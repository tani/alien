(defpackage #:alien/src/inductive/primitive
  (:use #:common-lisp)
  (:import-from #:alien/src/shared/name #:*n-nat* #:*n-nat-zero* #:*n-nat-succ* #:*n-bool-false* #:*n-bool-true*)
  (:import-from #:alien/src/shared/expr #:app-p #:app-fn #:app-arg #:binder-body #:const-levels #:const-name
    #:const-p #:expr-equal #:fvar-p #:get-app-args-list #:instantiate-lparams #:instantiate1 #:lam-p
    #:let-e-p #:let-e-body #:let-e-val #:mk-app #:mk-app-list #:mk-const #:mk-fvar #:mk-natlit #:mk-proj
    #:natlit-p #:natlit-val #:proj-idx #:proj-p #:proj-sname #:proj-struct)
  (:import-from #:alien/src/shared/env #:cinfo-all #:cinfo-induct #:cinfo-kind #:cinfo-lparams #:cinfo-native-nat-op
    #:cinfo-nfields #:cinfo-nindices #:cinfo-nminors #:cinfo-nmotives #:cinfo-nparams #:cinfo-rules
    #:cinfo-value #:get-const #:rec-rule-ctor #:rec-rule-nfields #:rec-rule-rhs)
  (:export #:verify-fuel-recursion))

(in-package #:alien/src/inductive/primitive)

;; Replay only forced reductions. A stuck proof, unaccounted branch, or
;; exhausted budget declines the optimization. Never unfold the candidate
;; by name or install symbolic equations into the kernel's conversion cache.
(defvar *budget*)
(defvar *variables*)
(defvar *facts*)
(defvar *loop*)
(defvar *projected*)
(defvar *depth* 0)
(defvar *in-guard* nil)

(defun decline ()
  "Leave the checked definition available with ordinary reduction only."
  (throw 'unsupported nil))

(defun require-match (condition)
  "Require one obligation of the symbolic execution."
  (unless condition (decline)))

(defun rigid ()
  "Create a distinct neutral token. No synthetic term is submitted for type inference."
  (mk-fvar (mk-const *n-nat* nil)))

(defun succ (term)
  "Construct a successor term."
  (mk-app (mk-const *n-nat-succ* nil) term))

(defun successor-value (v)
  "Normalize a symbolic natural successor."
  (if (integerp v) (1+ v) (list :succ v)))

(defun literal-spine (n)
  "Expose just the outermost constructor of a literal."
  (if (zerop n)
      (values (mk-const *n-nat-zero* nil) nil)
      (values (mk-const *n-nat-succ* nil) (list (mk-natlit (1- n))))))

(defun comparison (op x y)
  "Use only reflexivity, concrete comparisons, or the current case assumption."
  (cond ((and (integerp x) (integerp y)) (if (eq op :beq) (= x y) (<= x y)))
        ((equal x y) t)
        ((and (eq op :ble) (eql x 0)) t)
        ((and (eq op :ble) (eql x 1) (consp y) (eq (car y) :succ)) t)
        (t (let ((fact (assoc (list op x y) *facts* :test #'equal)))
             (require-match fact)
             (cdr fact)))))

(defun specialize (head c body)
  "Instantiate one transparent definition or checked recursor rule."
  (require-match (= (length (cinfo-lparams c)) (length (const-levels head))))
  (instantiate-lparams body (cinfo-lparams c) (const-levels head)))

(defun nat-rec-p (head)
  "Identify a checked recursor on Nat, independently of its spelling."
  (when (const-p head)
    (let ((c (get-const (const-name head))))
      (and (eq (cinfo-kind c) :rec) (equal (cinfo-all c) (list *n-nat*))
           (zerop (cinfo-nparams c)) (zerop (cinfo-nindices c))
           (= 1 (cinfo-nmotives c)) (= 2 (cinfo-nminors c))))))

(declaim (ftype function expose symbolic-value))

(defun checked-constructor (head args)
  "Return the constructor declaration only for a fully applied constructor."
  (require-match (const-p head))
  (let ((c (get-const (const-name head))))
    (require-match (and (eq :ctor (cinfo-kind c))
                (= (length args) (+ (cinfo-nparams c) (cinfo-nfields c)))))
    c))

(defun iota (head args)
  "Apply the checked rule to parameters, motives, minors, constructor fields and residual arguments."
  (let* ((c (get-const (const-name head)))
         (n (+ (cinfo-nparams c) (cinfo-nmotives c) (cinfo-nminors c)))
         (tail (nthcdr (+ n (cinfo-nindices c)) args)))
    (require-match tail)
    (multiple-value-bind (ctor fields) (expose (car tail))
      (let* ((constructor (checked-constructor ctor fields))
             (name (const-name ctor))
             (rule (find name (cinfo-rules c) :key #'rec-rule-ctor)))
        (require-match (and rule (= (rec-rule-nfields rule) (cinfo-nfields constructor))))
        (mk-app-list (specialize head c (rec-rule-rhs rule))
          (append (subseq args 0 n) (last fields (rec-rule-nfields rule)) (cdr tail)))))))

(defun projection (term)
  "Reduce a projection, retaining the outer projection on a fuel recursion."
  (multiple-value-bind (head args) (expose (proj-struct term) t)
    (if (nat-rec-p head)
        (values (mk-proj (proj-sname term) (proj-idx term) (mk-app-list head args)) t)
        (let ((c (checked-constructor head args)) (index (proj-idx term)))
          (require-match (and (eq (proj-sname term) (cinfo-induct c)) (< index (cinfo-nfields c))))
          (values (nth (+ (cinfo-nparams c) index) args) nil)))))

(defun bool-result (op args)
  "Evaluate a previously certified comparison under the current assumptions."
  (require-match (= 2 (length args)))
  ;; Do not assume anything about a recursive result to choose a branch.
  (let* ((*in-guard* t)
         (b (comparison op (symbolic-value (first args)) (symbolic-value (second args)))))
    (mk-const (if b *n-bool-true* *n-bool-false*) nil)))

(defun delta-or-iota (head args projected)
  "Return the next term and stack, or NIL when HEAD is a symbolic boundary."
  (let* ((c (get-const (const-name head))) (op (cinfo-native-nat-op c)))
    (case (cinfo-kind c)
      (:ctor nil)
      (:def
       (cond ((member op '(:beq :ble)) (values (bool-result op args) nil))
             (op nil)
             (t (values (specialize head c (cinfo-value c)) args))))
      (:rec
       ;; Stop at the call boundary. Division projects field zero of
       ;; the course-of-values pair. Well-founded recursion instead
       ;; supplies a pair of operands and a proof after the major.
       (unless (and (nat-rec-p head)
                (if *projected* (and projected (= 4 (length args))) (= 6 (length args))))
         (values (iota head args) nil)))
      (otherwise (decline)))))

(defun head-step (term args projected)
  "Take one call-by-name step without inspecting unused arguments."
  (cond ((app-p term) (values (app-fn term) (cons (app-arg term) args)))
        ((and (lam-p term) args) (values (instantiate1 (binder-body term) (car args)) (cdr args)))
        ((let-e-p term) (values (instantiate1 (let-e-body term) (let-e-val term)) args))
        ((const-p term) (delta-or-iota term args projected))
        ((proj-p term)
         (multiple-value-bind (next stop) (projection term) (values next args stop)))
        ((or (natlit-p term) (fvar-p term)) nil)
        (t (decline))))

(defun expose (term &optional projected)
  "Reduce to a constructor, neutral, certified arithmetic operator or suspended fuel loop."
  (let ((*depth* (1+ *depth*)) (args nil))
    (require-match (< *depth* 128))
    (loop
      (require-match (plusp (decf *budget*)))
      (multiple-value-bind (next rest stop) (head-step term args projected)
        (when stop (return (values next rest)))
        (unless next
          (when (natlit-p term)
            (require-match (null args))
            (return (literal-spine (natlit-val term))))
          (return (values term args)))
        (setf term next args rest)))))

(defstruct frame rec projection pair)

(defun unpack-pair (arg)
  "Separate a two-field state constructor from its changing arguments."
  (multiple-value-bind (head args) (expose arg)
    (require-match (= 2 (cinfo-nfields (checked-constructor head args))))
    (values (mk-app-list head (butlast args 2)) (last args 2))))

(defun record-frame (rec projection pair)
  "Require the recursive call to reuse the identical recursor, projection and state constructor."
  (if *loop*
      (progn
        (require-match (expr-equal rec (frame-rec *loop*)))
        (require-match (eq projection (frame-projection *loop*)))
        (when pair (require-match (expr-equal pair (frame-pair *loop*)))))
      (setf *loop* (make-frame :rec rec :projection projection :pair pair))))

(defun call-value (head args)
  "Capture a loop entry or verify a recursive edge. The final argument is universally abstracted."
  (require-match (not *in-guard*))
  (let ((projection nil))
    (when *projected*
      (require-match (and (proj-p head) (zerop (proj-idx head)) (= 2 (length args))))
      (setf projection (proj-sname head))
      (multiple-value-bind (h xs) (get-app-args-list (proj-struct head))
        (require-match (= 4 (length xs)))
        (setf head h args (append xs args))))
    (require-match (and (nat-rec-p head) (= 6 (length args))))
    (multiple-value-bind (pair state)
        (if projection (values nil (list (fifth args))) (unpack-pair (fifth args)))
      (record-frame (mk-app-list head (subseq args 0 3)) projection pair)
      (list* :call (symbolic-value (fourth args)) (mapcar #'symbolic-value state)))))

(defun symbolic-value (term)
  "Read out an arithmetic expression or a call with its explicit fuel and state."
  (let ((*depth* (1+ *depth*)))
    (multiple-value-bind (head args) (expose term)
      (cond
        ((fvar-p head)
         (require-match (null args))
         (or (cdr (assoc head *variables*)) (decline)))
        ((or (proj-p head) (nat-rec-p head)) (call-value head args))
        ((eq (const-name head) *n-nat-zero*) (require-match (null args)) 0)
        ((eq (const-name head) *n-nat-succ*)
         (require-match (= 1 (length args)))
         (successor-value (symbolic-value (car args))))
        (t (let ((op (cinfo-native-nat-op (get-const (const-name head)))))
             (require-match (and op (= 2 (length args))))
             (let ((x (symbolic-value (first args))) (y (symbolic-value (second args))))
               (if (and (eq op :add) (eql y 1)) (successor-value x) (list op x y)))))))))

(defun unfold-step (fuel a b)
  "Open the actual successor branch with fresh fuel, state and an arbitrary trailing argument."
  (multiple-value-bind (head args) (get-app-args-list (frame-rec *loop*))
    (let* ((next (iota head (append args (list (succ fuel)))))
           (projection (frame-projection *loop*))
           (fn (if projection (mk-proj projection 0 next) next))
           (state (if projection a (mk-app-list (frame-pair *loop*) (list a b)))))
      (mk-app-list fn (list state (rigid))))))

(defun obligation (term expected &rest facts)
  "Verify one path, under exactly the supplied facts about its input."
  (let ((*facts* facts))
    (require-match (equal (symbolic-value term) expected))))

(defun division-step (op body)
  "For d > 0 the state decreases by d whenever d <= a, and otherwise terminates."
  (let ((test '(:ble (:succ :y) :a)) (next '(:call :k (:sub :a (:succ :y)))))
    (obligation body (if (eq op :div) 0 :a) (cons test nil))
    (obligation body (if (eq op :div) (successor-value next) next) (cons test t))))

(defun gcd-step (body)
  "Check Euclid's step. The first component decreases because b % a < a when a is positive."
  (obligation body :b '((:beq :a 0) . t))
  (obligation body '(:call :k (:mod :b :a) :a) '((:beq :a 0) . nil)))

(defun bit-step (op body)
  "Check the zero boundaries and the four low-bit cases with positive operands."
  (let* ((next '(:call :k (:div :a 2) (:div :b 2)))
         (double (list :add next next))
         (x '(:beq :a 0)) (y '(:beq :b 0)))
    (obligation body (if (eq op :land) 0 :b) (cons x t))
    (obligation body (if (eq op :land) 0 :a) (cons x nil) (cons y t))
    (dolist (p '(nil t))
      (dolist (q '(nil t))
        (let ((low (ecase op (:land (and p q)) (:lor (or p q)) (:xor (not (eq p q))))))
          (obligation body (if low (successor-value double) double)
            (cons x nil) (cons y nil)
            (cons '(:beq (:mod :a 2) 1) p) (cons '(:beq (:mod :b 2) 1) q)))))))

(defun check-step (op)
  "Check one iteration for arbitrary inputs, without relying on a specific bound proof."
  ;; Initially fuel = x + 1. From fuel = k + 1 > a and a' < a, k > a'.
  ;; The zero-fuel alternative is consequently unreachable. The fresh
  ;; trailing argument has no symbolic value: forcing it must fail.
  (let* ((k (rigid)) (a (rigid)) (b (rigid))
         (*variables* (list* (cons k :k) (cons a :a) (cons b :b) *variables*))
         (body (unfold-step k a b)))
    (ecase op
      ((:div :mod) (division-step op body))
      (:gcd (gcd-step body))
      ((:land :lor :xor) (bit-step op body)))))

(defun division-entry (op f x y)
  "Cover division by zero, both modulus shortcuts, and the initial fuel of repeated subtraction."
  (let ((zero (mk-natlit 0)) (sx (succ x)) (sy (succ y)))
    (if (eq op :div)
        (progn
          (obligation (mk-app-list f (list x zero)) 0)
          (obligation (mk-app-list f (list x sy)) '(:call (:succ :x) :x)))
        (let ((test '(:ble (:succ :y) (:succ :x))) (both (mk-app-list f (list sx sy))))
          (obligation (mk-app-list f (list zero y)) 0)
          (obligation (mk-app-list f (list sx zero)) '(:succ :x))
          (obligation both '(:succ :x) (cons test nil))
          (obligation both '(:call (:succ (:succ :x)) (:succ :x)) (cons test t))))))

(defun verify-fuel-recursion (op c)
  "Verify the entry and every reachable step, without relying on export identities or hashes."
  (let* ((x (rigid)) (y (rigid)) (f (cinfo-value c))
         (*variables* (list (cons x :x) (cons y :y)))
         (*budget* 100000) (*loop* nil) (*projected* (member op '(:div :mod))))
    (catch 'unsupported
      (if *projected*
          (division-entry op f x y)
          (obligation (mk-app-list f (list x y)) '(:call (:succ :x) :x :y)))
      (check-step op)
      t)))
