(in-package #:clean)
(declaim (optimize (speed 3)
                   (safety 0)
                   (debug 0)
                   (space 0)
                   (compilation-speed 0))) ; see package.lisp

;;; Type checker: inference, weak head normalisation, definitional equality.
;;; Algorithmically this follows the Lean 4 C++ kernel (type_checker.cpp).

(defvar *lparams* '() "Universe parameters of the declaration being checked.")

;;; Per-declaration caches (STABs keyed by expression, or by a pair of
;;; expressions for the equality caches).
(defvar *rec-rhs-cache* (make-stab))
(defvar *infer-cache* (make-stab))
(defvar *infer-only-cache* (make-stab))
(defvar *whnf-core-cache* (make-stab))
(defvar *whnf-cache* (make-stab))
(defvar *eqv-cache* (make-stab))
(defvar *fail-cache* (make-stab))
(defvar *const-type-cache* (make-stab))
(defvar *const-value-cache* (make-stab))
(declaim (type stab *infer-cache* *infer-only-cache* *whnf-core-cache* *whnf-cache*
               *eqv-cache* *fail-cache* *const-type-cache* *const-value-cache*)
         (sb-ext:always-bound *infer-cache* *infer-only-cache* *whnf-core-cache* *whnf-cache*
                              *eqv-cache* *fail-cache* *const-type-cache* *const-value-cache*))

;;; Caches that outlive a declaration, for keys and results that are both in
;;; the permanent table. The visible environment grows monotonically within
;;; a worker. Fully checked inference has a separate, scope-sensitive cache.
(defvar *g-infer-only-cache* (make-stab 65536))
(defvar *g-whnf-cache* (make-stab 65536))
(defvar *g-eqv-cache* (make-stab 65536))
(declaim (type stab *g-infer-only-cache* *g-whnf-cache* *g-eqv-cache*)
         (sb-ext:always-bound *g-infer-only-cache* *g-whnf-cache* *g-eqv-cache*))

(declaim (inline perm-p))
(defun perm-p (e) (not (logtest (expr-flags e) +temp+)))

(defvar *check-cache* (make-stab))
(defvar *g-check-cache* (make-stab 4096))
(declaim (type stab *check-cache* *g-check-cache*)
         (sb-ext:always-bound *check-cache* *g-check-cache*))

(defun reset-tc-caches ()
  (stab-clear *rec-rhs-cache*)
  (mapc #'stab-clear (list *check-cache* *infer-cache* *infer-only-cache* *whnf-core-cache* *whnf-cache*
                           *eqv-cache* *fail-cache* *const-type-cache* *const-value-cache*)))

(defun promote (e)
  "A permanent copy of E, or NIL when E contains a free variable that is not
permanent."
  (if (perm-p e)
      e
      (let ((*intern-perm* t))
        (with-memo (lookup store)
          (labels ((go1 (e)
                     (if (perm-p e)
                         e
                         (or (lookup e 0)
                             (store e 0
                                    (etypecase e
                                      (fvar (return-from promote nil))
                                      (app (mk-app (go1 (app-fn e)) (go1 (app-arg e))))
                                      (lam (mk-lam (go1 (binder-dom e)) (go1 (binder-body e))
                                                   (binder-bname e) (binder-bi e)))
                                      (pi (mk-pi (go1 (binder-dom e)) (go1 (binder-body e))
                                                 (binder-bname e) (binder-bi e)))
                                      (let-e (mk-let (go1 (let-e-type e)) (go1 (let-e-val e))
                                                     (go1 (let-e-body e)) (let-e-bname e)))
                                      (proj (mk-proj (proj-sname e) (proj-idx e) (go1 (proj-struct e))))
                                      (bvar (mk-bvar (bvar-idx e)))
                                      (sort (mk-sort (sort-level e)))
                                      (natlit (mk-natlit (natlit-val e)))
                                      (strlit (mk-strlit (strlit-val e)))))))))
            (go1 e))))))

(defmacro keep-perm (tab key key2 form)
  "Return FORM's value, recording a permanent copy in TAB under KEY/KEY2."
  (let ((r (gensym)) (p (gensym)))
    `(let* ((,r ,form) (,p (promote ,r)))
       (if ,p (stab-put ,tab ,key ,key2 ,p) ,r))))

(defmacro cached ((tab key &optional key2) &body body)
  "Return the cached value of KEY (and KEY2) in TAB, computing it with BODY."
  (let ((k (gensym)) (k2 (gensym)))
    `(let ((,k ,key) (,k2 ,key2))
       (or (stab-get ,tab ,k ,k2)
           (stab-put ,tab ,k ,k2 (progn ,@body))))))

(defstruct (susp (:constructor make-susp (head stack thunk)))
  "A machine state stopped at a constant HEAD applied
to the entries on STACK, not yet materialised; THUNK materialises it.  Lazy
delta reduction unfolds such states further, and iota and projection steps
take constructor fields from them, without building the intermediate
terms."
  (head nil :type const)
  (stack nil :type list)
  (thunk nil :type function)
  (term nil))

(defun force (x)
  "The term for X, a term or a SUSP."
  (if (susp-p x)
      (or (susp-term x) (setf (susp-term x) (funcall (susp-thunk x))))
      x))

;;; ------------------------------------------------------------------
;;; Constants

;;; Universe instantiations of constants that are already in the environment
;;; are built in the permanent table and cached for the rest of the run:
;;; Std instantiates the same (constant, levels) pairs over and over.  Constants
;;; not yet added (the inductive block being checked, nested auxiliaries) live
;;; in the scratch table and use the per-declaration caches.
(defvar *global-const-type-cache* (make-stab 65536))
(defvar *global-const-value-cache* (make-stab 65536))
(declaim (type stab *global-const-type-cache* *global-const-value-cache*)
         (sb-ext:always-bound *global-const-type-cache* *global-const-value-cache*))

(defmacro const-inst (e c accessor local global)
  `(if (cinfo-added ,c)
       (cached (,global ,e)
         (let ((*intern-perm* t))
           (instantiate-lparams (,accessor ,c) (cinfo-lparams ,c) (const-levels ,e))))
       (cached (,local ,e)
         (instantiate-lparams (,accessor ,c) (cinfo-lparams ,c) (const-levels ,e)))))

(defun const-type-inst (e c)
  "Type of constant expression E (whose info is C), with universes instantiated."
  (const-inst e c cinfo-type *const-type-cache* *global-const-type-cache*))

(defun const-value-inst (e c)
  (const-inst e c cinfo-value *const-value-cache* *global-const-value-cache*))

(defun const-body-inst (e c m)
  "The value of constant E (info C) under its first M lambdas, with universes
instantiated.  Reduction consumes those binders without looking at their
domains, so they need no instance."
  (declare (fixnum m))
  (if (zerop m)
      (const-value-inst e c)
      (flet ((body ()
               (let ((v (cinfo-value c)))
                 (dotimes (i m) (setf v (binder-body v)))
                 (instantiate-lparams v (cinfo-lparams c) (const-levels e)))))
        (if (cinfo-added c)
            (cached (*global-const-value-cache* e m) (let ((*intern-perm* t)) (body)))
            (cached (*const-value-cache* e m) (body))))))

(defun unfold-onto (e c stack)
  "Values BODY ENV REST: the unfolding of constant E (info C) applied to the
entries on STACK, with the leading lambdas already applied."
  (let ((v (cinfo-value c)) (m 0) (env '()))
    (declare (fixnum m))
    (loop while (and stack (lam-p v))
          do (push (pop stack) env) (incf m) (setf v (binder-body v)))
    (values (const-body-inst e c m) env stack)))

;;; ------------------------------------------------------------------
;;; Literals

(defun nat-lit-ext-p (e)
  (or (natlit-p e) (and (const-p e) (eq (const-name e) *n-nat-zero*))))

(declaim (ftype (function (t) (values unsigned-byte &optional)) nat-lit-ext-val))
(defun nat-lit-ext-val (e)
  (if (natlit-p e) (natlit-val e) 0))

(defun mk-nat-type () (mk-const *n-nat* '()))

(defun nat-lit-to-constructor (e)
  (let ((n (natlit-val e)))
    (if (eql n 0)
        (mk-const *n-nat-zero* '())
        (mk-app (mk-const *n-nat-succ* '()) (mk-natlit (generic-arithmetic (1- n)))))))

(defun string-lit-to-constructor (e)
  (let* ((char (mk-const *n-char* '()))
         (lz (list *level-zero*))
         (nil-e (mk-app (mk-const *n-list-nil* lz) char))
         (cons-e (mk-app (mk-const *n-list-cons* lz) char))
         (ofnat (mk-const *n-char-ofnat* '()))
         (r nil-e))
    (loop for ch across (reverse (strlit-val e))
          do (setf r (mk-app (mk-app cons-e (mk-app ofnat (mk-natlit (char-code ch)))) r)))
    (mk-app (mk-const *n-string-oflist* '()) r)))

;;; ------------------------------------------------------------------
;;; Sorts / Pis

(defun ensure-sort (e)
  (if (sort-p e) e
      (let ((w (whnf e)))
        (if (sort-p w) w (kfail "type expected, got ~A" (expr-to-string e))))))

(defun ensure-pi (e)
  (if (pi-p e) e
      (let ((w (whnf e)))
        (if (pi-p w) w (kfail "function expected, got ~A" (expr-to-string e))))))

(defun is-prop (e)
  (let ((w (whnf (infer e t))))
    (eq w *prop*)))

(defun check-level (l)
  (unless (level-params-ok-p l *lparams*)
    (kfail "undeclared universe parameter in ~A" (level-to-string l))))

;;; ------------------------------------------------------------------
;;; Type inference

(defvar *check-token* nil)
;; Tokens identify both the declaration environment and its allowed universe
;; names. In a worker the shared input DAG is read-only.
(defvar *scope-tokens* (make-hash-table :test 'equal))
(defvar *shared-input-p* nil)
(defvar *log-checked-nodes* nil)
(defvar *checked-nodes* nil)
(defun check-token (params)
  (or (gethash params *scope-tokens*)
      (setf (gethash params *scope-tokens*) (list nil))))

(defmacro with-lparams ((params) &body body)
  `(let* ((*lparams* ,params) (*check-token* (check-token *lparams*))) ,@body))

(defstruct (application-type (:constructor defer-application-type (body args)))
  (body nil :type expr) (args nil :type simple-vector) result)

(defun force-application-type (value)
  (if (application-type-p value)
      (or (application-type-result value)
          (setf (application-type-result value)
                (instantiate-rev (application-type-body value) (application-type-args value))))
      value))

(defun infer (e &optional infer-only deferred)
  (when (fvar-p e) (return-from infer (fvar-type e)))
  (when (and (const-p e) (null (const-levels e)))
    (let ((c (get-const (const-name e))))
      (unless (null (cinfo-lparams c))
        (kfail "incorrect number of universe levels for ~A" (name-to-string (const-name e))))
      (return-from infer (cinfo-type c))))
  (when (has-loose-bvars-p e) (kfail "unexpected loose bound variable"))
  (let* ((cached (if *shared-input-p* (stab-get *infer-cache* e nil) (expr-checked-type e)))
         (token (if (has-lparam-p e) *check-token* *scope-tokens*)))
    (cond ((and cached (eq (car cached) token)) (if deferred (cdr cached) (force-application-type (cdr cached))))
          ((not infer-only)
           (let* ((r (if (and deferred (app-p e)) (infer-app e t) (infer-core e nil))) (entry (cons token r)))
             (if *shared-input-p*
                 (stab-put *infer-cache* e nil entry)
                 (progn (when *log-checked-nodes* (push e *checked-nodes*))
                        (setf (expr-checked-type e) entry)))
             r))
          ((perm-p e)
           (or (stab-get *g-infer-only-cache* e nil)
               (keep-perm *g-infer-only-cache* e nil
                          (cached (*infer-only-cache* e) (infer-core e t)))))
          (t (cached (*infer-only-cache* e) (infer-core e t))))))

(defun infer-core (e infer-only)
  (etypecase e
    (fvar (fvar-type e))
    (sort (unless infer-only (check-level (sort-level e)))
     (mk-sort (mk-succ (sort-level e))))
    (const (infer-const e infer-only))
    (app (if infer-only (infer-app-only e) (infer-app e)))
    (lam (infer-lambda e infer-only))
    (pi (mk-sort (infer-pi e infer-only)))
    (let-e (infer-let e infer-only))
    (natlit (mk-nat-type))
    (strlit (mk-const *n-string* '()))
    (proj (infer-proj e infer-only))
    (bvar (kfail "unexpected bound variable"))))

(defun infer-const (e infer-only)
  (let ((c (get-const (const-name e))))
    (unless (= (length (cinfo-lparams c)) (length (const-levels e)))
      (kfail "incorrect number of universe levels for ~A" (name-to-string (const-name e))))
    (unless infer-only (mapc #'check-level (const-levels e)))
    (const-type-inst e c)))

(declaim (inline same-term-p))
(defun same-term-p (x y)
  ;; Imported compound nodes are not interned, so equal subterms need not
  ;; be EQ.
  (or (eq x y) (and (= (expr-hash x) (expr-hash y)) (same-syntax x y))))

(defun matches-domain (pattern actual args end count)
  "Recognize an application domain after substituting preceding arguments.
Returning NIL requests the full substitution and conversion check.  Under D
binders of the pattern, bound variable K >= D stands for argument K - D."
  (declare (simple-vector args) (fixnum end count))
  (let ((fuel 64))
    (declare (fixnum fuel))
    (labels ((match (p a d)
               (declare (fixnum d))
               (cond ((<= (expr-bvr p) d) (same-term-p p a))
                     ((bvar-p p)
                      (let ((k (- (bvar-idx p) d)))
                        (declare (fixnum k))
                        (and (< k count) (same-term-p a (svref args (- end 1 k))))))
                     ((not (plusp (decf fuel))) nil)
                     ((app-p p)
                      (and (app-p a)
                           (match (app-arg p) (app-arg a) d)
                           (match (app-fn p) (app-fn a) d)))
                     ((pi-p p)
                      (and (pi-p a)
                           (match (binder-dom p) (binder-dom a) d)
                           (match (binder-body p) (binder-body a) (1+ d))))
                     ((lam-p p)
                      (and (lam-p a)
                           (match (binder-dom p) (binder-dom a) d)
                           (match (binder-body p) (binder-body a) (1+ d))))
                     ((proj-p p)
                      (and (proj-p a) (eq (proj-sname p) (proj-sname a)) (= (proj-idx p) (proj-idx a))
                           (match (proj-struct p) (proj-struct a) d))))))
      (match pattern actual 0))))

(defvar *prefix-cache* (make-array (* 4 8192) :initial-element nil))
(declaim (type simple-vector *prefix-cache*))

(defun matches-deferred-domain (p a args end count)
  (declare (simple-vector args) (fixnum end count) (type application-type a))
  (let* ((vals (application-type-args a)) (n (length vals)) (fuel 128))
    (declare (fixnum n fuel))
    (labels ((match (p q)
               (when (bvar-p p)
                 (let ((i (bvar-idx p)))
                   (unless (< i count) (return-from match nil))
                   (setf p (svref args (the fixnum (- end i 1)))) ))
               (when (bvar-p q)
                 (let ((i (bvar-idx q)))
                   (unless (< i n) (return-from match nil))
                   (setf q (svref vals (the fixnum (- n i 1)))) ))
               (cond ((and (not (has-loose-bvars-p p))
                           (or (eq p q) (and (= (expr-hash p) (expr-hash q)) (same-syntax p q))))
                      t)
                     ((and (app-p p) (app-p q) (plusp (decf fuel)))
                      (and (match (app-fn p) (app-fn q)) (match (app-arg p) (app-arg q)))))))
      (match p (application-type-body a)))))

(defun infer-app (e &optional deferred)
  "Check an application spine F A1 ... An at once.  Each argument's type is
compared with the binder domain instantiated with the preceding arguments;
the body is instantiated once at the end (or whenever whnf is needed to
expose the next binder)."
  (let* ((n (get-app-num-args e))
         (short (if (<= n 64) n 0))
         (stack-args (make-array short)) (stack-prefixes (make-array short))
         (args (if (= short n) stack-args (make-array n)))
         (prefixes (if (= short n) stack-prefixes (make-array n)))
         (begin 0) (j 0) (f e) (fty nil) (cache *prefix-cache*))
    (declare (dynamic-extent stack-args stack-prefixes) (fixnum n begin j))
    (loop for i fixnum downfrom (1- n) to 0 do
      (setf (svref args i) (app-arg f) (svref prefixes i) f
            f (app-fn f))
      (when (and (not fty) (app-p f))
        (let ((k (* 4 (logand (expr-hash f) 8191))))
          (when (and (eq f (svref cache k))
                     (eq *check-token* (svref cache (+ k 1))))
            (setf begin i j (the fixnum (svref cache (+ k 2)))
                  fty (svref cache (+ k 3)))))))
    (unless fty (setf fty (infer f nil)))
    (loop for i fixnum from begin below n do
        (unless (pi-p fty)
          (setf fty (ensure-pi (instantiate-rev fty args (the fixnum (- i j)) j))
                j i))
        (let* ((a (svref args i)) (domain (binder-dom fty))
               (actual (unless (lam-p a) (infer a nil t))))
          (unless (and actual
                       (or (if (application-type-p actual)
                               (matches-deferred-domain domain actual args i (the fixnum (- i j)))
                               (matches-domain domain actual args i (the fixnum (- i j))))
                           (domain-congruence domain args i (the fixnum (- i j)) actual)))
            (let ((d (instantiate-rev domain args (the fixnum (- i j)) j)))
              (unless (if actual (is-def-eq (force-application-type actual) d) (check-has-type a d))
                (kfail "application type mismatch: ~A~%  argument type ~A~%  expected ~A"
                       (expr-to-string (mk-app-vec f args 0 (1+ i)))
                       (expr-to-string (or (force-application-type actual) (infer a nil))) (expr-to-string d)))))
          (setf fty (binder-body fty))
          (when (< i (1- n))
            (let* ((prefix (svref prefixes i)) (k (* 4 (logand (expr-hash prefix) 8191))))
              (setf (svref cache k) prefix (svref cache (+ k 1)) *check-token*
                    (svref cache (+ k 2)) j (svref cache (+ k 3)) fty)))))
    (let ((k (expr-bvr fty)))
      (if (and deferred (app-p fty) (< 0 k) (<= k (- n j)))
          (defer-application-type fty (subseq args (the fixnum (- n k)) n))
          (instantiate-rev fty args (the fixnum (- n j)) j)))))


(defun check-has-type (e expected)
  "Check E and return whether its type is definitionally equal to EXPECTED.
A lambda is checked against a pi binder by binder, which decides the same
as comparing its inferred pi type with EXPECTED but neither abstracts the
inferred type nor instantiates it again."
  (if (not (lam-p e))
      (is-def-eq (infer e nil) expected)
      (let ((global (and (perm-p e) (perm-p expected) (not (has-lparam-p e)))))
        (or (stab-get *check-cache* e expected)
            (and global (stab-get *g-check-cache* e expected))
            (let ((r (check-lambda-has-type e expected)))
              (when r
                (stab-put *check-cache* e expected t)
                (when global (stab-put *g-check-cache* e expected t)))
              r)))))

(defun shared-argument (e)
  ;; The same open expression occupies every argument slot of a closed
  ;; function. Keep its surrounding binders pending while checking it.
  (when (and (app-p e) (has-loose-bvars-p (app-arg e)) (app-p (app-fn e)))
    (let ((a (app-arg e)) (f e) (n 0))
      (declare (fixnum n))
      (loop while (app-p f)
            do (unless (eq a (app-arg f)) (return-from shared-argument nil))
               (incf n)
               (setf f (app-fn f)))
      (unless (has-loose-bvars-p f) (values a f n)))))

(defun check-open-body (e expected locals n &optional wf)
  ;; EXPECTED is closed. LOCALS holds all the variables in scope in E.
  ;; WF means EXPECTED is known to be a type (an instance of a checked
  ;; type, reached without reduction), so a binder domain syntactically
  ;; equal to its domain needs no further check.
  ;; A nondependent application with identical arguments and domains has
  ;; just one distinct argument judgment. Descending into it avoids copying
  ;; the entire argument DAG every time we open a surrounding lambda.
  (declare (simple-vector locals) (fixnum n))
  (loop
    ;; EXPECTED stays open over the locals from P on; it is instantiated
    ;; once after the lambdas instead of once per binder.
    (let ((p n))
      (declare (fixnum p))
      (loop while (and (lam-p e) (pi-p expected))
            do (let ((d (instantiate-rev (binder-dom e) locals n))
                     (domain (instantiate-rev (binder-dom expected) locals (- n p) p)))
                 (unless (and wf (or (eq d domain)
                                     (and (= (expr-hash d) (expr-hash domain)) (same-syntax d domain))))
                   (ensure-sort (infer d nil))
                   (unless (is-def-eq d domain) (return-from check-open-body nil)))
                 (when (= n (length locals))
                   (setf locals (adjust-array locals (* 2 (max 1 n)))))
                 (let ((local (mk-local domain nil (binder-bname e))))
                   (setf (svref locals n) local
                         expected (binder-body expected)
                         e (binder-body e))
                   (incf n))))
      (setf expected (instantiate-rev expected locals (- n p) p)))
    (multiple-value-bind (arg head arity) (shared-argument e)
      (unless arg (return))
      (let* ((ft (infer head nil))
             (dom (and (pi-p ft) (binder-dom ft))))
        (unless dom (return))
        (dotimes (i (the fixnum arity))
          (unless (and (pi-p ft) (eq dom (binder-dom ft))
                       (not (has-loose-bvars-p (binder-body ft))))
            (return-from check-open-body
              (check-has-type (instantiate-rev e locals n) expected)))
          (setf ft (binder-body ft)))
        (unless (is-def-eq ft expected) (return-from check-open-body nil))
        (setf expected dom e arg wf t))))
  (check-open e locals n expected wf))

;;; Checking under the locals of enclosing lambdas.  Instantiating a body
;;; copies every lambda inside it, and each of those is copied again when
;;; it is opened in turn.  An application is instead checked argument by
;;; argument under LOCALS: an argument is instantiated only when its bound
;;; variable occurs in the rest of the function type (so later domains or
;;; the result type need its value); an open lambda or application in any
;;; other position is checked against its domain in place.

(defvar *occurs-cache* (make-array (* 2 8192) :initial-element nil))
(declaim (type simple-vector *occurs-cache*) (sb-ext:always-bound *occurs-cache*))

(defun bvar-occurs-p (e k)
  "Does loose bound variable K occur in E?"
  (declare (fixnum k))
  (with-memo (lookup store)
    (labels ((go1 (e k)
               (declare (fixnum k))
               (cond ((<= (expr-bvr e) k) nil)
                     ((bvar-p e) (= (bvar-idx e) k))
                     (t (let ((r (lookup e k)))
                          (if r
                              (eq r :yes)
                              (let ((v (typecase e
                                         (app (or (go1 (app-arg e) k) (go1 (app-fn e) k)))
                                         (binder (or (go1 (binder-dom e) k) (go1 (binder-body e) (1+ k))))
                                         (let-e (or (go1 (let-e-type e) k) (go1 (let-e-val e) k)
                                                    (go1 (let-e-body e) (1+ k))))
                                         (proj (go1 (proj-struct e) k)))))
                                (store e k (if v :yes :no))
                                v)))))))
      (go1 e k))))

(defun binder-dependent-p (body)
  "Does the variable bound around BODY occur in it?"
  (if (zerop (expr-bvr body))
      nil
      (let* ((c *occurs-cache*) (i (* 2 (logand 8191 (expr-hash body)))))
        (if (eq (svref c i) body)
            (svref c (1+ i))
            (let ((r (bvar-occurs-p body 0)))
              (setf (svref c i) body (svref c (1+ i)) r)
              r)))))

(defun check-open (e locals n expected wf)
  "Whether E, whose loose bound variables stand for LOCALS[0, N) (innermost
last), has type EXPECTED.  WF as for CHECK-OPEN-BODY."
  (declare (simple-vector locals) (fixnum n))
  (cond ((zerop (expr-bvr e)) (check-has-type e expected))
        ((lam-p e)
         (let* ((pi (pi-p expected)) (p (if pi expected (whnf expected))))
           (if (pi-p p)
               (let ((*fvar-depth* *fvar-depth*))
                 (check-open-body e p locals n (and pi wf)))
               (check-has-type (instantiate-rev e locals n) expected))))
        ((and (app-p e) (open-lambda-argument-p e))
         (is-def-eq (infer-open-app e locals n) expected))
        (t (check-has-type (instantiate-rev e locals n) expected))))

(defun open-lambda-argument-p (e)
  "Does the application E have an open lambda argument?"
  (loop while (app-p e)
        do (let ((a (app-arg e)))
             (when (and (lam-p a) (has-loose-bvars-p a)) (return t)))
           (setf e (app-fn e))))

(defun infer-open-app (e locals n)
  "The type of the application E under LOCALS, as for CHECK-OPEN."
  (declare (simple-vector locals) (fixnum n))
  (multiple-value-bind (f args) (get-app-args e)
    (let* ((nargs (length args))
           (fty (infer (instantiate-rev f locals n) nil))
           (vals (make-array nargs :initial-element nil))
           (j 0))
      (declare (fixnum nargs j))
      (dotimes (i nargs)
        (unless (pi-p fty)
          (setf fty (ensure-pi (instantiate-rev fty vals (the fixnum (- i j)) j)) j i))
        (let* ((a (svref args i))
               (dom (instantiate-rev (binder-dom fty) vals (the fixnum (- i j)) j))
               (body (binder-body fty)))
          ;; VALS[I] stays NIL only when nothing refers to it.
          (if (and (has-loose-bvars-p a)
                   (or (lam-p a) (and (app-p a) (open-lambda-argument-p a)))
                   (not (binder-dependent-p body)))
              (unless (check-open a locals n dom t)
                (kfail "application type mismatch: ~A~%  expected ~A"
                       (expr-to-string (instantiate-rev e locals n)) (expr-to-string dom)))
              (let ((v (instantiate-rev a locals n)))
                (setf (svref vals i) v)
                (unless (check-has-type v dom)
                  (kfail "application type mismatch: ~A~%  argument type ~A~%  expected ~A"
                         (expr-to-string (instantiate-rev e locals n))
                         (expr-to-string (infer v nil)) (expr-to-string dom)))))
          (setf fty body)))
      (instantiate-rev fty vals (the fixnum (- nargs j)) j))))

(defun check-lambda-has-type (e expected)
  (let* ((wf (pi-p expected))
         (p (if wf expected (whnf expected)))
         (*fvar-depth* *fvar-depth*))
    (if (not (pi-p p))
        (is-def-eq (infer e nil) expected)
        (let* ((vec (make-array (min (binder-telescope-length e #'lam-p)
                                     (binder-telescope-length p #'pi-p))))
               (n 0))
          (declare (fixnum n))
          (loop while (< n (length vec))
                do (let* ((de (binder-dom e)) (dq (binder-dom p))
                          ;; Both domains sit under the same N binders, so
                          ;; syntactically equal ones instantiate to the same term.
                          (same (or (eq de dq) (and (= (expr-hash de) (expr-hash dq)) (same-syntax de dq))))
                          (dp (instantiate-rev dq vec n))
                          (dl (if same dp (instantiate-rev de vec n))))
                     ;; The domain of a well-formed pi is a type.
                     (unless (and same wf) (ensure-sort (infer dl nil)))
                     (unless (or same (is-def-eq dl dp)) (return-from check-lambda-has-type nil))
                     (setf (svref vec n) (mk-local dp nil (binder-bname e)))
                     (incf n)
                     (setf e (binder-body e) p (binder-body p))))
          (check-open-body e (instantiate-rev p vec n) vec n wf)))))

(defun infer-app-only (e)
  (multiple-value-bind (f args) (get-app-args e)
    (let* ((n (length args))
           (fty (infer f t))
           (j 0))
      (declare (fixnum n j))
      (dotimes (i n)
        (if (pi-p fty)
            (setf fty (binder-body fty))
            (progn
              (setf fty (instantiate-rev fty args (- i j) j))
              (setf fty (ensure-pi fty))
              (setf j i)
              (setf fty (binder-body fty)))))
      (instantiate-rev fty args (- n j) j))))

(defun infer-lambda (e infer-only)
  (let* ((vec (make-array (binder-telescope-length e #'lam-p))) (n 0)
         (*fvar-depth* *fvar-depth*))
    (declare (fixnum n))
    (loop while (lam-p e)
          do (let ((d (instantiate-rev (binder-dom e) vec n)))
               (unless infer-only (ensure-sort (infer d nil)))
               (setf (svref vec n) (mk-local d nil (binder-bname e)))
               (incf n)
               (setf e (binder-body e))))
    (mk-binding-fvars nil vec (infer (instantiate-rev e vec n) infer-only))))

(defun infer-pi (e infer-only)
  "Return the universe level of pi type E."
  (let* ((vec (make-array (binder-telescope-length e #'pi-p))) (n 0) (us '())
         (*fvar-depth* *fvar-depth*))
    (declare (fixnum n))
    (loop while (pi-p e)
          do (let* ((d (instantiate-rev (binder-dom e) vec n))
                    (s (ensure-sort (infer d infer-only))))
               (push (sort-level s) us)
               (setf (svref vec n) (mk-local d nil (binder-bname e)))
               (incf n)
               (setf e (binder-body e))))
    (let ((r (sort-level (ensure-sort (infer (instantiate-rev e vec n) infer-only)))))
      (dolist (u us r) (setf r (mk-imax u r))))))

(defun infer-let (e infer-only)
  (let* ((vec (make-array (binder-telescope-length e #'let-e-p))) (n 0)
         (*fvar-depth* *fvar-depth*))
    (declare (fixnum n))
    (loop while (let-e-p e)
          do (let* ((ty (instantiate-rev (let-e-type e) vec n))
                    (val (instantiate-rev (let-e-val e) vec n)))
               (unless infer-only
                 (ensure-sort (infer ty nil))
                 (let ((vty (infer val nil)))
                   (unless (is-def-eq vty ty)
                     (kfail "let value type mismatch"))))
               (setf (svref vec n) (mk-local ty val (let-e-bname e)))
               (incf n)
               (setf e (let-e-body e))))
    (let ((r (infer (instantiate-rev e vec n) infer-only)))
      ;; Substitute the let-bound values back (zeta) instead of building lets.
      (if (expr-has-fvar-in r (coerce vec 'list))
          (let ((r2 r))
            (loop for i downfrom (1- (length vec)) to 0
                  do (let ((fv (svref vec i)))
                       (setf r2 (instantiate1 (abstract-fvars r2 (vector fv)) (fvar-value fv)))))
            r2)
          r))))

(defun infer-proj (e infer-only)
  (let* ((sname (proj-sname e)) (idx (proj-idx e)) (st (proj-struct e))
         (sty (whnf (infer st infer-only))))
    (multiple-value-bind (hd args) (get-app-args sty)
      (unless (and (const-p hd) (eq (const-name hd) sname))
        (kfail "invalid projection: structure type expected"))
      (let ((ic (get-const sname)))
        (unless (and (eq (cinfo-kind ic) :induct) (= (length (cinfo-ctors ic)) 1)
                     (= (cinfo-nindices ic) 0))
          (kfail "invalid projection: ~A is not a structure" (name-to-string sname)))
        (let* ((nparams (cinfo-nparams ic))
               (ctor (get-const (first (cinfo-ctors ic))))
               (_ (unless (= (length args) nparams) (kfail "invalid projection: bad params")))
               (r (const-type-inst (mk-const (cinfo-name ctor) (const-levels hd)) ctor))
               ;; Decide propness from the inductive's own universe as well: with
               ;; non-transitive defeq the instance's sort may fail to reduce to
               ;; Prop even though the structure was declared in Prop.
               (is-prop-type (or (is-prop sty)
                                 (let ((l (cinfo-result-level ic)))
                                   (and l (eq (level-normalize
                                               (level-instantiate l (cinfo-lparams ic) (const-levels hd)))
                                              *level-zero*)))))
               ;; Peel the parameter and field binders, substituting all of
               ;; them at once (VALS[J..M) are pending, outermost first).
               (vals (make-array (+ nparams idx)))
               (j 0) (m 0))
          (declare (ignore _) (fixnum j m))
          (flet ((expose ()
                   (unless (pi-p r)
                     (setf r (whnf (instantiate-rev r vals (- m j) j)) j m)
                     (unless (pi-p r) (kfail "invalid projection")))))
            (dotimes (i nparams)
              (expose)
              (setf (svref vals m) (svref args i) m (1+ m) r (binder-body r)))
            (dotimes (i idx)
              (expose)
              (when (and is-prop-type (binder-dependent-p (binder-body r))
                         (not (is-prop (instantiate-rev (binder-dom r) vals (- m j) j))))
                (kfail "invalid projection from a proposition"))
              (setf (svref vals m) (if (binder-dependent-p (binder-body r)) (mk-proj sname i st) nil)
                    m (1+ m) r (binder-body r)))
            (expose)
            (setf r (instantiate-rev (binder-dom r) vals (- m j) j)))
          (when (and is-prop-type (not (is-prop r)))
            (kfail "invalid projection from a proposition"))
          r)))))

;;; ------------------------------------------------------------------
;;; Weak head normal form

(defun whnf-core-stuck-head-p (f)
  "Can no head step apply to an application with head F?"
  (typecase f
    (const (let ((c (find-const (const-name f))))
             (not (and c (member (cinfo-kind c) '(:rec :quot))))))
    (fvar (null (fvar-value f)))
    ((or sort pi natlit strlit) t)
    (t nil)))

(defun whnf-core (e &optional cheap-rec cheap-proj)
  (typecase e
    ((or bvar sort pi lam natlit strlit const) e)
    (fvar (if (fvar-value e) (whnf-core (fvar-value e) cheap-rec cheap-proj) e))
    (t (let ((cacheable (not (or cheap-rec cheap-proj))))
         (or (and cacheable (stab-get *whnf-core-cache* e nil))
             (if cacheable
                 (stab-put *whnf-core-cache* e nil (whnf-core-1 e nil nil))
                 (whnf-core-1 e cheap-rec cheap-proj)))))))

(defun whnf-core-1 (e cheap-rec cheap-proj)
  (if (and (app-p e) (whnf-core-stuck-head-p (get-app-fn e)))
      e
      (run-head e nil nil cheap-rec cheap-proj)))

(defun reduce-proj (e cheap-rec cheap-proj)
  (if cheap-proj
      (let ((c (whnf-core (proj-struct e) cheap-rec cheap-proj)))
        (when (strlit-p c)
          (setf c (whnf-core (string-lit-to-constructor c) cheap-rec cheap-proj)))
        (ctor-field c (proj-idx e)))
      (reduce-proj-entry (proj-struct e) (proj-idx e))))

(defun reduce-proj-entry (x idx &optional keep-entry)
  "Field IDX of the structure X (a term or machine entry) once it reduces
to a constructor application, or NIL.  Only that field is materialised."
  (let ((c (whnf-lazy x)))
    (when (strlit-p c) (setf c (whnf (string-lit-to-constructor c))))
    (ctor-field c idx keep-entry)))

(defun ctor-field (c idx &optional keep-entry)
  "Field IDX of C, a term or a SUSP, when it is a constructor application."
  (declare (fixnum idx))
  (let ((mk (if (susp-p c) (susp-head c) (get-app-fn c))))
    (when (const-p mk)
      (let ((ci (find-const (const-name mk))))
        (when (and ci (eq (cinfo-kind ci) :ctor))
          (let ((k (fx+ (cinfo-nparams ci) idx)))
            (if (susp-p c)
                (let ((cell (nthcdr k (susp-stack c))))
                  (and cell (if keep-entry (car cell) (entry-value (car cell)))))
                (let ((nargs (get-app-num-args c)))
                  (when (< k nargs)
                    (let ((x c))
                      (dotimes (i (- nargs k 1)) (setf x (app-fn x)))
                      (app-arg x)))))))))))

(defun quot-reduce (e c)
  (let* ((kind (cinfo-quot-kind c))
         (mk-pos (case kind (:lift 5) (:ind 4) (t (return-from quot-reduce nil))))
         (arg-pos 3))
    (multiple-value-bind (f args) (get-app-args e)
      (declare (ignore f))
      (when (> (length args) mk-pos)
        (let ((mk (whnf (svref args mk-pos))))
          (when (is-app-of mk *n-quot-mk* 3)
            (mk-app-vec (mk-app (svref args arg-pos) (app-arg mk))
                        args (1+ mk-pos))))))))

(defun mk-nullary-cnstr (ty nparams)
  (multiple-value-bind (hd args) (get-app-args ty)
    (when (const-p hd)
      (let ((ic (find-const (const-name hd))))
        (when (and ic (eq (cinfo-kind ic) :induct) (cinfo-ctors ic) (>= (length args) nparams))
          (mk-app-vec (mk-const (first (cinfo-ctors ic)) (const-levels hd)) args 0 nparams))))))

(defun rec-major-induct (rec)
  ;; A nested recursor may eliminate a container outside the inductive block.
  ;; Its major premise's domain identifies that type.
  (let ((ty (cinfo-type rec)))
    (dotimes (i (fx+ (cinfo-nparams rec) (cinfo-nmotives rec) (cinfo-nminors rec)
                     (cinfo-nindices rec)))
      (unless (pi-p ty) (return-from rec-major-induct nil))
      (setf ty (binder-body ty)))
    (when (pi-p ty)
      (let ((head (get-app-fn (binder-dom ty))))
        (when (const-p head) (const-name head))))))

(defun to-cnstr-when-k (e rec)
  (let* ((app-type (whnf (infer e t)))
         (hd (get-app-fn app-type)))
    (if (not (and (const-p hd) (eq (const-name hd) (rec-major-induct rec))))
        e
        (let ((new (mk-nullary-cnstr app-type (cinfo-nparams rec))))
          (if (null new)
              e
              (let ((new-type (infer new t)))
                (if (is-def-eq app-type new-type) new e)))))))

(defun constructor-app-p (e)
  (let ((f (get-app-fn e)))
    (and (const-p f)
         (let ((c (find-const (const-name f)))) (and c (eq (cinfo-kind c) :ctor) c)))))

(defun expand-eta-struct (e-type e)
  (multiple-value-bind (hd args) (get-app-args e-type)
    (let* ((ic (get-const (const-name hd)))
           (ctor (get-const (first (cinfo-ctors ic))))
           (r (mk-app-vec (mk-const (cinfo-name ctor) (const-levels hd)) args 0 (cinfo-nparams ic))))
      (dotimes (i (cinfo-nfields ctor) r)
        (setf r (mk-app r (mk-proj (const-name hd) i e)))))))

(defun to-cnstr-when-structure (iname e &optional large-elimination)
  (if (or (not iname) (not (is-structure-like iname)) (constructor-app-p e))
      e
      (let ((e-type (whnf (infer e t))))
        (if (not (is-const-of (get-app-fn e-type) iname))
            e
            (if (and (not large-elimination) (eq (whnf (infer e-type t)) *prop*))
                e
                (expand-eta-struct e-type e))))))

(defun constant-structure-minor-p (rec args)
  ;; A single constructor with a field-independent branch can reduce even
  ;; when its major premise has no WHNF. The eta expansion supplies the
  ;; fields as projections, which this branch never forces.
  (when (and (= 1 (cinfo-nminors rec)) (= 1 (cinfo-nmotives rec))
             (zerop (cinfo-nindices rec)) (cinfo-rules rec))
    (let* ((rule (first (cinfo-rules rec)))
           (minor (nth (1+ (cinfo-nparams rec)) args))
           (body (if (consp minor) (car minor) minor)))
      (and (plusp (rec-rule-nfields rule))
           (loop repeat (rec-rule-nfields rule)
                 always (lam-p body) do (setf body (binder-body body)))
           (zerop (expr-bvr body))))))

(defun rec-rule-step (f rec args cheap-rec cheap-proj)
  "Iota step for recursor F (whose info is REC) applied to ARGS, a list of
terms or machine entries.  Return the rule's right-hand side, to be applied
to the parameters, motives and minor premises, then to the returned list of
constructor fields (machine entries), then to the arguments after the major
premise; or NIL when no rule applies.  The major premise is reduced without
materialising its constructor arguments."
  (declare (list args))
  (let ((major-idx (fx+ (cinfo-nparams rec) (cinfo-nmotives rec) (cinfo-nminors rec)
                        (cinfo-nindices rec))))
    (let ((cell (nthcdr major-idx args)))
      (when cell
        (let ((major (car cell)) (mf nil) (margs nil))
          (when (cinfo-k rec) (setf major (to-cnstr-when-k (entry-value major) rec)))
          (let ((expanded
                  (when (constant-structure-minor-p rec args)
                    (let* ((name (rec-major-induct rec)) (ic (and name (find-const name))))
                      (when (and ic (is-structure-like name))
                        (let* ((term (entry-value major))
                               (ctor (to-cnstr-when-structure
                                      name term (> (length (cinfo-lparams rec)) (length (cinfo-lparams ic))))))
                          (when (constructor-app-p ctor) ctor)))))))
            (setf major (or expanded (if cheap-rec
                                        (whnf-core (entry-value major) cheap-rec cheap-proj)
                                        (whnf-lazy major)))))
          (if (susp-p major)
              (setf mf (susp-head major) margs (susp-stack major))
              (progn
                (cond ((natlit-p major) (setf major (nat-lit-to-constructor major)))
                      ((strlit-p major)
                       (setf major (let ((x (string-lit-to-constructor major)))
                                     (if cheap-rec (whnf-core x cheap-rec cheap-proj) (whnf x)))))
                      ((not (constructor-app-p major))
                       (setf major (to-cnstr-when-structure (rec-major-induct rec) major))))
                (multiple-value-bind (hd as) (get-app-args major)
                  (setf mf hd margs (coerce as 'list)))))
          (let ((rule (and (const-p mf)
                           (find (const-name mf) (cinfo-rules rec) :key #'rec-rule-ctor :test #'eq))))
            (when rule
              (let ((nfields (rec-rule-nfields rule)) (nargs (length margs)))
                (when (and (<= nfields nargs)
                           (= (length (const-levels f)) (length (cinfo-lparams rec))))
                  (values (cached (*rec-rhs-cache* f (rec-rule-rhs rule))
                            (instantiate-lparams (rec-rule-rhs rule) (cinfo-lparams rec) (const-levels f)))
                          (copy-list (nthcdr (the fixnum (- nargs nfields)) margs))))))))))))

;;; ------------------------------------------------------------------
;;; Lazy head reduction
;;;
;;; WHNF-CORE and delta unfolding run a Krivine-style machine: a term, an
;;; environment for its loose bound variables and a stack of pending
;;; arguments.  Beta and zeta steps push the argument (a closure) onto the
;;; environment instead of substituting it into the whole body, so the parts
;;; of a body that the head never reaches (unused match arms, discarded
;;; arguments) are never copied.  Iota steps materialise only the major
;;; premise and push the constructor fields as entries.  When no head step
;;; applies, the residual term and the remaining arguments are materialised;
;;; the result is the same term the substituting reduction builds.  Lazy
;;; delta reduction and the WHNF of a major premise or projected structure
;;; may instead stop at a SUSP, so that states they only inspect or reduce
;;; further are never materialised.

;;; An environment or stack entry is a term, or a closure (TERM . ENV); once a
;;; closure is materialised it becomes (VALUE . T).  ENV is a list, so T
;;; marks the materialised form.

(declaim (inline env-entry))
(defun env-entry (term env)
  "An entry for TERM under ENV: TERM itself when it does not depend on ENV."
  (cond ((or (null env) (zerop (expr-bvr term))) term)
        ((bvar-p term) (or (nth (bvar-idx term) env) (cons term env)))
        (t (cons term env))))

(defun entry-value (x)
  (if (consp x)
      (if (eq (cdr x) t)
          (car x)
          (let ((v (materialize (car x) (cdr x))))
            (setf (car x) v (cdr x) t)
            v))
      x))

(defun make-materialize-cache ()
  (make-array (* 4 16384) :initial-element nil))

(defvar *materialize-cache* (make-materialize-cache))
(declaim (type simple-vector *materialize-cache*) (sb-ext:always-bound *materialize-cache*))

(defun equal-closure-environments (a b n)
  (declare (fixnum n))
  (let ((fuel 64))
    (declare (fixnum fuel))
    (labels ((agree (a b n)
               (declare (fixnum n))
               (loop repeat n
                     unless (and a b) return (eq a b)
                     do (when (eq a b) (return t))
                        (when (minusp (decf fuel)) (return nil))
                        (let ((x (pop a)) (y (pop b)))
                          (unless (or (eq x y)
                                      (let ((u (if (consp x) (car x) x))
                                            (v (if (consp y) (car y) y)))
                                        (and (eq u v)
                                             (agree (and (consp x) (not (eq (cdr x) t)) (cdr x))
                                                    (and (consp y) (not (eq (cdr y) t)) (cdr y))
                                                    (expr-bvr u)))))
                            (return nil)))
                     finally (return t))))
      (agree a b n))))

(defun materialize (e env)
  "Memoize substitutions sharing a body and the entries it can reference."
  (when (or (null env) (not (has-loose-bvars-p e))) (return-from materialize e))
  (when (or (bvar-p e) *intern-perm*) (return-from materialize (materialize-body e env)))
  (let* ((entry (car env))
         (hash (expr-hash (if (consp entry) (car entry) entry)))
         (i (* 4 (logand 16383 (logxor (expr-hash e) hash))))
         (cache *materialize-cache*))
    (if (and (eq e (svref cache i))
             (equal-closure-environments env (svref cache (+ i 1)) (expr-bvr e)))
        (svref cache (+ i 2))
        (let ((r (materialize-body e env)))
          (setf (svref cache i) e (svref cache (+ i 1)) env (svref cache (+ i 2)) r)
          r))))

(defun materialize-body (e env)
  "Substitute ENV (innermost binder first) into the loose bound variables of E."
  (declare (list env))
  (when (or (null env) (not (has-loose-bvars-p e))) (return-from materialize-body e))
  (when (bvar-p e)
    (let ((v (nth (bvar-idx e) env)))
      (when v (return-from materialize-body (entry-value v)))))
  (let ((n (min (expr-bvr e) (length env))))
    (declare (fixnum n))
    (if (= n 0)
        e
        (let* ((small (make-array (if (<= n 64) n 0))) (vec (if (<= n 64) small (make-array n))))
          (declare (dynamic-extent small))
          (loop for i fixnum below n for x in env do (setf (svref vec i) x))
          (with-memo (lookup store)
            (labels ((go1 (e d)
                       (declare (fixnum d))
                       (cond ((<= (expr-bvr e) d) e)
                             ((bvar-p e)
                              (let ((j (- (bvar-idx e) d)))
                                (declare (fixnum j))
                                (if (< j n)
                                    (let ((v (entry-value (svref vec j))))
                                      (if (or (= d 0) (not (has-loose-bvars-p v)))
                                          v
                                          (lift-loose v d)))
                                    (mk-bvar (the fixnum (- (bvar-idx e) n))))))
                             (t (walk e d))))
                     (walk (e d)
                       (declare (fixnum d))
                       (macrolet ((sub (x dd) `(let ((y ,x) (dd ,dd))
                                                 (declare (fixnum dd))
                                                 (if (<= (expr-bvr y) dd) y (go1 y dd)))))
                         (or (lookup e d)
                             (store e d
                                    (etypecase e
                                      (app (mk-app (sub (app-fn e) d) (sub (app-arg e) d)))
                                      (lam (mk-lam (sub (binder-dom e) d) (sub (binder-body e) (1+ d))
                                                   (binder-bname e) (binder-bi e)))
                                      (pi (mk-pi (sub (binder-dom e) d) (sub (binder-body e) (1+ d))
                                                 (binder-bname e) (binder-bi e)))
                                      (let-e (mk-let (sub (let-e-type e) d) (sub (let-e-val e) d)
                                                     (sub (let-e-body e) (1+ d)) (let-e-bname e)))
                                      (proj (mk-proj (proj-sname e) (proj-idx e)
                                                     (sub (proj-struct e) d)))))))))
              (go1 e 0)))))))

(defun run-head (e env stack cheap-rec cheap-proj &optional mode)
  "Head-reduce E under ENV applied to the entries on STACK (first argument
first) by beta, zeta, projection and iota steps; return the result as a term.
MODE :DELTA can return a neutral constant application as a SUSP.  MODE :CTOR
also unfolds definitions (as WHNF does) and returns an application of a
constructor as a SUSP."
  ;; BASE is the last application whose spine was unwound (under BASE-ENV);
  ;; while no step has been taken since, BASE applied to BASE-REST is the
  ;; state.  Materialising BASE itself keeps its closed subterms, so the
  ;; result shares them with the substituting reduction.
  (declare (list env stack))
  (let ((base nil) (base-env nil) (base-rest nil))
    (flet ((moved () (setf base nil))
           (state ()
             (if base
                 (let ((r (materialize base base-env)))
                   (dolist (x base-rest r) (setf r (mk-app r (entry-value x)))))
                 (let ((r (materialize e env)))
                   (dolist (x stack r) (setf r (mk-app r (entry-value x))))))))
      (loop
        (typecase e
          (app (setf base e base-env env base-rest stack)
               (loop while (app-p e)
                     do (push (env-entry (app-arg e) env) stack)
                        (setf e (app-fn e))))
          (lam (if stack
                   (progn (moved) (setf env (cons (pop stack) env) e (binder-body e)))
                   (return)))
          (bvar (moved)
                (let ((x (nth (bvar-idx e) env)))
                  (cond ((not (consp x)) (setf e x env nil))
                        ((eq (cdr x) t) (setf e (car x) env nil))
                        (t (setf e (car x) env (cdr x))))))
          (let-e (moved) (setf env (cons (env-entry (let-e-val e) env) env) e (let-e-body e)))
          (fvar (if (fvar-value e) (progn (moved) (setf e (fvar-value e) env nil)) (return)))
          (proj (let ((r (if cheap-proj
                             (reduce-proj (materialize e env) cheap-rec cheap-proj)
                             (reduce-proj-entry (env-entry (proj-struct e) env) (proj-idx e) t))))
                  (if r
                      (progn (moved)
                             (cond ((not (consp r)) (setf e r env nil))
                                   ((eq (cdr r) t) (setf e (car r) env nil))
                                   (t (setf e (car r) env (cdr r)))))
                      (return))))
          (const (let ((c (and (or stack (eq mode :ctor)) (find-const (const-name e)))))
                   (case (and c (cinfo-kind c))
                     (:rec
                      ;; Iota without materialising the parameters, motives
                      ;; and minor premises: they stay entries on the stack.
                      (multiple-value-bind (rhs fields)
                          (rec-rule-step e c stack cheap-rec cheap-proj)
                        (if (null rhs)
                            (return)
                            (let* ((nkeep (fx+ (cinfo-nparams c) (cinfo-nmotives c) (cinfo-nminors c)))
                                   (rest (nthcdr (fx+ nkeep (cinfo-nindices c) 1) stack)))
                              (moved)
                              (setf e rhs env nil
                                    stack (nconc (subseq stack 0 nkeep) fields rest))))))
                     (:quot
                      (let* ((app (if base
                                      (let ((r (materialize base base-env)))
                                        (dolist (x base-rest r) (setf r (mk-app r (entry-value x)))))
                                      (mk-app-list e (mapcar #'entry-value stack))))
                             (r (quot-reduce app c)))
                        (if r
                            (progn (moved) (setf e r env nil stack nil))
                            (return-from run-head app))))
                     (t
                      (cond ((and (eq mode :ctor) c (cinfo-has-value-p c)
                                  (= (length (cinfo-lparams c)) (length (const-levels e))))
                             ;; Literal arithmetic before unfolding Nat.add and
                             ;; friends, as in WHNF.
                             (when (and (name-nat-op (const-name e)) (= (length stack) 2))
                               (let ((v (reduce-nat (state))))
                                 (when v (return-from run-head v))))
                             (moved)
                             (multiple-value-setq (e env stack) (unfold-onto e c stack)))
                            ((and mode stack c
                                  (or (eq mode :delta) (eq (cinfo-kind c) :ctor)))
                             (let ((b base) (be base-env) (br base-rest) (e e) (env env) (st stack))
                               (return-from run-head
                                 (make-susp e stack
                                            (lambda ()
                                              (if b
                                                  (let ((r (materialize b be)))
                                                    (dolist (x br r) (setf r (mk-app r (entry-value x)))))
                                                  (let ((r (materialize e env)))
                                                    (dolist (x st r) (setf r (mk-app r (entry-value x)))))))))))
                            (t (return)))))))
          (t (return))))
      (state))))

(defun unfoldable-const (e)
  (when (const-p e)
    (let ((c (find-const (const-name e))))
      (when (and c (cinfo-has-value-p c)
                 (= (length (cinfo-lparams c)) (length (const-levels e))))
        c))))

(defun unfold-whnf-core (e)
  "WHNF-CORE of the delta unfolding of E, or NIL when E's head does not unfold."
  (or (stab-get *whnf-core-cache* e 1)
      (let* ((f (get-app-fn e)) (c (unfoldable-const f)))
        (when c
          (let ((stack '()) (x e))
            (loop while (app-p x) do (push (app-arg x) stack) (setf x (app-fn x)))
            (multiple-value-bind (v env rest) (unfold-onto f c stack)
              (stab-put *whnf-core-cache* e 1 (run-head v env rest nil nil))))))))

(defun unfold-lazy (x)
  "Like UNFOLD-WHNF-CORE for lazy delta reduction: X is a term or a SUSP,
and the result is a SUSP when it is again an application of a definition."
  (if (susp-p x)
      (let ((c (unfoldable-const (susp-head x))))
        (and c (multiple-value-bind (v env rest) (unfold-onto (susp-head x) c (susp-stack x))
                 (run-head v env rest nil nil :delta))))
      (or (stab-get *whnf-core-cache* x 2)
          (let* ((f (get-app-fn x)) (c (unfoldable-const f)))
            (when c
              (let ((stack '()) (y x))
                (loop while (app-p y) do (push (app-arg y) stack) (setf y (app-fn y)))
                (multiple-value-bind (v env rest) (unfold-onto f c stack)
                  (stab-put *whnf-core-cache* x 2 (run-head v env rest nil nil :delta)))))))))

(defun get-delta-info (e)
  "Return cinfo if E's head is an unfoldable constant."
  (let ((f (if (susp-p e) (susp-head e) (get-app-fn e))))
    (when (const-p f)
      (let ((c (find-const (const-name f))))
        (and c (cinfo-has-value-p c) c)))))

(defun nat-bool (b) (mk-const (if b *n-bool-true* *n-bool-false*) '()))

(defun reduce-nat (e)
  "Literal arithmetic: E is Nat.succ or a binary Nat operation applied to
literals (after WHNF).  The values may be bignums."

  (generic-arithmetic
  (let ((nargs (get-app-num-args e)))
    (cond
      ((= nargs 1)
       (let ((f (app-fn e)))
         (when (and (const-p f) (eq (const-name f) *n-nat-succ*))
           (let ((a (whnf (app-arg e))))
             (when (nat-lit-ext-p a) (mk-natlit (1+ (nat-lit-ext-val a))))))))
      ((= nargs 2)
       (let ((f (app-fn (app-fn e))))
         (when (const-p f)
           (let ((op (name-nat-op (const-name f))))
             (when (and op (not (eq op :succ)))
               (let ((a (whnf (app-arg (app-fn e)))))
                 (when (nat-lit-ext-p a)
                   (let ((b (whnf (app-arg e))))
                     (when (nat-lit-ext-p b)
                       (let ((x (nat-lit-ext-val a)) (y (nat-lit-ext-val b)))
                         (case op
                           (:add (mk-natlit (+ x y)))
                           (:sub (mk-natlit (max 0 (- x y))))
                           (:mul (mk-natlit (* x y)))
                           (:div (mk-natlit (if (= y 0) 0 (floor x y))))
                           (:mod (mk-natlit (if (= y 0) x (mod x y))))
                           (:gcd (mk-natlit (gcd x y)))
                           (:beq (nat-bool (= x y)))
                           (:ble (nat-bool (<= x y)))
                           (:land (mk-natlit (logand x y)))
                           (:lor (mk-natlit (logior x y)))
                           (:xor (mk-natlit (logxor x y)))
                           (:shl (cond ((= x 0) (mk-natlit 0))
                                       ((<= y (expt 2 24)) (mk-natlit (ash x y)))))
                           (:shr (mk-natlit (if (> y (integer-length x)) 0 (ash x (- y)))))
                           (:pow (when (and (<= y (expt 2 24))
                                            (<= (* (integer-length x) y) (expt 2 26)))
                                   (mk-natlit (expt x y)))))))))))))))))))

(defun whnf-lazy (x)
  "Reduce a major premise to a constructor with suspended arguments when possible.
Cache the result by the instantiated premise so separate closures share a reduction."
  (let ((term (entry-value x)))
    (if (typep term '(or bvar sort pi lam natlit strlit))
        term
        (or (and (perm-p term) (stab-get *g-whnf-cache* term nil))
            (stab-get *whnf-cache* term nil)
            (stab-get *whnf-core-cache* term 3)
            (stab-put *whnf-core-cache* term 3 (run-head term nil nil nil nil :ctor))))))

(defun whnf (e)
  (typecase e
    ((or bvar sort pi lam natlit strlit) e)
    (t (if (perm-p e)
           (or (stab-get *g-whnf-cache* e nil)
               (keep-perm *g-whnf-cache* e nil (whnf-1 e)))
           (whnf-1 e)))))

(defun whnf-1 (e)
  (typecase e
    (t (or (stab-get *whnf-cache* e nil)
           (stab-put *whnf-cache* e nil
                 (let ((t1 (whnf-core e)))
                   (loop
                     (let ((v (reduce-nat t1)))
                       (when v (return v)))
                     (let ((next (unfold-whnf-core t1)))
                       (if next (setf t1 next) (return t1))))))))))

;;; ------------------------------------------------------------------
;;; Definitional equality

(defvar *worker-arena* nil)
(defvar *worker-arena-limit* (ash 1 27))
(declaim (type (unsigned-byte 32) *worker-arena-limit*))
(defvar *arena-poll* 0)
(declaim (type fixnum *arena-poll*) (sb-ext:always-bound *worker-arena* *arena-poll*))

(defvar *argument-probe-fuel* nil)
(declaim (type (or null fixnum) *argument-probe-fuel*) (sb-ext:always-bound *argument-probe-fuel*))

(defvar *negative-eq-scope* nil)
(defvar *negative-eq-cache* (make-array (* 3 16384) :initial-element nil))
(declaim (type simple-vector *negative-eq-cache*))

(defun is-def-eq (t1 s1)
  ;; The equivalence caches hold each pair once, the side with the smaller
  ;; hash first (both orders when the hashes agree).
  (when (eq t1 s1) (return-from is-def-eq t))
  (multiple-value-bind (a b) (if (<= (expr-hash t1) (expr-hash s1)) (values t1 s1) (values s1 t1))
  (or (stab-get *eqv-cache* a b)
      (let ((global (and (perm-p t1) (perm-p s1))))
        (or (and global (stab-get *g-eqv-cache* a b))
            (let* ((cache *negative-eq-cache*)
                   (i (* 3 (stab-index t1 s1 16383))))
              (when (and *negative-eq-scope* (eq t1 (svref cache i))
                         (eq s1 (svref cache (+ i 1)))
                         (eq *negative-eq-scope* (svref cache (+ i 2))))
                (return-from is-def-eq nil))
              (unless (is-def-eq-core t1 s1)
                (when *negative-eq-scope*
                  (setf (svref cache i) t1 (svref cache (+ i 1)) s1
                        (svref cache (+ i 2)) *negative-eq-scope*))
                (return-from is-def-eq nil))
              (let ((both (= (expr-hash t1) (expr-hash s1))))
                (stab-put *eqv-cache* a b t)
                (when both (stab-put *eqv-cache* b a t))
                (when global
                  (stab-put *g-eqv-cache* a b t)
                  (when both (stab-put *g-eqv-cache* b a t))))
              t))))))

(defun is-def-eq-binding (t1 s1)
  "T1 and S1 are both lambdas or both pis."
  (let* ((lamp (lam-p t1))
         (vec (make-array (min (binder-telescope-length t1 (if lamp #'lam-p #'pi-p))
                               (binder-telescope-length s1 (if lamp #'lam-p #'pi-p)))
                          :initial-element nil))
         (n 0)
         (*fvar-depth* *fvar-depth*))
    (declare (fixnum n))
    (loop while (and (if lamp (lam-p t1) (pi-p t1)) (if lamp (lam-p s1) (pi-p s1)))
          do (let ((var-s-type nil))
               (unless (let ((a (binder-dom t1)) (b (binder-dom s1)))
                         (or (eq a b) (and (= (expr-hash a) (expr-hash b)) (same-syntax a b))))
                 (setf var-s-type (instantiate-rev (binder-dom s1) vec n))
                 (let ((var-t-type (instantiate-rev (binder-dom t1) vec n)))
                   (unless (is-def-eq var-t-type var-s-type)
                     (return-from is-def-eq-binding nil))))
               (when (eq (binder-body t1) (binder-body s1))
                 (return-from is-def-eq-binding t))
               ;; A binder whose bodies have no loose bvars is never referenced;
               ;; its slot stays NIL.
               (when (or (has-loose-bvars-p (binder-body t1)) (has-loose-bvars-p (binder-body s1)))
                 (setf (svref vec n)
                       (mk-local (or var-s-type (instantiate-rev (binder-dom s1) vec n))
                                nil (binder-bname s1))))
               (incf n)
               (setf t1 (binder-body t1) s1 (binder-body s1))))
    (is-def-eq (instantiate-rev t1 vec n) (instantiate-rev s1 vec n))))

(defun same-syntax (a b)
  ;; Imported nodes and generated nodes can have distinct identities. Bound
  ;; the tree walk because two compact DAGs may describe an exponential tree.
  (let ((fuel 128))
    (declare (fixnum fuel))
    (labels ((same (a b)
               (or (eq a b)
                   (and (plusp (decf fuel)) (= (expr-hash a) (expr-hash b))
                        (typecase a
                          (app (and (app-p b) (same (app-fn a) (app-fn b)) (same (app-arg a) (app-arg b))))
                          (binder (and (if (pi-p a) (pi-p b) (lam-p b))
                                       (same (binder-dom a) (binder-dom b))
                                       (same (binder-body a) (binder-body b))))
                          (let-e (and (let-e-p b) (same (let-e-type a) (let-e-type b))
                                      (same (let-e-val a) (let-e-val b)) (same (let-e-body a) (let-e-body b))))
                          (proj (and (proj-p b) (eq (proj-sname a) (proj-sname b)) (= (proj-idx a) (proj-idx b))
                                     (same (proj-struct a) (proj-struct b))))
                          (fvar nil)
                          (t (expr-equal a b)))))))
      (same a b))))

(defun quick-is-def-eq (t1 s1)
  "Return :true, :false or nil (unknown)."
  (cond ((eq t1 s1) :true)
        ((and (= (expr-hash t1) (expr-hash s1)) (same-syntax t1 s1)) :true)
        ((if (<= (expr-hash t1) (expr-hash s1))
             (stab-get *eqv-cache* t1 s1)
             (stab-get *eqv-cache* s1 t1))
         :true)
        ((and (lam-p t1) (lam-p s1)) (if (is-def-eq-binding t1 s1) :true :false))
        ((and (pi-p t1) (pi-p s1)) (if (is-def-eq-binding t1 s1) :true :false))
        ((and (sort-p t1) (sort-p s1))
         (if (level-equiv (sort-level t1) (sort-level s1)) :true :false))
        ((and (natlit-p t1) (natlit-p s1)) (if (nat= (natlit-val t1) (natlit-val s1)) :true :false))
        ((and (strlit-p t1) (strlit-p s1)) (if (string= (strlit-val t1) (strlit-val s1)) :true :false))
        ((and (nat-lit-ext-p t1) (nat-lit-ext-p s1))
         (if (nat= (nat-lit-ext-val t1) (nat-lit-ext-val s1)) :true :false))
        (t nil)))

(defun syntactic-codomain (term)
  "Return a constant application's uninstantiated codomain, if its binders are visible."
  (let* ((head (get-app-fn term)) (c (and (const-p head) (find-const (const-name head)))))
    (when c
      (let ((ty (cinfo-type c)))
        (dotimes (i (get-app-num-args term) ty)
          (unless (pi-p ty) (return nil))
          (setf ty (binder-body ty)))))))

(defun static-non-proof-type-p (ty doms)
  "Is TY, read under binders with domains DOMS (innermost first), a type
whose own type is a provably positive universe, or a Pi type into one?"
  ;; A Pi type is a proposition exactly when its codomain is one.
  (loop while (pi-p ty) do (push (binder-dom ty) doms) (setf ty (binder-body ty)))
  (or (sort-p ty)
      (let* ((h (get-app-fn ty))
             (hty (typecase h
                    (const (let ((c (find-const (const-name h)))) (and c (cinfo-type c))))
                    (fvar (fvar-type h))
                    (bvar (nth (bvar-idx h) doms)))))
        (and hty
             (progn
               (dotimes (i (get-app-num-args ty))
                 (unless (pi-p hty) (return-from static-non-proof-type-p nil))
                 (setf hty (binder-body hty)))
               (and (sort-p hty) (level-not-zero-p (sort-level hty))))))))

(defun known-non-proof-p (e)
  ;; A sort cannot be a proof. A term whose type lives in a provably
  ;; positive universe cannot be a proof either, nor can a function into
  ;; such terms. Substituting arguments or universe parameters preserves
  ;; these syntactic witnesses: binders stay binders and the universe levels
  ;; that LEVEL-NOT-ZERO-P accepts stay positive.
  (loop
    (typecase e
      ((or sort pi natlit strlit) (return t))
      (lam (setf e (binder-body e)))
      (t (return
           (let ((h (get-app-fn e)) (n (get-app-num-args e)))
             (declare (fixnum n))
             (when (lam-p h)
               ;; A beta redex has the type of its body.
               (loop while (and (lam-p h) (> n 0)) do (setf h (binder-body h)) (decf n))
               (when (= n 0) (return (known-non-proof-p h)))
               (setf n (+ n (get-app-num-args h)) h (get-app-fn h)))
             (let ((ty (typecase h
                         (const (let ((c (find-const (const-name h)))) (and c (cinfo-type c))))
                         (fvar (fvar-type h)))))
               (and ty
                    (let ((doms nil))
                      (dotimes (i n (static-non-proof-type-p ty doms))
                        (unless (pi-p ty) (return nil))
                        (push (binder-dom ty) doms)
                        (setf ty (binder-body ty))))))))))))

(defun is-def-eq-proof-irrel (t1 s1)
  (let ((tt (infer t1 t)))
    (if (is-prop tt)
        (if (is-def-eq tt (infer s1 t)) :true :false)
        nil)))

(defun nat-succ-of (e)
  "If E is a successor (Nat.succ x or positive literal), return the predecessor."
  (cond ((natlit-p e) (let ((v (natlit-val e)))
                        (and (not (eql v 0)) (mk-natlit (generic-arithmetic (1- v))))))
        ((and (app-p e) (const-p (app-fn e)) (eq (const-name (app-fn e)) *n-nat-succ*))
         (app-arg e))
        (t nil)))

(defun nat-zero-p (e)
  (or (and (natlit-p e) (eql (natlit-val e) 0))
      (and (const-p e) (eq (const-name e) *n-nat-zero*))))

(defun is-def-eq-offset (t1 s1)
  (cond ((and (nat-zero-p t1) (nat-zero-p s1)) :true)
        (t (let ((pt (nat-succ-of t1)))
             (when pt
               (let ((ps (nat-succ-of s1)))
                 (when ps
                   (if (is-def-eq-core pt ps) :true :false))))))))

(defun hint-compare (c1 c2)
  "<0: unfold the first, >0: unfold the second, 0: both."
  (let ((h1 (cinfo-hints c1)) (h2 (cinfo-hints c2)))
    (cond ((and (typep h1 'fixnum) (typep h2 'fixnum))
           (cond ((= h1 h2) 0) ((> h1 h2) -1) (t 1)))
          ((eq h1 h2) 0)
          ((eq h1 :opaque) 1)
          ((eq h2 :opaque) -1)
          ((eq h1 :abbrev) -1)
          ((eq h2 :abbrev) 1)
          (t 0))))

(defun is-def-eq-app (t1 s1)
  (when (and (app-p t1) (app-p s1))
    (let ((n (get-app-num-args t1)) (f (get-app-fn t1)) (g (get-app-fn s1)))
      (declare (fixnum n))
      (when (and (= n (get-app-num-args s1)) (is-def-eq f g))
        (let* ((c (and (const-p f) (const-p g) (eq (const-name f) (const-name g))
                       (levels-equiv (const-levels f) (const-levels g)) (find-const (const-name f))))
               (mask (if c (nonproof-argument-mask c n) -1)))
          (declare (fixnum mask))
          (loop for i of-type fixnum downfrom (1- n) to 0
                always (or (not (logbitp i mask)) (is-def-eq (app-arg t1) (app-arg s1)))
                do (setf t1 (app-fn t1) s1 (app-fn s1))))))))

(defun delta-spine (v)
  (if (susp-p v) (values (susp-head v) (susp-stack v)) (get-app-args-list v)))

(defun delta-argument-mask (definition n)
  "Bit I is set if argument I may affect the application. A negative mask checks everything."
  (declare (fixnum n))
  (let ((body (cinfo-value definition)))
    (if (or (not body) (> n 60)) -1
        (or (stab-get *const-value-cache* body n)
            (let ((used 0) (m 0) (fuel 512))
              (declare (fixnum used m fuel))
              (loop while (and (< m n) (lam-p body)) do (incf m) (setf body (binder-body body)))
              (setf used (logandc2 (1- (ash 1 n)) (1- (ash 1 m))))
              (labels ((visit (e d)
                         (declare (fixnum d))
                         (when (> (expr-bvr e) d)
                           (when (minusp (decf fuel)) (return-from delta-argument-mask
                                                        (stab-put *const-value-cache* (cinfo-value definition) n -1)))
                           (typecase e
                             (bvar (let ((i (- m 1 (- (bvar-idx e) d))))
                                     (when (<= 0 i (1- m)) (setf used (logior used (ash 1 i))))))
                             (app (visit (app-fn e) d) (visit (app-arg e) d))
                             (binder (visit (binder-dom e) d) (visit (binder-body e) (1+ d)))
                             (let-e (visit (let-e-type e) d) (visit (let-e-val e) d)
                                    (visit (let-e-body e) (1+ d)))
                             (proj (visit (proj-struct e) d))))))
                (visit body 0))
              (stab-put *const-value-cache* (cinfo-value definition) n used))))))

(defun entries-agree (x y)
  ;; Try congruence directly on two environments. Bound this optional walk
  ;; so a shared DAG or an unproductive redex cannot monopolize conversion.
  (let ((fuel 128))
    (declare (fixnum fuel))
    (labels ((head (x)
               (let ((e (if (consp x) (car x) x))
                     (env (and (consp x) (not (eq (cdr x) t)) (cdr x))) (args nil))
                 (loop
                   (when (minusp (decf fuel)) (return-from entries-agree nil))
                   (typecase e
                     (app (push (env-entry (app-arg e) env) args) (setf e (app-fn e)))
                     (lam (if args (setf env (cons (pop args) env) e (binder-body e)) (return)))
                     (let-e (setf env (cons (env-entry (let-e-val e) env) env) e (let-e-body e)))
                     (bvar (let ((v (nth (bvar-idx e) env)))
                             (unless v (return-from entries-agree nil))
                             (setf e (if (consp v) (car v) v)
                                   env (and (consp v) (not (eq (cdr v) t)) (cdr v)))))
                     (t (return))))
                 (values e env args)))
             (same (x y)
               (or (eq x y)
                   (multiple-value-bind (e env xs) (head x)
                     (multiple-value-bind (f ctx ys) (head y)
                       (and (eq e f) (equal-closure-environments env ctx (expr-bvr e))
                            (= (length xs) (length ys))
                            (every #'same xs ys)))))))
      (and (or (consp x) (consp y)) (same x y)))))

(defun syntactic-proposition-p (e domains)
  ;; In a telescope, a local's type may refer to earlier binders. We
  ;; only recognize codomains which are literally Sort 0 after stripping Pis.
  (loop while (pi-p e) do (push (binder-dom e) domains) (setf e (binder-body e)))
  (let* ((f (get-app-fn e))
         (ty (typecase f
               (const (let ((c (find-const (const-name f)))) (and c (cinfo-type c))))
               (bvar (nth (bvar-idx f) domains)))))
    (dotimes (i (get-app-num-args e))
      (unless (pi-p ty) (return-from syntactic-proposition-p nil))
      (setf ty (binder-body ty)))
    (and (sort-p ty) (level-zero-p (sort-level ty)))))

(defun nonproof-argument-mask (definition n)
  (declare (fixnum n))
  (if (> n 60) -1
      (let* ((ty (cinfo-type definition)) (key (- -1 n)))
        (or (stab-get *const-value-cache* ty key)
            (let ((proof-mask (1- (ash 1 n))) (domains nil) (p ty))
              (declare (fixnum proof-mask))
              (loop for i of-type fixnum below n while (pi-p p)
                    do (when (syntactic-proposition-p (binder-dom p) domains)
                         (setf proof-mask (logandc2 proof-mask (ash 1 i))))
                       (push (binder-dom p) domains)
                       (setf p (binder-body p)))
              (stab-put *const-value-cache* ty key proof-mask))))))

(defun relevant-arguments (definition n)
  (let ((body (delta-argument-mask definition n))
        (proofs (nonproof-argument-mask definition n)))
    (declare (fixnum body proofs))
    ;; Mixing masks could discard a parameter that a proof's domain depends on.
    (if (or (minusp body) (< (logcount proofs) (logcount body))) proofs body)))

(defun domain-congruence (p args end count actual)
  (declare (simple-vector args) (fixnum end count))
  ;; A deferred type is forced once (and kept in its record) rather than
  ;; instantiating its arguments again for every domain it is compared with.
  (let* ((suspended nil)
         (q (force-application-type actual))
         (ys nil))
    (when (and (app-p p) (app-p q))
      (let ((f (get-app-fn p)) (g (get-app-fn q)) (n (get-app-num-args p)))
        (when (and (const-p f) (eq f g) (= n (get-app-num-args q)))
          (with-trial (:domain (const-name f))
            (let* ((c (find-const (const-name f)))
                   (mask (cond ((null c) -1) ((cinfo-has-value-p c) (relevant-arguments c n))
                               (t (nonproof-argument-mask c n))))
                   (*argument-probe-fuel* (min (or *argument-probe-fuel* 32) 32)))
              (declare (fixnum mask))
              (prog1
                  (catch 'probe-exhausted
                    (loop for i fixnum downfrom (1- n) to 0
                          for x = (app-arg p) for y = (app-arg q)
                          unless (or (not (logbitp i mask))
                                     (and (eq x y) (not (has-loose-bvars-p x)))
                                     (is-def-eq (instantiate-rev x args count (the fixnum (- end count)))
                                                (if suspended (instantiate-rev y ys) y)))
                            return nil
                          do (setf p (app-fn p) q (app-fn q))
                          finally (return t)))
                (note-exhausted-trial)))))))))

(defun trial-budget (c)
  "Fuel for an argument trial with head C.  Abbreviations start with 4; a head
whose trials succeed less than 5% of the time gets none (every 64th visit
still runs one), and one whose trials succeed at least half the time gets 16."
  (let ((visits (incf (cinfo-trial-visits c)))
        (runs (cinfo-trial-runs c)) (wins (cinfo-trial-wins c)))
    (declare (fixnum visits runs wins))
    (cond ((integerp (cinfo-hints c)) 64)
          ((< runs 8) 4)
          ((< (* 20 wins) runs) (if (zerop (logand visits 63)) 4 0))
          ((>= (* 2 wins) runs) 16)
          (t 4))))

(defun same-delta-application (a b definition)
  ;; Terms stopped on the same definition can be compared before rebuilding
  ;; either application. Only open an argument closure when its turn arrives.
  (multiple-value-bind (f xs) (delta-spine a)
    (multiple-value-bind (g ys) (delta-spine b)
      (and (levels-equiv (const-levels f) (const-levels g))
           (= (length xs) (length ys))
           (flet ((check ()
                    (loop with mask of-type fixnum = (if (cinfo-has-value-p definition)
                                                         (relevant-arguments definition (length xs))
                                                         (nonproof-argument-mask definition (length xs)))
                          for x in xs for y in ys for i of-type fixnum from 0
                          always (or (eq x y) (not (logbitp i mask)) (entries-agree x y)
                                     (is-def-eq (entry-value x) (entry-value y))))))
             ;; Nested trials share the outer budget. Exhaustion resumes delta reduction.
             (if *argument-probe-fuel* (check)
                 (let ((fuel (trial-budget definition)))
                   (declare (fixnum fuel))
                   (and (> fuel 0)
                        (let ((r (let ((*argument-probe-fuel* fuel))
                                   (prog1 (catch 'probe-exhausted (check))
                                     (note-exhausted-trial)))))
                          (incf (cinfo-trial-runs definition))
                          (when r (incf (cinfo-trial-wins definition)))
                          r)))))))))

(defun remember-delta-head (past n right expr decl)
  (declare (simple-vector past) (fixnum n))
  (when (and (< n 4) (integerp (cinfo-hints decl)) (or (susp-p expr) (app-p expr)))
    (setf (svref past n) expr (svref past (+ n 4)) decl (svref past (+ n 8)) right)
    (incf n))
  n)

(defun lazy-delta-reduction-step (tn sn past n)
  "Return (values result tn sn) where result is :true/:false/nil(continue)/:unknown.
TN and SN are terms or SUSPs."
  (declare (simple-vector past) (fixnum n))
  (let ((dt (get-delta-info tn)) (ds (get-delta-info sn)))
    (dotimes (i n)
      (let ((right (svref past (+ i 8))))
        (when (and (eq (if right dt ds) (svref past (+ i 4)))
                   (with-trial (:past-head (cinfo-name (svref past (+ i 4))))
                     (same-delta-application (if right tn sn) (svref past i) (svref past (+ i 4)))))
          (return-from lazy-delta-reduction-step (values :true tn sn n)))))
    (cond ((and (null dt) (null ds))
           (when (or (susp-p tn) (susp-p sn))
             (let ((f (if (susp-p tn) (susp-head tn) (get-app-fn tn)))
                   (g (if (susp-p sn) (susp-head sn) (get-app-fn sn))))
               (when (and (const-p f) (const-p g) (eq (const-name f) (const-name g))
                          (with-trial (:stuck (const-name f))
                            (same-delta-application tn sn (get-const (const-name f)))))
                 (return-from lazy-delta-reduction-step (values :true tn sn)))))
           (return-from lazy-delta-reduction-step (values :unknown (force tn) (force sn))))
          ((and dt (null ds)) (setf tn (unfold-lazy tn)))
          ((and (null dt) ds) (setf sn (unfold-lazy sn)))
          (t (let ((c (hint-compare dt ds)))
               (cond ((< c 0) (setf n (remember-delta-head past n nil tn dt) tn (unfold-lazy tn)))
                     ((> c 0) (setf n (remember-delta-head past n t sn ds) sn (unfold-lazy sn)))
                     (t
                      (when (and (eq dt ds)
                                 (with-trial (:equal-height (cinfo-name dt))
                                   (same-delta-application tn sn dt)))
                        (return-from lazy-delta-reduction-step (values :true tn sn)))
                      (setf tn (unfold-lazy tn))
                      (setf sn (unfold-lazy sn)))))))
    (if (or (susp-p tn) (susp-p sn))
        (values nil tn sn n)
        (values (quick-is-def-eq tn sn) tn sn n))))

(defun nat-term-p (x)
  "May offsets or literal arithmetic apply to X, a term or a SUSP?"
  (if (susp-p x)
      (name-nat-op (const-name (susp-head x)))
      (or (natlit-p x)
          (let ((f (get-app-fn x)))
            (and (const-p f)
                 (or (eq (const-name f) *n-nat-succ*) (eq (const-name f) *n-nat-zero*)
                     (name-nat-op (const-name f))))))))

(defun compare-nat-application (a b)
  ;; A binary Nat primitive may force its closed operands to literals.
  ;; First try exposing the same primitive on the other side. A failed
  ;; congruence trial leaves both original terms available for arithmetic.
  (when (and (app-p a) (app-p (app-fn a)))
    (let ((f (app-fn (app-fn a))))
      (when (and (const-p f) (name-nat-op (const-name f))
                 (not (and (nat-lit-ext-p (app-arg a))
                           (nat-lit-ext-p (app-arg (app-fn a))))))
        (let ((definition (find-const (const-name f))))
          (when definition
            (with-trial (:nat-op (const-name f))
              (loop repeat 16
                    for g = (if (susp-p b) (susp-head b) (get-app-fn b))
                    while (const-p g)
                    when (eq (const-name f) (const-name g))
                      return (same-delta-application a b definition)
                    when (name-nat-op (const-name g)) return nil
                    do (setf b (unfold-lazy b))
                    while b))))))))

(defun lazy-delta-reduction (tn sn)
  (let ((past (make-array 12)) (n 0))
    (declare (dynamic-extent past) (fixnum n))
    (loop
      ;; Literal arithmetic and offsets apply only to Nat terms, never to a
      ;; suspended application of another definition.
      (when (and (or (susp-p tn) (susp-p sn)) (or (nat-term-p tn) (nat-term-p sn)))
        (setf tn (force tn) sn (force sn)))
      (unless (or (susp-p tn) (susp-p sn))
        (let ((r (is-def-eq-offset tn sn)))
          (when r (return (values r tn sn))))
        (when (and (not (has-free-fvar-p tn)) (not (has-free-fvar-p sn)))
          (when (or (compare-nat-application tn sn) (compare-nat-application sn tn))
            (return (values :true tn sn)))
          (let ((tv (reduce-nat tn)))
            (when tv (return (values (if (is-def-eq-core tv sn) :true :false) tn sn))))
          (let ((sv (reduce-nat sn)))
            (when sv (return (values (if (is-def-eq-core tn sv) :true :false) tn sn))))))
      (multiple-value-bind (r tn2 sn2 used) (lazy-delta-reduction-step tn sn past n)
        (setf tn tn2 sn sn2)
        (when r (return (values r tn sn)))
        (setf n used)))))

(defun try-eta-expansion-core (t1 s1)
  (and (lam-p t1) (not (lam-p s1))
       (let ((sty (whnf (infer s1 t))))
         (and (pi-p sty)
              (is-def-eq t1 (mk-lam (binder-dom sty) (mk-app s1 (mk-bvar 0)) (binder-bname sty)))))))

(defun try-eta-struct-core (t1 s1)
  (let ((ci (constructor-app-p s1)))
    (and ci
         (= (get-app-num-args s1) (fx+ (cinfo-nparams ci) (cinfo-nfields ci)))
         (is-structure-like (cinfo-induct ci))
         (is-def-eq (infer t1 t) (infer s1 t))
         (multiple-value-bind (f args) (get-app-args s1)
           (declare (ignore f))
           (loop for i of-type fixnum from (cinfo-nparams ci) below (length args)
                 always (is-def-eq (mk-proj (cinfo-induct ci) (the fixnum (- i (cinfo-nparams ci))) t1)
                                   (svref args i)))))))

(defun is-def-eq-unit-like (t1 s1)
  (let* ((tty (whnf (infer t1 t)))
         (hd (get-app-fn tty)))
    (and (const-p hd)
         (is-structure-like (const-name hd))
         (let ((ctor (find-const (first (cinfo-ctors (find-const (const-name hd)))))))
           (and ctor (= (cinfo-nfields ctor) 0)))
         (is-def-eq tty (infer s1 t)))))

(defun try-string-lit-expansion-core (t1 s1)
  (when (and (strlit-p t1) (app-p s1) (is-const-of (get-app-fn s1) *n-string-oflist*))
    (if (is-def-eq-core (string-lit-to-constructor t1) s1) :true :false)))

(defun same-head-delta-p (t1 s1)
  "Same unfoldable constant head with equivalent levels and equal arity."
  (let ((f (get-app-fn t1)) (g (get-app-fn s1)))
    (and (const-p f) (const-p g) (eq (const-name f) (const-name g))
         (= (get-app-num-args t1) (get-app-num-args s1))
         (let ((c (find-const (const-name f)))) (and c (cinfo-has-value-p c)))
         (levels-equiv (const-levels f) (const-levels g)))))

(defun is-def-eq-core (t1 s1)
  (when *spec-table* (incf *spec-calls*))
  (when (and *argument-probe-fuel* (minusp (decf (the fixnum *argument-probe-fuel*))))
    (throw 'probe-exhausted nil))
  (when (and *worker-arena* (zerop (logand (incf *arena-poll*) 1023))
             (> (the (unsigned-byte 64) (sb-vm:arena-bytes-used *worker-arena*)) (+ *worker-arena-limit* (ash 3 27))))
    (throw 'retry-on-heap t))
  (let ((r (quick-is-def-eq t1 s1)))
    (when r (return-from is-def-eq-core (eq r :true))))
  (when (and (not (has-fvar-p t1)) (is-const-of s1 *n-bool-true*))
    (when (with-trial (:bool-true (head-name t1)) (is-const-of (whnf t1) *n-bool-true*))
      (return-from is-def-eq-core t)))
  (when (and (app-p t1) (app-p s1) (same-head-delta-p t1 s1))
    (unless (stab-get *fail-cache* t1 s1)
      (if (let ((n (const-name (get-app-fn t1))))
            (with-trial (:same-delta n) (same-delta-application t1 s1 (get-const n))))
          (return-from is-def-eq-core t)
          (stab-put *fail-cache* t1 s1 t))))
  (unless (known-non-proof-p t1)
    (let ((r (with-trial (:irrelevance (head-name t1)) (is-def-eq-proof-irrel t1 s1))))
      (when r (return-from is-def-eq-core (eq r :true)))))
  (let ((tn (whnf-core t1))
        (sn (whnf-core s1)))
    (when (or (not (eq tn t1)) (not (eq sn s1)))
      (let ((r (quick-is-def-eq tn sn)))
        (when r (return-from is-def-eq-core (eq r :true)))))
    (multiple-value-bind (r tn2 sn2) (lazy-delta-reduction tn sn)
      (setf tn tn2 sn sn2)
      (when (member r '(:true :false)) (return-from is-def-eq-core (eq r :true))))
    (when (and (const-p tn) (const-p sn) (eq (const-name tn) (const-name sn))
               (levels-equiv (const-levels tn) (const-levels sn)))
      (return-from is-def-eq-core t))
    (when (and (fvar-p tn) (eq tn sn)) (return-from is-def-eq-core t))
    (when (and (proj-p tn) (proj-p sn) (= (proj-idx tn) (proj-idx sn))
               (is-def-eq (proj-struct tn) (proj-struct sn)))
      (return-from is-def-eq-core t))
    (let ((tn2 (whnf-core tn)) (sn2 (whnf-core sn)))
      (when (or (not (eq tn2 tn)) (not (eq sn2 sn)))
        (return-from is-def-eq-core (is-def-eq-core tn2 sn2))))
    (when (is-def-eq-app tn sn) (return-from is-def-eq-core t))
    (when (or (try-eta-expansion-core tn sn) (try-eta-expansion-core sn tn))
      (return-from is-def-eq-core t))
    (when (or (try-eta-struct-core tn sn) (try-eta-struct-core sn tn))
      (return-from is-def-eq-core t))
    (let ((r (or (try-string-lit-expansion-core tn sn) (try-string-lit-expansion-core sn tn))))
      (when r (return-from is-def-eq-core (eq r :true))))
    (when (is-def-eq-unit-like tn sn) (return-from is-def-eq-core t))
    nil))
