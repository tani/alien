(in-package #:clean-nbe)
(declaim (optimize (speed 3) (safety 0) (debug 0) (space 0) (compilation-speed 0)))

;;; Weak head normal forms of values.

(declaim (ftype (function (val) val) whnf-core whnf vtype)
         (ftype (function (val val) t) def-eq)
         (ftype (function (val) t) is-prop)
         (ftype (function (vconst cinfo) t) derive)
         (ftype (function (t simple-vector) t) fire))

(declaim (inline stuck-local-p))
(defun stuck-local-p (h)
  (and (= (vkind h) +local+) (null (vlocal-value (truly-the vlocal h)))))

(defun whnf-core (v)
  "V after beta (done by evaluation), iota, projection and let-variable steps."
  (if (< (vkind v) +const+)
      v
      (or (vneu-wc (truly-the vneu v))
          (let ((h (head-of v)))
            (if (stuck-local-p h) v (whnf-core-miss v h))))))

(defun whnf-core-miss (v h)
  (declare (type vneu v h))
  (tick)
  (stat :whnf-core-miss)
  (let ((r (let ((k (vkind h)))
             (cond ((= k +const+)
                    (let ((r (reduce-rec (truly-the vconst h) (args-of v))))
                      (if r (whnf-core r) v)))
                   ((= k +proj+)
                    (let ((f (reduce-proj (vproj-idx (truly-the vproj h)) (vproj-struct (truly-the vproj h)))))
                      (if f (whnf-core (apply-vec f (args-of v))) v)))
                   (t (whnf-core (apply-vec (vlocal-value (truly-the vlocal h)) (args-of v))))))))
    (setf (vneu-wc v) r)))

(defun whnf (v)
  (if (< (vkind v) +const+)
      v
      (or (vneu-wh (truly-the vneu v))
          (if (stuck-local-p (head-of v))
              v
              (let ((path '()) (x v) (r nil))
            (stat :whnf-miss)
            (loop
              (tick)
              (let ((m (and (neutral-p x) (vneu-wh (truly-the vneu x)))))
                (when m (setf r m) (return)))
              (push x path)
              (let* ((x1 (whnf-core x)) (n (reduce-nat x1)))
                (when n (setf r n) (return))
                ;; While deriving, Nat operations on locals stay folded: the
                ;; rule leaves them to literal arithmetic.  Nothing is memoized.
                (when (and **deriving** (opaque-nat-p x1)) (return-from whnf x1))
                (let ((u (unfold-whnf x1)))
                  (if u (setf x u) (progn (setf r x1) (return))))))
            (dolist (p path) (when (neutral-p p) (setf (vneu-wh (truly-the vneu p)) r)))
            r)))))

;;; ------------------------------------------------------------------
;;; Delta

;;; Whether a constant unfolds is recorded in it once its name is visible:
;;; a visible constant stays visible for the rest of the session, which
;;; checks declarations in order, and its kind and parameters never change.

(defun unfoldable-miss (h)
  (declare (type vconst h))
  (let ((c (find-const (vconst-name h))))
    (and c
         (setf (vconst-delta h)
               (and (member (cinfo-kind c) '(:def :thm))
                    (= (length (cinfo-lparams c)) (length (vconst-levels h)))
                    c)))))

(declaim (inline unfoldable delta-hint))
(defun unfoldable (h)
  "The definition or theorem the head H names, when it unfolds at H's levels."
  (and (= (vkind h) +const+)
       (let ((d (vconst-delta (truly-the vconst h))))
         (if (eql d 0) (unfoldable-miss h) d))))

(defun delta-hint (v)
  (let ((c (unfoldable (head-of v)))) (and c (cinfo-hints c))))

(defun const-body (h c)
  (declare (type vconst h))
  (let ((b (vconst-body h)))
    (if (eql b 0)
        (setf (vconst-body h) (ev **empty-env** (mk-sub (cinfo-lparams c) (vconst-levels h)) (cinfo-value c)))
        b)))

(defconstant +hot+ 32)

(declaim (inline count-unfolding))
(defun count-unfolding (h)
  (declare (type vconst h))
  (let ((n (vconst-hot h)))
    (when (and (typep n 'fixnum) (not **deriving**))
      (setf (vconst-hot h) (1+ n)))))

(declaim (inline unfold-plain))
(defun unfold-plain (v h c)
  "V with known head C unfolded, without updating V's memo or H's hot counter."
  (declare (type vconst h))
  (let ((b (const-body h c)))
    (if (= (vkind v) +app+) (apply-vec b (vapp-args v)) b)))

(defun unfold (v)
  "V with its head definition unfolded, or NIL."
  (if (< (vkind v) +const+)
      nil
      (let ((m (vneu-uf (truly-the vneu v))))
        (if (eql m 0)
            (setf (vneu-uf v)
                  (let* ((h (head-of v)) (c (unfoldable h)))
                    (and c (progn
                             (count-unfolding h)
                             (unfold-plain v h c)))))
            m))))

;;; Derived rules (derive.lisp).  A definition unfolded +HOT+ times gets a
;;; rule that may jump several steps at once.  Only WHNF fires rules: lazy
;;; delta compares the states plain unfolding goes through.  A fired result
;;; is not kept as V's unfolding for the same reason.

(defun opaque-nat-p (v)
  (and (vopen v) (>= (vkind v) +const+)
       (let ((h (head-of v)))
         (and (= (vkind h) +const+) (name-nat-op (vconst-name (truly-the vconst h)))))))

(defun nat-backed-p (n)
  "Whether N is a Nat primitive or one of its auxiliaries, which a rule would
evaluate structurally where literal arithmetic declined."
  (or (name-nat-op n)
      (let ((p (clean::name-prefix n))) (and (typep p 'name) (name-nat-op p)))))

;; DERIVE-CHECK binds this while comparing against plain unfolding, so its
;; reference cannot recursively fire the rule being checked (or another one).
(defvar *derive-checking* nil)

(defun hot-rule (h c)
  "The derived rule of the constant H (naming C), deriving it when H turns hot."
  (declare (type vconst h))
  (let ((n (vconst-hot h)))
    (cond (*derive-checking* nil)
          ((not (typep n 'fixnum)) (if (eq n :never) nil n))
          ((or **deriving** (< (the fixnum n) +hot+)) nil)
          ((nat-backed-p (vconst-name h)) (setf (vconst-hot h) :never) nil)
          (t (let ((r (derive h c)))
               (setf (vconst-hot h) (or r :never))
               r)))))

(defun unfold-whnf (v)
  "V unfolded one step for WHNF: by the plain unfolding when known, else by
its head's derived rule when that fires, else by plain unfolding."
  (if (< (vkind v) +const+)
      nil
      (let ((m (vneu-uf (truly-the vneu v))))
        (if (eql m 0)
            (let* ((h (head-of v)) (c (unfoldable h)))
              (if (null c)
                  (setf (vneu-uf v) nil)
                  (progn
                    (count-unfolding h)
                    (let ((rule (hot-rule h c)))
                      (or (and rule
                               #-nbe-derivecheck (fire rule (args-of v))
                               #+nbe-derivecheck (derive-check v h c (fire rule (args-of v))))
                          (setf (vneu-uf v) (unfold-plain v h c)))))))
            m))))

;;; ------------------------------------------------------------------
;;; Projections, recursors and quotients

(defun ctor-info (h)
  "The constructor H names, when H is a constant."
  (and (= (vkind h) +const+)
       (let ((c (find-const (vconst-name (truly-the vconst h)))))
         (and c (eq (cinfo-kind c) :ctor) c))))

(defun reduce-proj (idx s)
  (declare (fixnum idx))
  (let ((c (whnf s)))
    (when (= (vkind c) +str+) (setf c (whnf (str-to-ctor c))))
    (let ((ci (ctor-info (head-of c))))
      (when ci
        (let ((i (fx+ (cinfo-nparams ci) idx)) (args (args-of c)))
          (when (< i (length args)) (svref args i)))))))

(defun reduce-rec (h args)
  (declare (type vconst h) (simple-vector args))
  (let ((c (find-const (vconst-name h))))
    (when c
      (case (cinfo-kind c)
        (:rec (reduce-ind-rec c h args))
        (:quot (reduce-quot c args))))))

(defun reduce-quot (c args)
  (declare (simple-vector args))
  (let ((mk-pos (case (cinfo-quot-kind c) (:lift 5) (:ind 4) (t (return-from reduce-quot nil)))))
    (declare (fixnum mk-pos))
    (when (> (length args) mk-pos)
      (let* ((mk (whnf (svref args mk-pos))) (mh (head-of mk)))
        (when (and (= (vkind mh) +const+) (eq (vconst-name mh) *n-quot-mk*) (= (nargs mk) 3))
          (let ((r (apply1 (svref args 3) (svref (args-of mk) 2))))
            (apply-args r args (1+ mk-pos) (length args))))))))

(defun rec-induct (rec)
  "The inductive type whose values the recursor REC eliminates."
  (let* ((n (cinfo-name rec)) (h (name-hash n)) (tab **rec-inducts**))
    (let ((r (rec-inducts-get tab h n)))
      (if r
          (if (eq r :none) nil r)
          (let ((i (clean::rec-major-induct rec)))
            (rec-inducts-put tab h n (or i :none))
            i)))))

(defun structure-ctor (ind)
  "The constructor of IND when IND is structure-like."
  (and (is-structure-like ind)
       (find-const (first (cinfo-ctors (find-const ind))))))

(defun rule-rhs (rec idx rule levels)
  (declare (fixnum idx))
  (let* ((n (cinfo-name rec)) (h (hash3 (name-hash n) idx (levels-hash levels))))
    (or (rec-rules-get **rec-rules** h n idx levels)
        (rec-rules-put **rec-rules** h n idx levels
                       (ev **empty-env** (mk-sub (cinfo-lparams rec) levels) (rec-rule-rhs rule))))))

(defun reduce-ind-rec (rec h args)
  (declare (type vconst h) (simple-vector args))
  (let* ((np (cinfo-nparams rec))
         (pmm (fx+ np (cinfo-nmotives rec) (cinfo-nminors rec)))
         (mi (fx+ pmm (cinfo-nindices rec))))
    (declare (fixnum np pmm mi))
    (when (< mi (length args))
      (let ((major (svref args mi)) (levels (vconst-levels h)))
        (when (cinfo-k rec) (setf major (expose-ctor-when-k rec major)))
        (let ((m (eta-major rec levels args major)))
          (if m
              (setf major m)
              (progn
                (setf major (whnf major))
                (let ((k (vkind major)))
                  (cond ((= k +nat+) (setf major (nat-to-ctor (vnat-n (truly-the vnat major)))))
                        ((= k +str+) (setf major (whnf (str-to-ctor major))))
                        (t (let ((ind (rec-induct rec)))
                             (when ind (setf major (expose-ctor-when-structure ind major))))))))))
        (let ((mh (head-of major)))
          (when (= (vkind mh) +const+)
            (let* ((rules (cinfo-rules rec))
                   (ri (position (vconst-name mh) rules :key #'rec-rule-ctor :test #'eq)))
              (when ri
                (let* ((rule (nth ri rules)) (nf (rec-rule-nfields rule))
                       (margs (args-of major)) (nm (length margs)))
                  (declare (fixnum nf nm))
                  (when (and (<= nf nm) (= (length levels) (length (cinfo-lparams rec))))
                    (let* ((rhs (rule-rhs rec ri rule levels))
                           (rest (- (length args) (1+ mi)))
                           (n (fx+ pmm nf rest))
                           (all (make-array n)))
                      (declare (dynamic-extent all) (fixnum rest n))
                      (replace all args :end2 pmm)
                      (replace all margs :start1 pmm :start2 (- nm nf))
                      (replace all args :start1 (fx+ pmm nf) :start2 (1+ mi))
                      (apply-args rhs all 0 n))))))))))))

(defun eta-major (rec levels args major)
  "For a structure eliminated into any sort, the major MAJOR as its
constructor applied to its projections, so a major without a weak head
normal form still reduces."
  (declare (simple-vector args))
  (let ((k (vkind major)))
    (when (or (= k +nat+) (= k +str+) (ctor-info (head-of major))
              ;; The type of a local is a placeholder while deriving.
              (and **deriving** (vopen major)))
      (return-from eta-major nil)))
  (let* ((ind (rec-induct rec)) (ctor (and ind (structure-ctor ind))))
    (when ctor
      (let ((ic (find-const ind)))
        (when (= (length levels) (1+ (length (cinfo-lparams ic))))
          (let* ((np (cinfo-nparams ic)) (nf (cinfo-nfields ctor))
                 (all (make-array (fx+ np nf))))
            (declare (fixnum np nf) (dynamic-extent all))
            (replace all args :end2 np)
            (dotimes (f nf) (setf (svref all (fx+ np f)) (do-proj ind f major)))
            (apply-vec (konst (cinfo-name ctor) (cdr levels)) all)))))))

(defun expose-ctor-when-k (rec e)
  ;; CONV is loaded later; keep this intentional early call out of line.
  (declare (notinline def-eq))
  (let ((ind (rec-induct rec)))
    (if (or (null ind) (null (cinfo-rules rec)) (and **deriving** (vopen e)))
        e
        (let* ((ty (whnf (vtype e))) (th (head-of ty)) (np (cinfo-nparams rec)))
          (if (not (and (= (vkind th) +const+) (eq (vconst-name th) ind) (>= (nargs ty) np)))
              e
              (let* ((c (konst (rec-rule-ctor (first (cinfo-rules rec))) (vconst-levels th)))
                     (nc (apply-args c (args-of ty) 0 np)))
                (if (def-eq ty (vtype nc)) nc e)))))))

(defun expose-ctor-when-structure (ind e)
  (let ((ctor (structure-ctor ind)))
    (if (or (null ctor) (ctor-info (head-of e)) (and **deriving** (vopen e)))
        e
        (let* ((ty (whnf (vtype e))) (th (head-of ty)))
          (if (or (not (and (= (vkind th) +const+) (eq (vconst-name th) ind))) (is-prop ty))
              e
              (let* ((np (min (cinfo-nparams (find-const ind)) (nargs ty)))
                     (nf (cinfo-nfields ctor))
                     (all (make-array (fx+ np nf))))
                (declare (fixnum np nf) (dynamic-extent all))
                (replace all (args-of ty) :end2 np)
                (dotimes (f nf) (setf (svref all (fx+ np f)) (mk-proj-head ind f e)))
                (apply-vec (konst (cinfo-name ctor) (vconst-levels th)) all)))))))

;;; ------------------------------------------------------------------
;;; Literals

(defun nat-to-ctor (n)
  (declare (type unsigned-byte n))
  (if (eql n 0)
      (konst *n-nat-zero* '())
      (apply1 (konst *n-nat-succ* '()) (mk-nat (generic-arithmetic (1- n))))))

(defun str-to-ctor (v)
  (declare (type vstr v))
  (let* ((l0 (list *level-zero*))
         (ch (konst *n-char* '()))
         (of-nat (konst *n-char-ofnat* '()))
         (cons (konst *n-list-cons* l0))
         (out (apply1 (konst *n-list-nil* l0) ch))
         (s (vstr-s v)))
    (loop for i from (1- (length s)) downto 0
          do (let ((x (apply1 of-nat (mk-nat (char-code (char s i)))))
                   (args (make-array 3)))
               (declare (dynamic-extent args))
               (setf (svref args 0) ch (svref args 1) x (svref args 2) out)
               (setf out (apply-args cons args 0 3))))
    (apply1 (konst *n-string-oflist* '()) out)))

(defun nat-val (v)
  (let ((w (whnf v)))
    (cond ((= (vkind w) +nat+) (vnat-n (truly-the vnat w)))
          ((and (= (vkind w) +const+) (eq (vconst-name (truly-the vconst w)) *n-nat-zero*)) 0)
          (t nil))))

(defun nat-bool (b) (konst (if b *n-bool-true* *n-bool-false*) '()))

(defun reduce-nat (v)
  "Literal arithmetic on V, a Nat operation applied to literals."
  (when (= (vkind v) +app+)
    (let* ((args (vapp-args (truly-the vapp v))) (n (length args)) (h (vapp-head (truly-the vapp v))))
      (when (and (<= n 2) (= (vkind h) +const+))
        (let ((op (name-nat-op (vconst-name (truly-the vconst h)))))
          (when op
            (if (= n 1)
                (when (eq op :succ)
                  (let ((x (nat-val (svref args 0))))
                    (when x (mk-nat (generic-arithmetic (1+ x))))))
                (unless (eq op :succ)
                  (let ((x (nat-val (svref args 0))))
                    (when x
                      (let ((y (nat-val (svref args 1))))
                        (when y
                          (generic-arithmetic
                            (case op
                              (:add (mk-nat (+ x y)))
                              (:sub (mk-nat (max 0 (- x y))))
                              (:mul (mk-nat (* x y)))
                              (:div (mk-nat (if (= y 0) 0 (floor x y))))
                              (:mod (mk-nat (if (= y 0) x (mod x y))))
                              (:gcd (mk-nat (gcd x y)))
                              (:beq (nat-bool (= x y)))
                              (:ble (nat-bool (<= x y)))
                              (:land (mk-nat (logand x y)))
                              (:lor (mk-nat (logior x y)))
                              (:xor (mk-nat (logxor x y)))
                              (:shl (cond ((= x 0) (mk-nat 0))
                                          ((<= y (expt 2 24)) (mk-nat (ash x y)))))
                              (:shr (mk-nat (if (> y (integer-length x)) 0 (ash x (- y)))))
                              (:pow (when (and (<= y (expt 2 24))
                                               (<= (* (integer-length x) y) (expt 2 26)))
                                      (mk-nat (expt x y))))))))))))))))))
