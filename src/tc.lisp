(in-package #:klean)
(declaim (optimize (speed 3) (safety 0) (debug 0))) ; see package.lisp

;;; Type checker: inference, weak head normalisation, definitional equality.
;;; Algorithmically this follows the Lean 4 C++ kernel (type_checker.cpp).

(defvar *lparams* '() "Universe parameters of the declaration being checked.")

;;; Per-declaration caches (STABs keyed by expression, or by a pair of
;;; expressions for the equality caches).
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
  "A machine state stopped at HEAD (a definition or a constructor) applied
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
(defun check-token (params)
  (or (gethash params *scope-tokens*)
      (setf (gethash params *scope-tokens*) (list nil))))

(defmacro with-lparams ((params) &body body)
  `(let* ((*lparams* ,params) (*check-token* (check-token *lparams*))) ,@body))

(defun infer (e &optional infer-only)
  (when (fvar-p e) (return-from infer (fvar-type e)))
  (when (and (const-p e) (null (const-levels e)))
    (let ((c (get-const (const-name e))))
      (unless (null (cinfo-lparams c))
        (kfail "incorrect number of universe levels for ~A" (name-to-string (const-name e))))
      (return-from infer (cinfo-type c))))
  (when (has-loose-bvars-p e) (kfail "unexpected loose bound variable"))
  (let* ((cached (if *shared-input-p* (stab-get *infer-cache* e nil) (expr-checked-type e)))
         (token (if (has-lparam-p e) *check-token* *scope-tokens*)))
    (cond ((and cached (eq (car cached) token)) (cdr cached))
          ((not infer-only)
           (let* ((r (infer-core e nil)) (entry (cons token r)))
             (if *shared-input-p*
                 (stab-put *infer-cache* e nil entry)
                 (setf (expr-checked-type e) entry))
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

(defun matches-domain (pattern actual args end count)
  "Recognize an application domain after substituting preceding arguments.
Returning NIL requests the full substitution and conversion check."
  (declare (simple-vector args) (fixnum end count))
  (let ((fuel 64))
    (declare (fixnum fuel))
    (labels ((match (p a)
               (cond ((not (has-loose-bvars-p p)) (eq p a))
                   ((bvar-p p)
                    (let ((k (bvar-idx p)))
                      (and (< k count) (eq a (svref args (- end 1 k))))))
                   ((and (app-p p) (app-p a) (plusp (decf fuel)))
                    (and (match (app-arg p) (app-arg a))
                         (match (app-fn p) (app-fn a)))))))
      (match pattern actual))))

(defvar *prefix-cache* (make-array (* 4 8192) :initial-element nil))
(declaim (type simple-vector *prefix-cache*))

(defun infer-app (e)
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
               (actual (unless (lam-p a) (infer a nil))))
          (unless (and actual (matches-domain domain actual args i (the fixnum (- i j))))
            (let ((d (instantiate-rev domain args (the fixnum (- i j)) j)))
              (unless (if actual (is-def-eq actual d) (check-has-type a d))
                (kfail "application type mismatch: ~A~%  argument type ~A~%  expected ~A"
                       (expr-to-string (mk-app-vec f args 0 (1+ i)))
                       (expr-to-string (or actual (infer a nil))) (expr-to-string d)))))
          (setf fty (binder-body fty))
          (when (< i (1- n))
            (let* ((prefix (svref prefixes i)) (k (* 4 (logand (expr-hash prefix) 8191))))
              (setf (svref cache k) prefix (svref cache (+ k 1)) *check-token*
                    (svref cache (+ k 2)) j (svref cache (+ k 3)) fty)))))
    (instantiate-rev fty args (the fixnum (- n j)) j)))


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

(defun check-lambda-has-type (e expected)
  (let ((p (if (pi-p expected) expected (whnf expected)))
        (*fvar-depth* *fvar-depth*))
    (if (not (pi-p p))
        (is-def-eq (infer e nil) expected)
        (let* ((vec (make-array (min (binder-telescope-length e #'lam-p)
                                     (binder-telescope-length p #'pi-p))))
               (n 0))
          (declare (fixnum n))
          (loop while (< n (length vec))
                do (let ((dl (instantiate-rev (binder-dom e) vec n))
                         (dp (instantiate-rev (binder-dom p) vec n)))
                     (ensure-sort (infer dl nil))
                     (unless (is-def-eq dl dp) (return-from check-lambda-has-type nil))
                     (setf (svref vec n) (mk-local dp nil (binder-bname e)))
                     (incf n)
                     (setf e (binder-body e) p (binder-body p))))
          (check-has-type (instantiate-rev e vec n) (instantiate-rev p vec n))))))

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
               (r (instantiate-lparams (cinfo-type ctor) (cinfo-lparams ctor) (const-levels hd)))
               ;; Decide propness from the inductive's own universe as well: with
               ;; non-transitive defeq the instance's sort may fail to reduce to
               ;; Prop even though the structure was declared in Prop.
               (is-prop-type (or (is-prop sty)
                                 (let ((l (cinfo-result-level ic)))
                                   (and l (eq (level-normalize
                                               (level-instantiate l (cinfo-lparams ic) (const-levels hd)))
                                              *level-zero*))))))
          (declare (ignore _))
          (dotimes (i nparams)
            (setf r (whnf r))
            (unless (pi-p r) (kfail "invalid projection"))
            (setf r (instantiate1 (binder-body r) (svref args i))))
          (dotimes (i idx)
            (setf r (whnf r))
            (unless (pi-p r) (kfail "invalid projection index"))
            (if (has-loose-bvars-p (binder-body r))
                (progn
                  (when (and is-prop-type (not (is-prop (binder-dom r))))
                    (kfail "invalid projection from a proposition"))
                  (setf r (instantiate1 (binder-body r) (mk-proj sname i st))))
                (setf r (binder-body r))))
          (setf r (whnf r))
          (unless (pi-p r) (kfail "invalid projection index"))
          (setf r (binder-dom r))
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

(defun reduce-proj-entry (x idx)
  "Field IDX of the structure X (a term or machine entry) once it reduces
to a constructor application, or NIL.  Only that field is materialised."
  (let ((c (whnf-lazy x)))
    (when (strlit-p c) (setf c (whnf (string-lit-to-constructor c))))
    (ctor-field c idx)))

(defun ctor-field (c idx)
  "Field IDX of C, a term or a SUSP, when it is a constructor application."
  (declare (fixnum idx))
  (let ((mk (if (susp-p c) (susp-head c) (get-app-fn c))))
    (when (const-p mk)
      (let ((ci (find-const (const-name mk))))
        (when (and ci (eq (cinfo-kind ci) :ctor))
          (let ((k (fx+ (cinfo-nparams ci) idx)))
            (if (susp-p c)
                (let ((cell (nthcdr k (susp-stack c))))
                  (and cell (entry-value (car cell))))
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

(defun to-cnstr-when-k (e rec)
  (let* ((app-type (whnf (infer e t)))
         (hd (get-app-fn app-type)))
    (if (not (and (const-p hd) (eq (const-name hd) (first (cinfo-all rec)))))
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

(defun to-cnstr-when-structure (iname e)
  (if (or (not (is-structure-like iname)) (constructor-app-p e))
      e
      (let ((e-type (whnf (infer e t))))
        (if (not (is-const-of (get-app-fn e-type) iname))
            e
            (if (eq (whnf (infer e-type t)) *prop*)
                e
                (expand-eta-struct e-type e))))))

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
          (setf major (if cheap-rec
                          (whnf-core (entry-value major) cheap-rec cheap-proj)
                          (whnf-lazy major)))
          (if (susp-p major)
              (setf mf (susp-head major) margs (susp-stack major))
              (progn
                (cond ((natlit-p major) (setf major (nat-lit-to-constructor major)))
                      ((strlit-p major)
                       (setf major (let ((x (string-lit-to-constructor major)))
                                     (if cheap-rec (whnf-core x cheap-rec cheap-proj) (whnf x)))))
                      ((not (constructor-app-p major))
                       (setf major (to-cnstr-when-structure (first (cinfo-all rec)) major))))
                (multiple-value-bind (hd as) (get-app-args major)
                  (setf mf hd margs (coerce as 'list)))))
          (let ((rule (and (const-p mf)
                           (find (const-name mf) (cinfo-rules rec) :key #'rec-rule-ctor :test #'eq))))
            (when rule
              (let ((nfields (rec-rule-nfields rule)) (nargs (length margs)))
                (when (and (<= nfields nargs)
                           (= (length (const-levels f)) (length (cinfo-lparams rec))))
                  (values (instantiate-lparams (rec-rule-rhs rule) (cinfo-lparams rec) (const-levels f))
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

(defun materialize (e env)
  "Substitute ENV (innermost binder first) into the loose bound variables of E."
  (declare (list env))
  (when (or (null env) (not (has-loose-bvars-p e))) (return-from materialize e))
  (when (bvar-p e)
    (let ((v (nth (bvar-idx e) env)))
      (when v (return-from materialize (entry-value v)))))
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
                       (if (<= (expr-bvr e) d)
                           e
                           (or (lookup e d)
                               (store e d
                                      (etypecase e
                                        (bvar (let ((j (- (bvar-idx e) d)))
                                                (if (< j n)
                                                    (let ((v (entry-value (svref vec j))))
                                                      (if (or (= d 0) (not (has-loose-bvars-p v)))
                                                          v
                                                          (lift-loose v d)))
                                                    (mk-bvar (the fixnum (- (bvar-idx e) n))))))
                                        (app (mk-app (go1 (app-fn e) d) (go1 (app-arg e) d)))
                                        (lam (mk-lam (go1 (binder-dom e) d) (go1 (binder-body e) (1+ d))
                                                     (binder-bname e) (binder-bi e)))
                                        (pi (mk-pi (go1 (binder-dom e) d) (go1 (binder-body e) (1+ d))
                                                   (binder-bname e) (binder-bi e)))
                                        (let-e (mk-let (go1 (let-e-type e) d) (go1 (let-e-val e) d)
                                                       (go1 (let-e-body e) (1+ d)) (let-e-bname e)))
                                        (proj (mk-proj (proj-sname e) (proj-idx e)
                                                       (go1 (proj-struct e) d)))))))))
              (go1 e 0)))))))

(defun run-head (e env stack cheap-rec cheap-proj &optional mode)
  "Head-reduce E under ENV applied to the entries on STACK (first argument
first) by beta, zeta, projection and iota steps; return the result as a term.
MODE :DELTA returns an application of a definition as a SUSP.  MODE :CTOR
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
                             (reduce-proj-entry (env-entry (proj-struct e) env) (proj-idx e)))))
                  (if r (progn (moved) (setf e r env nil)) (return))))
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
                             (setf e (const-value-inst e c) env nil))
                            ((and mode stack c
                                  (if (eq mode :ctor) (eq (cinfo-kind c) :ctor) (cinfo-has-value-p c)))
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

(defun unfold-definition-core (e)
  (when (const-p e)
    (let ((c (find-const (const-name e))))
      (when (and c (cinfo-has-value-p c)
                 (= (length (cinfo-lparams c)) (length (const-levels e))))
        (const-value-inst e c)))))

(defun unfold-whnf-core (e)
  "WHNF-CORE of the delta unfolding of E, or NIL when E's head does not unfold."
  (or (stab-get *whnf-core-cache* e 1)
      (let ((v (unfold-definition-core (get-app-fn e))))
        (when v
          (let ((stack '()) (x e))
            (loop while (app-p x) do (push (app-arg x) stack) (setf x (app-fn x)))
            (stab-put *whnf-core-cache* e 1 (run-head v nil stack nil nil)))))))

(defun unfold-lazy (x)
  "Like UNFOLD-WHNF-CORE for lazy delta reduction: X is a term or a SUSP,
and the result is a SUSP when it is again an application of a definition."
  (if (susp-p x)
      (let ((v (unfold-definition-core (susp-head x))))
        (and v (run-head v nil (susp-stack x) nil nil :delta)))
      (or (stab-get *whnf-core-cache* x 2)
          (let ((v (unfold-definition-core (get-app-fn x))))
            (when v
              (let ((stack '()) (y x))
                (loop while (app-p y) do (push (app-arg y) stack) (setf y (app-fn y)))
                (stab-put *whnf-core-cache* x 2 (run-head v nil stack nil nil :delta))))))))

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
  (when (has-free-fvar-p e) (return-from reduce-nat nil))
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
  "WHNF of X, a term or machine entry, for iota and projection steps: an
application of a constructor comes back as a SUSP whose arguments are
not materialised; anything else as the WHNF term (possibly in a form that
differs from WHNF's but is definitionally equal).  X itself is
materialised, so that the WHNF caches apply: the same major premise is
reduced over and over."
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

(defun is-def-eq (t1 s1)
  (or (eq t1 s1)
      (stab-get *eqv-cache* t1 s1)
      (let ((global (and (perm-p t1) (perm-p s1))))
        (or (and global (stab-get *g-eqv-cache* t1 s1))
            (let ((r (is-def-eq-core t1 s1)))
              (when r
                (stab-put *eqv-cache* t1 s1 t)
                (stab-put *eqv-cache* s1 t1 t)
                (when global
                  (stab-put *g-eqv-cache* t1 s1 t)
                  (stab-put *g-eqv-cache* s1 t1 t)))
              r)))))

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
               (unless (eq (binder-dom t1) (binder-dom s1))
                 (setf var-s-type (instantiate-rev (binder-dom s1) vec n))
                 (let ((var-t-type (instantiate-rev (binder-dom t1) vec n)))
                   (unless (is-def-eq var-t-type var-s-type)
                     (return-from is-def-eq-binding nil))))
               ;; A binder whose bodies have no loose bvars is never referenced;
               ;; its slot stays NIL.
               (when (or (has-loose-bvars-p (binder-body t1)) (has-loose-bvars-p (binder-body s1)))
                 (setf (svref vec n)
                       (mk-local (or var-s-type (instantiate-rev (binder-dom s1) vec n))
                                nil (binder-bname s1))))
               (incf n)
               (setf t1 (binder-body t1) s1 (binder-body s1))))
    (is-def-eq (instantiate-rev t1 vec n) (instantiate-rev s1 vec n))))

(defun quick-is-def-eq (t1 s1)
  "Return :true, :false or nil (unknown)."
  (cond ((eq t1 s1) :true)
        ((stab-get *eqv-cache* t1 s1) :true)
        ((and (lam-p t1) (lam-p s1)) (if (is-def-eq-binding t1 s1) :true :false))
        ((and (pi-p t1) (pi-p s1)) (if (is-def-eq-binding t1 s1) :true :false))
        ((and (sort-p t1) (sort-p s1))
         (if (level-equiv (sort-level t1) (sort-level s1)) :true :false))
        ((and (natlit-p t1) (natlit-p s1)) (if (nat= (natlit-val t1) (natlit-val s1)) :true :false))
        ((and (strlit-p t1) (strlit-p s1)) (if (string= (strlit-val t1) (strlit-val s1)) :true :false))
        ((and (nat-lit-ext-p t1) (nat-lit-ext-p s1))
         (if (nat= (nat-lit-ext-val t1) (nat-lit-ext-val s1)) :true :false))
        (t nil)))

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

(defun is-def-eq-args (t1 s1)
  (loop (cond ((and (app-p t1) (app-p s1))
               (unless (is-def-eq (app-arg t1) (app-arg s1)) (return nil))
               (setf t1 (app-fn t1) s1 (app-fn s1)))
              ((or (app-p t1) (app-p s1)) (return nil))
              (t (return t)))))

(defun is-def-eq-app (t1 s1)
  (and (app-p t1) (app-p s1)
       (= (get-app-num-args t1) (get-app-num-args s1))
       (is-def-eq (get-app-fn t1) (get-app-fn s1))
       (is-def-eq-args t1 s1)))

(defun lazy-delta-reduction-step (tn sn)
  "Return (values result tn sn) where result is :true/:false/nil(continue)/:unknown.
TN and SN are terms or SUSPs."
  (let ((dt (get-delta-info tn)) (ds (get-delta-info sn)))
    (cond ((and (null dt) (null ds)) (return-from lazy-delta-reduction-step (values :unknown tn sn)))
          ((and dt (null ds)) (setf tn (unfold-lazy tn)))
          ((and (null dt) ds) (setf sn (unfold-lazy sn)))
          (t (let ((c (hint-compare dt ds)))
               (cond ((< c 0) (setf tn (unfold-lazy tn)))
                     ((> c 0) (setf sn (unfold-lazy sn)))
                     (t
                      (when (and (eq dt ds) (integerp (cinfo-hints dt))
                                 (or (susp-p tn) (app-p tn)) (or (susp-p sn) (app-p sn)))
                        (let ((ft (force tn)) (fs (force sn)))
                          (when (and (app-p ft) (app-p fs))
                            (unless (stab-get *fail-cache* ft fs)
                              (if (and (levels-equiv (const-levels (get-app-fn ft))
                                                     (const-levels (get-app-fn fs)))
                                       (= (get-app-num-args ft) (get-app-num-args fs))
                                       (is-def-eq-args ft fs))
                                  (return-from lazy-delta-reduction-step (values :true ft fs))
                                  (stab-put *fail-cache* ft fs t))))))
                      (setf tn (unfold-lazy tn))
                      (setf sn (unfold-lazy sn)))))))
    (if (or (susp-p tn) (susp-p sn))
        (values nil tn sn)
        (values (quick-is-def-eq tn sn) tn sn))))

(defun nat-term-p (x)
  "May offsets or literal arithmetic apply to X, a term or a SUSP?"
  (if (susp-p x)
      (name-nat-op (const-name (susp-head x)))
      (or (natlit-p x)
          (let ((f (get-app-fn x)))
            (and (const-p f)
                 (or (eq (const-name f) *n-nat-succ*) (eq (const-name f) *n-nat-zero*)
                     (name-nat-op (const-name f))))))))

(defun lazy-delta-reduction (tn sn)
  (loop
    ;; Literal arithmetic and offsets apply only to Nat terms, never to a
    ;; suspended application of another definition.
    (when (and (or (susp-p tn) (susp-p sn)) (or (nat-term-p tn) (nat-term-p sn)))
      (setf tn (force tn) sn (force sn)))
    (unless (or (susp-p tn) (susp-p sn))
      (let ((r (is-def-eq-offset tn sn)))
        (when r (return (values r tn sn))))
      (when (and (not (has-free-fvar-p tn)) (not (has-free-fvar-p sn)))
        (let ((tv (reduce-nat tn)))
          (when tv (return (values (if (is-def-eq-core tv sn) :true :false) tn sn))))
        (let ((sv (reduce-nat sn)))
          (when sv (return (values (if (is-def-eq-core tn sv) :true :false) tn sn))))))
    (multiple-value-bind (r tn2 sn2) (lazy-delta-reduction-step tn sn)
      (setf tn tn2 sn sn2)
      (when r (return (values r tn sn))))))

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
  (let ((r (quick-is-def-eq t1 s1)))
    (when r (return-from is-def-eq-core (eq r :true))))
  (when (and (not (has-fvar-p t1)) (is-const-of s1 *n-bool-true*))
    (when (is-const-of (whnf t1) *n-bool-true*) (return-from is-def-eq-core t)))
  (let ((r (is-def-eq-proof-irrel t1 s1)))
    (when r (return-from is-def-eq-core (eq r :true))))
  (when (and (app-p t1) (app-p s1) (same-head-delta-p t1 s1))
    (unless (stab-get *fail-cache* t1 s1)
      (if (is-def-eq-args t1 s1)
          (return-from is-def-eq-core t)
          (stab-put *fail-cache* t1 s1 t))))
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
