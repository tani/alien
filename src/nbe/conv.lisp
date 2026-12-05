(in-package #:clean-nbe)
(declaim (optimize (speed 3) (safety 0) (debug 0) (space 0) (compilation-speed 0)))

;;; Definitional equality of values.

(defconstant +probe-budget+ 16384)
(defconstant +cheap-probe-budget+ 1024)
(defconstant +past+ 4)
(defconstant +same-fuel+ 512)

(declaim (ftype (function (val val) t) def-eq-core def-eq-reduce args-eq def-eq-binding)
         (ftype (function (val) t) unit-valued))

;;; ------------------------------------------------------------------
;;; Verdicts: pairs decided equal, or established unequal.

(declaim (inline verdict-order verdict-hash verdict))
(defun verdict-order (a b)
  (if (< (vid a) (vid b)) (values a b) (values b a)))

(defun verdict-hash (a b)
  "Hash the ordered identity pair A, B with one multiplication."
  (hfin (hfold (ash (logand (vid a) #xFFFFFFFF) 32) (vid b))))

(defun verdict (a b)
  (multiple-value-bind (x y) (verdict-order a b)
    (verdicts-get **verdicts** (verdict-hash x y) x y)))

(declaim (inline quick-kinds))
(defun quick-kinds (a b)
  "(VALUES DECIDED RESULT) for the cases that the kinds of A and B decide."
  (let ((k (vkind a)))
    (if (/= k (vkind b))
        (values nil nil)
        (cond ((or (= k +lam+) (= k +pi+)) (values t (def-eq-binding a b)))
              ((= k +sort+) (values t (level-equiv (vsort-level a) (vsort-level b))))
              ((= k +nat+) (values t (nat= (vnat-n a) (vnat-n b))))
              ((= k +str+) (values t (string= (vstr-s a) (vstr-s b))))
              (t (values nil nil))))))

(defun def-eq-verdict (a b)
  (multiple-value-bind (x y) (verdict-order a b)
    (let* ((h (verdict-hash x y)) (k (verdicts-get **verdicts** h x y)))
      (cond ((eq k :yes) t)
            ((eq k :no) nil)
            (t (def-eq-slow a b h x y))))))

(declaim (inline def-eq))
(defun def-eq (a b)
  (stat :deq)
  (or (eq a b) (def-eq-verdict a b)))

(defglobal **fuel** 0 fixnum)

(defun def-eq-slow (a b h x y)
  "Whether A and B, which are not EQ and have no verdict, are equal.  H
hashes their ordered pair X, Y."
  (declare (type (and fixnum unsigned-byte) h))
  (tick)
  (stat :deq-slow)
  (let ((r (or (progn (setf **fuel** +same-fuel+) (same a b))
               ;; DEF-EQ-CORE, but QUICK's tests are known to fail.
               (multiple-value-bind (d r) (quick-kinds a b)
                 (if d r (def-eq-reduce a b))))))
    (when (or r (and (/= (vkind a) +lam+) (/= (vkind b) +lam+)))
      (verdicts-put **verdicts** h x y (if r :yes :no)))
    r))

;;; ------------------------------------------------------------------
;;; Bounded structural equality.  False means unknown.

(declaim (ftype (function (t t) t) same same-env))

(declaim (inline same-clo))
(defun same-clo (body1 typed1 sub1 env1 body2 typed2 sub2 env2)
  (and (eq body1 body2) (eq typed1 typed2) (eq sub1 sub2) (same-env env1 env2)))

(defun same (a b)
  (or (eq a b)
      (and (> **fuel** 0)
           (progn (decf **fuel**) t)
           (let ((k (vkind a)))
             (and (= k (vkind b))
                  (cond
                    ((= k +sort+) (eq (vsort-level a) (vsort-level b)))
                    ((= k +nat+) (nat= (vnat-n a) (vnat-n b)))
                    ((= k +str+) (string= (vstr-s a) (vstr-s b)))
                    ((= k +const+) (and (eq (vconst-name a) (vconst-name b))
                                        (levels= (vconst-levels a) (vconst-levels b))))
                    ((= k +local+) nil)
                    ((= k +proj+) (and (eq (vproj-sname a) (vproj-sname b))
                                       (= (vproj-idx a) (vproj-idx b))
                                       (same (vproj-struct a) (vproj-struct b))))
                    ((= k +app+)
                     (let ((xs (vapp-args a)) (ys (vapp-args b)))
                       (and (= (length xs) (length ys))
                            (same (vapp-head a) (vapp-head b))
                            (every #'same xs ys))))
                    ((= k +pi+)
                     (and (same (vpi-dom a) (vpi-dom b))
                          (same-clo (vpi-body a) (vpi-typed a) (vpi-sub a) (vpi-env a)
                                    (vpi-body b) (vpi-typed b) (vpi-sub b) (vpi-env b))))
                    ((= k +lam+)
                     (let ((d (vlam-dom a)) (e (vlam-dom b)))
                       (and (or (eq d e)
                                (and (eq (lazy-expr d) (lazy-expr e)) (eq (lazy-sub d) (lazy-sub e))
                                     (same-env (lazy-env d) (lazy-env e))))
                            (same-clo (vlam-body a) (vlam-typed a) (vlam-sub a) (vlam-env a)
                                      (vlam-body b) (vlam-typed b) (vlam-sub b) (vlam-env b)))))
                    (t nil)))))))

(defun same-env (a b)
  (loop
    (when (eq a b) (return t))
    (if (and (enode-p a) (enode-p b))
        (progn (unless (same (enode-head a) (enode-head b)) (return nil))
               (setf a (enode-tail a) b (enode-tail b)))
        (let ((n (env-size a)))
          (return (and (= n (env-size b))
                       (dotimes (i n t)
                         (unless (same (env-get a i) (env-get b i)) (return nil)))))))))

;;; ------------------------------------------------------------------
;;; Binders

(defun conv-local (d)
  "The local for a binder of domain D at the current depth.  Sibling
scopes share one; nested scopes never do."
  (let* ((depth **depth**) (h (hash2 depth (vid d))))
    (or (conv-locals-get **conv-locals** h depth d)
        (conv-locals-put **conv-locals** h depth d (fresh-local d)))))

(defun binder-local (d)
  (prog1 (conv-local d) (incf **depth**)))

(defmacro restoring-depth (&body body)
  "BODY's value, with **DEPTH** restored after it.  A non-local exit leaves
the depth to its catcher: PROBE-ARGS restores it after an exhausted probe,
and a rejection ends the declaration (NBE-DECLARATION-RESET zeroes it)."
  (let ((saved (gensym)))
    `(let ((,saved **depth**))
       (prog1 (progn ,@body) (setf **depth** ,saved)))))

(defun quick (a b)
  "(VALUES DECIDED RESULT) for the cheap cases."
  (if (or (eq a b) (eq (verdict a b) :yes))
      (values t t)
      (quick-kinds a b)))

(declaim (inline identical-clo-p))
(defun identical-clo-p (body1 typed1 sub1 env1 body2 typed2 sub2 env2)
  (and (eq body1 body2) (eq typed1 typed2) (eq sub1 sub2) (eq env1 env2)))

(defun def-eq-binding (a b)
  (restoring-depth
    (loop
      (let ((ka (vkind a)) td sd tbody ttyped tsub tenv sbody styped ssub senv)
        (cond ((and (= ka +pi+) (= (vkind b) +pi+))
               (setf td (vpi-dom a) sd (vpi-dom b)
                     tbody (vpi-body a) ttyped (vpi-typed a) tsub (vpi-sub a) tenv (vpi-env a)
                     sbody (vpi-body b) styped (vpi-typed b) ssub (vpi-sub b) senv (vpi-env b)))
              ((and (= ka +lam+) (= (vkind b) +lam+))
               (setf tbody (vlam-body a) ttyped (vlam-typed a) tsub (vlam-sub a) tenv (vlam-env a)
                     sbody (vlam-body b) styped (vlam-typed b) ssub (vlam-sub b) senv (vlam-env b))
               (when (and (eq (vlam-dom a) (vlam-dom b))
                          (identical-clo-p tbody ttyped tsub tenv sbody styped ssub senv))
                 (return t))
               (setf td (force (vlam-dom a)) sd (force (vlam-dom b))))
              (t (return (def-eq a b))))
        (unless (or (eq td sd) (def-eq td sd)) (return nil))
        (when (identical-clo-p tbody ttyped tsub tenv sbody styped ssub senv) (return t))
        (let ((x (if (or (uses-arg tbody) (uses-arg sbody)) (conv-local sd) **dummy**)))
          (incf **depth**)
          (setf a (inst tenv tsub tbody ttyped x)
                b (inst senv ssub sbody styped x)))))))

;;; ------------------------------------------------------------------
;;; Proof irrelevance

(defun strip-pis (ty n)
  (declare (fixnum n))
  (dotimes (i n ty)
    (unless (pi-p ty) (return nil))
    (setf ty (binder-body ty))))

(defun positive-level-p (l)
  (case (level-kind l)
    (1 t)
    (2 (or (positive-level-p (level-a l)) (positive-level-p (level-b l))))
    (3 (positive-level-p (level-b l)))
    (t nil)))

(defun zero-level-p (l)
  (case (level-kind l)
    (0 t)
    (2 (and (zero-level-p (level-a l)) (zero-level-p (level-b l))))
    (3 (zero-level-p (level-b l)))
    (t nil)))

(defun expr-head-args (e)
  (let ((n 0))
    (declare (fixnum n))
    (loop while (app-p e) do (incf n) (setf e (app-fn e)))
    (values e n)))

(defun const-decl-type (h)
  (let ((c (find-const (vconst-name h)))) (and c (cinfo-type c))))

(defun statically-not-proof (v)
  "True when V's type is syntactically a sort or a type family into a
nonzero sort, so V is not a proof."
  (let ((k (vkind v)))
    (cond ((or (= k +sort+) (= k +pi+) (= k +nat+) (= k +str+)) t)
          ((>= k +const+)
           (let ((h (head-of v)))
             (cond ((= (vkind h) +const+)
                    (let* ((dty (const-decl-type h))
                           (ty (and dty (strip-pis dty (nargs v)))))
                      (cond ((null ty) nil)
                            ((sort-p ty) t)
                            (t (multiple-value-bind (hd n) (expr-head-args ty)
                                 (and (const-p hd)
                                      (let* ((c (find-const (const-name hd)))
                                             (s (and c (strip-pis (cinfo-type c) n))))
                                        (and s (sort-p s) (positive-level-p (sort-level s))))))))))
                   ((and (= (vkind h) +local+) (= k +local+))
                    (let ((ty (vlocal-type h)))
                      (cond ((= (vkind ty) +sort+) t)
                            ((let ((th (head-of ty)))
                               (and (= (vkind th) +const+)
                                    (let* ((dty (const-decl-type th))
                                           (s (and dty (strip-pis dty (nargs ty)))))
                                      (and s (sort-p s) (positive-level-p (sort-level s)))))))
                            (t nil))))
                   (t nil))))
          (t nil))))

(defun proof-irrel (a b)
  "(VALUES DECIDED RESULT)"
  (let ((ta (vtype a)))
    (if (is-prop ta)
        (values t (def-eq ta (vtype b)))
        (values nil nil))))

;;; ------------------------------------------------------------------
;;; Argument probes

(defun relevant-args (v count)
  "A simple-vector of COUNT booleans: whether argument I of V's head can
matter.  An argument the definition's body never reads, or whose type is
a proposition, cannot."
  (declare (fixnum count))
  (let ((h (head-of v)))
    (if (/= (vkind h) +const+)
        nil
        (let* ((n (vconst-name h)) (key (hash2 (name-hash n) count)))
          (or (arg-masks-get **arg-masks** key n count)
              (arg-masks-put **arg-masks** key n count (compute-relevant n count)))))))

(defun prop-type-p (e doms)
  (if (pi-p e)
      (prop-type-p (binder-body e) (cons (binder-dom e) doms))
      (multiple-value-bind (hd n) (expr-head-args e)
        (let ((ty (cond ((const-p hd) (let ((c (find-const (const-name hd)))) (and c (cinfo-type c))))
                        ((bvar-p hd) (nth (bvar-idx hd) doms))
                        (t nil))))
          (and ty (let ((s (strip-pis ty n))) (and s (sort-p s) (zero-level-p (sort-level s)))))))))

(defun compute-relevant (n count)
  (declare (fixnum count))
  (let ((mask (make-array count :initial-element t))
        (c (find-const n)))
    (when (and c (member (cinfo-kind c) '(:def :thm)))
      (let ((body (cinfo-value c)) (consumed 0))
        (declare (fixnum consumed))
        (loop while (and (< consumed count) (lam-p body))
              do (setf body (binder-body body)) (incf consumed))
        (let ((s (support body)))
          (unless (eq s :wide)
            (fill mask nil :end consumed)
            (dolist (j (support-list s))
              (let ((i (- consumed (the fixnum j) 1)))
                (when (>= i 0) (setf (svref mask i) t))))))))
    (when c
      (let ((ty (cinfo-type c)) (doms '()))
        (dotimes (i count)
          (unless (pi-p ty) (return))
          (when (and (svref mask i) (prop-type-p (binder-dom ty) doms))
            (setf (svref mask i) nil))
          (push (binder-dom ty) doms)
          (setf ty (binder-body ty)))))
    mask))

(defun args-eq (a b)
  (let ((xs (args-of a)) (ys (args-of b)))
    (and (= (length xs) (length ys))
         (let ((rel (relevant-args a (length xs))))
           (dotimes (i (length xs) t)
             (when (and (or (null rel) (svref rel i))
                        (not (def-eq (svref xs i) (svref ys i))))
               (return nil)))))))

(defun fail-key (a b) (hash2 (vid a) (vid b)))

(defun probe-args (a b &optional (budget +probe-budget+))
  "Whether the arguments of A and B, same-head applications, are equal,
within BUDGET steps."
  (cond ((fails-get **fails** (fail-key a b) a b) nil)
        (**probing** (args-eq a b))
        (t (stat :probe)
           (let* ((depth **depth**)
                  (r (with-budget (budget) (args-eq a b))))
             (setf **depth** depth)
             (let ((equal (and r (not (eq r :exhausted)))))
               (unless equal
                 (stat :probe-fail)
                 (fails-put **fails** (fail-key a b) a b t)
                 (fails-put **fails** (fail-key b a) b a t))
               equal)))))

(defun probe-budget (hint)
  (if (typep hint 'fixnum) +probe-budget+ +cheap-probe-budget+))

;;; ------------------------------------------------------------------
;;; Lazy delta

(defun unfold-order (ht hs)
  "<0: unfold the first, >0: the second, 0: both."
  (cond ((and (typep ht 'fixnum) (typep hs 'fixnum))
         (cond ((= ht hs) 0) ((> ht hs) -1) (t 1)))
        ((eq ht hs) 0)
        ((or (eq ht :opaque) (eq hs :abbrev)) 1)
        (t -1)))

(defun nat-zero-value-p (v)
  (let ((k (vkind v)))
    (or (and (= k +nat+) (eql (vnat-n v) 0))
        (and (= k +const+) (eq (vconst-name v) *n-nat-zero*)))))

(defun nat-pred (v)
  (let ((k (vkind v)))
    (cond ((and (= k +nat+) (not (eql (vnat-n v) 0))) (mk-nat (generic-arithmetic (1- (vnat-n v)))))
          ((and (= k +app+) (= (length (vapp-args v)) 1)
                (let ((h (vapp-head v))) (and (= (vkind h) +const+) (eq (vconst-name h) *n-nat-succ*))))
           (svref (vapp-args v) 0))
          (t nil))))

(defun offset (a b)
  (if (and (nat-zero-value-p a) (nat-zero-value-p b))
      (values t t)
      (let ((x (nat-pred a)))
        (if x
            (let ((y (nat-pred b)))
              (if y (values t (def-eq x y)) (values nil nil)))
            (values nil nil)))))

(defun unfold-core (v)
  (let ((u (unfold v)))
    (unless u (kfail "internal: delta hint without unfolding"))
    (whnf-core u)))

(defun same-const-app-p (a b)
  "A and B apply the same constant at equivalent levels to equally many
arguments (at least one)."
  (and (= (vkind a) +app+) (= (vkind b) +app+)
       (let ((ha (vapp-head a)) (hb (vapp-head b)))
         (and (= (vkind ha) +const+) (= (vkind hb) +const+)
              (eq (vconst-name ha) (vconst-name hb))
              (= (length (vapp-args a)) (length (vapp-args b)))
              (levels-equiv* (vconst-levels ha) (vconst-levels hb))))))

(defun levels-equiv* (a b)
  (loop (cond ((null a) (return (null b)))
              ((null b) (return nil))
              ((not (let ((x (pop a)) (y (pop b))) (or (eq x y) (level-equiv x y)))) (return nil)))))

(defun met-past (a b past)
  (loop for (right . p) in past
        for cur = (if right a b)
        thereis (and (same-const-app-p cur p) (probe-args cur p))))

(defun lazy-delta (a b)
  "(VALUES DECIDED RESULT A B): a decision, or the two sides where no
unfolding applies."
  (let ((past '()) (npast 0))
    (declare (fixnum npast))
    (flet ((remember (right v hint)
             (when (and (< npast +past+) (typep hint 'fixnum) (= (vkind v) +app+)
                        (= (vkind (vapp-head v)) +const+))
               (push (cons right v) past)
               (incf npast))))
      (loop
        (multiple-value-bind (d r) (offset a b)
          (when d (return (values t r))))
        (unless (or (vopen a) (vopen b))
          (let ((av (reduce-nat a)))
            (when av (return (values t (def-eq-core av b)))))
          (let ((bv (reduce-nat b)))
            (when bv (return (values t (def-eq-core a bv))))))
        (let ((ha (delta-hint a)) (hb (delta-hint b)))
          (when (and past (met-past a b past)) (return (values t t)))
          (cond ((and (null ha) (null hb)) (return (values nil nil a b)))
                ((null hb) (setf a (unfold-core a)))
                ((null ha) (setf b (unfold-core b)))
                (t (let ((o (unfold-order ha hb)))
                     (declare (fixnum o))
                     (cond ((< o 0) (remember nil a ha) (setf a (unfold-core a)))
                           ((> o 0) (remember t b hb) (setf b (unfold-core b)))
                           (t (when (and (typep ha 'fixnum) (same-const-app-p a b) (probe-args a b))
                                (return (values t t)))
                              (setf a (unfold-core a) b (unfold-core b))))))))
        (multiple-value-bind (d r) (quick a b)
          (when d (return (values t r))))))))

;;; ------------------------------------------------------------------
;;; The core

(defun heads-eq (a b)
  (let ((k (vkind a)))
    (and (= k (vkind b))
         (cond ((= k +local+) (eq a b))
               ((= k +const+) (and (eq (vconst-name a) (vconst-name b))
                                   (levels-equiv* (vconst-levels a) (vconst-levels b))))
               ((= k +proj+) (and (eq (vproj-sname a) (vproj-sname b))
                                  (= (vproj-idx a) (vproj-idx b))
                                  (def-eq (vproj-struct a) (vproj-struct b))))
               (t nil)))))

(defun def-eq-app (a b)
  (and (= (vkind a) +app+) (= (vkind b) +app+)
       (= (length (vapp-args a)) (length (vapp-args b)))
       (heads-eq (vapp-head a) (vapp-head b))
       (if (= (vkind (vapp-head a)) +const+)
           (args-eq a b)
           (every #'def-eq (vapp-args a) (vapp-args b)))))

(defun eta (a b)
  (and (= (vkind a) +lam+) (/= (vkind b) +lam+)
       (let ((st (whnf (vtype b))))
         (and (= (vkind st) +pi+)
              (let ((d (vpi-dom st)) (td (force (vlam-dom a))))
                (and (or (eq td d) (def-eq td d))
                     (restoring-depth
                       (let ((x (binder-local d)))
                         (def-eq (inst (vlam-env a) (vlam-sub a) (vlam-body a) (vlam-typed a) x)
                                 (apply1 b x))))))))))

(defun eta-struct (a b)
  (let ((ci (ctor-info (head-of b))))
    (and ci
         (= (nargs b) (fx+ (cinfo-nparams ci) (cinfo-nfields ci)))
         (is-structure-like (cinfo-induct ci))
         (def-eq (vtype a) (vtype b))
         (let ((args (args-of b)) (np (cinfo-nparams ci)))
           (dotimes (i (cinfo-nfields ci) t)
             (unless (def-eq (do-proj (cinfo-induct ci) i a) (svref args (fx+ np i)))
               (return nil)))))))

(defun string-expand (a b)
  (flet ((of-list-p (v) (let ((h (head-of v)))
                          (and (= (vkind h) +const+) (eq (vconst-name h) *n-string-oflist*)))))
    (cond ((and (= (vkind a) +str+) (of-list-p b)) (values t (def-eq-core (str-to-ctor a) b)))
          ((and (= (vkind b) +str+) (of-list-p a)) (values t (def-eq-core a (str-to-ctor b))))
          (t (values nil nil)))))

(defun partial-p (v)
  "A constructor of a structure, or a recursor with eta or K, short of
arguments."
  (let ((h (head-of v)))
    (and (= (vkind h) +const+)
         (let ((c (find-const (vconst-name h))))
           (and c
                (case (cinfo-kind c)
                  (:ctor (and (< (nargs v) (fx+ (cinfo-nparams c) (cinfo-nfields c)))
                              (is-structure-like (cinfo-induct c))))
                  (:rec (and (<= (nargs v) (fx+ (cinfo-nparams c) (cinfo-nmotives c)
                                                (cinfo-nminors c) (cinfo-nindices c)))
                             (or (cinfo-k c)
                                 (let ((i (rec-induct c))) (and i (is-structure-like i))))))))))))

(defun eta-partial (a b)
  (and (or (partial-p a) (partial-p b))
       (let ((ta (whnf (vtype a))))
         (and (= (vkind ta) +pi+)
              (let ((tb (whnf (vtype b))))
                (and (= (vkind tb) +pi+)
                     (let ((d (vpi-dom ta)) (e (vpi-dom tb)))
                       (and (or (eq d e) (def-eq d e))
                            (restoring-depth
                              (let ((x (binder-local d)))
                                (def-eq (apply1 a x) (apply1 b x))))))))))))

(defun unit-valued (v)
  "Values of a Pi into a unit-like type, or of a structure whose fields are
all proofs or unit-like, are all equal."
  (let ((ty (whnf (vtype v))))
    (cond ((= (vkind ty) +pi+)
           (restoring-depth
             (let ((x (binder-local (vpi-dom ty))))
               (unit-valued (apply1 v x)))))
          ((>= (vkind ty) +const+)
           (let ((h (head-of ty)))
             (and (= (vkind h) +const+)
                  (let ((ctor (structure-ctor (vconst-name h))))
                    (and ctor
                         (dotimes (i (cinfo-nfields ctor) t)
                           (let ((p (do-proj (vconst-name h) i v)))
                             (unless (or (is-prop (vtype p)) (unit-valued p))
                               (return nil)))))))))
          (t nil))))

(defun unit-like (a b)
  (and (unit-valued a)
       (def-eq-core (vtype a) (vtype b))))

(defun def-eq-core (a b)
  (multiple-value-bind (d r) (quick a b)
    (if d r (def-eq-reduce a b))))

(defun def-eq-reduce (a b)
  "DEF-EQ-CORE past QUICK."
  ;; Bool.true on the right: compare by evaluating the left.
  (when (and (not (vopen a))
             (= (vkind b) +const+) (eq (vconst-name b) *n-bool-true*)
             (let ((w (whnf a))) (and (= (vkind w) +const+) (eq (vconst-name w) *n-bool-true*))))
    (return-from def-eq-reduce t))
  (when (and (same-const-app-p a b)
             (let ((h (delta-hint a))) (and h (probe-args a b (probe-budget h)))))
    (return-from def-eq-reduce t))
  (unless (statically-not-proof a)
    (multiple-value-bind (d r) (proof-irrel a b)
      (when d (return-from def-eq-reduce r))))
  (let ((an (whnf-core a)) (bn (whnf-core b)))
    (when (or (not (eq an a)) (not (eq bn b)))
      (multiple-value-bind (d r) (quick an bn)
        (when d (return-from def-eq-reduce r))))
    (multiple-value-bind (d r an1 bn1) (lazy-delta an bn)
      (when d (return-from def-eq-reduce r))
      (setf an an1 bn bn1))
    (let ((ka (vkind an)) (kb (vkind bn)))
      (when (and (= ka +const+) (= kb +const+)
                 (eq (vconst-name an) (vconst-name bn))
                 (levels-equiv* (vconst-levels an) (vconst-levels bn)))
        (return-from def-eq-reduce t))
      (when (and (= ka +proj+) (= kb +proj+)
                 (eq (vproj-sname an) (vproj-sname bn)) (= (vproj-idx an) (vproj-idx bn))
                 (def-eq (vproj-struct an) (vproj-struct bn)))
        (return-from def-eq-reduce t)))
    ;; LAZY-DELTA only returns its WHNF-CORE inputs or UNFOLD-CORE results,
    ;; so both sides are already core-normal here.
    (when (or (def-eq-app an bn) (eta an bn) (eta bn an)
              (eta-struct an bn) (eta-struct bn an) (eta-partial an bn))
      (return-from def-eq-reduce t))
    (multiple-value-bind (d r) (string-expand an bn)
      (when d (return-from def-eq-reduce r)))
    (unit-like an bn)))
