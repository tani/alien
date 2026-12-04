(in-package #:clean-nbe)
(declaim (optimize (speed 3) (safety 0) (debug 0) (space 0) (compilation-speed 0)))

;;; Evaluation of syntax into values.

;;; ------------------------------------------------------------------
;;; Supports: the loose bound variables a term reads.  A support is a
;;; fixnum mask when every loose variable of the term is below
;;; +MASK-BITS+, else a sorted simple-vector of indices, or :WIDE when it
;;; would hold more than +EXACT+ of them.  Supports are kept in the
;;; term's CHECKED-TYPE slot, which the inductive checker leaves alone
;;; while *SHARED-INPUT-P* holds.

(defconstant +mask-bits+ 60)
(defconstant +exact+ 256)

(declaim (ftype (function (expr) t) store-support))

(declaim (inline support))
(defun support (e)
  (if (= 0 (expr-bvr e))
      0
      (or (expr-checked-type e) (store-support e))))

(defun support-list (s)
  "The indices of support S, increasing."
  (if (typep s 'fixnum)
      (loop for i of-type fixnum from 0 below +mask-bits+ when (logbitp i s) collect i)
      (coerce (the simple-vector s) 'list)))

(defun support-from-list (indices bvr)
  "The support for the increasing INDICES of a term whose bound variable
range is BVR."
  (declare (fixnum bvr))
  (cond ((<= bvr +mask-bits+)
         (let ((m 0))
           (declare (fixnum m))
           (dolist (i indices m) (setf m (logior m (ash 1 (the (integer 0 #.(1- +mask-bits+)) i)))))))
        ((> (length indices) +exact+) :wide)
        (t (coerce indices 'simple-vector))))

(defun merge-indices (a b)
  (let ((out '()))
    (loop (cond ((null a) (return (nreconc out b)))
                ((null b) (return (nreconc out a)))
                ((< (the fixnum (car a)) (the fixnum (car b))) (push (pop a) out))
                ((> (the fixnum (car a)) (the fixnum (car b))) (push (pop b) out))
                (t (push (pop a) out) (pop b))))))

(defun compute-support (e)
  (declare (type expr e))
  (let ((bvr (expr-bvr e)))
    (if (<= bvr +mask-bits+)
        ;; Fast path: every child's support below a binder may still be wide
        ;; (range BVR + 1), so binders go through SHIFTED.  A child's support
        ;; is :WIDE when a term below it reads too many variables; it then
        ;; stands for every index below the child's range.
        (flet ((mask (x)
                 (let ((s (support x)))
                   (the fixnum
                        (cond ((typep s 'fixnum) s)
                              ((eq s :wide) (1- (ash 1 (the (integer 0 #.+mask-bits+) (expr-bvr x)))))
                              (t (support-from-list (support-list s) +mask-bits+))))))
               (shifted (x)
                 (let ((s (support x)))
                   (cond
                     ((typep s 'fixnum) (ash s -1))
                     ((eq s :wide) (1- (ash 1 (1- (the (integer 1 #.(1+ +mask-bits+)) (expr-bvr x))))))
                     (t
                       (let ((m 0))
                         (declare (fixnum m))
                         (dolist (i (support-list s) m)
                           (when (< 0 (the fixnum i) (1+ +mask-bits+))
                             (setf m (logior m (ash 1 (1- (the fixnum i)))))))))))))
          (expr-case e
            (app (logior (mask (app-fn e)) (mask (app-arg e))))
            (bvar (ash 1 (the (integer 0 #.(1- +mask-bits+)) (bvar-idx e))))
            (binder (logior (mask (binder-dom e)) (shifted (binder-body e))))
            (let-e (logior (mask (let-e-type e)) (mask (let-e-val e)) (shifted (let-e-body e))))
            (proj (mask (proj-struct e)))
            (t 0)))
        (flet ((sl (x) (let ((s (support x))) (if (eq s :wide) (return-from compute-support :wide) (support-list s))))
               (under (l) (loop for i in l when (> (the fixnum i) 0) collect (1- (the fixnum i)))))
          (support-from-list
           (typecase e
             (bvar (list (bvar-idx e)))
             (app (merge-indices (sl (app-fn e)) (sl (app-arg e))))
             (binder (merge-indices (sl (binder-dom e)) (under (sl (binder-body e)))))
             (let-e (merge-indices (merge-indices (sl (let-e-type e)) (sl (let-e-val e)))
                                   (under (sl (let-e-body e)))))
             (proj (sl (proj-struct e)))
             (t '()))
           bvr)))))

(defun permanent-copy (v)
  "A copy of the vector V that lives as long as the imported terms: in the
import arena, which the collector does not trace (so a heap object that
only a term points to would be collected), or in the heap without one."
  (let ((imp clean::*import-arena*))
    (if (typep imp 'sb-vm:arena)
        ;; SBCL switches between an arena and the heap only.
        (let ((cur (sb-vm::thread-current-arena)))
          (sb-vm:unuse-arena)
          (sb-vm:switch-to-arena imp)
          (unwind-protect (copy-seq v)
            (sb-vm:unuse-arena)
            (when (sb-vm::arena-p cur) (sb-vm:switch-to-arena cur))))
        (sb-vm:without-arena (copy-seq v)))))

(defun store-support (e)
  (let ((s (compute-support e)))
    ;; The term outlives a worker arena, so a wide support is copied.
    (setf (expr-checked-type e) (if (simple-vector-p s) (permanent-copy s) s))))

(declaim (inline uses-arg))
(defun uses-arg (body)
  "Whether BODY reads the variable its binder binds (true when unsure)."
  (and (/= 0 (expr-bvr body))
       (let ((s (support body)))
         (cond ((typep s 'fixnum) (logbitp 0 s))
               ((eq s :wide) t)
               (t (eql 0 (svref s 0)))))))

;;; ------------------------------------------------------------------
;;; Trimming: a closure keeps only the slots its term reads, so closures
;;; that differ only in unused captures are one value.

(defconstant +shallow+ 8)
(defconstant +wide-floor+ 128)
(defconstant +sparse+ 4)

(defun trim-mask (env mask)
  (declare (type env env) (fixnum mask))
  (let ((n (integer-length mask)) (len (logcount mask)))
    (declare (fixnum n len))
    (when (and (= len n) (= (env-size env) n) (<= (env-depth env) +shallow+))
      (return-from trim-mask env))
    (let* ((h (hash2 (env-id env) mask)) (cache **prune-cache**))
      (or (prune-cache-get cache h env mask)
          ;; One walk down the run, then the frame below it, hashing as
          ;; MK-FRAME does; OB gathers the OPEN bits.
          (let* ((buf **trim-buf**) (dummy **dummy**) (db (val-bits dummy)) (ob 0)
                 (e env) (j 0) (k (hk)) (acc n) (mm mask))
            ;; MM is MASK shifted right by J.
            (declare (fixnum j) (type env e) (type (unsigned-byte 64) k acc)
                     (type (and fixnum unsigned-byte) db ob mm))
            (stat :prune-miss)
            (loop while (and (< j n) (/= 0 (env-depth e)))
                  do (if (oddp mm)
                         (let* ((v (enode-head (truly-the enode e))) (b (val-bits v)))
                           (raw-set buf j v)
                           (setf acc (hfold-k acc b k) ob (logior ob b)))
                         (progn (raw-set buf j dummy)
                                (setf acc (hfold-k acc db k))))
                     (setf e (enode-tail (truly-the enode e)) mm (ash mm -1))
                     (incf j))
            (when (< j n)
              (let ((vals (eframe-vals (truly-the eframe e))) (j0 j))
                (declare (fixnum j0))
                (loop while (< j n)
                      do (if (oddp mm)
                             (let ((i (- j j0)))
                               (declare (fixnum i))
                               (let* ((v (if (< i (length vals)) (svref vals i) (unbound-bvar j)))
                                      (b (val-bits (truly-the val v))))
                                 (raw-set buf j v)
                                 (setf acc (hfold-k acc b k) ob (logior ob b))))
                             (progn (raw-set buf j dummy)
                                    (setf acc (hfold-k acc db k))))
                         (setf mm (ash mm -1))
                         (incf j))))
            (prune-cache-put cache h env mask
                             (mk-frame-hashed buf n (logbitp 0 ob) (hfin acc))))))))

(defun trim-wide (env idx)
  (declare (type env env) (simple-vector idx))
  (let* ((len (length idx)) (n (1+ (the fixnum (svref idx (1- len))))))
    (declare (fixnum len n))
    (when (or (and (>= n +wide-floor+) (> n (* +sparse+ len)))
              (and (= len n) (= (env-size env) n) (<= (env-depth env) +shallow+)))
      (return-from trim-wide env))
    (let ((buf (make-array n :initial-element **dummy**)) (open nil))
      (loop for j across idx
            do (let ((v (env-get env j)))
                 (raw-set buf j v)
                 (when (vopen v) (setf open t))))
      (mk-frame buf n open))))

(defun trim (env e)
  (stat :trim)
  (let ((s (support e)))
    (cond ((eql s 0) **empty-env**)
          ((typep s 'fixnum) (trim-mask env s))
          ((eq s :wide) env)
          (t (trim-wide env s)))))

;;; ------------------------------------------------------------------
;;; Evaluation

(declaim (ftype (function (env sub expr) val) ev ev-compound ev-miss)
         (ftype (function (t simple-vector fixnum fixnum) val) apply-args)
         (ftype (function (env sub expr t) val) infer))

(declaim (inline ev))
(defun ev (env sub e)
  (if (bvar-p e)
      (env-get env (bvar-idx e))
      (ev-compound env sub e)))

(defmacro do-support ((j s) &body body)
  "Run BODY with J bound to each index of the support S (not :WIDE), increasing."
  (let ((m (gensym)) (ss (gensym)))
    `(let ((,ss ,s))
       (if (typep ,ss 'fixnum)
           (let ((,m ,ss))
             (declare (type (unsigned-byte #.+mask-bits+) ,m))
             (loop while (/= ,m 0)
                   do (let ((,j (1- (integer-length (logand ,m (- ,m))))))
                        (declare (fixnum ,j))
                        (setf ,m (logand ,m (1- ,m)))
                        ,@body)))
           (loop for ,j of-type fixnum across (the simple-vector ,ss) do (progn ,@body))))))

(declaim (inline env-seek))
(defun env-seek (e at j)
  "The value at index J of environment E, whose slot 0 is index AT, and a
cursor (environment and its index) to continue from."
  (declare (fixnum at j))
  (loop
    (let ((d (env-depth (truly-the env e))) (k (- j at)))
      (declare (fixnum d k))
      (cond ((< k d)
             (loop repeat k do (setf e (enode-tail (truly-the enode e))))
             (return (values (enode-head (truly-the enode e)) e j)))
            ((/= d 0) (setf e (enode-base (truly-the enode e)) at (+ at d)))
            (t (let ((vals (eframe-vals (truly-the eframe e))))
                 (return (values (if (< k (length vals)) (svref vals k) nil) e at))))))))

(defun agree (a b s)
  "Whether environments A and B hold the same value at every index of S.
Past a suffix they share, every later index agrees once the last is in range."
  (declare (type env a b))
  (when (eq s :wide) (return-from agree nil))
  ;; Every index in both runs: walk them in step.  A node is at its run's
  ;; depth minus the steps taken, so the walk never leaves the runs.
  (when (typep s 'fixnum)
    (let ((m s) (max (1- (integer-length s))))
      (declare (type (unsigned-byte #.+mask-bits+) m) (fixnum max))
      (when (and (< max (env-depth a)) (< max (env-depth b)))
        (loop
          (when (eq a b) (return-from agree t))
          (when (and (oddp m)
                     (not (eq (enode-head (truly-the enode a)) (enode-head (truly-the enode b)))))
            (return-from agree nil))
          (setf m (ash m -1))
          (when (= m 0) (return-from agree t))
          (setf a (enode-tail (truly-the enode a)) b (enode-tail (truly-the enode b)))))))
  (let ((ia 0) (ib 0)
        (max (if (typep s 'fixnum) (1- (integer-length s)) (svref s (1- (length s))))))
    (declare (fixnum ia ib max))
    (do-support (j s)
      (when (and (= ia ib) (eq a b)) (return-from agree (< (- max ia) (env-size a))))
      (multiple-value-bind (x a1 ia1) (env-seek a ia j)
        (multiple-value-bind (y b1 ib1) (env-seek b ib j)
          (unless (and x (eq x y)) (return-from agree nil))
          (setf a a1 ia ia1 b b1 ib ib1))))
    t))

;;; The open evaluation memo and the projection memo are read and written
;;; through a SAP to the entry: one load or store per word.  Both vectors
;;; are in the tables' arena (see NBE-RESET), where nothing moves.
(defmacro entry-sap (vec b)
  "A SAP to word B of the simple-vector VEC, which must not move."
  `(sb-sys:int-sap (logand (+ (sb-kernel:get-lisp-obj-address ,vec)
                              ,(- (* sb-vm:vector-data-offset sb-vm:n-word-bytes) sb-vm:other-pointer-lowtag)
                              (the fixnum (* ,b sb-vm:n-word-bytes)))
                           #xFFFFFFFFFFFFFFFF)))
(defmacro sap-eq (sap k obj)
  `(= (sb-sys:sap-ref-word ,sap ,(* k sb-vm:n-word-bytes)) (sb-kernel:get-lisp-obj-address ,obj)))
(defmacro sap-obj (sap k)
  `(sb-kernel:%make-lisp-obj (sb-sys:sap-ref-word ,sap ,(* k sb-vm:n-word-bytes))))
(defmacro sap-put (sap k obj)
  `(setf (sb-sys:sap-ref-word ,sap ,(* k sb-vm:n-word-bytes)) (sb-kernel:get-lisp-obj-address ,obj)))

;; EVAL-OPEN is a DEFINE-LOSSY table of 2^20 entries [expr sub env value].
(defmacro eval-open-sap (h) `(entry-sap **eval-open** (* 4 (logand ,h (1- (ash 1 20))))))

(defmacro eval-open-store (h e sub env v)
  "Store V for (E SUB ENV) in the open evaluation memo; V's value.  All are variables."
  `(let ((%s (eval-open-sap ,h)))
     (sap-put %s 0 ,e) (sap-put %s 1 ,sub) (sap-put %s 2 ,env) (sap-put %s 3 ,v)
     ,v))

(declaim (ftype (function (env sub expr (and fixnum unsigned-byte)) val) ev-open-miss))
(defun ev-closed-miss (sub e h)
  (declare (type (and fixnum unsigned-byte) h))
  (stat :ev-closed-miss)
  (eval-closed-put **eval-closed** h e sub (ev-miss **empty-env** sub e)))

(defmacro sub-prefix (sub &optional k)
  "The closed memo hash prefix for SUB, using multiplier K when supplied."
  (if k `(hfold-k 0 (sub-id ,sub) ,k) `(hfold 0 (sub-id ,sub))))

(defmacro env-prefix (cp env &optional k)
  "The open memo hash prefix extending CP with ENV."
  (if k `(hfold-k ,cp (env-id ,env) ,k) `(hfold ,cp (env-id ,env))))

(defmacro ev-memo (env sub e cp op &optional k)
  "EV of the non-variable term E, with its memo probe inline.  CP and OP are
(SUB-PREFIX SUB) and (ENV-PREFIX CP ENV), evaluated only when needed.  The
closed hash is HASH2(SUB-ID,EXPR-HASH), and the open hash extends that prefix
with ENV-ID before EXPR-HASH, exactly HASH3(SUB-ID,ENV-ID,EXPR-HASH)."
  `(if (= 0 (expr-bvr ,e))
       (let ((%h ,(if k `(hfin (hfold-k ,cp (expr-hash ,e) ,k))
                      `(hfin (hfold ,cp (expr-hash ,e))))))
         (stat :ev-closed)
         (or (eval-closed-get **eval-closed** %h ,e ,sub) (ev-closed-miss ,sub ,e %h)))
       (let ((%h ,(if k `(hfin (hfold-k ,op (expr-hash ,e) ,k))
                      `(hfin (hfold ,op (expr-hash ,e))))))
         (stat :ev-open)
         (or (eval-open-get **eval-open** %h ,e ,sub ,env)
             (progn (stat :ev-open-miss) (ev-open-miss ,env ,sub ,e %h))))))

(defmacro ev-inline (env sub e cp op &optional k)
  "EV with the memo probe inline.  ENV, SUB and E are variables."
  `(if (bvar-p ,e) (env-get ,env (bvar-idx ,e)) (ev-memo ,env ,sub ,e ,cp ,op ,k)))

(defun ev-compound (env sub e)
  (with-hk (%k)
    (let ((cp (sub-prefix sub %k)))
      (ev-memo env sub e cp (env-prefix cp env %k) %k))))

(declaim (ftype (function (env sub app) val) ev-app) (inline ev-app))
(defun ev-app (env sub e)
  (declare (type app e))
  (let ((n 1) (f (app-fn e)))
    (declare (fixnum n))
    (loop while (app-p f) do (incf n) (setf f (app-fn (truly-the app f))))
    (with-args (stk base end n)
      (with-hk (%hk)
        (let* ((x e) (i end) (cp (sub-prefix sub %hk)) (op (env-prefix cp env %hk)))
          (declare (fixnum i))
          ;; Arguments are evaluated last to first, as the spine is walked.
          (loop (let ((a (app-arg (truly-the app x))))
                  ;; The value first: STK and I need not survive a miss's call.
                  (let ((v (ev-inline env sub a cp op %hk)))
                    (decf i)
                    (raw-set stk i v))
                  (setf x (app-fn (truly-the app x)))
                  (when (eq x f) (return))))
          ;; X is the head now.  A neutral head takes the arguments at once.
          (let* ((fv (ev-inline env sub x cp op %hk)) (vk (vkind fv)))
            (cond ((= vk +app+)
                   (mk-app (vapp-head (truly-the vapp fv)) (vapp-args (truly-the vapp fv)) stk base end))
                  ((>= vk +const+) (mk-app fv #() stk base end))
                  (t (apply-args fv stk base end)))))))))

(defun ev-open-miss (env sub e h)
  "Evaluate the open term E on a memo miss.  An application evaluated last in
an environment that agrees with ENV on every slot E reads has the same value."
  (declare (type (and fixnum unsigned-byte) h))
  (if (app-p e)
      (let* ((vec **eval-proj**)
             (b (* 4 (logand (hash2 (expr-hash e) (sub-id sub)) (1- (ash 1 +eval-proj-bits+))))))
        (declare (fixnum b))
        (stat :eproj)
        (if (and (eq (svref vec b) e) (eq (svref vec (+ b 1)) sub)
                 (agree (svref vec (+ b 2)) env (support e)))
            (let ((v (svref vec (+ b 3))))
              (stat :eproj-hit)
              (eval-open-store h e sub env v))
            (let ((v (progn (tick) (ev-app env sub e))))
              ;; The evaluation moved nothing: VEC is in the arena.
              (let ((s (entry-sap vec b)))
                (sap-put s 0 e) (sap-put s 1 sub) (sap-put s 2 env) (sap-put s 3 v))
              (eval-open-store h e sub env v))))
      (let ((v (ev-miss env sub e)))
        (eval-open-store h e sub env v))))

(defun ev-miss (env sub e)
  (declare (notinline ev-app))
  (tick)
  (expr-case e
    (app (ev-app env sub e))
    (lam (let ((env (trim env e)))
           (mk-lam (mk-lazy env sub (binder-dom e)) env sub (binder-body e) nil)))
    (pi (let* ((env (trim env e)) (d (ev env sub (binder-dom e))))
          (mk-pi d env sub (binder-body e) nil)))
    (const (konst (const-name e) (subst-levels (const-levels e) sub)))
    (sort (mk-sort (subst-level (sort-level e) sub)))
    (proj (do-proj (proj-sname e) (proj-idx e) (ev env sub (proj-struct e))))
    (let-e (let ((v (ev env sub (let-e-val e))))
             (ev (env-push env v) sub (let-e-body e))))
    (natlit (mk-nat (natlit-val e)))
    (strlit (mk-str (strlit-val e)))
    (bvar (env-get env (bvar-idx e)))
    (t (kfail "unexpected term in a declaration"))))

(defun do-proj (sname idx s)
  "Field IDX of S, a value of structure SNAME."
  (declare (fixnum idx) (type val s))
  (let ((h (head-of s)))
    (when (= (vkind h) +const+)
      (let ((c (find-const (vconst-name h))))
        (when (and c (eq (cinfo-kind c) :ctor))
          (let ((i (fx+ (cinfo-nparams c) idx)) (args (args-of s)))
            (when (< i (length args)) (return-from do-proj (svref args i))))))))
  (mk-proj-head sname idx s))

(defun force (l)
  (declare (type lazy l))
  (or (lazy-val l)
      (setf (lazy-val l) (let ((env (lazy-env l)) (sub (lazy-sub l)) (e (lazy-expr l)))
                           (ev-inline env sub e (sub-prefix sub) (env-prefix (sub-prefix sub) env))))))

(defun inst (env sub body typed x)
  "The body of a closure at X."
  (let ((env (env-push env x)))
    (if typed (infer env sub body :only) (ev-inline env sub body (sub-prefix sub) (env-prefix (sub-prefix sub) env)))))

(declaim (inline inst-pi))
(defun inst-pi (p x)
  (declare (type vpi p))
  (inst (vpi-env p) (vpi-sub p) (vpi-body p) (vpi-typed p) x))

(defun apply-args (f args start end)
  "F applied to ARGS[START, END)."
  (declare (simple-vector args) (fixnum start end))
  (let ((i start))
    (declare (fixnum i))
    (loop
      (when (>= i end) (return f))
      (let ((k (vkind f)))
        (cond ((= k +lam+)
               (let ((l (truly-the vlam f)))
                 (if (vlam-typed l)
                     (setf f (inst (vlam-env l) (vlam-sub l) (vlam-body l) t (svref args i))
                           i (1+ i))
                     ;; Bind nested lambdas at once; evaluate only the innermost body.
                     (let ((env (env-push (vlam-env l) (svref args i))) (body (vlam-body l)))
                       (incf i)
                       (loop while (and (< i end) (lam-p body))
                             do (setf env (env-push env (svref args i))
                                      body (binder-body (truly-the lam body)))
                                (incf i))
                       (setf f (let ((sub (vlam-sub l)))
                                  (ev-inline env sub body (sub-prefix sub) (env-prefix (sub-prefix sub) env))))))))
              ((= k +app+)
               (return (mk-app (vapp-head (truly-the vapp f)) (vapp-args (truly-the vapp f)) args i end)))
              ((>= k +const+) (return (mk-app f #() args i end)))
              (t (kfail "function expected")))))))

(defun apply1 (f x)
  (with-args (stk base end 1)
    (raw-set stk base x)
    (apply-args f stk base end)))

(defun apply-vec (f args)
  (declare (simple-vector args))
  (apply-args f args 0 (length args)))

(defun const-type (h)
  "The type of the constant H (a VCONST)."
  (declare (type vconst h))
  (or (val-ty h)
      (let ((c (find-const (vconst-name h))))
        (unless c (kfail "unknown constant '~A'" (name-to-string (vconst-name h))))
        (unless (= (length (vconst-levels h)) (length (cinfo-lparams c)))
          (kfail "incorrect number of universe levels for ~A" (name-to-string (vconst-name h))))
        (setf (val-ty h) (ev **empty-env** (mk-sub (cinfo-lparams c) (vconst-levels h))
                             (cinfo-type c))))))
