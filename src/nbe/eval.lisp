(defpackage #:alien/src/nbe/eval
  (:use #:common-lisp)
  (:import-from #:alien/src/shared/package #:*import-arena* #:fx+ #:kfail)
  (:import-from #:alien/src/shared/name #:name-to-string)
  (:shadowing-import-from #:alien/src/shared/expr #:pi #:sort)
  (:import-from #:alien/src/shared/expr #:+app-kind+ #:+bvar-kind+ #:app #:app-arg #:app-fn #:binder
    #:binder-body #:binder-dom #:bvar #:bvar-expression-p #:bvar-idx #:const #:const-levels #:const-name
    #:expr #:expr-bvr #:expr-checked-type #:expr-info #:get-app-num-args #:info-bvr #:info-kind #:lam
    #:lam-expression-p #:let-e #:let-e-body #:let-e-type #:let-e-val #:natlit #:natlit-val #:proj #:proj-idx
    #:proj-sname #:proj-struct #:sort-level #:strlit #:strlit-val #:truly-the)
  (:import-from #:alien/src/shared/env #:cinfo-kind #:cinfo-lparams #:cinfo-nparams #:cinfo-type)
  (:import-from #:alien/src/nbe/package #:infer)
  (:import-from #:alien/src/nbe/value #:**app-memo** #:**dummy** #:**empty-env** #:**eval-closed** #:**eval-open**
    #:**prune-cache** #:**trim-buf** #:+const+ #:+lam+ #:app-memo-index #:args-of #:const-declaration #:eframe
    #:eframe-vals #:enode #:enode-base #:enode-head #:enode-tail #:env #:env-depth #:env-get #:env-push
    #:env-run-node #:env-size #:eval-closed-get #:eval-closed-put #:eval-open-get #:eval-open-put #:expr-case
    #:head-of #:memo-address
    #:hfin #:hfold-k #:konst #:lazy #:lazy-env #:lazy-expr #:lazy-sub #:lazy-val #:mk-app #:mk-frame
    #:mk-frame-hashed #:mk-lam #:mk-lazy #:mk-nat #:mk-pi #:mk-proj-head #:mk-sort #:mk-str #:mk-sub #:neutral-p
    #:prune-cache-get #:prune-cache-put #:raw-set #:stat #:sub #:subst-level #:subst-levels #:tick
    #:unbound-bvar #:val #:val-bits #:val-ty #:vconst #:vconst-levels #:vconst-name #:vkind #:vlam #:vlam-body
    #:vlam-env #:vlam-sub #:vlam-typed #:vopen #:vpi #:vpi-body #:vpi-env #:vpi-sub #:vpi-typed #:with-args
    #:with-hk)
  (:export #:agree #:apply-args #:apply-vec #:apply1 #:closed-expr-hash #:const-type #:do-proj #:env-prefix #:ev
    #:ev-closed-memo #:ev-memo #:ev-open-memo #:force #:inst #:inst-pi #:memo-expr-hash #:open-expr-hash
    #:sub-prefix #:support #:support-list #:trim #:uses-arg #:with-wide-support-batch))

(in-package #:alien/src/nbe/eval)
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

(declaim (inline open-support))
(defun open-support (e)
  "Return E's support when E is already known to be open."
  (or (expr-checked-type e) (store-support e)))

(declaim (inline support))
(defun support (e)
  "Return the cached set of loose bound-variable indices read by E."
  (if (= 0 (expr-bvr e))
      0
      (open-support e)))

(defun support-list (s)
  "The indices of support S, increasing."
  (if (typep s 'fixnum)
      (loop for i of-type fixnum from 0 below +mask-bits+ when (logbitp i s) collect i)
      (coerce (the simple-vector s) 'list)))

(defun support-from-indices (indices)
  "Represent a wide term's increasing INDICES or mark it as too wide."
  (declare (list indices))
  (if (> (length indices) +exact+) :wide (coerce indices 'simple-vector)))

(defun merge-indices (a b)
  "Merge increasing index lists A and B, eliminating duplicates."
  (let ((out '()))
    (loop (cond ((null a) (return (nreconc out b)))
                ((null b) (return (nreconc out a)))
                ((< (the fixnum (car a)) (the fixnum (car b))) (push (pop a) out))
                ((> (the fixnum (car a)) (the fixnum (car b))) (push (pop b) out))
                (t (push (pop a) out) (pop b))))))

(declaim (inline support-mask shifted-support-mask))
(defun support-mask (e)
  "Return E's support when its bound-variable range fits the fixnum mask."
  (the (unsigned-byte #.+mask-bits+) (support e)))

(defun shifted-support-mask (e)
  "Remove index zero and shift E's support out of one binder into a mask."
  (let ((support (support e)))
    (cond ((typep support '(unsigned-byte #.+mask-bits+)) (ash support -1))
          ((eq support :wide)
           (1- (ash 1 (1- (the (integer 1 #.(1+ +mask-bits+)) (expr-bvr e))))))
          (t
           (let ((mask 0))
             (declare (type (unsigned-byte #.+mask-bits+) mask))
             (loop for index of-type (integer 0 #.+mask-bits+) across (the simple-vector support)
               unless (= index 0) do (setf mask (logior mask (ash 1 (1- index)))))
             mask)))))

(declaim (inline compute-support-mask))
(defun compute-support-mask (e)
  "Compute the loose-variable mask of E, whose whole range fits in a fixnum."
  (expr-case e
    (bvar (ash 1 (the (integer 0 #.(1- +mask-bits+)) (bvar-idx e))))
    (app (logior (support-mask (app-fn e)) (support-mask (app-arg e))))
    (binder (logior (support-mask (binder-dom e)) (shifted-support-mask (binder-body e))))
    (let-e
     (logior (support-mask (let-e-type e)) (support-mask (let-e-val e)) (shifted-support-mask (let-e-body e))))
    (proj (support-mask (proj-struct e)))
    (t 0)))

(defmacro exact-support-indices (e)
  "Read E's support as indices, exiting COMPUTE-SUPPORT-VECTOR when it is too wide."
  (let ((support (gensym "SUPPORT")))
    `(let ((,support (support ,e)))
       (when (eq ,support :wide) (return-from compute-support-vector :wide))
       (support-list ,support))))

(defun indices-under-binder (indices)
  "Drop index zero and subtract one from the remaining loose indices."
  (loop for index of-type fixnum in indices when (> index 0) collect (1- index)))

(declaim (inline compute-support-vector))
(defun compute-support-vector (e)
  "Compute E's wide support as a sorted vector or the conservative :WIDE sentinel."
  (support-from-indices
   (expr-case e
     (bvar (list (bvar-idx e)))
     (app (merge-indices (exact-support-indices (app-fn e)) (exact-support-indices (app-arg e))))
     (binder
      (let ((dom (exact-support-indices (binder-dom e)))
            (body (indices-under-binder (exact-support-indices (binder-body e)))))
        (merge-indices dom body)))
     (let-e
      (let ((type (exact-support-indices (let-e-type e)))
            (value (exact-support-indices (let-e-val e)))
            (body (indices-under-binder (exact-support-indices (let-e-body e)))))
        (merge-indices (merge-indices type value) body)))
     (proj (exact-support-indices (proj-struct e)))
     (t nil))))

(defun compute-support (e)
  "Compute E's support in mask or wide form according to its bound-variable range."
  (declare (type expr e))
  (if (<= (expr-bvr e) +mask-bits+) (compute-support-mask e) (compute-support-vector e)))

(defvar *pending-wide-supports* :immediate)
(declaim (type (or list (eql :immediate)) *pending-wide-supports*))

(defun promote-wide-supports (arena expressions)
  "Move EXPRESSIONS' cached supports to the import ARENA before worker reuse."
  (declare (type sb-vm:arena arena) (list expressions))
  (sb-vm:with-arena (arena)
    (dolist (e expressions)
      (let ((support (expr-checked-type e)))
        (when (simple-vector-p support)
          (setf (expr-checked-type e) (copy-seq support)))))))

(defmacro with-wide-support-batch (&body body)
  "Promote wide supports in one arena switch after a worker batch exits."
  `(let ((*pending-wide-supports* nil))
     (unwind-protect (progn ,@body)
       (when *pending-wide-supports*
         (promote-wide-supports *import-arena* *pending-wide-supports*)))))

(defun permanent-copy (v)
  "A copy of the vector V that lives as long as the imported terms: in the
import arena, which the collector does not trace (so a heap object that
only a term points to would be collected), or in the heap without one."
  (declare (simple-vector v))
  (let ((imp *import-arena*))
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
  "Compute E's support, retaining it after the current checking arena is reclaimed."
  (let ((s (compute-support e)))
    (setf (expr-checked-type e)
          (cond ((not (simple-vector-p s)) s)
                ((eq *pending-wide-supports* :immediate) (permanent-copy s))
                (t (push e *pending-wide-supports*) s)))))

(declaim (inline uses-arg))
(defun uses-arg (body)
  "Whether BODY reads its argument, consulting a cached support first."
  (let ((mask (or (expr-checked-type body) (support body))))
    (cond ((typep mask 'fixnum) (logbitp 0 mask))
          ((eq mask :wide) t)
          (t (eql 0 (svref mask 0))))))

;;; ------------------------------------------------------------------
;;; Trimming: a closure keeps only the slots its term reads, so closures
;;; that differ only in unused captures are one value.

(defconstant +shallow+ 8)
(defconstant +wide-floor+ 128)
(defconstant +sparse+ 4)

(defmacro fold-trim-slot ((buf index mask hash open multiplier dummy dummy-bits) value)
  "Store VALUE if MASK's low bit is set and fold the slot into the frame hash."
  (let ((v (gensym "VALUE")) (bits (gensym "BITS")))
    `(if (oddp ,mask)
         (let* ((,v ,value) (,bits (val-bits ,v)))
           (raw-set ,buf ,index ,v)
           (setf ,hash (hfold-k ,hash ,bits ,multiplier) ,open (logior ,open ,bits)))
         (progn
           (raw-set ,buf ,index ,dummy)
           (setf ,hash (hfold-k ,hash ,dummy-bits ,multiplier))))))

(defmacro fold-trim-run ((env index count mask) &body body)
  "Walk ENV's linked run and consume one MASK bit per slot while executing BODY."
  `(loop while (and (< ,index ,count) (/= 0 (env-depth ,env)))
     do ,@body
        (setf ,env (enode-tail (truly-the enode ,env)) ,mask (ash ,mask -1))
        (incf ,index)))

(defmacro fold-trim-frame ((env index count mask vals offset) &body body)
  "Walk the frame below ENV's run, consuming one MASK bit for each visited slot."
  `(when (< ,index ,count)
     (let ((,vals (eframe-vals (truly-the eframe ,env))) (,offset ,index))
       (declare (fixnum ,offset))
       (loop while (< ,index ,count)
         do ,@body
            (setf ,mask (ash ,mask -1))
            (incf ,index)))))

(declaim (inline trim-frame-slot))
(defun trim-frame-slot (vals index base)
  "Return the value in the frame below BASE, or signal an unbound index."
  (declare (simple-vector vals) (fixnum index base))
  (let ((i (the fixnum (- index base))))
    (if (< i (length vals)) (svref vals i) (unbound-bvar index))))

(declaim (inline build-trimmed-frame compact-env-p))
(defun build-trimmed-frame (env mask count)
  "Copy retained mask slots and hash the resulting compact capture in one pass."
  (declare (type env env) (fixnum count) (type (and fixnum unsigned-byte) mask))
  (with-hk (k)
    (let* ((buf **trim-buf**) (dummy **dummy**) (db (val-bits dummy))
           (index 0) (hash count) (open-bits 0))
      (declare (fixnum index) (type (unsigned-byte 64) hash)
               (type (and fixnum unsigned-byte) db open-bits))
      (fold-trim-run (env index count mask)
        (fold-trim-slot (buf index mask hash open-bits k dummy db)
          (enode-head (truly-the enode env))))
      (fold-trim-frame (env index count mask vals base)
        (fold-trim-slot (buf index mask hash open-bits k dummy db)
          (truly-the val (trim-frame-slot vals index base))))
      (mk-frame-hashed buf count (logbitp 0 open-bits) (hfin hash)))))

(defun compact-env-p (env count size)
  "Whether ENV already has exactly the retained contiguous slots."
  (declare (type env env) (fixnum count size))
  (and (= count size) (= (env-size env) size) (<= (env-depth env) +shallow+)))

(defmacro prune-hash (env mask)
  "Hash ENV's address with MASK's low word for the lossy pruning cache."
  `(logxor (memo-address ,env)
           (logand (* (logand ,mask #xFFFFFFFF) 2654435761) #xFFFFFFFF)))

(defun trim-mask (env mask)
  "Intern a compact environment retaining precisely MASK's selected slots."
  (declare (type env env) (type (and fixnum unsigned-byte) mask))
  (let ((size (integer-length mask)))
    (declare (fixnum size))
    (when (compact-env-p env (logcount mask) size) (return-from trim-mask env))
    (let* ((h (prune-hash env mask)) (cache **prune-cache**))
      (or (prune-cache-get cache h env mask)
          (progn
            (stat :prune-miss)
            (prune-cache-put cache h env mask (build-trimmed-frame env mask size)))))))

(defun trim-wide (env idx)
  "Keep only the exact wide support IDX, unless the result would be too sparse."
  (declare (type env env) (simple-vector idx))
  (let* ((len (length idx)) (n (1+ (the fixnum (svref idx (1- len))))))
    (declare (fixnum len n))
    (when (or (and (>= n +wide-floor+) (> n (* +sparse+ len)))
              (compact-env-p env len n))
      (return-from trim-wide env))
    (let ((buf (make-array n :initial-element **dummy**)) (open nil))
      (loop for j across idx
        do (let ((v (env-get env j)))
             (raw-set buf j v)
             (when (vopen v) (setf open t))))
      (mk-frame buf n open))))

(defun trim (env e)
  "Keep only the environment slots that E may read."
  (stat :trim)
  (let ((s (support e)))
    (cond ((eql s 0) **empty-env**)
          ((typep s 'fixnum) (trim-mask env s))
          ((eq s :wide) env)
          (t (trim-wide env s)))))

;;; ------------------------------------------------------------------
;;; Evaluation

(declaim (ftype (function (env sub expr) val) ev)
         (ftype (function (t simple-vector fixnum fixnum) val) apply-args)
         (ftype (function (env sub expr) val) ev-miss)
         (ftype (function (env sub expr t) val) infer))

(defmacro do-support ((j s) &body body)
  "Run BODY with J bound to each index of the support S (not :WIDE), increasing."
  (let ((m (gensym)) (ss (gensym)))
    `(let ((,ss ,s))
       (cond
         ((typep ,ss 'fixnum)
          (let ((,m ,ss))
            (declare (type (unsigned-byte #.+mask-bits+) ,m))
            (loop while (/= ,m 0)
              do
              (let ((,j (1- (integer-length (logand ,m (- ,m))))))
                (declare (fixnum ,j))
                (setf ,m (logand ,m (1- ,m)))
                ,@body))))
         (t (loop for ,j of-type fixnum across (the simple-vector ,ss) do (progn ,@body)))))))

(declaim (inline env-seek))
(defun env-seek (e at j)
  "The value at index J of environment E, whose slot 0 is index AT, and a
cursor (environment and its index) to continue from."
  (declare (fixnum at j))
  (let ((depth (env-depth (truly-the env e))) (index (- j at)))
    (declare (fixnum depth index))
    (if (< index depth)
        (let ((node (env-run-node e index)))
          (values (enode-head node) node j))
        (let* ((frame (if (= depth 0) e (enode-base (truly-the enode e))))
               (values (eframe-vals (truly-the eframe frame)))
               (offset (the fixnum (- index depth))))
          (values (and (< offset (length values)) (svref values offset)) frame (the fixnum (+ at depth)))))))

(declaim (inline agree-mask-runs agree-by-seeking))
(defun agree-mask-runs (a b mask)
  "Compare masked slots already known to lie inside both linked runs."
  (declare (type env a b) (type (unsigned-byte #.+mask-bits+) mask))
  (loop
    (when (eq a b) (return t))
    (when (and (oddp mask)
               (not (eq (enode-head (truly-the enode a)) (enode-head (truly-the enode b)))))
      (return nil))
    (setf mask (ash mask -1))
    (when (= mask 0) (return t))
    (setf a (enode-tail (truly-the enode a)) b (enode-tail (truly-the enode b)))))

(defun agree-by-seeking (a b support last)
  "Compare selected slots using cursors that can cross from runs into frames."
  (declare (type env a b) (fixnum last))
  (let ((ia 0) (ib 0))
    (declare (fixnum ia ib))
    (do-support (j support)
      (when (and (= ia ib) (eq a b)) (return-from agree-by-seeking (< (- last ia) (env-size a))))
      (multiple-value-bind (x a1 ia1) (env-seek a ia j)
        (multiple-value-bind (y b1 ib1) (env-seek b ib j)
          (unless (and x (eq x y)) (return-from agree-by-seeking nil))
          (setf a a1 ia ia1 b b1 ib ib1))))
    t))

(declaim (inline agree))
(defun agree (a b support)
  "Whether both environments contain the same value at every supported index."
  (declare (type env a b))
  (cond
    ((eq support :wide) nil)
    ((eql support 0) t)
    ((typep support 'fixnum)
     (let ((last (the fixnum (1- (integer-length support)))))
       (if (and (< last (env-depth a)) (< last (env-depth b)))
           (agree-mask-runs a b support)
           (agree-by-seeking a b support last))))
    (t (agree-by-seeking a b support (svref support (1- (length (the simple-vector support))))))))


(declaim (ftype (function (env sub expr (and fixnum unsigned-byte)) val) ev-open-miss))
(defun ev-closed-miss (sub e h)
  "Evaluate closed E on a cache miss and store it under H and SUB."
  (declare (type (and fixnum unsigned-byte) h))
  (stat :ev-closed-miss)
  (eval-closed-put **eval-closed** h e sub (ev-miss **empty-env** sub e)))

(defmacro sub-prefix (sub)
  "The closed memo index prefix for SUB."
  `(memo-address ,sub))

(defmacro env-prefix (cp env)
  "The open memo index prefix extending CP with ENV."
  `(logxor (the (and fixnum unsigned-byte) ,cp) (memo-address ,env)))

(defmacro memo-expr-hash (prefix e)
  "The raw memo index of E salted by PREFIX."
  `(logxor (the (and fixnum unsigned-byte) ,prefix) (memo-address ,e)))

(defmacro closed-expr-hash (sub e)
  "Build the closed-expression memo hash of SUB and E."
  `(memo-expr-hash (sub-prefix ,sub) ,e))

(defmacro open-expr-hash (env sub e)
  "Build the open-expression memo hash of ENV, SUB and E."
  `(memo-expr-hash (env-prefix (sub-prefix ,sub) ,env) ,e))

(defmacro ev-closed-memo (sub e h)
  "EV of closed E at raw memo hash H, with its probe and miss inline."
  (let ((hash (gensym "HASH")))
    `(let ((,hash ,h))
       (stat :ev-closed)
       (or (eval-closed-get **eval-closed** ,hash ,e ,sub)
           (ev-closed-miss ,sub ,e ,hash)))))

(defmacro ev-open-memo-kind (env sub e kind h)
  "Evaluate open E with dense KIND, computing H only for nonapplications."
  (let ((hash (gensym "HASH")))
    `(progn
       (stat :ev-open)
       (if (= ,kind +app-kind+)
           (eval-open-app ,env ,sub (truly-the app ,e))
           (let ((,hash ,h))
             (or (eval-open-get **eval-open** ,hash ,e ,sub ,env)
                (progn (stat :ev-open-miss) (ev-open-miss ,env ,sub ,e ,hash))))))))

(defmacro ev-open-memo (env sub e h)
  "Evaluate open E using a syntax row for applications and H otherwise."
  `(ev-open-memo-kind ,env ,sub ,e (info-kind (expr-info ,e)) ,h))

(defmacro ev-memo-info (env sub e info kind cp op)
  "Evaluate non-variable E with packed INFO, dense KIND and a memo probe."
  `(if (= 0 (info-bvr ,info))
       (ev-closed-memo ,sub ,e (memo-expr-hash ,cp ,e))
       (ev-open-memo-kind ,env ,sub ,e ,kind (memo-expr-hash ,op ,e))))

(defmacro ev-memo (env sub e cp op)
  "EV of the non-variable term E, with its memo probe inline."
  (let ((info (gensym "INFO")))
    `(let ((,info (expr-info ,e)))
       (ev-memo-info ,env ,sub ,e ,info (info-kind ,info) ,cp ,op))))

(defmacro ev-inline (env sub e cp op)
  "EV with the memo probe inline.  ENV, SUB and E are variables."
  (let ((info (gensym "INFO")) (kind (gensym "KIND")))
    `(let* ((,info (expr-info ,e)) (,kind (info-kind ,info)))
       (if (= ,kind +bvar-kind+)
           (env-get ,env (bvar-idx (truly-the bvar ,e)))
           (ev-memo-info ,env ,sub ,e ,info ,kind ,cp ,op)))))

(declaim (inline ev))
(defun ev (env sub e)
  "Evaluate E in environment ENV with universe substitution SUB."
  (ev-inline env sub e (sub-prefix sub) (env-prefix (sub-prefix sub) env)))


(declaim (ftype (function (env sub app) val) ev-app)
         (ftype (function (val val) val) apply1)
         (inline ev-app))
(declaim (inline evaluate-spine-arguments))
(defun evaluate-spine-arguments (env sub e stk base end cp op)
  "Evaluate a spine's arguments right to left, returning its unevaluated head."
  (declare (simple-vector stk) (fixnum base end) (type (and fixnum unsigned-byte) cp op))
  (loop for i of-type fixnum from (1- end) downto base
    do (let* ((arg (app-arg (truly-the app e))) (value (ev-inline env sub arg cp op)))
         (raw-set stk i value)
         (setf e (app-fn (truly-the app e)))))
  e)

(defun ev-app (env sub e)
  "Evaluate application E using the argument stack."
  (declare (type app e))
  (with-args (stk base end (get-app-num-args e))
    (let* ((cp (sub-prefix sub)) (op (env-prefix cp env))
           (head (evaluate-spine-arguments env sub e stk base end cp op))
           (value (ev-inline env sub head cp op)))
      (if (neutral-p value) (mk-app value stk base end) (apply-args value stk base end)))))

(defun eval-open-app (env sub e)
  "Reuse an application under an environment that agrees on its support."
  (declare (type app e))
  (let* ((row (app-memo-index e)) (vec **app-memo**))
    (stat :eproj)
    (block reuse
      (unless (eq (svref vec row) sub) (return-from reuse))
      (let ((saved (svref vec (+ row 1))))
        (unless (eq saved env)
          (unless (agree saved env (open-support e)) (return-from reuse))
          (raw-set vec (+ row 1) env)))
      (stat :eproj-hit)
      (return-from eval-open-app (svref vec (+ row 2))))
    (tick)
    (let* ((value (ev-app env sub e)) (vec **app-memo**))
      (raw-set vec row sub)
      (raw-set vec (+ row 1) env)
      (raw-set vec (+ row 2) value)
      value)))

(defun ev-open-miss (env sub e h)
  "Evaluate open E on a raw memo miss and remember its value under H."
  (declare (type (and fixnum unsigned-byte) h))
  (eval-open-put **eval-open** h e sub env (ev-miss env sub e)))

(declaim (inline ev-lambda ev-pi))
(defun ev-lambda (env sub e)
  "Close a lambda over its supported environment, delaying its domain."
  (let ((env (trim env e)))
    (mk-lam (mk-lazy env sub (binder-dom e)) env sub (binder-body e) nil)))

(defun ev-pi (env sub e)
  "Evaluate a Pi domain and close its codomain over its supported environment."
  (let* ((env (trim env e)) (domain (ev env sub (binder-dom e))))
    (mk-pi domain env sub (binder-body e) nil)))

(defun ev-miss (env sub e)
  "Evaluate uncached expression E, trimming binder environments as needed."
  (declare (notinline ev-app))
  (tick)
  (expr-case e
    (app (ev-app env sub e))
    (lam (ev-lambda env sub e))
    (pi (ev-pi env sub e))
    (const (konst (const-name e) (subst-levels (const-levels e) sub)))
    (sort (mk-sort (subst-level (sort-level e) sub)))
    (proj (do-proj (proj-sname e) (proj-idx e) (ev env sub (proj-struct e))))
    (let-e
     (let ((v (ev env sub (let-e-val e))))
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
      (let ((c (const-declaration h)))
        (when (and c (eq (cinfo-kind c) :ctor))
          (let ((i (fx+ (cinfo-nparams c) idx)) (args (args-of s)))
            (when (< i (length args)) (return-from do-proj (svref args i))))))))
  (mk-proj-head sname idx s))

(defun force (l)
  "Evaluate and memoize lazy value L."
  (declare (type lazy l))
  (or (lazy-val l)
      (let* ((env (lazy-env l)) (sub (lazy-sub l)) (e (lazy-expr l)) (cp (sub-prefix sub)))
        (setf (lazy-val l) (ev-inline env sub e cp (env-prefix cp env))))))

(declaim (inline ev-open-body))
(defun ev-open-body (env sub body)
  "Evaluate open closure BODY under ENV and SUB using its memo prefixes."
  (let ((cp (sub-prefix sub)))
    (ev-inline env sub body cp (env-prefix cp env))))

(declaim (inline inst))
(defun inst (env sub body typed x)
  "The body of a closure at X."
  (cond ((and (not typed) (bvar-expression-p body))
         ;; Index zero denotes X; older indices bypass the new binding.
         ;; Typed variables need INFER to recover the value's type instead.
         (let ((i (bvar-idx (truly-the bvar body))))
           (if (= i 0) x (env-get env (1- i)))))
        ((= 0 (expr-bvr body))
         ;; A closed body reads neither X nor any captured slot.
         (if typed
             (locally (declare (notinline infer)) (infer **empty-env** sub body :only))
             (ev-closed-memo sub body (closed-expr-hash sub body))))
        (t
         (let ((env (env-push env x)))
           (if typed
               (locally (declare (notinline infer)) (infer env sub body :only))
               (ev-open-body env sub body))))))

(declaim (inline inst-pi))
(defun inst-pi (p x)
  "Instantiate the codomain of Pi value P at X."
  (declare (type vpi p))
  (inst (vpi-env p) (vpi-sub p) (vpi-body p) (vpi-typed p) x))

(declaim (inline inst-lam))
(defun inst-lam (l x)
  "Instantiate lambda L's body at value X."
  (declare (type vlam l) (type val x))
  (inst (vlam-env l) (vlam-sub l) (vlam-body l) (vlam-typed l) x))

(defun apply-lam-args (l args i end)
  "Consume at least one argument, stepping over leading untyped lambdas."
  (declare (type vlam l) (simple-vector args) (fixnum i end))
  (if (vlam-typed l)
      (values (inst-lam l (svref args i)) (1+ i))
      (let ((env (vlam-env l)) (body (vlam-body l)))
        (loop while (and (< (1+ i) end) (lam-expression-p body))
          do (setf env (if (= 0 (expr-bvr body)) **empty-env** (env-push env (svref args i))))
             (setf body (binder-body (truly-the lam body)))
             (incf i))
        (values (inst env (vlam-sub l) body nil (svref args i)) (1+ i)))))

(defun apply-args (f args start end)
  "F applied to ARGS[START, END)."
  (declare (simple-vector args) (fixnum start end))
  (let ((i start))
    (declare (fixnum i))
    (loop
      (when (>= i end) (return f))
      (let ((k (vkind f)))
        (cond ((= k +lam+)
               (multiple-value-setq (f i) (apply-lam-args (truly-the vlam f) args i end)))
              ((>= k +const+) (return (mk-app f args i end)))
              (t (kfail "function expected")))))))

(defun apply1 (f x)
  "Apply F to one value X without allocating an argument vector."
  (if (= (vkind f) +lam+)
      (inst-lam (truly-the vlam f) x)
      (with-args (stk base end 1)
        (raw-set stk base x)
        (apply-args f stk base end))))

(defun apply-vec (f args)
  "Apply F to every argument in the simple vector ARGS."
  (declare (simple-vector args))
  (apply-args f args 0 (length args)))

(defun const-type (h)
  "The type of the constant H (a VCONST)."
  (declare (type vconst h))
  (or (val-ty h)
      (let ((c (const-declaration h)))
        (unless c (kfail "unknown constant '~A'" (name-to-string (vconst-name h))))
        (unless (= (length (vconst-levels h)) (length (cinfo-lparams c)))
          (kfail "incorrect number of universe levels for ~A" (name-to-string (vconst-name h))))
        (let ((sub (mk-sub (cinfo-lparams c) (vconst-levels h))))
          (setf (val-ty h) (ev **empty-env** sub (cinfo-type c)))))))
