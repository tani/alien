(in-package #:clean-nbe)
(declaim (optimize (speed 3) (safety 0) (debug 0) (space 0) (compilation-speed 0)))

;;; Type inference.  MODE is :CHECK (check the term and compute its type) or
;;; :ONLY (compute the type of a term known to be well typed).
;;;
;;; A checked type is cached with the universe parameters it relied on (NIL
;;; when it relied on none): it answers in a later declaration whose
;;; parameters include them.

(defun ensure-sort (v)
  (if (= (vkind v) +sort+)
      (vsort-level v)
      (let ((w (whnf v)))
        (if (= (vkind w) +sort+) (vsort-level w) (kfail "type expected")))))

(defun is-prop (ty)
  (let ((s (whnf (vtype ty))))
    (and (= (vkind s) +sort+)
         (let ((l (vsort-level s))) (or (level-zero-p l) (level-equiv l *level-zero*))))))

(defun check-level (l)
  (when (level-has-param l)
    (incf **scoped**)
    (unless (level-params-ok-p l **uparams**)
      (kfail "undeclared universe parameter in ~A" (level-to-string l)))))

(defun within (params)
  "Whether every name of PARAMS is a universe parameter in scope."
  (or (null params) (levels= params **uparams**)
      (let* ((h (let ((h 37)) (declare (type (unsigned-byte 64) h))
                  (dolist (p params) (setf h (hfold h (name-hash p))))
                  (hfin h)))
             (r (included-get **included** h params)))
        (if r
            (eq r :yes)
            (let ((ok (every (lambda (p) (member p **uparams** :test #'eq)) params)))
              (included-put **included** h params (if ok :yes :no))
              ok)))))

(declaim (inline admit))
(defun admit (entry)
  "The type of a cached ENTRY (TYPE . PARAMS) when its parameters are in scope."
  (let ((params (cdr entry)))
    (cond ((null params) (car entry))
          ((within params) (incf **scoped**) (car entry))
          (t nil))))

(defun literal-type (name)
  (let* ((ty (konst name '())) (s (vtype ty)))
    (unless (def-eq s (mk-sort (mk-succ *level-zero*))) (kfail "invalid literal type"))
    ty))

;;; ------------------------------------------------------------------
;;; Types of values

(defun inst-pi-memo (p x)
  "The codomain of the Pi value P at X."
  (declare (type vpi p))
  (if (vpi-typed p)
      (inst-pi p x)
      (let ((h (hash2 (vid p) (vid x))) (cache **inst-cache**))
        (stat :inst)
        (or (inst-cache-get cache h p x)
            (progn (stat :inst-miss) (inst-cache-put cache h p x (inst-pi p x)))))))

(defun vtype (v)
  (or (val-ty v)
      (setf (val-ty v)
            (progn
              (tick)
              (stat :type-miss)
              (let ((k (vkind v)))
                (cond
                  ((= k +sort+) (mk-sort (mk-succ (vsort-level v))))
                  ((= k +nat+) (literal-type *n-nat*))
                  ((= k +str+) (literal-type *n-string*))
                  ((= k +pi+)
                   (let ((s1 (ensure-sort (vtype (vpi-dom v))))
                         (s2 (restoring-depth
                               (let ((x (binder-local (vpi-dom v))))
                                 (ensure-sort (vtype (inst-pi v x)))))))
                     (mk-sort (mk-imax s1 s2))))
                  ((= k +lam+)
                   (let ((d (force (vlam-dom v))))
                     (mk-pi d (vlam-env v) (vlam-sub v) (vlam-body v) t)))
                  ((= k +const+) (const-type v))
                  ((= k +local+) (vlocal-type v))
                  ((= k +proj+) (proj-type (vproj-sname v) (vproj-idx v) (vproj-struct v)))
                  (t (let ((ty (vtype (vapp-head v))))
                       (loop for a across (vapp-args v)
                             do (let ((p (if (= (vkind ty) +pi+) ty (whnf ty))))
                                  (unless (= (vkind p) +pi+) (kfail "function expected"))
                                  (setf ty (inst-pi-memo p a))))
                       ty))))))))

(defun proj-type (sname idx s)
  (declare (fixnum idx))
  (let* ((st0 (vtype s))
         (prop (is-prop st0))
         (st (whnf st0))
         (h (head-of st)))
    (unless (and (= (vkind h) +const+) (eq (vconst-name h) sname))
      (kfail "invalid projection: structure type expected"))
    (let ((ic (find-const sname)))
      (unless (and ic (eq (cinfo-kind ic) :induct) (= (length (cinfo-ctors ic)) 1)
                   (= (cinfo-nindices ic) 0))
        (kfail "invalid projection: ~A is not a structure" (name-to-string sname)))
      (let ((args (args-of st)))
        (unless (= (length args) (cinfo-nparams ic)) (kfail "invalid projection: bad parameters"))
        (let ((r (const-type (konst (first (cinfo-ctors ic)) (vconst-levels h)))))
          (loop for a across args
                do (unless (= (vkind r) +pi+) (setf r (whnf r)))
                   (unless (= (vkind r) +pi+) (kfail "invalid projection"))
                   (setf r (inst-pi r a)))
          (dotimes (i idx)
            (setf r (whnf r))
            (unless (= (vkind r) +pi+) (kfail "invalid projection"))
            (if (uses-arg (vpi-body r))
                (progn
                  (when (and prop (not (is-prop (vpi-dom r))))
                    (kfail "invalid projection from a proposition"))
                  (setf r (inst-pi r (do-proj sname i s))))
                (setf r (inst-pi r **dummy**))))
          (setf r (whnf r))
          (unless (= (vkind r) +pi+) (kfail "invalid projection"))
          (when (and prop (not (is-prop (vpi-dom r))))
            (kfail "invalid projection from a proposition"))
          (vpi-dom r))))))

;;; ------------------------------------------------------------------
;;; Zeta: a let-bound local replaced by its value

(define-mtab (zeta-memo :barrier t) val)

(defun zeta (x v ty)
  (declare (type vlocal x))
  (let ((memo (make-zeta-memo 64)))
    (labels ((val (y)
               (if (not (vopen y))
                   y
                   (let ((hy (vid y)))
                     (or (zeta-memo-get memo hy y)
                         (zeta-memo-put memo hy y (val-open y))))))
             (val-open (y)
               (tick)
               (let ((k (vkind y)))
                 (cond
                   ((>= k +const+)
                    (let* ((h (head-of y)) (args (args-of y))
                           (vs (map 'simple-vector #'val args))
                           (nh (cond ((eq h x) v)
                                     ((= (vkind h) +proj+)
                                      (let ((s1 (val (vproj-struct h))))
                                        (if (eq s1 (vproj-struct h)) h
                                            (do-proj (vproj-sname h) (vproj-idx h) s1))))
                                     (t h))))
                      (cond ((and (eq nh h) (every #'eq vs args)) y)
                            ((neutral-p nh)
                             (if (= (vkind nh) +app+)
                                 (mk-app (vapp-head nh) (vapp-args nh) vs 0 (length vs))
                                 (mk-app nh #() vs 0 (length vs))))
                            (t (apply-vec nh vs)))))
                   ((= k +pi+)
                    (let ((d1 (val (vpi-dom y))) (env (env* (vpi-env y))))
                      (if (and (eq d1 (vpi-dom y)) (eq env (vpi-env y)))
                          y
                          (mk-pi d1 env (vpi-sub y) (vpi-body y) (vpi-typed y)))))
                   ((= k +lam+)
                    (let* ((l (vlam-dom y)) (le (env* (lazy-env l))) (env (env* (vlam-env y))))
                      (if (and (eq le (lazy-env l)) (eq env (vlam-env y)))
                          y
                          (mk-lam (mk-lazy le (lazy-sub l) (lazy-expr l)) env (vlam-sub y)
                                  (vlam-body y) (vlam-typed y)))))
                   (t y))))
             (env* (env)
               (if (not (env-open env))
                   env
                   (if (enode-p env)
                       (let ((tail (env* (enode-tail env))) (head (val (enode-head env))))
                         (if (and (eq tail (enode-tail env)) (eq head (enode-head env)))
                             env
                             (env-push tail head)))
                       (let* ((vals (eframe-vals env)) (vs (map 'simple-vector #'val vals)))
                         (if (every #'eq vs vals)
                             env
                             (mk-frame vs (length vs) (some #'vopen vs))))))))
      (val ty))))

;;; ------------------------------------------------------------------
;;; Inference

(defun infer-binder (env sub dom body mode)
  (restoring-depth
    (let ((x (binder-local dom)))
      (infer (env-push env x) sub body mode))))

(defun infer-redex (env sub ty body a)
  "The type of ((fun x : TY => BODY) A): BODY is checked once under a local
and A substituted into its type."
  (ensure-sort (infer env sub ty :check))
  (let* ((dom (ev env sub ty))
         (at (infer env sub a :check)))
    (unless (def-eq at dom) (kfail "application type mismatch"))
    (let ((v (and (uses-arg body) (ev env sub a))))
      (restoring-depth
        (let* ((x (binder-local dom))
               (ty (infer (env-push env x) sub body :check)))
          (if v (zeta x v ty) ty))))))

(defun infer-app (env sub e mode)
  (declare (type app e))
  (let ((n 0) (f e))
    (declare (fixnum n))
    (loop while (app-p f) do (incf n) (setf f (app-fn (truly-the app f))))
    (let ((args (make-array n)))
      (declare (dynamic-extent args))
      (let ((x e))
        (loop for i of-type fixnum from (1- n) downto 0
              do (raw-set args i (app-arg (truly-the app x))) (setf x (app-fn (truly-the app x)))))
      (let ((start 0) (ft nil))
        (declare (fixnum start))
        (if (and (lam-p f) (eq mode :check))
            (setf ft (infer-redex env sub (binder-dom f) (binder-body f) (svref args 0))
                  start 1)
            (setf ft (infer env sub f mode)))
        (loop for i of-type fixnum from start below n
              do (let* ((a (svref args i))
                        (p (if (= (vkind ft) +pi+) ft (whnf ft))))
                   (unless (= (vkind p) +pi+) (kfail "function expected"))
                   (when (eq mode :check)
                     (let ((at (infer env sub a :check)))
                       (unless (def-eq at (vpi-dom p)) (kfail "application type mismatch"))))
                   (setf ft (inst-pi-memo p (if (uses-arg (vpi-body p)) (ev env sub a) **dummy**)))))
        ft))))

(defun nat-typed-p (ty)
  (and (const-p ty) (eq (const-name ty) *n-nat*)))

(defun infer (env sub e mode)
  (stat :infer)
  (when (bvar-p e)
    (let ((v (env-get env (bvar-idx e))))
      (return-from infer
        (if (= (vkind v) +local+) (vlocal-type v) (vtype v)))))
  (let ((closed (= 0 (expr-bvr e))))
    (if closed
        (let* ((h (hash2 (expr-hash e) (sub-id sub)))
               (entry (infer-closed-get **infer-closed** h e sub :check)))
          (when entry
            (let ((ty (admit entry))) (when ty (return-from infer ty))))
          (when (eq mode :only)
            (let ((entry (infer-closed-get **infer-closed** h e sub :only)))
              (when entry (return-from infer (car entry))))))
        (let* ((h (hash3 (expr-hash e) (sub-id sub) (env-id env)))
               (entry (infer-open-get **infer-open** h e sub env :check)))
          (when entry
            (let ((ty (admit entry))) (when ty (return-from infer ty))))
          (when (eq mode :only)
            (let ((entry (infer-open-get **infer-open** h e sub env :only)))
              (when entry (return-from infer (car entry)))))))
    (infer-slow env sub e mode closed)))

(defun store-inferred (e sub env mode closed entry)
  (if closed
      (infer-closed-put **infer-closed** (hash2 (expr-hash e) (sub-id sub)) e sub mode entry)
      (infer-open-put **infer-open** (hash3 (expr-hash e) (sub-id sub) (env-id env)) e sub env mode entry)))

(defun infer-slow (env sub e mode closed)
  (tick)
  (stat :infer-miss)
  (let* ((raw env)
         (env (cond (closed **empty-env**)
                    ((or (lam-p e) (pi-p e) (let-e-p e)) (trim env e))
                    (t env)))
         (mark **scoped**))
    (when (and (not closed) (app-p e))
      (let* ((vec **infer-proj**)
             (b (* 5 (logand (hash2 (expr-hash e) (sub-id sub)) (1- (ash 1 +proj-bits+))))))
        (declare (fixnum b))
        (stat :iproj)
        (when (and (eq (svref vec b) e) (eq (svref vec (+ b 1)) sub)
                   (not (and (eq (svref vec (+ b 4)) :only) (eq mode :check)))
                   (agree (svref vec (+ b 2)) env (support e)))
          (let* ((entry (svref vec (+ b 3))) (ty (admit entry)))
            (when ty
              (stat :iproj-hit)
              (store-inferred e sub raw mode nil entry)
              (return-from infer-slow ty))))))
    (when (and (not closed) (not (eq env raw)))
      (let* ((h (hash3 (expr-hash e) (sub-id sub) (env-id env)))
             (entry (infer-open-get **infer-open** h e sub env :check))
             (ty (and entry (admit entry))))
        (unless ty
          (when (eq mode :only)
            (let ((o (infer-open-get **infer-open** h e sub env :only)))
              (when o (setf entry o ty (car o))))))
        (when ty
          (store-inferred e sub raw mode nil entry)
          (return-from infer-slow ty))))
    (let* ((check (eq mode :check))
           (ty
             (expr-case e
               (app (infer-app env sub e mode))
               (sort (when check (check-level (sort-level e)))
                (mk-sort (mk-succ (subst-level (sort-level e) sub))))
               (const
                (let ((c (find-const (const-name e))))
                  (unless c (kfail "unknown constant '~A'" (name-to-string (const-name e))))
                  (unless (= (length (const-levels e)) (length (cinfo-lparams c)))
                    (kfail "incorrect number of universe levels for ~A" (name-to-string (const-name e))))
                  (when check (mapc #'check-level (const-levels e)))
                  (const-type (konst (const-name e) (subst-levels (const-levels e) sub)))))
               (lam
                (let ((dom (ev env sub (binder-dom e))))
                  (when check
                    (ensure-sort (infer env sub (binder-dom e) :check))
                    (infer-binder env sub dom (binder-body e) :check))
                  (mk-pi dom env sub (binder-body e) t)))
               (pi
                (let* ((s1 (ensure-sort (infer env sub (binder-dom e) mode)))
                       (dom (ev env sub (binder-dom e)))
                       (s2 (ensure-sort (infer-binder env sub dom (binder-body e) mode))))
                  (mk-sort (mk-imax s1 s2))))
               (let-e
                (if (or (not check) (not (nat-typed-p (let-e-type e))))
                    (progn
                      (when check
                        (ensure-sort (infer env sub (let-e-type e) :check))
                        (let ((tv (ev env sub (let-e-type e)))
                              (at (infer env sub (let-e-val e) :check)))
                          (unless (def-eq at tv) (kfail "let value type mismatch"))))
                      (let ((v (ev env sub (let-e-val e))))
                        (infer (env-push env v) sub (let-e-body e) mode)))
                    ;; A Nat let body sees a local, so literal folding never forces the value.
                    (progn
                      (ensure-sort (infer env sub (let-e-type e) :check))
                      (let ((tv (ev env sub (let-e-type e)))
                            (at (infer env sub (let-e-val e) :check)))
                        (unless (def-eq at tv) (kfail "let value type mismatch"))
                        (let* ((v (ev env sub (let-e-val e)))
                               (x (fresh-local tv v))
                               (ty (infer (env-push env x) sub (let-e-body e) :check)))
                          (zeta x v ty))))))
               (proj
                (when check (infer env sub (proj-struct e) :check))
                (let ((sv (ev env sub (proj-struct e))))
                  (vtype (mk-proj-head (proj-sname e) (proj-idx e) sv))))
               (natlit (literal-type *n-nat*))
               (strlit (literal-type *n-string*))
               (bvar (let ((v (env-get env (bvar-idx e)))) (vtype v)))
               (t (kfail "unexpected term in a declaration"))))
           (entry (cons ty (if (or (not check) (= **scoped** mark)) nil **uparams**))))
      (store-inferred e sub env mode closed entry)
      (unless (or closed (eq env raw))
        (store-inferred e sub raw mode nil entry))
      (when (and (not closed) (app-p e))
        (let* ((vec **infer-proj**)
               (b (* 5 (logand (hash2 (expr-hash e) (sub-id sub)) (1- (ash 1 +proj-bits+))))))
          (declare (fixnum b))
          (raw-set vec b e) (raw-set vec (+ b 1) sub) (raw-set vec (+ b 2) env)
          (raw-set vec (+ b 3) entry) (raw-set vec (+ b 4) mode)))
      ty)))
