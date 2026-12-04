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

(defun within-slow (params)
  (or (levels= params **uparams**)
      (let* ((h (let ((h 37)) (declare (type (unsigned-byte 64) h))
                  (dolist (p params) (setf h (hfold h (name-hash p))))
                  (hfin h)))
             (r (included-get **included** h params)))
        (if r
            (eq r :yes)
            (let ((ok (every (lambda (p) (member p **uparams** :test #'eq)) params)))
              (included-put **included** h params (if ok :yes :no))
              ok)))))

(declaim (inline within))
(defun within (params)
  "Whether every name of PARAMS is a universe parameter in scope.  Parameter
lists are canonical within a session (see CANONICAL-UPARAMS), so a type
cached under the same parameters carries the very list in force."
  (or (null params) (eq params **uparams**) (within-slow params)))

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

(defun inst-pi-miss (p x h)
  "The codomain of the Pi value P at X, computed and cached under hash H, or
not cached when P is typed."
  (declare (type vpi p) (type (and fixnum unsigned-byte) h))
  (if (vpi-typed p)
      (inst-pi p x)
      (progn (stat :inst-miss) (inst-cache-put **inst-cache** h p x (inst-pi p x)))))

(declaim (inline inst-pi-memo))
(defun inst-pi-memo (p x)
  "The codomain of the Pi value P at X.  The cache probe is inline; a typed
P is never cached (a typed codomain is inferred, see INST)."
  (declare (type vpi p))
  (let ((h (hash2 (vid p) (vid x))))
    (stat :inst)
    (or (and (not (vpi-typed p)) (inst-cache-get **inst-cache** h p x))
        (inst-pi-miss p x h))))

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
;;; Zeta: let-bound locals replaced by their values

(define-mtab (zeta-memo :barrier t) val)

(defun zeta (x v ty)
  (declare (type vlocal x))
  (%subst-locals x v nil ty))

(defun subst-locals (binds ty)
  "TY with each local in the alist BINDS replaced by its value, sharing
every part that mentions none of them."
  (declare (list binds))
  (cond ((null binds) ty)
        ((null (cdr binds))
         (let ((b (car binds))) (%subst-locals (car b) (cdr b) nil ty)))
        (t (%subst-locals nil nil binds ty))))

(defun %subst-locals (x v binds ty)
  "The shared substitution walk.  NIL BINDS selects the single X/V hot path."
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
                           (nh (if binds
                                   (let ((b (and (= (vkind h) +local+)
                                                 (assoc h binds :test #'eq))))
                                     (cond (b (cdr b))
                                           ((= (vkind h) +proj+)
                                            (let ((s1 (val (vproj-struct h))))
                                              (if (eq s1 (vproj-struct h)) h
                                                  (do-proj (vproj-sname h) (vproj-idx h) s1))))
                                           (t h)))
                                   (cond ((eq h x) v)
                                         ((= (vkind h) +proj+)
                                          (let ((s1 (val (vproj-struct h))))
                                            (if (eq s1 (vproj-struct h)) h
                                                (do-proj (vproj-sname h) (vproj-idx h) s1))))
                                         (t h)))))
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

;;; INFER keeps an inline expansion but is a full call by default: the
;;; application spine, its hottest caller, inlines the memo probe locally.
(declaim (inline infer))
(defun infer (env sub e mode)
  (stat :infer)
  (when (bvar-p e)
    (let ((v (env-get env (bvar-idx e))))
      (return-from infer
        (if (= (vkind v) +local+) (vlocal-type v) (vtype v)))))
  (let ((closed (= 0 (expr-bvr e))))
    (if closed
        (let* ((h (hash2 (sub-id sub) (expr-hash e)))
               (entry (infer-closed-get **infer-closed** h e sub :check)))
          (when entry
            (let ((ty (admit entry))) (when ty (return-from infer ty))))
          (when (eq mode :only)
            (let ((entry (infer-closed-get **infer-closed** h e sub :only)))
              (when entry (return-from infer (car entry)))))
          (if (app-p e)
              (infer-app **empty-env** sub e mode t h)
              (infer-slow env sub e mode t h)))
        (let* ((h (hash3 (sub-id sub) (env-id env) (expr-hash e)))
               (entry (infer-open-get **infer-open** h e sub env :check)))
          (when entry
            (let ((ty (admit entry))) (when ty (return-from infer ty))))
          (when (eq mode :only)
            (let ((entry (infer-open-get **infer-open** h e sub env :only)))
              (when entry (return-from infer (car entry)))))
          (if (app-p e)
              (infer-app env sub e mode nil h)
              (infer-slow env sub e mode nil h))))))
(declaim (notinline infer))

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

(defun infer-app (env sub e mode closed h)
  "Infer the application E on a memo miss (see INFER-SLOW; ENV is empty when
CLOSED).  The common spine uses bounded local recursion and no argument
vector; especially deep spines finish iteratively in the argument arena."
  (declare (type app e) (type (and fixnum unsigned-byte) h))
  (tick)
  (stat :infer-miss)
  (let* ((pb (if closed 0 (* 5 (logand (hash2 (expr-hash e) (sub-id sub))
                                      (1- (ash 1 +infer-proj-bits+))))))
         (cp (sub-prefix sub))
         (op (env-prefix cp env))
         (mark **scoped**))
    (declare (fixnum pb))
    (unless closed
      (let ((vec **infer-proj**))
        (stat :iproj)
        (when (and (eq (svref vec pb) e) (eq (svref vec (+ pb 1)) sub)
                   (not (and (eq (svref vec (+ pb 4)) :only) (eq mode :check)))
                   (agree (svref vec (+ pb 2)) env (support e)))
          (let* ((entry (svref vec (+ pb 3))) (ty (admit entry)))
            (when ty
              (stat :iproj-hit)
              (infer-open-put **infer-open** h e sub env mode entry)
              (return-from infer-app ty))))))
    (labels ((infer-argument (ft a)
               (let ((p (if (= (vkind ft) +pi+) ft (whnf ft))))
                 (unless (= (vkind p) +pi+) (kfail "function expected"))
                 (if (bvar-p a)
                     ;; A variable: its value and type from one environment lookup.
                     (let ((v (env-get env (bvar-idx a))))
                       (when (eq mode :check)
                         (let ((at (if (= (vkind v) +local+) (vlocal-type v) (vtype v))))
                           (unless (def-eq at (vpi-dom p)) (kfail "application type mismatch"))))
                       (inst-pi-memo p (if (uses-arg (vpi-body p)) v **dummy**)))
                     (if (eq mode :check)
                         ;; INFER and EV of A inline, sharing their memo key's hash.
                         (flet ((check (at)
                                  (unless (def-eq at (vpi-dom p)) (kfail "application type mismatch"))))
                           (declare (inline check))
                           (if (= 0 (expr-bvr a))
                               (let ((h (hfin (hfold cp (expr-hash a)))))
                                 (stat :infer)
                                 (check (let ((entry (infer-closed-get **infer-closed** h a sub :check)))
                                          (or (and entry (admit entry))
                                              (if (app-p a)
                                                  (infer-app **empty-env** sub a :check t h)
                                                  (infer-slow env sub a :check t h)))))
                                 (inst-pi-memo
                                  p (if (uses-arg (vpi-body p))
                                        (progn
                                          (stat :ev-closed)
                                          (or (eval-closed-get **eval-closed** h a sub)
                                              (progn (stat :ev-closed-miss)
                                                     (eval-closed-put **eval-closed** h a sub
                                                                      (ev-miss **empty-env** sub a)))))
                                        **dummy**)))
                               (let ((h (hfin (hfold op (expr-hash a)))))
                                 (stat :infer)
                                 (check (let ((entry (infer-open-get **infer-open** h a sub env :check)))
                                          (or (and entry (admit entry))
                                              (if (app-p a)
                                                  (infer-app env sub a :check nil h)
                                                  (infer-slow env sub a :check nil h)))))
                                 (inst-pi-memo
                                  p (if (uses-arg (vpi-body p))
                                        (progn
                                          (stat :ev-open)
                                          (or (eval-open-get **eval-open** h a sub env)
                                              (progn (stat :ev-open-miss)
                                                     (ev-open-miss env sub a h))))
                                        **dummy**)))))
                         (inst-pi-memo p (if (uses-arg (vpi-body p))
                                             (ev-inline env sub a cp op)
                                             **dummy**))))))
             (wide (x)
               (declare (type app x))
               (let ((n 0) (f x))
                 (declare (fixnum n))
                 (loop while (app-p f) do (incf n) (setf f (app-fn (truly-the app f))))
                 (with-args (args base end n)
                   (let ((y x))
                     (loop for i of-type fixnum from (1- end) downto base
                           do (raw-set args i (app-arg (truly-the app y)))
                              (setf y (app-fn (truly-the app y)))))
                   (let ((start base) (ft nil))
                     (declare (fixnum start))
                     (setf ft
                           (if (and (lam-p f) (eq mode :check))
                               (prog1 (infer-redex env sub (binder-dom f) (binder-body f)
                                                   (svref args base))
                                 (setf start (1+ start)))
                               (locally (declare (inline infer)) (infer env sub f mode))))
                     (loop for i of-type fixnum from start below end
                           do (setf ft (infer-argument ft (svref args i))))
                     ft))))
             (spine (x depth)
               (declare (type app x) (fixnum depth))
               (let ((f (app-fn x)) (a (app-arg x)))
                 (if (and (lam-p f) (eq mode :check))
                     (infer-redex env sub (binder-dom f) (binder-body f) a)
                     (infer-argument (if (app-p f)
                                         (if (= depth 128)
                                             (wide f)
                                             (spine f (1+ depth)))
                                         (locally (declare (inline infer)) (infer env sub f mode)))
                                     a)))))
      (let* ((ty (spine e 0))
             (entry (cons ty (if (or (not (eq mode :check)) (= **scoped** mark)) nil **uparams**))))
        (if closed
            (infer-closed-put **infer-closed** h e sub mode entry)
            (let ((vec **infer-proj**))
              (infer-open-put **infer-open** h e sub mode entry)
              (raw-set vec pb e) (raw-set vec (+ pb 1) sub) (raw-set vec (+ pb 2) env)
              (raw-set vec (+ pb 3) entry) (raw-set vec (+ pb 4) mode)))
        ty))))

(defun nat-typed-p (ty)
  (and (const-p ty) (eq (const-name ty) *n-nat*)))

(defun store-inferred (e sub env mode closed entry)
  (if closed
      (infer-closed-put **infer-closed** (hash2 (sub-id sub) (expr-hash e)) e sub mode entry)
      (infer-open-put **infer-open** (hash3 (sub-id sub) (env-id env) (expr-hash e))
                      e sub env mode entry)))

(defun infer-slow (env sub e mode closed h)
  "Infer E, not an application (see INFER-APP), on a memo miss.  H is its
table hash: of SUB and E when CLOSED, else of SUB, ENV and E."
  (declare (type (and fixnum unsigned-byte) h))
  (tick)
  (stat :infer-miss)
  (let* ((raw env)
         (env (cond (closed **empty-env**)
                    ((or (lam-p e) (pi-p e) (let-e-p e)) (trim env e))
                    (t env)))
         ;; The table hash under the trimmed environment.
         (ht (if (or closed (eq env raw)) h (hash3 (sub-id sub) (env-id env) (expr-hash e))))
         (mark **scoped**))
    (declare (type (and fixnum unsigned-byte) ht))
    (when (and (not closed) (not (eq env raw)))
      (let* ((entry (infer-open-get **infer-open** ht e sub env :check))
             (ty (and entry (admit entry))))
        (unless ty
          (when (eq mode :only)
            (let ((o (infer-open-get **infer-open** ht e sub env :only)))
              (when o (setf entry o ty (car o))))))
        (when ty
          (infer-open-put **infer-open** h e sub raw mode entry)
          (return-from infer-slow ty))))
    (let* ((check (eq mode :check))
           (ty
             (expr-case e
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
      (cond (closed (infer-closed-put **infer-closed** h e sub mode entry))
            ((eq env raw) (infer-open-put **infer-open** h e sub env mode entry))
            (t (infer-open-put **infer-open** ht e sub env mode entry)
               (infer-open-put **infer-open** h e sub raw mode entry)))
      ty)))
