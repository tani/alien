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

(defun inst-pi-uncached (p x)
  "The codomain of Pi value P at X, checking the one-entry memo first."
  (declare (type vpi p))
  (if (vpi-typed p)
      (inst-pi p x)
      (let* ((h (hash2 (vid p) (vid x)))
             (result (or (inst-cache-get **inst-cache** h p x)
                         (progn
                           (stat :inst-miss)
                           (inst-cache-put **inst-cache** h p x (inst-pi p x))))))
        (setf (vpi-inst-arg p) x
              (vpi-inst-result p) result)
        result)))

(declaim (inline inst-pi-memo))
(defun inst-pi-memo (p x)
  "The codomain of the Pi value P at X."
  (declare (type vpi p))
  (stat :inst)
  (if (eq (vpi-inst-arg p) x)
      (vpi-inst-result p)
      (inst-pi-uncached p x)))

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

(declaim (inline %subst-local-val))
(defun %subst-local-val (memo x v binds y)
  (declare (type val y))
  (if (not (vopen y))
      y
      (let ((hy (vid y)))
        (or (zeta-memo-get memo hy y)
            (zeta-memo-put memo hy y (%subst-local-open memo x v binds y))))))

(defun %subst-local-open (memo x v binds y)
  (declare (type val y))
  (tick)
  (let ((k (vkind y)))
    (cond
      ((>= k +const+)
       (let* ((h (head-of y)) (args (args-of y))
              (vs (map 'simple-vector
                       (lambda (a) (%subst-local-val memo x v binds a)) args))
              (nh (if binds
                      (let ((b (and (= (vkind h) +local+)
                                    (assoc h binds :test #'eq))))
                        (cond (b (cdr b))
                              ((= (vkind h) +proj+)
                               (let ((s1 (%subst-local-val memo x v binds (vproj-struct h))))
                                 (if (eq s1 (vproj-struct h)) h
                                     (do-proj (vproj-sname h) (vproj-idx h) s1))))
                              (t h)))
                      (cond ((eq h x) v)
                            ((= (vkind h) +proj+)
                             (let ((s1 (%subst-local-val memo x v binds (vproj-struct h))))
                               (if (eq s1 (vproj-struct h)) h
                                   (do-proj (vproj-sname h) (vproj-idx h) s1))))
                            (t h)))))
         (cond ((and (eq nh h) (every #'eq vs args)) y)
               ((neutral-p nh) (mk-app nh vs 0 (length vs)))
               (t (apply-vec nh vs)))))
      ((= k +pi+)
       (let ((d1 (%subst-local-val memo x v binds (vpi-dom y)))
             (env (%subst-local-env memo x v binds (vpi-env y))))
         (if (and (eq d1 (vpi-dom y)) (eq env (vpi-env y)))
             y
             (mk-pi d1 env (vpi-sub y) (vpi-body y) (vpi-typed y)))))
      ((= k +lam+)
       (let* ((l (vlam-dom y))
              (le (%subst-local-env memo x v binds (lazy-env l)))
              (env (%subst-local-env memo x v binds (vlam-env y))))
         (if (and (eq le (lazy-env l)) (eq env (vlam-env y)))
             y
             (mk-lam (mk-lazy le (lazy-sub l) (lazy-expr l)) env (vlam-sub y)
                     (vlam-body y) (vlam-typed y)))))
      (t y))))

(defun %subst-local-env (memo x v binds env)
  (declare (type env env))
  (if (not (env-open env))
      env
      (if (enode-p env)
          (let ((tail (%subst-local-env memo x v binds (enode-tail env)))
                (head (%subst-local-val memo x v binds (enode-head env))))
            (if (and (eq tail (enode-tail env)) (eq head (enode-head env)))
                env
                (env-push tail head)))
          (let* ((vals (eframe-vals env))
                 (vs (map 'simple-vector
                          (lambda (a) (%subst-local-val memo x v binds a)) vals)))
            (if (every #'eq vs vals)
                env
                (mk-frame vs (length vs) (some #'vopen vs)))))))

(defun %subst-locals (x v binds ty)
  "The shared substitution walk.  NIL BINDS selects the single X/V hot path."
  (%subst-local-val (make-zeta-memo 64) x v binds ty))

;;; ------------------------------------------------------------------
;;; Inference

(defmacro infer-memo-probe (mode check-probe only-probe)
  "An admitted :CHECK type, or an :ONLY type when MODE requests it.
CHECK-PROBE and ONLY-PROBE are the corresponding table lookups."
  (let ((entry (gensym "ENTRY")))
    `(let ((,entry ,check-probe))
       (or (and ,entry (admit ,entry))
           (and (eq ,mode :only)
                (let ((,entry ,only-probe))
                  (and ,entry (car ,entry))))))))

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
        (let* ((h (closed-expr-hash sub e))
               (ty (infer-memo-probe mode
                     (infer-closed-get **infer-closed** h e sub :check)
                     (infer-closed-get **infer-closed** h e sub :only))))
          (when ty (return-from infer ty))
          (if (app-p e)
              (infer-app **empty-env** sub e mode t h)
              (infer-slow env sub e mode t h)))
        (let* ((h (open-expr-hash env sub e))
               (ty (infer-memo-probe mode
                     (infer-open-get **infer-open** h e sub env :check)
                     (infer-open-get **infer-open** h e sub env :only))))
          (when ty (return-from infer ty))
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

(declaim (inline infer-app-projection infer-app-store))
(defun infer-app-projection (env sub e mode h pb)
  "The projected type of open application E, or NIL on a projection miss.
PB is E's projection bucket and H its raw open inference memo hash."
  (declare (type env env) (type sub sub) (type app e) (fixnum pb)
           (type (and fixnum unsigned-byte) h))
  (let ((vec **infer-proj**))
    (stat :iproj)
    (when (and (eq (svref vec pb) e) (eq (svref vec (+ pb 1)) sub)
               (not (and (eq (svref vec (+ pb 4)) :only) (eq mode :check)))
               (agree (svref vec (+ pb 2)) env (support e)))
      (let* ((entry (svref vec (+ pb 3))) (ty (admit entry)))
        (when ty
          (stat :iproj-hit)
          (infer-open-put **infer-open** h e sub env mode entry)
          ty)))))

(defun infer-app-store (env sub e mode closed h pb mark ty)
  "Memoize application type TY and its projection, returning TY."
  (declare (type env env) (type sub sub) (type app e) (fixnum pb mark)
           (type (and fixnum unsigned-byte) h))
  (let ((entry (cons ty (if (or (not (eq mode :check)) (= **scoped** mark)) nil **uparams**))))
    (if closed
        (infer-closed-put **infer-closed** h e sub mode entry)
        (let ((vec **infer-proj**))
          (infer-open-put **infer-open** h e sub env mode entry)
          (raw-set vec pb e) (raw-set vec (+ pb 1) sub) (raw-set vec (+ pb 2) env)
          (raw-set vec (+ pb 3) entry) (raw-set vec (+ pb 4) mode)))
    ty))

(declaim (inline check-app-domain))
(defun check-app-domain (at dom)
  (unless (def-eq at dom) (kfail "application type mismatch")))

(declaim (inline infer-app-argument))
(defun infer-app-argument (env sub ft a mode cp op)
  "Infer application argument A against FT and instantiate its codomain."
  (declare (type env env) (type sub sub) (type val ft) (type expr a)
           (type (and fixnum unsigned-byte) cp op))
  (let ((p (if (= (vkind ft) +pi+) ft (whnf ft))))
    (declare (type vpi p))
    (unless (= (vkind p) +pi+) (kfail "function expected"))
    (let ((dom (vpi-dom p)) (used (uses-arg (vpi-body p))))
      (if (bvar-p a)
          ;; Avoid even the environment lookup for an ignored :ONLY argument.
          (if (and (not used) (not (eq mode :check)))
              (inst-pi-memo p **dummy**)
              (let ((v (env-get env (bvar-idx a))))
                (when (eq mode :check)
                  (check-app-domain
                   (if (= (vkind v) +local+) (vlocal-type v) (vtype v)) dom))
                (inst-pi-memo p (if used v **dummy**))))
          (if (eq mode :check)
              ;; INFER and EV of A share their memo key's hash.
              (if (= 0 (expr-bvr a))
                  (let ((h (memo-expr-hash cp a)))
                    (stat :infer)
                    (let ((entry (infer-closed-get **infer-closed** h a sub :check)))
                      (check-app-domain
                       (or (and entry (admit entry))
                           (if (app-p a)
                               (infer-app **empty-env** sub a :check t h)
                               (infer-slow env sub a :check t h)))
                       dom))
                    (inst-pi-memo p (if used (ev-closed-memo sub a h) **dummy**)))
                  (let ((h (memo-expr-hash op a)))
                    (stat :infer)
                    (let ((entry (infer-open-get **infer-open** h a sub env :check)))
                      (check-app-domain
                       (or (and entry (admit entry))
                           (if (app-p a)
                               (infer-app env sub a :check nil h)
                               (infer-slow env sub a :check nil h)))
                       dom))
                    (inst-pi-memo p (if used (ev-open-memo env sub a h) **dummy**))))
              (inst-pi-memo p (if used (ev-memo env sub a cp op) **dummy**)))))))

(defun infer-app-long-spine (env sub e mode)
  "Infer a multi-argument spine through the argument arena."
  (declare (type env env) (type sub sub) (type app e))
  (with-args (args base end (get-app-num-args e))
    (let ((f e) (start base))
      (declare (fixnum start))
      (loop for i of-type fixnum downfrom (1- end) to base
        do (raw-set args i (app-arg (truly-the app f)))
           (setf f (app-fn (truly-the app f))))
      (let ((ft (if (and (lam-p f) (eq mode :check))
                    (prog1 (infer-redex env sub (binder-dom f) (binder-body f) (svref args base))
                      (incf start))
                    (locally (declare (inline infer)) (infer env sub f mode)))))
        (with-hk (k)
          (let* ((cp (sub-prefix sub k)) (op (env-prefix cp env k)))
            (loop for i of-type fixnum from start below end
              do (setf ft (infer-app-argument env sub ft (svref args i) mode cp op)))))
        ft))))

(defun infer-app-spine (env sub e mode)
  "Infer E left to right, avoiding the arena for an immediate unary application."
  (declare (type env env) (type sub sub) (type app e))
  (let ((f (app-fn e)) (a (app-arg e)))
    (cond ((app-p f) (infer-app-long-spine env sub e mode))
          ((and (lam-p f) (eq mode :check))
           (infer-redex env sub (binder-dom f) (binder-body f) a))
          (t (let ((ft (locally (declare (inline infer)) (infer env sub f mode))))
               (with-hk (k)
                 (let* ((cp (sub-prefix sub k)) (op (env-prefix cp env k)))
                   (infer-app-argument env sub ft a mode cp op))))))))

(defun infer-app (env sub e mode closed h)
  "Infer application E on a memo miss (see INFER-SLOW; ENV is empty when
CLOSED).  Every spine is iterative and uses the shared argument arena."
  (declare (type env env) (type sub sub) (type app e)
           (type (and fixnum unsigned-byte) h))
  (tick)
  (stat :infer-miss)
  (let ((pb (if closed 0 (* 5 (logand (hash2 (expr-hash e) (sub-id sub))
                                     (1- (ash 1 +infer-proj-bits+))))))
        (mark **scoped**))
    (declare (fixnum pb mark))
    (or (and (not closed) (infer-app-projection env sub e mode h pb))
        (infer-app-store env sub e mode closed h pb mark
                         (infer-app-spine env sub e mode)))))

(defun nat-typed-p (ty)
  (and (const-p ty) (eq (const-name ty) *n-nat*)))

(defun store-inferred (e sub env mode closed entry)
  (if closed
      (infer-closed-put **infer-closed** (closed-expr-hash sub e) e sub mode entry)
      (infer-open-put **infer-open** (open-expr-hash env sub e)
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
         (ht (if (or closed (eq env raw)) h (open-expr-hash env sub e)))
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
