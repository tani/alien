(defpackage #:alien/src/nbe/infer
  (:use #:common-lisp)
  (:import-from #:alien/src/shared/package #:kfail)
  (:import-from #:alien/src/shared/name #:*n-nat* #:*n-string* #:name #:name-to-string)
  (:import-from #:alien/src/shared/level #:*level-zero* #:level-equiv #:level-has-param #:level-params-ok-p
    #:level-to-string #:level-zero-p #:mk-imax #:mk-succ)
  (:shadowing-import-from #:alien/src/shared/expr #:pi #:sort)
  (:import-from #:alien/src/shared/expr #:app #:app-arg #:app-expression-p #:app-fn #:binder-body #:binder-dom
    #:bvar #:bvar-expression-p #:bvar-idx #:const #:const-levels #:const-name #:const-p #:expr #:expr-bvr
    #:expr-hash #:get-app-num-args #:lam #:lam-expression-p #:lam-p #:let-e #:let-e-body #:let-e-p #:let-e-type
    #:let-e-val #:natlit #:pi-p #:proj #:proj-idx #:proj-sname #:proj-struct #:shared-spine-p
    #:sort-level #:strlit #:truly-the)
  (:import-from #:alien/src/shared/env #:cinfo-ctors #:cinfo-kind #:cinfo-lparams #:cinfo-nindices #:cinfo-nparams
    #:find-const)
  (:import-from #:alien/src/nbe/package #:def-eq #:infer #:is-prop #:vtype)
  (:import-from #:alien/src/nbe/value #:**app-memo** #:**dummy** #:**empty-env**
    #:**infer-closed** #:**infer-open** #:**inst-cache** #:**lambda-checks** #:**probing** #:**scoped**
    #:**uparams** #:lambda-checks-get #:lambda-checks-put #:+const+ #:+lam+ #:+local+ #:+nat+ #:+pi+
    #:+proj+ #:+sort+ #:+str+ #:app-memo-index #:args-of #:define-mtab #:eframe-vals #:enode-head
    #:enode-p #:enode-tail #:env #:env-get #:env-open #:env-push #:expr-case #:fresh-local #:head-of
    #:infer-closed-get #:infer-closed-put #:infer-open-get #:infer-open-put #:inst-cache-get #:inst-cache-put
    #:konst #:lazy #:lazy-env #:lazy-expr #:lazy-sub
    #:memo-pointer-pair
    #:mk-app #:mk-frame #:mk-lam #:mk-lazy #:mk-pi #:mk-proj-head #:mk-sort #:neutral-p #:raw-set #:stat #:sub
    #:scope-names #:scope-within-p #:subst-level #:subst-levels #:tick #:val #:val-ty #:vapp-args #:vapp-head
    #:vconst-levels
    #:vconst-name #:vid #:vkind #:vlam-body #:vlam-dom #:vlam-env #:vlam-sub #:vlam-typed #:vlocal #:vlocal-type
    #:vopen #:vpi #:vpi-body #:vpi-dom #:vpi-env #:vpi-inst-arg #:vpi-inst-result #:vpi-sub #:vpi-typed
    #:vproj-idx #:vproj-sname #:vproj-struct #:vsort-level #:with-args)
  (:import-from #:alien/src/nbe/eval #:agree #:apply-vec #:closed-expr-hash #:const-type #:do-proj #:env-prefix
    #:ev #:ev-closed-memo #:ev-memo #:ev-open-memo #:force #:inst #:inst-pi #:memo-expr-hash #:open-expr-hash
    #:sub-prefix #:support #:trim #:uses-arg)
  (:import-from #:alien/src/nbe/whnf #:whnf)
  (:import-from #:alien/src/nbe/conv #:binder-local #:restoring-depth)
  (:export #:ensure-sort #:store-inferred #:subst-locals))

(in-package #:alien/src/nbe/infer)
(declaim (optimize (speed 3) (safety 0) (debug 0) (space 0) (compilation-speed 0)))

;;; Type inference.  MODE is :CHECK (check the term and compute its type) or
;;; :ONLY (compute the type of a term known to be well typed).
;;;
;;; A checked type is cached with the universe parameters it relied on (NIL
;;; when it relied on none): it answers in a later declaration whose
;;; parameters include them.

(defun ensure-sort (v)
  "Return V's universe level, reducing V to a sort if necessary."
  (if (= (vkind v) +sort+)
      (vsort-level v)
      (let ((w (whnf v)))
        (if (= (vkind w) +sort+) (vsort-level w) (kfail "type expected")))))

(defun is-prop (ty)
  "Whether the type TY is a proposition."
  (let ((s (whnf (vtype ty))))
    (and (= (vkind s) +sort+)
         (let ((l (vsort-level s))) (or (level-zero-p l) (level-equiv l *level-zero*))))))

(defun check-level (l)
  "Check L's universe parameters and record any dependence on their scope."
  (when (level-has-param l)
    (incf **scoped**)
    (unless (and **uparams** (level-params-ok-p l (scope-names **uparams**)))
      (kfail "undeclared universe parameter in ~A" (level-to-string l)))))

(declaim (inline within))
(defun within (scope)
  "Whether every name of a cached entry's SCOPE is in the current universe scope."
  (or (null scope) (eq scope **uparams**) (scope-within-p scope)))

(declaim (inline admit))
(defun admit (entry)
  "The type of a cached ENTRY (TYPE . SCOPE) when its scope is included in the current one."
  (let ((scope (cdr entry)))
    (cond ((null scope) (car entry))
          ((within scope) (incf **scoped**) (car entry))
          (t nil))))

(defun literal-type (name)
  "Return the builtin type of a literal, checking its universe."
  (let* ((ty (konst name '())) (s (vtype ty)))
    (unless (def-eq s (mk-sort (mk-succ *level-zero*))) (kfail "invalid literal type"))
    ty))

;;; ------------------------------------------------------------------
;;; Types of values

(defun inst-pi-uncached (p x)
  "Instantiate P at X after missing its one-entry memo."
  (declare (type vpi p))
  (if (vpi-typed p)
      (inst-pi p x)
      (let* ((hash (memo-pointer-pair p x))
             (result (inst-cache-get **inst-cache** hash p x)))
        (unless result
          (stat :inst-miss)
          (setf result (inst-cache-put **inst-cache** hash p x (inst-pi p x))))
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

(declaim (inline function-pi type-of-pi vtype-uncached))
(defun function-pi (type)
  "Expose the Pi binder of a function type or signal an application error."
  (let ((pi (if (= (vkind type) +pi+) type (whnf type))))
    (unless (= (vkind pi) +pi+) (kfail "function expected"))
    pi))

(defun type-of-pi (v)
  "Return the sort of Pi value V."
  (let ((domain-sort (ensure-sort (vtype (vpi-dom v))))
        (body-sort
          (restoring-depth
            (let ((local (binder-local (vpi-dom v))))
              (ensure-sort (vtype (inst-pi v local)))))))
    (mk-sort (mk-imax domain-sort body-sort))))

(declaim (ftype (function (val) val) type-of-application))

(defun vtype-uncached (v)
  "Compute and record the type of V on a value-type cache miss."
  (tick)
  (stat :type-miss)
  (let* ((kind (vkind v))
         (ty
           (cond
             ((= kind +sort+) (mk-sort (mk-succ (vsort-level v))))
             ((= kind +nat+) (literal-type *n-nat*))
             ((= kind +str+) (literal-type *n-string*))
             ((= kind +pi+) (type-of-pi v))
             ((= kind +lam+)
              (mk-pi (force (vlam-dom v)) (vlam-env v) (vlam-sub v) (vlam-body v) t))
             ((= kind +const+) (const-type v))
             ((= kind +local+) (vlocal-type v))
             ((= kind +proj+) (proj-type (vproj-sname v) (vproj-idx v) (vproj-struct v)))
             (t (type-of-application v)))))
    (setf (val-ty v) ty)))

(defun vtype (v)
  "Return the memoized or inferred type of value V."
  (or (val-ty v) (vtype-uncached v)))

(declaim (inline check-proposition-field))
(defun check-proposition-field (pi prop)
  "Require the domain of PI to live in Prop when projecting from Prop."
  (when (and prop (not (is-prop (vpi-dom pi))))
    (kfail "invalid projection from a proposition")))

(defun projection-field-type (constructor-type sname idx s prop)
  "Instantiate earlier dependent fields and return field IDX's checked type."
  (declare (fixnum idx))
  (let ((pi constructor-type))
    (dotimes (i idx)
      (setf pi (whnf pi))
      (unless (= (vkind pi) +pi+) (kfail "invalid projection"))
      (if (uses-arg (vpi-body pi))
          (progn
            (check-proposition-field pi prop)
            (setf pi (inst-pi pi (do-proj sname i s))))
          (setf pi (inst-pi pi **dummy**))))
    (setf pi (whnf pi))
    (unless (= (vkind pi) +pi+) (kfail "invalid projection"))
    (check-proposition-field pi prop)
    (vpi-dom pi)))

(defun projection-constructor-type (sname structure head)
  "Return SNAME's sole constructor type with the structure parameters applied."
  (let* ((ic (find-const sname)) (args (args-of structure)))
    (unless (and ic (eq (cinfo-kind ic) :induct) (= (length (cinfo-ctors ic)) 1) (= (cinfo-nindices ic) 0))
      (kfail "invalid projection: ~A is not a structure" (name-to-string sname)))
    (unless (= (length args) (cinfo-nparams ic))
      (kfail "invalid projection: bad parameters"))
    (let ((pi (const-type (konst (first (cinfo-ctors ic)) (vconst-levels head)))))
      (loop for arg across args
        do (unless (= (vkind pi) +pi+) (setf pi (whnf pi)))
           (unless (= (vkind pi) +pi+) (kfail "invalid projection"))
           (setf pi (inst-pi pi arg)))
      pi)))

(defun proj-type (sname idx s)
  "Check projection IDX from structure value S and return its field type."
  (declare (fixnum idx))
  (let* ((raw (vtype s)) (prop (is-prop raw)) (structure (whnf raw))
         (head (head-of structure)))
    (unless (and (= (vkind head) +const+) (eq (vconst-name head) sname))
      (kfail "invalid projection: structure type expected"))
    (projection-field-type (projection-constructor-type sname structure head) sname idx s prop)))

;;; ------------------------------------------------------------------
;;; Zeta: let-bound locals replaced by their values

(define-mtab (zeta-memo :barrier t) val)

(defun zeta (x v ty)
  "Substitute the value V for the let-bound local X in TY."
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
  "Substitute in Y once per open value, sharing closed values and memo hits."
  (declare (type val y))
  (if (not (vopen y))
      y
      (let ((hy (vid y)))
        (or (zeta-memo-get memo hy y)
            (zeta-memo-put memo hy y (%subst-local-open memo x v binds y))))))

(defun subst-value-vector (memo x v binds args)
  "Substitute in ARGS, copying the vector only when an element changes."
  (declare (simple-vector args))
  (let ((result args))
    (loop for arg across args for i of-type fixnum from 0
      do (let ((value (%subst-local-val memo x v binds arg)))
           (unless (eq arg value)
             (when (eq result args) (setf result (copy-seq args)))
             (setf (svref result i) value))))
    result))

(defun subst-neutral-head (memo x v binds head)
  "Replace a let local or the subject of a neutral projection."
  (cond
    ((and (null binds) (eq head x)) v)
    ((and binds (= (vkind head) +local+))
     (let ((binding (assoc head binds :test #'eq))) (if binding (cdr binding) head)))
    ((= (vkind head) +proj+)
     (let* ((subject (vproj-struct head))
            (value (%subst-local-val memo x v binds subject)))
       (if (eq subject value) head (do-proj (vproj-sname head) (vproj-idx head) value))))
    (t head)))

(defun subst-neutral (memo x v binds y)
  "Substitute in a neutral application and reduce it if its head becomes a function."
  (let* ((head (head-of y)) (args (args-of y))
         (new-args (subst-value-vector memo x v binds args))
         (new-head (subst-neutral-head memo x v binds head)))
    (cond ((and (eq new-head head) (eq new-args args)) y)
          ((neutral-p new-head) (mk-app new-head new-args 0 (length new-args)))
          (t (apply-vec new-head new-args)))))

(defun subst-pi (memo x v binds y)
  "Substitute in a Pi domain and its captured environment."
  (let ((domain (%subst-local-val memo x v binds (vpi-dom y)))
        (env (%subst-local-env memo x v binds (vpi-env y))))
    (if (and (eq domain (vpi-dom y)) (eq env (vpi-env y)))
        y
        (mk-pi domain env (vpi-sub y) (vpi-body y) (vpi-typed y)))))

(defun subst-lambda (memo x v binds y)
  "Substitute in the captured environments of a lambda and its lazy domain."
  (let* ((lazy (vlam-dom y))
         (domain-env (%subst-local-env memo x v binds (lazy-env lazy)))
         (env (%subst-local-env memo x v binds (vlam-env y))))
    (if (and (eq domain-env (lazy-env lazy)) (eq env (vlam-env y)))
        y
        (let ((domain (mk-lazy domain-env (lazy-sub lazy) (lazy-expr lazy))))
          (mk-lam domain env (vlam-sub y) (vlam-body y) (vlam-typed y))))))

(defun %subst-local-open (memo x v binds y)
  "Rebuild the parts of open Y that reference the substituted locals."
  (declare (type val y))
  (tick)
  (let ((kind (vkind y)))
    (cond ((>= kind +const+) (subst-neutral memo x v binds y))
          ((= kind +pi+) (subst-pi memo x v binds y))
          ((= kind +lam+) (subst-lambda memo x v binds y))
          (t y))))

(defun %subst-local-env (memo x v binds env)
  "Replace let-bound locals in the captured slots of ENV."
  (declare (type env env))
  (cond
    ((not (env-open env)) env)
    ((enode-p env)
     (let ((tail (%subst-local-env memo x v binds (enode-tail env)))
           (head (%subst-local-val memo x v binds (enode-head env))))
       (if (and (eq tail (enode-tail env)) (eq head (enode-head env)))
           env
           (env-push tail head))))
    (t
     (let* ((vals (eframe-vals env)) (result (subst-value-vector memo x v binds vals)))
       (if (eq result vals) env (mk-frame result (length result) (some #'vopen result)))))))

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
(declaim (inline bound-value-type infer-closed-at-hash infer))
(defun bound-value-type (value)
  "Read the type of a bound value, using the local's stored type directly."
  (if (= (vkind value) +local+) (vlocal-type value) (vtype value)))

(defun infer-closed-at-hash (env sub e mode hash)
  "Infer closed E using its precomputed inference-table HASH."
  (declare (type (and fixnum unsigned-byte) hash))
  (or (infer-memo-probe mode
        (infer-closed-get **infer-closed** hash e sub :check)
        (infer-closed-get **infer-closed** hash e sub :only))
      (if (app-expression-p e)
          (infer-closed-app sub (truly-the app e) mode hash)
          (infer-slow env sub e mode t hash))))

(declaim (ftype (function (env sub app t) val) infer-app-spine))

(declaim (inline infer-row-type))
(defun infer-row-type (vec row env sub e mode)
  "Return the type in ROW if its environment, substitution and scope agree."
  (declare (simple-vector vec) (fixnum row))
  (stat :iproj)
  (when (and (eq (svref vec (+ row 3)) sub)
             (not (and (eq (svref vec (+ row 7)) :only) (eq mode :check))))
    (let ((saved (svref vec (+ row 4))))
      (when (or (eq saved env) (agree saved env (support e)))
        (let ((scope (svref vec (+ row 6))))
          (when (or (null scope) (within scope))
            (when scope (incf **scoped**))
            (unless (eq saved env) (raw-set vec (+ row 4) env))
            (stat :iproj-hit)
            (svref vec (+ row 5))))))))

(declaim (ftype (function (env sub app t) val) infer-open-app-miss))

(declaim (inline infer-open-app))
(defun infer-open-app (env sub e mode)
  "Infer an open application's type using the row indexed by its syntax."
  (declare (type env env) (type sub sub) (type app e))
  (let ((row (app-memo-index e)))
    (or (infer-row-type **app-memo** row env sub e mode)
        (infer-open-app-miss env sub e mode))))

(defmacro infer-open-memo (env sub e mode hash)
  "Check or infer open E; applications use their worker-local memo row."
  (let ((h (gensym "HASH")))
    `(if (app-expression-p ,e)
         (infer-open-app ,env ,sub (truly-the app ,e) ,mode)
         (let ((,h ,hash))
           (or (infer-memo-probe ,mode
                (infer-open-get **infer-open** ,h ,e ,sub ,env :check)
                (infer-open-get **infer-open** ,h ,e ,sub ,env :only))
               (infer-slow ,env ,sub ,e ,mode nil ,h))))))

(defun infer (env sub e mode)
  "Type E in ENV under SUB, validating it when MODE is :CHECK."
  (stat :infer)
  (cond ((bvar-expression-p e) (bound-value-type (env-get env (bvar-idx (truly-the bvar e)))))
        ((= 0 (expr-bvr e)) (infer-closed-at-hash env sub e mode (closed-expr-hash sub e)))
        (t (infer-open-memo env sub e mode (open-expr-hash env sub e)))))
(declaim (notinline infer))

(defun infer-binder (env sub dom body mode)
  "Infer BODY with a canonical local of type DOM added to ENV."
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

(declaim (inline check-app-domain))
(defun check-app-domain (at dom)
  "Require the argument type AT to agree with the function domain DOM."
  (unless (or (eq at dom) (def-eq at dom)) (kfail "application type mismatch")))

(defun checked-binder-domain (env sub annotation domain)
  "Validate a binder annotation against DOMAIN and return its semantic type."
  (ensure-sort (infer env sub annotation :check))
  (let ((type (ev env sub annotation)))
    (check-app-domain type domain)
    type))

(defun check-lambda-argument-miss (env sub e domain)
  "Check consecutive lambdas directly against the expected function type."
  (restoring-depth
    (loop while (lam-expression-p e)
      do (tick)
         (let* ((lam (truly-the lam e)) (pi (function-pi domain))
                (type (checked-binder-domain env sub (binder-dom lam) (vpi-dom pi)))
                (local (binder-local type)))
           (setf e (binder-body lam)
                env (env-push env local)
                domain (inst-pi-memo pi local))))
    (check-app-domain (infer env sub e :check) domain)))

(defun check-lambda-argument (env sub e domain)
  "Reuse a checked lambda under an environment agreeing on its full syntax support."
  (let* ((key (logxor (memo-pointer-pair e domain) (memo-pointer-pair sub e)))
         (entry (lambda-checks-get **lambda-checks** key e domain sub))
         (scope (and entry (cdr entry))))
    (cond
      ((and entry
            (or (eq (car entry) env) (agree (car entry) env (support e)))
            (within scope))
       (when scope (incf **scoped**)))
      (t
       (let ((mark **scoped**))
         (check-lambda-argument-miss env sub e domain)
         (lambda-checks-put **lambda-checks** key e domain sub
           (cons env (and (/= **scoped** mark) **uparams**))))))))

(declaim (inline checked-argument bound-app-argument infer-app-argument))
(defun checked-argument (env sub a domain used cp op)
  "Check A against DOMAIN, sharing the evaluation hash if its value is needed."
  (declare (type (and fixnum unsigned-byte) cp op))
  (stat :infer)
  (when (lam-expression-p a)
    (check-lambda-argument env sub a domain)
    (return-from checked-argument (if used (ev env sub a) **dummy**)))
  (if (= 0 (expr-bvr a))
      (let ((hash (memo-expr-hash cp a)))
        (check-app-domain (infer-closed-at-hash env sub a :check hash) domain)
        (if used (ev-closed-memo sub a hash) **dummy**))
      (if used
          (let ((hash (memo-expr-hash op a)))
            (check-app-domain (infer-open-memo env sub a :check hash) domain)
            (ev-open-memo env sub a hash))
          (progn
            (check-app-domain (infer-open-memo env sub a :check (memo-expr-hash op a)) domain)
            **dummy**))))

(defun bound-app-argument (env a mode dom used)
  "Check a bound argument in :CHECK mode and return its value when used."
  (if (and (not used) (not (eq mode :check)))
      **dummy**
      (let ((value (env-get env (bvar-idx a))))
        (when (eq mode :check)
          (check-app-domain (bound-value-type value) dom))
        (if used value **dummy**))))

(declaim (inline checked-spine-value))
(defun checked-spine-value (env sub a mode dom body cp op)
  "Check an argument and evaluate it when its codomain uses the bound slot."
  (declare (type expr a body) (type (and fixnum unsigned-byte) cp op))
  (let ((used (uses-arg body)))
    (cond ((bvar-expression-p a) (bound-app-argument env a mode dom used))
          ((eq mode :check) (checked-argument env sub a dom used cp op))
          (used (ev-memo env sub a cp op))
          (t **dummy**))))

(defun infer-app-argument (env sub ft a mode cp op)
  "Check application argument A against FT and instantiate its codomain."
  (declare (type env env) (type sub sub) (type val ft) (type expr a)
           (type (and fixnum unsigned-byte) cp op))
  (let ((pi (function-pi ft)))
    (inst-pi-memo pi (checked-spine-value env sub a mode (vpi-dom pi) (vpi-body pi) cp op))))

(declaim (inline infer-cold-chain))
(declaim (inline cold-pi-at))
(defun cold-pi-at (p arg)
  "Fuse only a fresh argument without an existing semantic instantiation."
  (declare (type vpi p) (type val arg))
  (let ((last (vpi-inst-arg p)))
    (unless (or (eq last arg) (and (eq last :spine-seen) (eq (vpi-inst-result p) arg)))
      (let ((stored
             (and last (inst-cache-get **inst-cache** (memo-pointer-pair p arg) p arg))))
        (cond (stored (setf (vpi-inst-arg p) arg (vpi-inst-result p) stored) nil)
              (t (setf (vpi-inst-arg p) :spine-seen (vpi-inst-result p) arg) t))))))

(declaim (inline follow-value-pis))
(defun follow-value-pis (p wrapper x args i end)
  "Consume an already evaluated neutral spine without building or evaluating
intermediate domains."
  (declare (type vpi p) (type expr wrapper) (type val x)
           (simple-vector args) (fixnum i end))
  (let ((closure-sub (vpi-sub p)) (capture (vpi-env p)))
    (loop
      (setf capture (if (= 0 (expr-bvr wrapper)) **empty-env** (env-push capture x)))
      (let ((body (binder-body (truly-the pi wrapper))))
        (setf x (truly-the val (svref args i)))
        (incf i)
        (unless (and (< i end) (pi-p body))
          (return (values (inst capture closure-sub body nil x) i)))
        (setf wrapper body)))))

(defun type-of-application (v)
  "Infer a neutral application's type by instantiating its head's binders."
  (declare (type val v))
  (let* ((type (vtype (vapp-head v))) (args (vapp-args v))
         (end (length args)) (i 0))
    (declare (simple-vector args) (fixnum i end))
    (loop while (< i end)
      do (let* ((p (function-pi type)) (body (vpi-body p))
              (arg (truly-the val (svref args i))))
           (if (and (< (the fixnum (+ i 1)) end) (not (vpi-typed p)) (pi-p body)
                (not **probing**) (cold-pi-at p arg))
               (multiple-value-setq (type i)
                (follow-value-pis p body arg args (1+ i) end))
               (setf type (inst-pi-memo p arg) i (1+ i)))))
    type))

(defun infer-cold-chain (env sub p wrapper x args i end mode cp op)
  "Consume consecutive plain Pi binders without allocating the intermediate closures."
  (declare (type vpi p) (type expr wrapper) (type val x) (simple-vector args)
           (fixnum i end) (type (and fixnum unsigned-byte) cp op))
  (let ((closure-sub (vpi-sub p)) (capture (vpi-env p)))
    (loop
      (setf capture (if (= 0 (expr-bvr wrapper)) **empty-env** (env-push capture x)))
      (let* ((pi (truly-the pi wrapper))
             (domain (ev capture closure-sub (binder-dom pi)))
             (body (binder-body pi)))
        (setf x (checked-spine-value env sub (svref args i) mode domain body cp op))
        (incf i)
        (unless (and (< i end) (pi-p body))
          (return (values (inst capture closure-sub body nil x) i)))
        (setf wrapper body)))))

(declaim (inline collect-infer-arguments infer-remaining-arguments infer-unary-app))
;; Restrict recursive splits to a bounded prefix, even on extremely deep
;; spines. Probes keep the original grouping and fuel accounting.
(defconstant +max-shared-prefix+ 32)

(defun collect-infer-arguments (e args base end)
  "Return the head or a reusable prefix and the first argument index after it."
  (declare (simple-vector args) (fixnum base end))
  (loop for i of-type fixnum downfrom (1- end) to base
    do (raw-set args i (app-arg (truly-the app e)))
       (setf e (app-fn (truly-the app e)))
       (when (and (<= 2 (- i base) +max-shared-prefix+)
                (shared-spine-p (truly-the app e)) (not **probing**))
         (return-from collect-infer-arguments (values e i))))
  (values e base))

(defmacro consume-inference-spine (env sub ty args start end mode cp op)
  "Iterate in one checking mode, using Pi fusion when admissible."
  (let ((i (gensym "INDEX")) (p (gensym "PI")) (body (gensym "BODY")) (arg (gensym "ARG")))
    `(loop for ,i of-type fixnum = ,start then ,i while (< ,i ,end)
      do (let* ((,p (function-pi ,ty)) (,body (vpi-body ,p))
              (,arg (checked-spine-value ,env ,sub (svref ,args ,i) ,mode (vpi-dom ,p) ,body ,cp ,op)))
           (if (and (< (the fixnum (+ ,i 1)) ,end) (not (vpi-typed ,p))
                (pi-p ,body) (not **probing**) (cold-pi-at ,p ,arg))
               (multiple-value-setq (,ty ,i)
                (infer-cold-chain ,env ,sub ,p ,body ,arg ,args
                (the fixnum (1+ ,i)) ,end ,mode ,cp ,op))
               (setf ,ty (inst-pi-memo ,p ,arg) ,i (1+ ,i)))))))

(defun infer-remaining-arguments (env sub ty args start end mode)
  "Instantiate TY with the argument slice ARGS[START, END)."
  (declare (simple-vector args) (fixnum start end))
  (let* ((cp (sub-prefix sub)) (op (env-prefix cp env)))
    (if (eq mode :check)
        (consume-inference-spine env sub ty args start end :check cp op)
        (consume-inference-spine env sub ty args start end :only cp op)))
  ty)

(defun infer-app-long-spine (env sub e mode)
  "Infer a multi-argument spine through the shared argument stack."
  (declare (type env env) (type sub sub) (type app e))
  (with-args (args base end (get-app-num-args e))
    (multiple-value-bind (head offset) (collect-infer-arguments e args base end)
      (declare (fixnum offset))
      (let* ((redex (and (lam-expression-p head) (eq mode :check)))
             (ty (if redex
                (infer-redex env sub (binder-dom (truly-the lam head))
                (binder-body (truly-the lam head)) (svref args offset))
                (locally (declare (inline infer)) (infer env sub head mode))))
             (start (if redex (1+ offset) offset)))
        (infer-remaining-arguments env sub ty args start end mode)))))

(defun infer-unary-app (env sub f a mode)
  "Infer the head and consume one argument without reserving stack slots."
  (let* ((type (locally (declare (inline infer)) (infer env sub f mode)))
         (cp (sub-prefix sub)) (op (env-prefix cp env)))
    (if (eq mode :check)
        (infer-app-argument env sub type a :check cp op)
        (infer-app-argument env sub type a :only cp op))))

(declaim (inline infer-app-spine))
(defun infer-app-spine (env sub e mode)
  "Infer E from head to arguments, checking lambda redexes under canonical locals."
  (declare (type env env) (type sub sub) (type app e))
  (let ((f (app-fn e)) (a (app-arg e)))
    (cond ((app-expression-p f) (infer-app-long-spine env sub e mode))
          ((and (lam-expression-p f) (eq mode :check))
           (infer-redex env sub
            (binder-dom (truly-the lam f)) (binder-body (truly-the lam f)) a))
          (t (infer-unary-app env sub f a mode)))))

(defun infer-open-app-miss (env sub e mode)
  "Infer an open application's type on a row miss and record it in the row."
  (declare (type env env) (type sub sub) (type app e))
  (let ((row (app-memo-index e)) (mark **scoped**))
    (tick)
    (stat :infer-miss)
    (let* ((type (infer-app-spine env sub e mode)) (vec **app-memo**))
      (raw-set vec (+ row 3) sub)
      (raw-set vec (+ row 4) env)
      (raw-set vec (+ row 5) type)
      (raw-set vec (+ row 6) (and (eq mode :check) (/= **scoped** mark) **uparams**))
      (raw-set vec (+ row 7) mode)
      type)))

(defun infer-closed-app (sub e mode hash)
  "Infer a closed application's type and record its checking scope."
  (declare (type sub sub) (type app e) (type (and fixnum unsigned-byte) hash))
  (tick)
  (stat :infer-miss)
  (let* ((mark **scoped**) (type (infer-app-spine **empty-env** sub e mode))
         (scope (and (eq mode :check) (/= **scoped** mark) **uparams**)))
    (infer-closed-put **infer-closed** hash e sub mode (cons type scope))
    type))

(defun nat-typed-p (ty)
  "Whether TY is syntactically the Nat constant."
  (and (const-p ty) (eq (const-name ty) *n-nat*)))

(defun store-inferred (e sub env mode closed entry)
  "Store ENTRY in the raw closed or open inference table for E."
  (if closed
      (infer-closed-put **infer-closed** (closed-expr-hash sub e) e sub mode entry)
      (infer-open-put **infer-open** (open-expr-hash env sub e) e sub env mode entry)))

(declaim (inline infer-const-expr infer-lambda-expr infer-pi-expr check-let-value infer-let-expr
          infer-proj-expr infer-nonapplication inference-environment reuse-trimmed-type cache-inference-miss))
(defun infer-const-expr (sub e check)
  "Look up a constant and instantiate its type after validating its universe arguments."
  (let ((constant (find-const (const-name e))) (levels (const-levels e)))
    (unless constant (kfail "unknown constant '~A'" (name-to-string (const-name e))))
    (unless (= (length levels) (length (cinfo-lparams constant)))
      (kfail "incorrect number of universe levels for ~A" (name-to-string (const-name e))))
    (when check (mapc #'check-level levels))
    (const-type (konst (const-name e) (subst-levels levels sub)))))

(defun infer-lambda-expr (env sub e check)
  "Check a lambda and build its Pi type with an inferred codomain."
  (let ((domain (ev env sub (binder-dom e))))
    (when check
      (ensure-sort (infer env sub (binder-dom e) :check))
      (infer-binder env sub domain (binder-body e) :check))
    (mk-pi domain env sub (binder-body e) t)))

(defun infer-pi-expr (env sub e mode)
  "Return the sort of Pi expression E by inferring its domain and codomain sorts."
  (let* ((domain (binder-dom e))
         (s1 (ensure-sort (infer env sub domain mode)))
         (value (ev env sub domain))
         (s2 (ensure-sort (infer-binder env sub value (binder-body e) mode))))
    (mk-sort (mk-imax s1 s2))))

(defun check-let-value (env sub e)
  "Check E's let-bound value against its declared type and return that type."
  (ensure-sort (infer env sub (let-e-type e) :check))
  (let ((type (ev env sub (let-e-type e)))
        (actual (infer env sub (let-e-val e) :check)))
    (unless (def-eq actual type) (kfail "let value type mismatch"))
    type))

(defun infer-let-expr (env sub e mode)
  "Infer a let body, keeping a checked Nat binding local during literal folding."
  (let* ((check (eq mode :check))
         (type (when check (check-let-value env sub e)))
         (value (ev env sub (let-e-val e)))
         (body (let-e-body e)))
    (if (and check (nat-typed-p (let-e-type e)))
        (let* ((local (fresh-local type value))
               (ty (infer (env-push env local) sub body :check)))
          (zeta local value ty))
        (infer (env-push env value) sub body mode))))

(defun infer-proj-expr (env sub e check)
  "Check a projection's subject and return the corresponding field type."
  (let ((subject (proj-struct e)))
    (when check (infer env sub subject :check))
    (vtype (mk-proj-head (proj-sname e) (proj-idx e) (ev env sub subject)))))

(defun infer-nonapplication (env sub e mode)
  "Compute E's type when E is not an application."
  (let ((check (eq mode :check)))
    (expr-case e
      (sort
       (when check (check-level (sort-level e)))
       (mk-sort (mk-succ (subst-level (sort-level e) sub))))
      (const (infer-const-expr sub e check))
      (lam (infer-lambda-expr env sub e check))
      (pi (infer-pi-expr env sub e mode))
      (let-e (infer-let-expr env sub e mode))
      (proj (infer-proj-expr env sub e check))
      (natlit (literal-type *n-nat*))
      (strlit (literal-type *n-string*))
      (bvar (vtype (env-get env (bvar-idx e))))
      (t (kfail "unexpected term in a declaration")))))

(defun inference-environment (env e closed)
  "Select the empty or trimmed environment for a compound inference miss."
  (cond (closed **empty-env**)
        ((or (lam-p e) (pi-p e) (let-e-p e)) (trim env e))
        (t env)))

(defun reuse-trimmed-type (env raw sub e mode hash trimmed-hash)
  "Reuse a memo under the trimmed environment, also caching it under RAW."
  (declare (type (and fixnum unsigned-byte) hash trimmed-hash))
  (let* ((entry (infer-open-get **infer-open** trimmed-hash e sub env :check))
         (type (and entry (admit entry))))
    (unless type
      (when (eq mode :only)
        (let ((only (infer-open-get **infer-open** trimmed-hash e sub env :only)))
          (when only (setf entry only type (car only))))))
    (when type (infer-open-put **infer-open** hash e sub raw mode entry))
    type))

(defun cache-inference-miss (ty env raw sub e mode closed hash trimmed-hash mark)
  "Store TY with its universe scope and both raw and trimmed keys where needed."
  (declare (type (and fixnum unsigned-byte) hash trimmed-hash) (fixnum mark))
  (let ((entry (cons ty (when (and (eq mode :check) (/= **scoped** mark)) **uparams**))))
    (cond (closed (infer-closed-put **infer-closed** hash e sub mode entry))
          ((eq env raw) (infer-open-put **infer-open** hash e sub env mode entry))
          (t
           (infer-open-put **infer-open** trimmed-hash e sub env mode entry)
           (infer-open-put **infer-open** hash e sub raw mode entry))))
  ty)

(defun infer-slow (env sub e mode closed hash)
  "Infer non-application E on a raw memo miss."
  (declare (type (and fixnum unsigned-byte) hash))
  (tick)
  (stat :infer-miss)
  (let* ((raw env)
         (env (inference-environment raw e closed))
         (trimmed (and (not closed) (not (eq env raw))))
         (trimmed-hash (if trimmed (open-expr-hash env sub e) hash))
         (mark **scoped**))
    (or (and trimmed (reuse-trimmed-type env raw sub e mode hash trimmed-hash))
        (let ((type (infer-nonapplication env sub e mode)))
          (cache-inference-miss type env raw sub e mode closed hash trimmed-hash mark)))))
