(defpackage #:clean/src/nbe/decl
  (:use #:common-lisp)
  (:import-from #:clean/src/shared/package #:kfail)
  (:import-from #:clean/src/shared/level #:*level-zero* #:level #:level-equiv #:level-zero-p #:mk-imax)
  (:shadowing-import-from #:clean/src/shared/expr #:sort)
  (:import-from #:clean/src/shared/expr #:binder-body #:binder-dom #:expr-bvr #:lam-p #:pi-p)
  (:import-from #:clean/src/shared/env #:cinfo-kind #:cinfo-lparams #:cinfo-type #:cinfo-value)
  (:import-from #:clean/src/nbe/package #:def-eq #:infer)
  (:import-from #:clean/src/nbe/value #:**empty-env** #:**id-sub** #:**infer-closed** #:**ready** #:**scoped**
    #:**uparams** #:canonical-uparams #:env #:env-push #:infer-closed-get #:mk-sort #:nbe-declaration-reset
    #:nbe-reset #:tick)
  (:import-from #:clean/src/nbe/eval #:closed-expr-hash #:ev)
  (:import-from #:clean/src/nbe/conv #:binder-local #:restoring-depth)
  (:import-from #:clean/src/nbe/infer #:ensure-sort #:store-inferred)
  ;; Load the derivation implementations declared in the recursive NbE protocol.
  (:import-from #:clean/src/nbe/derive)
  (:export #:check-ordinary))

(in-package #:clean/src/nbe/decl)
(declaim (optimize (speed 3) (safety 0) (debug 0) (space 0) (compilation-speed 0)))

;;; Ordinary declarations.

(defun check-sort-of (ty)
  "Check the closed type TY and return the universe in which it lives."
  (ensure-sort (infer **empty-env** **id-sub** ty :check)))

(defun telescope-sort (ty)
  "Check the domains of TY under canonical locals and return its universe."
  (let ((env **empty-env**) (e ty) (sorts '()))
    (loop while (pi-p e)
      do (tick)
         (let ((domain (binder-dom e)))
           (push (ensure-sort (infer env **id-sub** domain :check)) sorts)
           (setf env (env-push env (binder-local (ev env **id-sub** domain))))
           (setf e (binder-body e))))
    (let ((level (ensure-sort (infer env **id-sub** e :check))))
      (dolist (sort sorts level) (setf level (mk-imax sort level))))))

(defun check-telescope (ty)
  "The sort of TY, checked binder by binder under canonical locals, so that
the value check reuses the type check's caches."
  (if (or (/= 0 (expr-bvr ty)) (not (pi-p ty))
          (infer-closed-get **infer-closed** (closed-expr-hash **id-sub** ty) ty **id-sub** :check))
      (check-sort-of ty)
      (restoring-depth
        (let* ((mark **scoped**) (level (telescope-sort ty))
               (params (unless (= **scoped** mark) **uparams**)))
          (store-inferred ty **id-sub** **empty-env** :check t (cons (mk-sort level) params))
          level))))

(defun check-value-body (v ty env domains)
  "Compare V's inferred type with TY and check lambda domains deferred in DOMAINS."
  (let ((vt (infer env **id-sub** v :check)))
    (loop for (dom denv expected) in domains
      do (unless (def-eq dom (ev denv **id-sub** expected))
           (kfail "declaration type mismatch")))
    (unless (def-eq vt (ev env **id-sub** ty))
      (kfail "declaration type mismatch"))))

(defun check-value (v ty)
  "Check that the value V has type TY.  A lambda domain equal to the type's
own domain needs no check, since the type is well formed."
  (restoring-depth
    (let ((env **empty-env**) (doms '()))
      (loop while (and (lam-p v) (pi-p ty))
        do (let* ((a (binder-dom v)) (b (binder-dom ty)) (dom (ev env **id-sub** a)))
             (unless (eq a b)
               (ensure-sort (infer env **id-sub** a :check))
               (push (list dom env b) doms))
             (setf env (env-push env (binder-local dom)))
             (setf v (binder-body v) ty (binder-body ty))))
      (check-value-body v ty env doms))))

(defun check-ordinary (c)
  "Check an axiom, definition, theorem or opaque constant."
  (unless **ready** (nbe-reset))
  (nbe-declaration-reset)
  (setf **uparams** (canonical-uparams (cinfo-lparams c)))
  (handler-bind ((serious-condition (lambda (e) (declare (ignore e)) (setf **ready** nil))))
    (ecase (cinfo-kind c)
      (:axiom (check-sort-of (cinfo-type c)))
      ((:def :opaque) (check-telescope (cinfo-type c))
       (check-value (cinfo-value c) (cinfo-type c)))
      (:thm
       (let ((l (check-telescope (cinfo-type c))))
         (unless (or (level-zero-p l) (level-equiv l *level-zero*))
           (kfail "theorem type must be a proposition")))
       (check-value (cinfo-value c) (cinfo-type c))))))

