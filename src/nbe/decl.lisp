(in-package #:clean-nbe)
(declaim (optimize (speed 3) (safety 0) (debug 0) (space 0) (compilation-speed 0)))

;;; Declarations, and the command line entry point.

(defun check-sort-of (ty)
  (ensure-sort (infer **empty-env** **id-sub** ty :check)))

(defun check-telescope (ty)
  "The sort of TY, checked binder by binder under canonical locals, so that
the value check reuses the type check's caches."
  (if (or (/= 0 (expr-bvr ty)) (not (pi-p ty))
          (infer-closed-get **infer-closed** (hash2 0 (expr-hash ty)) ty **id-sub** :check))
      (check-sort-of ty)
      (restoring-depth
        (let ((mark **scoped**) (env **empty-env**) (e ty) (sorts '()))
          (loop while (pi-p e)
                do (tick)
                   (push (ensure-sort (infer env **id-sub** (binder-dom e) :check)) sorts)
                   (let ((x (binder-local (ev env **id-sub** (binder-dom e)))))
                     (setf env (env-push env x) e (binder-body e))))
          (let ((l (ensure-sort (infer env **id-sub** e :check))))
            (dolist (s sorts) (setf l (mk-imax s l)))
            (store-inferred ty **id-sub** **empty-env** :check t
                            (cons (mk-sort l) (if (= **scoped** mark) nil **uparams**)))
            l)))))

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
                 (setf env (env-push env (binder-local dom))
                       v (binder-body v) ty (binder-body ty))))
      (let ((vt (infer env **id-sub** v :check)))
        (loop for (dom denv b) in doms
              do (unless (def-eq dom (ev denv **id-sub** b))
                   (kfail "declaration type mismatch")))
        (unless (def-eq vt (ev env **id-sub** ty))
          (kfail "declaration type mismatch"))))))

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
      (:thm (let ((l (check-telescope (cinfo-type c))))
              (unless (or (level-zero-p l) (level-equiv l *level-zero*))
                (kfail "theorem type must be a proposition")))
       (check-value (cinfo-value c) (cinfo-type c))))))

;;; ------------------------------------------------------------------
;;; Entry point: clean's driver, with this checker for the ordinary
;;; declarations.  The tables are global, so the run uses one worker.

(defun install ()
  (setf clean::*ordinary-checker* #'check-ordinary
        clean::*session-hook* #'nbe-reset
        clean::*force-shared-input* t
        clean::*shared-input-p* t
        clean::**import-supports** t
        clean::*worker-arena-bytes* (let ((s (uiop:getenv "CLEAN_NBE_ARENA_MB")))
                                      (ash (if (and s (plusp (length s))) (parse-integer s) 4096) 20))
        **table-scale** (let ((s (uiop:getenv "CLEAN_NBE_SCALE")))
                          (if (and s (plusp (length s))) (parse-integer s) 16))
        **ready** nil))

(defun main (&optional (args (uiop:command-line-arguments)))
  (install)
  (let ((rest '()))
    (loop while args
          do (let ((a (pop args)))
               (if (or (string= a "-j") (string= a "--jobs"))
                   (pop args)
                   (push a rest))))
    (unwind-protect (clean::main (list* "-j" "1" (nreverse rest)))
      (report-stats))))

(defun toplevel ()
  (handler-case (main)
    (clean::invalid-declaration (e)
      (format *error-output* "~&error: ~A~%" e)
      (sb-ext:exit :code 1 :abort t))
    (kernel-error (e)
      (format *error-output* "~&fatal: ~A~%" (kernel-error-message e))
      (sb-ext:exit :code 3 :abort t))
    (sb-sys:interactive-interrupt ()
      (sb-ext:exit :code 130 :abort t))))
