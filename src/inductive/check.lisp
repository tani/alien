(defpackage #:clean/src/inductive/check
  (:use #:common-lisp)
  (:import-from #:clean/src/shared/package #:kfail)
  (:import-from #:clean/src/shared/name #:*n-eq* #:*n-eq-refl* #:*n-quot* #:*n-quot-ind* #:*n-quot-lift*
    #:*n-quot-mk* #:name-to-string)
  (:import-from #:clean/src/shared/level #:mk-param)
  (:import-from #:clean/src/shared/expr #:*prop* #:expr-equal #:mk-app #:mk-bvar #:mk-const #:mk-pi #:mk-sort)
  (:import-from #:clean/src/shared/env #:cinfo-added #:cinfo-block #:cinfo-ctors #:cinfo-kind #:cinfo-lparams
    #:cinfo-name #:cinfo-quot-kind #:cinfo-type #:find-const #:get-const #:ind-block-ctors #:ind-block-recs
    #:ind-block-types)
  (:import-from #:clean/src/inductive/tc #:*scope-tokens* #:ensure-sort #:infer #:with-lparams)
  (:import-from #:clean/src/inductive/inductive #:check-inductive-block)
  (:export #:check-special-decl #:mark-added))

(in-package #:clean/src/inductive/check)
(declaim (optimize (speed 3) (safety 0) (debug 0)
          (space 0) (compilation-speed 0)))

;;; Declaration checking and the quotient primitives.

(defun check-type-expr (ty)
  "Ensure that the expression TY is a well-formed type."
  (ensure-sort (infer ty nil)))

(defun expected-eq-refl-type (u)
  "Construct the type of Eq.refl, with universe U."
  (let* ((eq-head (mk-const *n-eq* (list u)))
         (relation (mk-app eq-head (mk-bvar 1)))
         (x (mk-bvar 0)))
    (mk-pi (mk-sort u) (mk-pi (mk-bvar 0) (mk-app (mk-app relation x) x)))))

(defun check-eq-type ()
  "Quot requires Eq.{u} : {α : Sort u} → α → α → Prop with Eq.refl."
  (let ((eq-c (find-const *n-eq*)))
    (unless (and eq-c (eq (cinfo-kind eq-c) :induct) (= (length (cinfo-lparams eq-c)) 1))
      (kfail "quotient types require Eq"))
    (let* ((u (mk-param (first (cinfo-lparams eq-c))))
           (want (mk-pi (mk-sort u) (mk-pi (mk-bvar 0) (mk-pi (mk-bvar 1) *prop*)))))
      (unless (expr-equal (cinfo-type eq-c) want) (kfail "unexpected type for Eq"))
      (unless (and (= (length (cinfo-ctors eq-c)) 1) (eq (first (cinfo-ctors eq-c)) *n-eq-refl*))
        (kfail "unexpected constructors for Eq"))
      (let* ((refl (get-const *n-eq-refl*))
             (refl-universe (mk-param (first (cinfo-lparams refl)))))
        (unless (expr-equal (cinfo-type refl) (expected-eq-refl-type refl-universe))
          (kfail "unexpected type for Eq.refl"))))))

(defun quot-at (head type-index relation-index)
  "Apply a quotient primitive HEAD to its type and relation bound variables."
  (mk-app (mk-app head (mk-bvar type-index)) (mk-bvar relation-index)))

(defun quot-lift-respect-type (v)
  "Construct the proof that the function being lifted respects the relation."
  (let* ((lifted-function (mk-bvar 3))
         (relation (quot-at (mk-bvar 4) 1 0))
         (f-left (mk-app lifted-function (mk-bvar 2)))
         (f-right (mk-app lifted-function (mk-bvar 1)))
         (eq-head (mk-app (mk-const *n-eq* (list v)) (mk-bvar 4)))
         (conclusion (mk-app (mk-app eq-head f-left) f-right)))
    (mk-pi (mk-bvar 3) (mk-pi (mk-bvar 4) (mk-pi relation conclusion)))))

(defun quot-lift-type-body (quot v)
  "Construct the remaining Quot.lift binders under the type and relation."
  (let ((function-type (mk-pi (mk-bvar 2) (mk-bvar 1)))
        (respect (quot-lift-respect-type v))
        (result (mk-pi (quot-at quot 4 3) (mk-bvar 3))))
    (mk-pi (mk-sort v) (mk-pi function-type (mk-pi respect result)))))

(defun quot-ind-type-body (quot u)
  "Construct the motive, constructor case, and result of Quot.ind."
  (let* ((motive (mk-pi (quot-at quot 1 0) *prop*))
         (ctor (quot-at (mk-const *n-quot-mk* (list u)) 3 2))
         (ctor-applied (mk-app ctor (mk-bvar 0)))
         (case-type (mk-pi (mk-bvar 2) (mk-app (mk-bvar 1) ctor-applied)))
         (result (mk-pi (quot-at quot 3 2) (mk-app (mk-bvar 2) (mk-bvar 0)))))
    (mk-pi motive (mk-pi case-type result))))

(defun quot-expected-type (kind lparams)
  "Construct the kernel signature of the quotient primitive KIND."
  (let* ((u (mk-param (first lparams)))
         (rel (mk-pi (mk-bvar 0) (mk-pi (mk-bvar 1) *prop*)))
         (quot (mk-const *n-quot* (list u)))
         (body
           (ecase kind
             (:type (mk-sort u))
             (:ctor (mk-pi (mk-bvar 1) (quot-at quot 2 1)))
             (:lift (quot-lift-type-body quot (mk-param (second lparams))))
             (:ind (quot-ind-type-body quot u)))))
    (mk-pi (mk-sort u) (mk-pi rel body))))

(defun check-quot (c)
  "Check a quotient declaration against the primitive signature and name."
  (check-eq-type)
  (let* ((kind (cinfo-quot-kind c))
         (want-name (ecase kind (:type *n-quot*) (:ctor *n-quot-mk*) (:lift *n-quot-lift*) (:ind *n-quot-ind*)))
         (nlp (if (eq kind :lift) 2 1)))
    (unless (eq (cinfo-name c) want-name)
      (kfail "quotient kind does not match name ~A" (name-to-string (cinfo-name c))))
    (unless (= (length (cinfo-lparams c)) nlp)
      (kfail "bad universe parameters for ~A" (name-to-string (cinfo-name c))))
    (check-type-expr (cinfo-type c))
    (let ((want (quot-expected-type kind (cinfo-lparams c))))
      (unless (expr-equal (cinfo-type c) want)
        (kfail "unexpected type for quotient primitive ~A" (name-to-string (cinfo-name c)))))))

(defun check-special-decl (c)
  "Check an inductive block or quotient primitive under its universe parameters."
  (let ((*scope-tokens* (make-hash-table :test 'equal)))
    (with-lparams ((cinfo-lparams c))
      (ecase (cinfo-kind c)
        (:quot (check-quot c))
        (:induct (check-inductive-block (cinfo-block c)))))))

(defun mark-added (c)
  "Mark C and its generated inductive constants visible."
  (if (eq (cinfo-kind c) :induct)
      (let ((b (cinfo-block c)))
        (dolist (x (append (ind-block-types b) (ind-block-ctors b) (ind-block-recs b)))
          (setf (cinfo-added x) t)))
      (setf (cinfo-added c) t)))
