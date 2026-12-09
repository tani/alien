(defpackage #:alien/src/io/nat-prelude
  (:use #:common-lisp)
  (:import-from #:alien/src/io/ndjson #:load-nat-reference #:load-ndjson)
  (:import-from #:alien/src/shared/expr #:expr-equal)
  (:import-from #:alien/src/shared/name #:name-decl #:name-nat-op)
  (:import-from #:alien/src/shared/env #:cinfo-all #:cinfo-cidx #:cinfo-ctors #:cinfo-induct
    #:cinfo-is-rec #:cinfo-is-reflexive #:cinfo-k #:cinfo-kind #:cinfo-lparams #:cinfo-name #:cinfo-native-nat-op
    #:cinfo-nfields #:cinfo-nindices #:cinfo-nminors #:cinfo-nmotives #:cinfo-nnested #:cinfo-nparams
    #:cinfo-quot-kind #:cinfo-rules #:cinfo-type #:cinfo-value #:rec-rule-ctor #:rec-rule-nfields #:rec-rule-rhs)
  (:export #:load-checkable-export))

(in-package #:alien/src/io/nat-prelude)

(defmacro same-slots (a b &rest readers)
  "Compare the values returned by READERS on the bound objects A and B."
  `(and ,@(loop for reader in readers collect `(equal (,reader ,a) (,reader ,b)))))

(defun same-recursor-rule-p (a b)
  "Compare the constructor, arity and computation of two recursor rules."
  (and (same-slots a b rec-rule-ctor rec-rule-nfields)
       (expr-equal (rec-rule-rhs a) (rec-rule-rhs b))))

(defun same-recursor-p (a b)
  "Check that two recursors have the same reduction behavior."
  (let ((ra (cinfo-rules a)) (rb (cinfo-rules b)))
    (and (same-slots a b cinfo-all cinfo-k cinfo-nparams cinfo-nindices cinfo-nminors cinfo-nmotives)
         (= (length ra) (length rb))
         (every #'same-recursor-rule-p ra rb))))

(defun same-declaration-p (a b)
  "Check the type and computational content against the trusted prelude declaration."
  (and a (same-slots a b cinfo-kind cinfo-lparams)
       (expr-equal (cinfo-type a) (cinfo-type b))
       (case (cinfo-kind b)
         (:def (expr-equal (cinfo-value a) (cinfo-value b)))
         (:induct (same-slots a b cinfo-all cinfo-ctors cinfo-is-rec cinfo-is-reflexive
                    cinfo-nparams cinfo-nindices cinfo-nnested))
         (:ctor (same-slots a b cinfo-induct cinfo-cidx cinfo-nparams cinfo-nfields))
         (:rec (same-recursor-p a b))
         (:quot (same-slots a b cinfo-quot-kind))
         ((:axiom :thm :opaque) t))))

(defun matches-reference-p (reference matches)
  "Cache checks of reference declarations shared by several operations."
  (multiple-value-bind (matched present) (gethash reference matches)
    (if present matched
        (setf (gethash reference matches)
          (same-declaration-p (name-decl (cinfo-name reference)) reference)))))

(defun enable-native-nat-operations (references)
  "Enable a binary operation only after matching its full computational dependency closure."
  (let ((matches (make-hash-table :test 'eq)))
    (dolist (group references)
      (let* ((reference (car group)) (name (cinfo-name reference)))
        (when (and (matches-reference-p reference matches)
                   (every (lambda (dep) (matches-reference-p dep matches)) (cdr group)))
          (setf (cinfo-native-nat-op (name-decl name)) (name-nat-op name)))))))

(defun load-checkable-export (path)
  "Import PATH and establish which native arithmetic reductions are justified."
  ;; Both imports share interned names and universe levels for exact comparison.
  (let ((references (load-nat-reference)))
    (let ((decls (load-ndjson path :discard-importer t)))
      (enable-native-nat-operations references)
      decls)))
