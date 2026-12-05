;;;; clean-nbe — a value-based (normalization by evaluation) kernel for clean.
;;;;
;;;; Definitions, theorems, axioms and opaque constants are checked by
;;;; evaluating their syntax into values: closures over environments of
;;;; values, with universe substitutions applied lazily.  Values are
;;;; hash-consed and carry their own memos (weak head normal forms, delta
;;;; unfoldings, types), and the tables outlive a declaration, so later
;;;; declarations reuse what earlier ones computed.  The design follows
;;;; nano-lean's value checker.  Import, names, levels, the environment and
;;;; inductive blocks come from clean.

(defpackage #:clean-nbe
  (:use #:common-lisp)
  (:shadowing-import-from #:clean #:sort #:pi)
  (:import-from
   #:clean
   ;; utilities
   #:kfail #:mix #:truly-the #:fx+ #:while #:generic-arithmetic #:nat=
   #:kernel-error #:kernel-error-message
   ;; expressions
   #:expr #:expr-info #:expr-hash #:expr-bvr #:expr-checked-type
   #:bvar #:bvar-p #:bvar-idx #:sort-p #:sort-level
   #:const #:const-p #:const-name #:const-levels
   #:app #:app-p #:app-fn #:app-arg #:get-app-num-args
   #:binder #:binder-dom #:binder-body #:lam #:lam-p #:pi-p
   #:let-e #:let-e-p #:let-e-type #:let-e-val #:let-e-body
   #:natlit #:natlit-p #:natlit-val #:strlit #:strlit-p #:strlit-val
   #:proj #:proj-p #:proj-sname #:proj-idx #:proj-struct #:fvar-p
   ;; names
   #:name #:name-hash #:name-id #:name-decl #:name-nat-op #:name-to-string
   ;; levels
   #:level #:level-kind #:level-a #:level-b #:level-hash #:level-has-param
   #:level-zero-p #:level-succ-p #:level-max-p #:level-imax-p #:level-param-p
   #:*level-zero* #:mk-succ #:mk-max #:mk-imax #:mk-param
   #:level-equiv #:level-leq #:level-geq #:level-instantiate #:level-params-ok-p
   #:level-normalize #:level-to-string
   ;; environment
   #:cinfo #:cinfo-kind #:cinfo-name #:cinfo-lparams #:cinfo-type #:cinfo-value
   #:cinfo-hints #:cinfo-pos #:cinfo-added #:cinfo-nparams #:cinfo-nindices
   #:cinfo-result-level #:cinfo-ctors #:cinfo-is-rec #:cinfo-induct #:cinfo-cidx
   #:cinfo-nfields #:cinfo-nmotives #:cinfo-nminors #:cinfo-rules #:cinfo-k
   #:cinfo-quot-kind #:find-const #:get-const #:*visible-limit* #:is-structure-like
   #:rec-rule-ctor #:rec-rule-nfields #:rec-rule-rhs
   ;; builtin names
   #:*n-nat* #:*n-nat-zero* #:*n-nat-succ* #:*n-string* #:*n-string-oflist*
   #:*n-char* #:*n-char-ofnat* #:*n-list-nil* #:*n-list-cons*
   #:*n-bool-true* #:*n-bool-false* #:*n-quot-mk*)
  (:export #:check-ordinary #:nbe-start #:nbe-reset #:nbe-release #:report-stats))
