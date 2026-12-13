(defpackage #:alien/src/inductive/inductive
  (:use #:common-lisp)
  (:import-from #:alien/src/shared/package #:fx+ #:kfail)
  (:import-from #:alien/src/shared/name #:*anonymous* #:*name-counter* #:mk-name #:name #:name-append-index #:name-decl
    #:name-replace-prefix #:name-to-string)
  (:import-from #:alien/src/shared/level #:*level-zero* #:level-a #:level-equiv #:level-geq #:level-not-zero-p
    #:level-param-p #:level-zero-p #:mk-param)
  (:shadowing-import-from #:alien/src/shared/expr #:pi)
  (:import-from #:alien/src/shared/expr #:abstract-fvars #:app #:app-arg #:app-fn #:app-p #:binder-bi
    #:binder-bname #:binder-body #:binder-dom #:const-levels #:const-name #:const-p #:expr-equal
    #:expr-has-const-p #:expr-to-string #:fvar-type #:get-app-args #:get-app-fn #:has-loose-bvars-p
    #:instantiate-lparams #:instantiate-rev #:instantiate1 #:lam #:lam-p #:let-e #:let-e-bname #:let-e-body
    #:let-e-type #:let-e-val #:mk-app #:mk-app-list #:mk-app-vec #:mk-binding-fvars #:mk-const #:mk-fvar #:mk-lam
    #:mk-lambda-fvars #:mk-let #:mk-pi #:mk-pi-fvars #:mk-proj #:mk-sort #:pi-p #:proj #:proj-idx #:proj-sname
    #:proj-struct #:sort-level #:sort-p #:with-memo)
  (:import-from #:alien/src/shared/env #:cinfo-added #:cinfo-all #:cinfo-cidx #:cinfo-ctors #:cinfo-induct
    #:cinfo-is-rec #:cinfo-is-reflexive #:cinfo-k #:cinfo-kind #:cinfo-lparams #:cinfo-name #:cinfo-nfields
    #:cinfo-nindices #:cinfo-nminors #:cinfo-nmotives #:cinfo-nnested #:cinfo-nparams #:cinfo-result-level
    #:cinfo-rules #:cinfo-type #:find-const #:get-const #:ind-block-ctors #:ind-block-recs #:ind-block-types
    #:make-cinfo #:rec-rule-ctor #:rec-rule-nfields #:rec-rule-rhs)
  (:import-from #:alien/src/inductive/tc #:*check-token* #:*lparams* #:check-token #:ensure-sort #:infer
    #:is-def-eq #:whnf #:with-lparams)
  (:export #:check-inductive-block))

(in-package #:alien/src/inductive/inductive)
(declaim (optimize (speed 3) (safety 0) (debug 0)
          (space 0) (compilation-speed 0))) ; see package.lisp

;;; Inductive declarations: the exported block (types, constructors and
;;; recursors) is not trusted. Types and constructors are checked, nested
;;; occurrences are eliminated into auxiliary types, recursors and their
;;; computation rules are regenerated and compared with the export.
;;; Follows Lean 4's inductive.cpp (add_inductive_fn, elim_nested_inductive).

(defstruct (itype (:copier nil))
  name type (ctors nil :type list))     ; ctors: list of (name . type)

(defstruct (ind-state (:conc-name ist-) (:copier nil))
  (lparams nil :type list) (levels nil :type list)
  (nparams 0 :type fixnum)
  (types #() :type simple-vector)       ; of itype
  (params #() :type simple-vector)      ; param fvars
  (ind-consts #() :type simple-vector)  ; const exprs
  (nindices #() :type simple-vector)    ; of fixnum
  (aux-declarations nil :type list)
  result-level is-not-zero elim-level k-target
  (rec-infos #() :type simple-vector))

(defstruct (rec-info (:copier nil))
  motive (indices nil :type list) major (minors nil :type list))

;;; ------------------------------------------------------------------
;;; Helpers

(defun ind-occ-p (st e)
  "Return true when E mentions a constant from the inductive block ST."
  (flet ((block-name-p (name)
           (find name (ist-ind-consts st)
             :key #'const-name :test #'eq)))
    (expr-has-const-p e #'block-name-p)))

(defun valid-ind-app-args-p (st args idx)
  "Check the arity and shared parameters of block application IDX."
  (declare (simple-vector args) (fixnum idx))
  (and (= (length args)
         (fx+ (ist-nparams st) (svref (ist-nindices st) idx)))
    (loop for i below (ist-nparams st)
      always (eq (svref args i) (svref (ist-params st) i)))))

(defun valid-ind-app-idx (st e)
  "If E is `I_idx params indices` for a type of the block, return idx."
  (declare (ind-state st))
  (multiple-value-bind (head args) (get-app-args e)
    (when (const-p head)
      (let ((idx (position head (ist-ind-consts st) :test #'eq)))
        (when (and idx (valid-ind-app-args-p st args idx))
          idx)))))

(defun open-rec-argument (ty)
  "Open the Pi telescope of recursive argument type TY."
  (let ((ty (whnf ty)))
    (loop while (pi-p ty)
      do (setf ty
           (whnf (instantiate1 (binder-body ty)
                (mk-fvar (binder-dom ty) nil (binder-bname ty))))))
    ty))

(defun rec-argument-idx (st ty)
  "Return the block index targeted by recursive argument type TY."
  (valid-ind-app-idx st (open-rec-argument ty)))

(defun check-positivity (st ty ctor-name i)
  "Validate argument I of CTOR-NAME and all later constructor arguments."
  (declare (fixnum i))
  (let ((ty (whnf ty)))
    (cond
      ((not (ind-occ-p st ty)))
      ((pi-p ty)
       (when (ind-occ-p st (binder-dom ty))
         (kfail "arg #~D of '~A' has a non positive occurrence of the datatypes being declared"
           (1+ i) (name-to-string ctor-name)))
       (check-positivity st
         (instantiate1 (binder-body ty) (mk-fvar (binder-dom ty)))
         ctor-name i))
      ((valid-ind-app-idx st ty))
      (t
       (kfail "arg #~D of '~A' has a non valid occurrence of the datatypes being declared"
         (1+ i) (name-to-string ctor-name))))))

;;; ------------------------------------------------------------------
;;; Types and constructors

(defun instantiate-shared-parameter (ty first i params)
  "Instantiate one shared inductive parameter and return its body and fvar."
  (let ((param (if first
                (mk-fvar (binder-dom ty) nil (binder-bname ty))
                (nth i params))))
    (unless (or first (is-def-eq (binder-dom ty) (fvar-type param)))
      (kfail "parameters of all inductive datatypes must match"))
    (values (instantiate1 (binder-body ty) param) param)))

(defun open-inductive-binders (st ty first params)
  "Open an inductive type, returning its result, parameters and index count."
  (let ((nparams (ist-nparams st)) (i 0) (nidx 0))
    (declare (fixnum i nidx))
    (ensure-sort (infer ty nil))
    (loop while (pi-p (setf ty (whnf ty)))
      do (if (< i nparams)
           (multiple-value-bind (body param)
               (instantiate-shared-parameter ty first i params)
             (setf ty body)
             (when first
               (setf params (append params (list param)))))
           (progn
             (setf ty (instantiate1 (binder-body ty)
                (mk-fvar (binder-dom ty) nil (binder-bname ty))))
             (incf nidx)))
         (incf i))
    (when (< i nparams)
      (kfail "number of parameters mismatch in inductive datatype declaration"))
    (values ty params nidx)))

(defun check-inductive-result (st ty first idx nidx)
  "Validate and record the result of type IDX in ST."
  (unless (sort-p ty)
    (if (has-loose-bvars-p ty)
      (kfail "invalid inductive datatype resultant type")
      (setf ty (ensure-sort ty))))
  (if first
    (setf (ist-result-level st) (sort-level ty)
      (ist-is-not-zero st) (level-not-zero-p (sort-level ty)))
    (unless (level-equiv (sort-level ty) (ist-result-level st))
      (kfail "mutually inductive types must live in the same universe")))
  (setf (svref (ist-nindices st) idx) nidx))

(defun check-inductive-types (st)
  "Check every datatype signature and derive shared parameter information."
  (let ((params '()))
    (declare (list params))
    (loop for it across (ist-types st)
      for first = t then nil
      for idx of-type fixnum from 0
      do (multiple-value-bind (ty new-params nidx)
             (open-inductive-binders st (itype-type it) first params)
           (when first
             (setf params new-params
               (ist-params st) (coerce params 'simple-vector)))
           (check-inductive-result st ty first idx nidx)))))

(defun instantiate-constructor-parameter (st ty ctor-name i)
  "Instantiate constructor parameter I and check its domain."
  (let ((param (svref (ist-params st) i)))
    (unless (is-def-eq (binder-dom ty) (fvar-type param))
      (kfail "arg #~D of '~A' does not match inductive datatype parameters"
        (1+ i) (name-to-string ctor-name)))
    (instantiate1 (binder-body ty) param)))

(defun instantiate-constructor-field (st ty ctor-name i)
  "Check and instantiate one non-parameter constructor field."
  (declare (ind-state st) (fixnum i))
  (let ((sort (ensure-sort (infer (binder-dom ty) nil))))
    (unless (or (level-geq (ist-result-level st) (sort-level sort))
              (level-zero-p (ist-result-level st)))
      (kfail
        "universe level of type_of(arg #~D) of '~A' is too big for the corresponding inductive datatype"
        (1+ i) (name-to-string ctor-name)))
    (check-positivity st (binder-dom ty) ctor-name i)
    (instantiate1 (binder-body ty)
      (mk-fvar (binder-dom ty) nil (binder-bname ty)))))

(defun open-constructor-binders (st ty ctor-name)
  "Check and instantiate all binders of constructor CTOR-NAME."
  (let ((i 0))
    (declare (fixnum i))
    (loop while (pi-p ty)
      do (setf ty
           (if (< i (ist-nparams st))
             (instantiate-constructor-parameter st ty ctor-name i)
             (instantiate-constructor-field st ty ctor-name i)))
         (incf i))
    ty))

(defun check-constructor (st ctor idx)
  "Check constructor CTOR and its return against block type IDX."
  (ensure-sort (infer (cdr ctor) nil))
  (let ((ty (open-constructor-binders st (cdr ctor) (car ctor))))
    (unless (eql (valid-ind-app-idx st ty) idx)
      (kfail "invalid return type for '~A'" (name-to-string (car ctor))))))

(defun check-constructors (st)
  "Check every constructor in declaration order."
  (loop for it across (ist-types st)
    for idx of-type fixnum from 0
    do (dolist (ctor (itype-ctors it))
         (check-constructor st ctor idx))))

(defun constructor-is-recursive-p (st ty)
  "Return true when a constructor type has a recursive field."
  (loop while (pi-p ty)
    thereis (ind-occ-p st (binder-dom ty))
    do (setf ty (binder-body ty))))

(defun block-is-rec (st)
  "Return true when any constructor has a recursive field."
  (loop for it across (ist-types st)
    thereis (loop for ctor in (itype-ctors it)
             thereis (constructor-is-recursive-p st (cdr ctor)))))

(defun constructor-is-reflexive-p (st ty)
  "Return true when a constructor has a higher-order recursive field."
  (loop while (pi-p ty)
    thereis (and (pi-p (binder-dom ty)) (ind-occ-p st (binder-dom ty)))
    do (setf ty (instantiate1 (binder-body ty) (mk-fvar (binder-dom ty))))))

(defun block-is-reflexive (st)
  "Return true when any constructor has a higher-order recursive field."
  (loop for it across (ist-types st)
    thereis (loop for ctor in (itype-ctors it)
             thereis (constructor-is-reflexive-p st (cdr ctor)))))

;;; ------------------------------------------------------------------
;;; Elimination level, K

(defun large-constructor-fields (st ty)
  "Open one constructor, returning its result and non-Prop fields."
  (let ((i 0) (to-check '()))
    (declare (fixnum i))
    (loop while (pi-p ty)
      do (let ((fvar (mk-fvar (binder-dom ty))))
           (when (>= i (ist-nparams st))
             (let ((sort (ensure-sort (infer (binder-dom ty) t))))
               (unless (level-zero-p (sort-level sort))
                (push fvar to-check))))
           (setf ty (instantiate1 (binder-body ty) fvar))
           (incf i)))
    (values ty to-check)))

(defun large-field-missing-p (ty fields)
  "Return true if a field in FIELDS is absent from result indices in TY."
  (multiple-value-bind (head args) (get-app-args ty)
    (declare (ignore head))
    (loop for fvar in fields
      thereis (not (find fvar args :test #'eq)))))

(defun singleton-needs-small-elim-p (st)
  "Inspect ST's sole constructor for large fields absent from its indices."
  (let ((ctor (first (itype-ctors (svref (ist-types st) 0)))))
    (multiple-value-bind (ty fields) (large-constructor-fields st (cdr ctor))
      (large-field-missing-p ty fields))))

(defun elim-only-at-universe-zero (st)
  "Return true when ST's recursor must eliminate only into Prop."
  (let ((types (ist-types st)))
    (cond
      ((ist-is-not-zero st) nil)
      ((> (length types) 1) t)
      ((> (length (itype-ctors (svref types 0))) 1) t)
      ((= (length (itype-ctors (svref types 0))) 0) nil)
      (t (singleton-needs-small-elim-p st)))))

(defun fresh-elimination-level (st)
  "Return a universe parameter unused by the declaration ST."
  (let ((name (mk-name *anonymous* "u")) (i 1))
    (declare (fixnum i))
    (loop while (member name (ist-lparams st))
      do (setf name (mk-name *anonymous* (format nil "u_~D" i)))
         (incf i))
    (mk-param name)))

(defun init-elim-level (st)
  "Choose the elimination universe for ST."
  (setf (ist-elim-level st)
    (if (elim-only-at-universe-zero st)
      *level-zero*
      (fresh-elimination-level st))))

(defun parameters-only-constructor-p (st ty)
  "Return true when constructor type TY has only shared parameters."
  (let ((i 0))
    (declare (fixnum i))
    (loop while (pi-p ty)
      do (when (>= i (ist-nparams st))
           (return-from parameters-only-constructor-p nil))
         (setf ty (binder-body ty))
         (incf i))
    t))

(defun init-k-target (st)
  "Record whether ST supports K-like elimination."
  (setf (ist-k-target st)
    (and (= (length (ist-types st)) 1)
      (level-zero-p (ist-result-level st))
      (let ((type (svref (ist-types st) 0)))
        (and (= (length (itype-ctors type)) 1)
          (parameters-only-constructor-p
            st (cdr (first (itype-ctors type)))))))))

;;; ------------------------------------------------------------------
;;; Recursors

(defun rec-levels (st)
  "Return recursor universe levels, including its elimination level."
  (if (level-param-p (ist-elim-level st))
    (cons (ist-elim-level st) (ist-levels st))
    (ist-levels st)))

(defun recursor-lparams (st)
  "Return recursor universe parameter names, including elimination."
  (if (level-param-p (ist-elim-level st))
    (cons (level-a (ist-elim-level st)) (ist-lparams st))
    (ist-lparams st)))

(defun get-i-indices (st ty)
  "Return a recursive result's block index and index arguments."
  (let ((idx (valid-ind-app-idx st ty)))
    (unless idx (kfail "invalid recursive argument"))
    (multiple-value-bind (head args) (get-app-args ty)
      (declare (ignore head))
      (values idx (coerce (subseq args (ist-nparams st)) 'list)))))

(declaim (ftype (function (t t) (values list list t &optional)) ctor-fields))
(defun ctor-fields (st ctor-type)
  "Instantiate params; return (values fields rec-fields result-type)."
  (let ((ty ctor-type) (i 0) (fields '()) (recursive '()))
    (declare (fixnum i))
    (loop while (pi-p ty)
      do (if (< i (ist-nparams st))
           (setf ty (instantiate1 (binder-body ty)
                (svref (ist-params st) i)))
           (let ((field (mk-fvar (binder-dom ty) nil (binder-bname ty))))
             (push field fields)
             (when (rec-argument-idx st (binder-dom ty))
               (push field recursive))
             (setf ty (instantiate1 (binder-body ty) field))))
         (incf i))
    (values (nreverse fields) (nreverse recursive) ty)))

(defun ih-telescope (st field)
  "Return (values xs it-idx it-indices) for recursive field FIELD."
  (let ((ty (whnf (fvar-type field))) (xs '()))
    (loop while (pi-p ty)
      do (let ((x (mk-fvar (binder-dom ty) nil (binder-bname ty))))
           (push x xs)
           (setf ty (whnf (instantiate1 (binder-body ty) x)))))
    (multiple-value-bind (idx indices) (get-i-indices st ty)
      (values (nreverse xs) idx indices))))

(defun motive-indices (st d)
  "Open type D's signature and return its index fvars."
  (let ((ty (itype-type (svref (ist-types st) d))) (i 0) (indices '()))
    (declare (fixnum i))
    (loop while (pi-p (setf ty (whnf ty)))
      do (if (< i (ist-nparams st))
           (setf ty (instantiate1 (binder-body ty)
                (svref (ist-params st) i)))
           (let ((x (mk-fvar (binder-dom ty) nil (binder-bname ty))))
             (push x indices)
             (setf ty (instantiate1 (binder-body ty) x))))
         (incf i))
    (nreverse indices)))

(defun make-indexed-rec-info (st d)
  "Build motive, indices, and major premise for block type D."
  (let* ((indices (motive-indices st d))
         (head (mk-app-vec (svref (ist-ind-consts st) d) (ist-params st)))
         (major-type (mk-app-list head indices))
         (major (mk-fvar major-type nil (mk-name *anonymous* "t")))
         (motive-type (mk-pi-fvars (append indices (list major))
                (mk-sort (ist-elim-level st)))))
    (make-rec-info
      :motive (mk-fvar motive-type nil (mk-name *anonymous* "motive"))
      :indices indices :major major)))

(defun make-minor-induction-hypothesis (st infos field)
  "Construct the induction hypothesis for one recursive constructor field."
  (multiple-value-bind (xs idx indices) (ih-telescope st field)
    (let ((motive (rec-info-motive (svref infos idx))))
      (mk-fvar
        (mk-pi-fvars xs
          (mk-app (mk-app-list motive indices) (mk-app-list field xs)))))))

(defun minor-premise-result (st infos ctor fields result-type)
  "Construct the constructor case's motive application."
  (multiple-value-bind (idx indices) (get-i-indices st result-type)
    (let ((motive (rec-info-motive (svref infos idx)))
          (head (mk-app-vec (mk-const (car ctor) (ist-levels st))
                (ist-params st))))
      (mk-app (mk-app-list motive indices) (mk-app-list head fields)))))

(defun make-minor-premise (st infos ctor)
  "Construct one constructor's minor premise."
  (multiple-value-bind (fields recursive result-type)
      (ctor-fields st (cdr ctor))
    (let* ((result (minor-premise-result st infos ctor fields result-type))
           (hypotheses
             (mapcar
               (lambda (field)
                (make-minor-induction-hypothesis st infos field))
               recursive)))
      (mk-fvar (mk-pi-fvars (append fields hypotheses) result)))))

(defun make-rec-minors (st infos)
  "Add all constructor minor premises to INFOs."
  (loop for it across (ist-types st)
    for d of-type fixnum from 0
    do (dolist (ctor (itype-ctors it))
         (let ((info (svref infos d))
               (minor (make-minor-premise st infos ctor)))
           (setf (rec-info-minors info)
             (append (rec-info-minors info) (list minor)))))))

(defun mk-rec-infos (st)
  "Generate motive, major, and minor premise information for ST."
  (let ((infos (make-array (length (ist-types st)))))
    (loop for d of-type fixnum below (length infos)
      do (setf (svref infos d) (make-indexed-rec-info st d)))
    (setf (ist-rec-infos st) infos)
    (make-rec-minors st infos)
    infos))

(defun generated-rec-call (st rec-names levels params motives minors field)
  "Construct a recursive recursor call used by a computation rule."
  (multiple-value-bind (xs idx indices) (ih-telescope st field)
    (let* ((rec (mk-const (svref rec-names idx) levels))
           (head (mk-app-list rec (append params motives minors)))
           (body (mk-app (mk-app-list head indices) (mk-app-list field xs))))
      (mk-lambda-fvars xs body))))

(defun generated-rec-rule
    (st ctor minor params motives minors rec-names levels)
  "Generate one constructor's recursor computation rule."
  (multiple-value-bind (fields recursive) (ctor-fields st (cdr ctor))
    (let* ((values (mapcar
                (lambda (field)
                (generated-rec-call
                st rec-names levels params motives minors field))
                recursive))
           (call (mk-app-list (mk-app-list minor fields) values))
           (rhs (mk-lambda-fvars (append params motives minors fields) call)))
      (list (car ctor) (length fields) rhs))))

(defun generate-type-rules
    (st it start minors params motives rec-names levels)
  "Generate IT's computation rules and return them with the next minor index."
  (let ((minor-idx start))
    (declare (fixnum minor-idx))
    (values
      (loop for ctor in (itype-ctors it)
        collect (prog1
                (generated-rec-rule st ctor (nth minor-idx minors)
                params motives minors rec-names levels)
                (incf minor-idx)))
      minor-idx)))

(defun generate-type-recursor
    (st d it start params motives minors rec-names levels)
  "Generate type D's recursor signature and computation rules."
  (let* ((info (svref (ist-rec-infos st) d))
         (motive-app (mk-app-list (rec-info-motive info) (rec-info-indices info)))
         (result (mk-app motive-app (rec-info-major info)))
         (binders (append params motives minors (rec-info-indices info)
                (list (rec-info-major info))))
         (rec-type (mk-pi-fvars binders result)))
    (multiple-value-bind (rules next)
        (generate-type-rules st it start minors params motives rec-names levels)
      (values (cons rec-type rules) next))))

(defun generate-recursors (st rec-names)
  "Return a list of (type . rules) per block type; rules = list of (ctor nfields rhs)."
  (let* ((infos (ist-rec-infos st))
         (motives (map 'list #'rec-info-motive infos))
         (minors (loop for info across infos append (rec-info-minors info)))
         (levels (rec-levels st))
         (params (coerce (ist-params st) 'list))
         (minor-idx 0))
    (declare (fixnum minor-idx) (simple-vector rec-names))
    (loop for it across (ist-types st)
      for d of-type fixnum from 0
      collect (multiple-value-bind (generated next)
                (generate-type-recursor st d it minor-idx
                params motives minors rec-names levels)
                (setf minor-idx next)
                generated))))

;;; ------------------------------------------------------------------
;;; Nested inductives

(defstruct (nested-state (:conc-name ns-) (:copier nil))
  block-names                           ; names of types being declared (grows)
  aux                                   ; list of (nested-app . aux-name), in creation order
  (new-types (make-array 0 :adjustable t :fill-pointer 0)
   :type (and (vector t) (not simple-array))) ; of itype
  levels lparams (nparams 0 :type fixnum) prefix (counter 0 :type fixnum))

(defun nested-parameter-status (ns args np)
  "Return whether nested parameters occur, and whether any contain loose bvars."
  (declare (nested-state ns) (simple-vector args) (fixnum np))
  (let ((nested nil) (loose nil))
    (flet ((block-name-p (name)
             (member name (ns-block-names ns) :test #'eq)))
      (dotimes (i np)
        (let ((arg (svref args i)))
          (when (has-loose-bvars-p arg) (setf loose t))
          (when (expr-has-const-p arg #'block-name-p)
            (setf nested t)))))
    (values nested loose)))

(defun nested-app-candidate (ns head args info)
  "Return the nested head application when HEAD's parameters mention the block."
  (declare (simple-vector args))
  (let ((np (cinfo-nparams info)))
    (when (<= np (length args))
      (multiple-value-bind (nested loose) (nested-parameter-status ns args np)
        (when nested
          (when loose
            (kfail
              (concatenate 'string
                "invalid nested inductive datatype '~A', nested inductive "
                "datatypes parameters cannot contain local variables.")
              (name-to-string (const-name head))))
          (mk-app-vec head args 0 np))))))

(defun ns-is-nested-app (ns e)
  "Recognize an application of an existing inductive type nested on the block."
  (when (app-p e)
    (multiple-value-bind (head args) (get-app-args e)
      (when (const-p head)
        (let ((info (find-const (const-name head))))
          (when (and info (eq (cinfo-kind info) :induct))
            (nested-app-candidate ns head args info)))))))

(defun existing-nested-replacement (ns as candidate args np)
  "Return a previously generated auxiliary replacement for CANDIDATE."
  (loop for (key . aux-name) in (ns-aux ns)
    when (expr-equal key candidate)
      do (let ((head (mk-app-list (mk-const aux-name (ns-levels ns)) as)))
           (return (mk-app-vec head args np)))))

(defun nested-aux-type (info levels np args as)
  "Instantiate an existing nested datatype as an auxiliary type."
  (let* ((type (instantiate-lparams
                (cinfo-type info) (cinfo-lparams info) levels))
         (type (instantiate-pi-params type np args)))
    (mk-pi-fvars as type)))

(defun nested-aux-constructor (jname aux-name info levels np args as)
  "Instantiate one constructor of an existing nested datatype."
  (let* ((type (instantiate-lparams
                (cinfo-type info) (cinfo-lparams info) levels))
         (type (instantiate-pi-params type np args)))
    (cons (name-replace-prefix (cinfo-name info) jname aux-name)
      (mk-pi-fvars as type))))

(defun nested-aux-constructors (jname aux-name info levels np args as)
  "Instantiate all constructors of one nested datatype."
  (mapcar
    (lambda (name)
      (nested-aux-constructor jname aux-name (get-const name) levels np args as))
    (cinfo-ctors info)))

(defun fresh-nested-name (ns)
  "Allocate a name that cannot occur in the imported DAG, even in projection metadata."
  (let ((first *name-counter*))
    (loop for name = (mk-name (ns-prefix ns) (format nil "_nested_~D" (incf (ns-counter ns))))
      when (> *name-counter* first) return name)))

(defun register-nested-type (ns jname iname levels np args as)
  "Create one nested auxiliary type and return its replacement when requested."
  (let* ((info (get-const jname))
         (aux-name (fresh-nested-name ns))
         (type (nested-aux-type info levels np args as))
         (key (mk-app-vec (mk-const jname levels) args 0 np)))
    (setf (ns-aux ns) (append (ns-aux ns) (list (cons key aux-name))))
    (push aux-name (ns-block-names ns))
    (let ((ctors (nested-aux-constructors
                jname aux-name info levels np args as)))
      (vector-push-extend
        (make-itype :name aux-name :type type :ctors ctors)
        (ns-new-types ns)))
    (when (eq jname iname)
      (let ((head (mk-app-list (mk-const aux-name (ns-levels ns)) as)))
        (mk-app-vec head args np)))))

(defun make-nested-replacements (ns iname info levels np args as)
  "Create auxiliary types for a whole existing nested inductive block."
  (let ((result nil))
    (dolist (jname (cinfo-all info))
      (let ((replacement
              (register-nested-type ns jname iname levels np args as)))
        (when replacement (setf result replacement))))
    result))

(defun ns-replace-if-nested (ns as e)
  "Replace E by auxiliary types when it is a nested inductive application."
  (let ((candidate (ns-is-nested-app ns e)))
    (when candidate
      (multiple-value-bind (head args) (get-app-args e)
        (let* ((iname (const-name head))
               (levels-head (const-levels head))
               (info (get-const iname))
               (np (cinfo-nparams info)))
          (or (existing-nested-replacement ns as candidate args np)
            (make-nested-replacements
              ns iname info levels-head np args as)))))))

(defun instantiate-pi-params (ty np args)
  "Remove NP Pi binders and instantiate them with ARGS."
  (declare (fixnum np))
  (dotimes (i np)
    (unless (pi-p ty) (kfail "ill-formed nested inductive"))
    (setf ty (binder-body ty)))
  (instantiate-rev ty args np))

(defun replace-pre-node (e d f lookup store)
  "Replace one expression node or return its memoized replacement."
  (declare (fixnum d) (function f lookup store))
  (or (funcall lookup e d)
    (funcall store e d
      (or (funcall f e d) (replace-pre-children e d f lookup store)))))

(defun replace-pre-children (e d f lookup store)
  "Replace every direct child of expression E at binder depth D."
  (declare (fixnum d) (function f lookup store))
  (typecase e
    (app (mk-app (replace-pre-node (app-fn e) d f lookup store)
           (replace-pre-node (app-arg e) d f lookup store)))
    (lam (mk-lam (replace-pre-node (binder-dom e) d f lookup store)
           (replace-pre-node (binder-body e) (1+ d) f lookup store)
           (binder-bname e) (binder-bi e)))
    (pi (mk-pi (replace-pre-node (binder-dom e) d f lookup store)
          (replace-pre-node (binder-body e) (1+ d) f lookup store)
          (binder-bname e) (binder-bi e)))
    (let-e (mk-let (replace-pre-node (let-e-type e) d f lookup store)
             (replace-pre-node (let-e-val e) d f lookup store)
             (replace-pre-node (let-e-body e) (1+ d) f lookup store)
             (let-e-bname e)))
    (proj (mk-proj (proj-sname e) (proj-idx e)
            (replace-pre-node (proj-struct e) d f lookup store)))
    (t e)))

(defun replace-pre (e f)
  "Pre-order replace: F gets (node offset) and returns a replacement or nil."
  (declare (function f))
  (with-memo (lookup store)
    (replace-pre-node e 0 f #'lookup #'store)))

(defun make-nested-elim-state (types lparams nparams levels)
  "Create mutable state for nested inductive elimination."
  (declare (list types lparams) (fixnum nparams))
  (make-nested-state
    :block-names (mapcar #'itype-name types)
    :new-types (make-array (length types) :adjustable t
                :fill-pointer (length types) :initial-contents types)
    :levels levels :lparams lparams :nparams nparams
    :prefix (itype-name (first types))))

(defun nested-parameter-fvars (types nparams)
  "Create parameter fvars using the first declared inductive signature."
  (declare (list types) (fixnum nparams))
  (let ((ty (itype-type (first types))) (as '()))
    (dotimes (i nparams)
      (unless (pi-p ty)
        (kfail "number of parameters mismatch in inductive datatype declaration"))
      (let* ((previous (coerce (reverse as) 'simple-vector))
             (domain (instantiate-rev (binder-dom ty) previous))
             (param (mk-fvar domain nil (binder-bname ty))))
        (push param as)
        (setf ty (binder-body ty))))
    (nreverse as)))

(defun close-constructor-parameters (type params body)
  "Close BODY over PARAMS with the exported domains, including dependencies on earlier parameters."
  (declare (simple-vector params))
  (let ((prefix nil) (result (abstract-fvars body params)))
    (dotimes (i (length params))
      (push type prefix)
      (setf type (binder-body type)))
    (dolist (binder prefix result)
      (setf result (mk-pi (binder-dom binder) result (binder-bname binder) (binder-bi binder))))))

(defun elim-nested-constructor (ns as asv nparams ctor)
  "Only rewrite the body below the constructor's own parameter telescope."
  (let ((body (instantiate-pi-params (cdr ctor) nparams asv)) (changed nil))
    (flet ((rewrite (e depth)
             (declare (ignore depth))
             (let ((replacement (ns-replace-if-nested ns as e)))
               (when replacement (setf changed t))
               replacement)))
      (let ((result (replace-pre body #'rewrite)))
        (if changed
          (cons (car ctor) (close-constructor-parameters (cdr ctor) asv result))
          ctor)))))

(defun elim-nested-type (ns as asv nparams i)
  "Replace nested applications throughout extended block type I."
  (let ((it (aref (ns-new-types ns) i)))
    (setf (aref (ns-new-types ns) i)
      (make-itype :name (itype-name it) :type (itype-type it)
        :ctors (mapcar
                (lambda (ctor)
                (elim-nested-constructor ns as asv nparams ctor))
                (itype-ctors it))))))

(defun elim-all-nested-types (ns as nparams)
  "Traverse original and newly added auxiliary types until no more remain."
  (declare (nested-state ns) (list as) (fixnum nparams))
  (let ((asv (coerce as 'simple-vector)) (i 0))
    (declare (fixnum i))
    (loop while (< i (length (ns-new-types ns)))
      do (elim-nested-type ns as asv nparams i)
         (incf i))))

(declaim (ftype (function (list list fixnum) (values simple-vector list list &optional)) elim-nested))
(defun elim-nested (types lparams nparams)
  "Return extended types, auxiliary applications, and shared parameter fvars."
  (let* ((levels (mapcar #'mk-param lparams))
         (ns (make-nested-elim-state types lparams nparams levels))
         (as (nested-parameter-fvars types nparams)))
    (elim-all-nested-types ns as nparams)
    (values (coerce (ns-new-types ns) 'simple-vector) (ns-aux ns) as)))

(defun nested-of (aux-name aux)
  "Look up the original nested application for AUX-NAME."
  (declare (list aux))
  (car (find aux-name aux :key #'cdr :test #'eq)))

(defun open-restore-parameters (e nparams)
  "Open generated NPARAMS binders, returning body, fvars, and lambda status."
  (declare (fixnum nparams))
  (let ((as '()) (lambda-p (lam-p e)))
    (dotimes (i nparams)
      (let* ((previous (coerce (reverse as) 'simple-vector))
             (domain (instantiate-rev (binder-dom e) previous))
             (param (mk-fvar domain)))
        (setf e (binder-body e))
        (push param as)))
    (values e (nreverse as) lambda-p)))

(defun restore-aux-recursor (term aux-rec-map)
  "Restore a temporary auxiliary recursor constant in TERM."
  (when (const-p term)
    (let ((name (cdr (assoc (const-name term) aux-rec-map :test #'eq))))
      (and name (mk-const name (const-levels term))))))

(defun restore-aux-application (term nparams nested)
  "Replace an auxiliary application with its original nested type."
  (declare (fixnum nparams))
  (multiple-value-bind (head args) (get-app-args term)
    (declare (ignore head))
    (when (< (length args) nparams) (kfail "restore: bad aux app"))
    (mk-app-vec (instantiate-rev nested args nparams) args nparams)))

(defun restore-aux-constructor (term nparams auxi aux)
  "Replace an auxiliary constructor application by its exported constructor."
  (declare (fixnum nparams) (list aux))
  (multiple-value-bind (head args) (get-app-args term)
    (declare (ignore head))
    (when (< (length args) nparams) (kfail "restore: bad aux ctor app"))
    (let ((nested (instantiate-rev (nested-of auxi aux) args nparams)))
      (multiple-value-bind (nested-head indices) (get-app-args nested)
        (let* ((new-name (name-replace-prefix
                (const-name (get-app-fn term)) auxi
                (const-name nested-head)))
               (ctor (mk-const new-name (const-levels nested-head))))
          (mk-app-vec (mk-app-vec ctor indices) args nparams))))))

(defun restore-aux-head (term nparams aux aux-ctor-map)
  "Restore an auxiliary type or constructor application headed by TERM's head."
  (let ((head (get-app-fn term)))
    (when (const-p head)
      (let ((nested (nested-of (const-name head) aux)))
        (if nested
          (restore-aux-application term nparams nested)
          (let ((auxi (cdr (assoc (const-name head) aux-ctor-map :test #'eq))))
            (when auxi
              (restore-aux-constructor term nparams auxi aux))))))))

(defun restore-generated-node (term nparams aux aux-rec-map aux-ctor-map)
  "Restore any temporary auxiliary constant or application at one node."
  (or (restore-aux-recursor term aux-rec-map)
    (restore-aux-head term nparams aux aux-ctor-map)))

(defun restore-nested (e nparams aux aux-rec-map aux-ctor-map)
  "Undo auxiliary types throughout a generated recursor type or rule."
  (declare (fixnum nparams) (list aux))
  (multiple-value-bind (body as lambda-p) (open-restore-parameters e nparams)
    (declare (list as))
    (let* ((asv (coerce as 'simple-vector))
           (body (instantiate-rev body asv))
           (result (replace-pre body
                (lambda (term d)
                (declare (ignore d))
                (restore-generated-node
                term nparams aux aux-rec-map aux-ctor-map)))))
      (mk-binding-fvars lambda-p asv result))))

;;; ------------------------------------------------------------------
;;; Entry point

(defun restore-generated-term (e nparams aux aux-rec-map aux-ctor-map nnested)
  "Restore nested declarations in E when the block has auxiliary types."
  (declare (fixnum nparams nnested))
  (if (zerop nnested)
    e
    (restore-nested e nparams aux aux-rec-map aux-ctor-map)))

(defun generated-recursor-signature
    (st name generated nparams aux aux-rec-map aux-ctor-map nnested)
  "Build temporary visible metadata for a generated recursor."
  (make-cinfo :name name :kind :axiom :added t
    :lparams (recursor-lparams st)
    :type (restore-generated-term
            (car generated) nparams aux aux-rec-map aux-ctor-map nnested)))

(defun call-with-generated-recursor-signatures
    (fn st final-rec-names gen nparams aux aux-rec-map aux-ctor-map nnested)
  "Call FN with generated recursors visible, restoring prior declarations after."
  (declare (function fn) (fixnum nparams nnested))
  (let ((saved nil))
    (unwind-protect
      (progn
        (loop for name in final-rec-names for generated in gen
          do (push (cons name (name-decl name)) saved)
             (setf (name-decl name)
               (generated-recursor-signature st name generated nparams
                aux aux-rec-map aux-ctor-map nnested)))
        (funcall fn))
      (dolist (pair saved)
        (setf (name-decl (car pair)) (cdr pair))))))

(defun rec-name-of (name)
  "Return the generated recursor name for declaration NAME."
  (mk-name name "rec"))

(defun check-inductive-type-metadata (types lparams nparams orig-names)
  "Validate common universe parameters, parameter counts, and block membership."
  (declare (list types lparams orig-names) (fixnum nparams))
  (dolist (type types)
    (unless (equal (cinfo-lparams type) lparams)
      (kfail "inductive types must share universe parameters"))
    (unless (= (cinfo-nparams type) nparams)
      (kfail "inductive types must share parameter count"))
    (unless (equal (cinfo-all type) orig-names)
      (kfail "bad 'all' for ~A" (name-to-string (cinfo-name type))))))

(defun check-constructor-metadata (type all-ctors lparams nparams)
  "Validate constructor metadata for one exported inductive type."
  (declare (list all-ctors lparams) (fixnum nparams))
  (loop for name in (cinfo-ctors type)
    for i of-type fixnum from 0
    do (let ((ctor (find name all-ctors :key #'cinfo-name)))
         (unless (and ctor (eq (cinfo-induct ctor) (cinfo-name type))
                (= (cinfo-cidx ctor) i)
                (equal (cinfo-lparams ctor) lparams)
                (= (cinfo-nparams ctor) nparams))
           (kfail "bad constructor metadata for ~A" (name-to-string name))))))

(defun check-block-constructors (blk types lparams nparams)
  "Validate constructor order, ownership, and count for an exported block."
  (let ((all-ctors (ind-block-ctors blk)))
    (dolist (type types)
      (check-constructor-metadata type all-ctors lparams nparams))
    (unless (= (length all-ctors)
              (reduce #'+ types
                :key (lambda (type) (length (cinfo-ctors type)))))
      (kfail "constructor count mismatch"))))

(defun make-declared-itype (type)
  "Convert an exported declaration into internal inductive type data."
  (make-itype :name (cinfo-name type) :type (cinfo-type type)
    :ctors (mapcar
             (lambda (name) (cons name (cinfo-type (name-decl name))))
             (cinfo-ctors type))))

(defun abstract-aux-applications (aux-fvars elim-as)
  "Abstract elimination parameter fvars from auxiliary application keys."
  (declare (list aux-fvars elim-as))
  (let ((asv (coerce elim-as 'simple-vector)))
    (mapcar
      (lambda (pair) (cons (abstract-fvars (car pair) asv) (cdr pair)))
      aux-fvars)))

(defun make-block-state (ext lparams nparams)
  "Create the internal checking state for an extended inductive block."
  (declare (simple-vector ext) (list lparams) (fixnum nparams))
  (let ((levels (mapcar #'mk-param lparams)))
    (make-ind-state :lparams lparams :levels levels :nparams nparams
      :types ext :nindices (make-array (length ext) :initial-element 0)
      :ind-consts (map 'simple-vector
                (lambda (it) (mk-const (itype-name it) levels)) ext))))

(defun check-exported-type-info
    (st c i ntypes is-rec is-reflexive)
  "Compare generated and exported metadata for an original block type."
  (declare (ind-state st) (fixnum i ntypes))
  (let ((name (cinfo-name c)))
    (unless (= (cinfo-nindices c) (the fixnum (svref (ist-nindices st) i)))
      (kfail "numIndices mismatch for ~A" (name-to-string name)))
    (unless (eq (and (cinfo-is-rec c) t) (and is-rec t))
      (kfail "isRec mismatch for ~A" (name-to-string name)))
    (unless (eq (and (cinfo-is-reflexive c) t) (and is-reflexive t))
      (kfail "isReflexive mismatch for ~A" (name-to-string name)))
    (unless (= (cinfo-nnested c) (- (length (ist-types st)) ntypes))
      (kfail "numNested mismatch for ~A" (name-to-string name)))))

(defun initialize-aux-type-info
    (st c it i lparams nparams is-rec)
  "Populate metadata and visibility for a temporary nested type."
  (setf (cinfo-lparams c) lparams (cinfo-nparams c) nparams
    (cinfo-nindices c) (svref (ist-nindices st) i)
    (cinfo-all c) (map 'list #'itype-name (ist-types st))
    (cinfo-ctors c) (mapcar #'car (itype-ctors it))
    (cinfo-is-rec c) is-rec))

(defun register-aux-declaration (st name declaration)
  "Install a temporary declaration and remember its binding for cleanup."
  (when (name-decl name) (kfail "auxiliary declaration name clash"))
  (push name (ist-aux-declarations st))
  (setf (name-decl name) declaration))

(defun register-extended-type (st types it i is-rec is-reflexive)
  "Make one original or auxiliary inductive type visible during checking."
  (declare (ind-state st) (list types) (fixnum i))
  (let* ((ntypes (length types))
         (exported (< i ntypes))
         (c (if exported
              (nth i types)
              (make-cinfo :kind :induct :name (itype-name it)
                :type (itype-type it)))))
    (unless exported
      (register-aux-declaration st (itype-name it) c))
    (setf (cinfo-result-level c) (ist-result-level st))
    (if exported
      (check-exported-type-info st c i ntypes is-rec is-reflexive)
      (initialize-aux-type-info
        st c it i (ist-lparams st) (ist-nparams st) is-rec))
    (setf (cinfo-added c) t)))

(defun check-nested-applications (st aux)
  "Check each erased parameter application in the original scope, before installing auxiliaries."
  ;; An indexed family applied to its parameters can still have a Pi type.
  (dolist (entry aux)
    (infer (instantiate-rev (car entry) (ist-params st)) nil)))

(defun register-inductive-types (st types aux)
  "Expose the original family, check the nested applications, then expose auxiliary types."
  (declare (list types aux))
  (let ((is-rec (block-is-rec st))
        (is-reflexive (block-is-reflexive st))
        (ntypes (length types)))
    (loop for it across (ist-types st)
      for i of-type fixnum from 0
      do (when (= i ntypes) (check-nested-applications st aux))
         (register-extended-type st types it i is-rec is-reflexive))))

(defun constructor-field-count (type nparams)
  "Count constructor fields after shared parameters."
  (declare (fixnum nparams))
  (let ((count (- (the fixnum
                (loop for x = type then (binder-body x)
                while (pi-p x) count t))
                nparams)))
    (declare (fixnum count))
    count))

(defun register-extended-constructor
    (st it ci name type exported)
  "Check an original constructor or temporarily register an auxiliary one."
  (let ((nfields (constructor-field-count type (ist-nparams st))))
    (if exported
      (let ((c (name-decl name)))
        (unless (= nfields (cinfo-nfields c))
          (kfail "numFields mismatch for ~A" (name-to-string name)))
        (setf (cinfo-added c) t))
      (let ((c (make-cinfo :kind :ctor :name name :type type
                :lparams (ist-lparams st) :induct (itype-name it) :cidx ci
                :nparams (ist-nparams st) :nfields nfields)))
        (register-aux-declaration st name c)))))

(defun register-inductive-constructors (st ntypes)
  "Check and temporarily register every original and auxiliary constructor."
  (declare (ind-state st) (fixnum ntypes))
  (loop for it across (ist-types st)
    for i of-type fixnum from 0
    do (loop for (name . type) in (itype-ctors it)
         for ci of-type fixnum from 0
         do (register-extended-constructor
              st it ci name type (< i ntypes)))))

(defun prepare-inductive-state (st types aux)
  "Check signatures, register types, and validate constructors."
  (check-inductive-types st)
  (register-inductive-types st types aux)
  (check-constructors st))

(defun auxiliary-recursor-name (first-name idx)
  "Append the one-based auxiliary recursor index IDX to FIRST-NAME."
  (name-append-index (rec-name-of first-name) idx))

(defun generated-recursor-names (st first-name ntypes)
  "Return internal and exported recursor names for the extended block."
  (declare (ind-state st) (fixnum ntypes))
  (let ((rec-names (map 'simple-vector
                (lambda (it) (rec-name-of (itype-name it)))
                (ist-types st))))
    (values rec-names
      (loop for i of-type integer below (length rec-names)
        collect (if (< i ntypes)
                (svref rec-names i)
                (auxiliary-recursor-name first-name
                (the fixnum (1+ (the fixnum (- i ntypes))))))))))

(defun auxiliary-name-maps (st rec-names final-names ntypes)
  "Return auxiliary recursor and constructor to exported-name mappings."
  (declare (ind-state st) (simple-vector rec-names)
    (list final-names) (fixnum ntypes))
  (values
    (loop for i from ntypes below (length rec-names)
      collect (cons (svref rec-names i) (nth i final-names)))
    (loop for it across (subseq (ist-types st) ntypes)
      append (mapcar (lambda (c) (cons (car c) (itype-name it)))
               (itype-ctors it)))))

(defun compare-generated-recursors
    (st gen final-names exported orig-names aux aux-rec-map aux-ctor-map)
  "Compare every exported recursor while generated signatures are available."
  (declare (ind-state st) (list gen final-names exported orig-names aux))
  (let ((nnested (- (length gen) (length orig-names))))
    (flet ((with-signatures (fn)
             (call-with-generated-recursor-signatures fn st final-names gen
               (ist-nparams st) aux aux-rec-map aux-ctor-map nnested)))
      (loop for generated in gen
        for i of-type fixnum from 0
        for name in final-names
        do (let ((rc (find name exported :key #'cinfo-name)))
             (unless rc (kfail "missing recursor ~A" (name-to-string name)))
             (compare-recursor st rc generated name orig-names aux
               aux-rec-map aux-ctor-map nnested i #'with-signatures)))
      (dolist (rc exported) (setf (cinfo-added rc) t)))))

(defun check-generated-recursors (st blk orig-names aux)
  "Generate, compare, and mark all exported block recursors."
  (declare (ind-state st) (list orig-names aux))
  (let ((ntypes (length orig-names))
        (exported (ind-block-recs blk)))
    (multiple-value-bind (rec-names final-names)
        (generated-recursor-names st (first orig-names) ntypes)
      (multiple-value-bind (aux-rec-map aux-ctor-map)
          (auxiliary-name-maps st rec-names final-names ntypes)
        (let ((gen (generate-recursors st rec-names)))
          (unless (= (length exported) (length gen))
            (kfail "expected ~D recursors, export has ~D"
              (length gen) (length exported)))
          (compare-generated-recursors st gen final-names exported
            orig-names aux aux-rec-map aux-ctor-map))))))

(defun remove-aux-declarations (st)
  "Remove the temporary declarations that were installed during checking."
  (dolist (name (ist-aux-declarations st))
    (setf (name-decl name) nil)))

(defun check-extended-block (blk types ext orig-names aux)
  "Check an extended block, always removing its temporary declarations."
  (declare (list types orig-names aux) (simple-vector ext))
  (let ((st (make-block-state ext (cinfo-lparams (first types))
              (cinfo-nparams (first types)))))
    (unwind-protect
      (progn
        (prepare-inductive-state st types aux)
        (register-inductive-constructors st (length types))
        (init-elim-level st)
        (init-k-target st)
        (mk-rec-infos st)
        (check-generated-recursors st blk orig-names aux))
      (remove-aux-declarations st))))

(defun check-inductive-block (blk)
  "Validate an exported inductive block and all generated recursors."
  (let* ((types (ind-block-types blk))
         (first-type (first types))
         (lparams (cinfo-lparams first-type))
         (nparams (cinfo-nparams first-type))
         (*lparams* lparams)
         (*check-token* (check-token lparams))
         (orig-names (mapcar #'cinfo-name types)))
    (declare (list types))
    (check-inductive-type-metadata types lparams nparams orig-names)
    (check-block-constructors blk types lparams nparams)
    (let ((itypes (mapcar #'make-declared-itype types)))
      (multiple-value-bind (ext aux-fvars elim-as)
          (elim-nested itypes lparams nparams)
        (let ((aux (abstract-aux-applications aux-fvars elim-as)))
          (check-extended-block blk types ext orig-names aux))))))

(defun recursor-minor-count (infos)
  "Count all minor premises in a recursor information vector."
  (declare (simple-vector infos))
  (loop for info across infos
    sum (length (rec-info-minors info)) of-type fixnum))

(defun check-recursor-metadata (st rc name orig-names want-lparams d)
  "Compare recursor universe, block, and telescope metadata."
  (let ((infos (ist-rec-infos st)))
    (unless (equal (cinfo-lparams rc) want-lparams)
      (kfail "recursor ~A: universe parameters mismatch" (name-to-string name)))
    (unless (equal (cinfo-all rc) orig-names)
      (kfail "recursor ~A: bad 'all'" (name-to-string name)))
    (unless (and (= (cinfo-nparams rc) (ist-nparams st))
              (= (cinfo-nindices rc)
                (length (rec-info-indices (svref infos d))))
              (= (cinfo-nmotives rc) (length infos))
              (= (cinfo-nminors rc) (recursor-minor-count infos))
              (eq (and (cinfo-k rc) t) (and (ist-k-target st) t)))
      (kfail "recursor ~A: metadata mismatch" (name-to-string name)))))

(defun check-recursor-type (rc name generated-type want-lparams)
  "Compare an exported recursor type with its generated signature."
  (let ((type (cinfo-type rc)))
    (unless (or (expr-equal type generated-type)
              (with-lparams (want-lparams)
                (ensure-sort (infer type nil))
                (is-def-eq type generated-type)))
      (kfail "recursor ~A: type mismatch~%  export:    ~A~%  generated: ~A"
        (name-to-string name) (expr-to-string type 30)
        (expr-to-string generated-type 30)))))

(defun restored-rule-constructor (name nnested aux aux-ctor-map)
  "Restore a generated aux constructor name for comparison with an export."
  (declare (fixnum nnested) (list aux))
  (if (zerop nnested)
    name
    (let ((auxi (cdr (assoc name aux-ctor-map :test #'eq))))
      (if auxi
        (let* ((nested (car (find auxi aux :key #'cdr :test #'eq)))
               (head (get-app-fn nested)))
          (name-replace-prefix name auxi (const-name head)))
        name))))

(defun generated-rule-equal-p (generated rhs want-lparams with-signatures)
  "Compare generated and exported rules with temporary recursor signatures."
  (declare (function with-signatures))
  (or (expr-equal generated rhs)
    (funcall with-signatures
      (lambda ()
        (with-lparams (want-lparams)
          (and (is-def-eq (infer rhs nil) (infer generated nil))
            (is-def-eq generated rhs)))))))

(defun check-recursor-rule
    (rr name cn nf rhs nnested nparams aux aux-rec-map aux-ctor-map
        want-lparams with-signatures)
  "Compare one generated computation rule with its exported counterpart."
  (declare (function with-signatures) (fixnum nnested nparams))
  (let ((cn2 (restored-rule-constructor cn nnested aux aux-ctor-map))
        (generated (restore-generated-term
                rhs nparams aux aux-rec-map aux-ctor-map nnested)))
    (unless (and (eq cn2 (rec-rule-ctor rr))
              (eql nf (rec-rule-nfields rr)))
      (kfail "recursor ~A: rule metadata mismatch" (name-to-string name)))
    (unless (generated-rule-equal-p
              generated (rec-rule-rhs rr) want-lparams with-signatures)
      (kfail "recursor ~A: rule for ~A mismatch~%  export:    ~A~%  generated: ~A"
        (name-to-string name) (name-to-string cn2)
        (expr-to-string (rec-rule-rhs rr) 30) (expr-to-string generated 30)))))

(defun check-recursor-rules
    (rc gen name nnested nparams aux aux-rec-map aux-ctor-map
        want-lparams with-signatures)
  "Check computation rule count, metadata, and definitional equality."
  (declare (function with-signatures) (cons gen))
  (let ((rules (cdr gen)))
    (declare (list rules))
    (unless (= (length rules) (length (cinfo-rules rc)))
      (kfail "recursor ~A: rule count mismatch" (name-to-string name)))
    (loop for (cn nf rhs) in rules
      for rr in (cinfo-rules rc)
      do (check-recursor-rule rr name cn nf rhs nnested nparams aux
           aux-rec-map aux-ctor-map want-lparams with-signatures))))

(defun compare-recursor
    (st rc gen rn orig-names aux aux-rec-map aux-ctor-map nnested d
        with-signatures)
  "Compare an exported recursor's signature, metadata, and computation rules."
  (declare (fixnum nnested d) (cons gen) (list aux)
    (function with-signatures))
  (let ((want-lparams (recursor-lparams st))
        (generated-type (restore-generated-term (car gen) (ist-nparams st)
                aux aux-rec-map aux-ctor-map nnested)))
    (check-recursor-metadata st rc rn orig-names want-lparams d)
    (check-recursor-type rc rn generated-type want-lparams)
    (check-recursor-rules rc gen rn nnested (ist-nparams st) aux
      aux-rec-map aux-ctor-map want-lparams with-signatures)))
