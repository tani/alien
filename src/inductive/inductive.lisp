(in-package #:clean)
(declaim (optimize (speed 3)
                   (safety 0)
                   (debug 0)
                   (space 0)
                   (compilation-speed 0))) ; see package.lisp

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
  result-level is-not-zero elim-level k-target
  (rec-infos #() :type simple-vector))

(defstruct (rec-info (:copier nil))
  motive (indices nil :type list) major (minors nil :type list))

;;; ------------------------------------------------------------------
;;; Helpers

(defun ind-occ-p (st e)
  (let ((consts (ist-ind-consts st)))
    (expr-has-const-p e (lambda (n) (some (lambda (c) (eq (const-name c) n)) consts)))))

(defun valid-ind-app-idx (st e)
  "If E is `I_idx params indices` for a type of the block, return idx."
  (declare (ind-state st))
  (multiple-value-bind (hd args) (get-app-args e)
    (when (const-p hd)
      (let ((idx (position hd (ist-ind-consts st) :test #'eq)))
        (when (and idx
                   (= (length args) (fx+ (ist-nparams st) (svref (ist-nindices st) idx)))
                   (loop for i below (ist-nparams st)
                         always (eq (svref args i) (svref (ist-params st) i))))
          idx)))))

(defun rec-argument-idx (st ty)
  (let ((ty (whnf ty)))
    (loop while (pi-p ty)
          do (setf ty (whnf (instantiate1 (binder-body ty) (mk-fvar (binder-dom ty) nil (binder-bname ty))))))
    (valid-ind-app-idx st ty)))

(defun check-positivity (st ty ctor-name i)
  (declare (fixnum i))
  (let ((ty (whnf ty)))
    (cond ((not (ind-occ-p st ty)))
          ((pi-p ty)
           (when (ind-occ-p st (binder-dom ty))
             (kfail "arg #~D of '~A' has a non positive occurrence of the datatypes being declared"
                    (1+ i) (name-to-string ctor-name)))
           (check-positivity st (instantiate1 (binder-body ty) (mk-fvar (binder-dom ty))) ctor-name i))
          ((valid-ind-app-idx st ty))
          (t (kfail "arg #~D of '~A' has a non valid occurrence of the datatypes being declared"
                    (1+ i) (name-to-string ctor-name))))))

;;; ------------------------------------------------------------------
;;; Types and constructors

(defun check-inductive-types (st)
  (let ((nparams (ist-nparams st))
        (types (ist-types st))
        (params '()))
    (loop for it across types
          for first = t then nil
          for idx of-type fixnum from 0
          do (let ((ty (itype-type it)) (i 0) (nidx 0))
               (declare (fixnum i nidx))
               (ensure-sort (infer ty nil))
               (loop while (pi-p (setf ty (whnf ty)))
                     do (if (< i nparams)
                            (if first
                                (let ((p (mk-fvar (binder-dom ty) nil (binder-bname ty))))
                                  (setf params (append params (list p)))
                                  (setf ty (instantiate1 (binder-body ty) p)))
                                (let ((p (nth i params)))
                                  (unless (is-def-eq (binder-dom ty) (fvar-type p))
                                    (kfail "parameters of all inductive datatypes must match"))
                                  (setf ty (instantiate1 (binder-body ty) p))))
                            (progn (setf ty (instantiate1 (binder-body ty) (mk-fvar (binder-dom ty) nil (binder-bname ty))))
                                   (incf nidx)))
                        (incf i))
               (when first (setf (ist-params st) (coerce params 'simple-vector)))
               (unless (= i nparams)
                 (when (< i nparams)
                   (kfail "number of parameters mismatch in inductive datatype declaration")))
               (unless (sort-p ty)
                 (if (has-loose-bvars-p ty)
                     (kfail "invalid inductive datatype resultant type")
                     (setf ty (ensure-sort ty))))
               (if first
                   (setf (ist-result-level st) (sort-level ty)
                         (ist-is-not-zero st) (level-not-zero-p (sort-level ty)))
                   (unless (level-equiv (sort-level ty) (ist-result-level st))
                     (kfail "mutually inductive types must live in the same universe")))
               (setf (svref (ist-nindices st) idx) nidx)))))

(defun check-constructors (st)
  (let ((nparams (ist-nparams st)))
    (loop for it across (ist-types st)
          for idx of-type fixnum from 0
          do (dolist (c (itype-ctors it))
               (let ((n (car c)) (ty (cdr c)) (i 0))
                 (declare (fixnum i))
                 (ensure-sort (infer ty nil))
                 (loop while (pi-p ty)
                       do (if (< i nparams)
                              (let ((p (svref (ist-params st) i)))
                                (unless (is-def-eq (binder-dom ty) (fvar-type p))
                                  (kfail "arg #~D of '~A' does not match inductive datatype parameters"
                                         (1+ i) (name-to-string n)))
                                (setf ty (instantiate1 (binder-body ty) p)))
                              (let ((s (ensure-sort (infer (binder-dom ty) nil))))
                                (unless (or (level-geq (ist-result-level st) (sort-level s))
                                            (level-zero-p (ist-result-level st)))
                                  (kfail "universe level of type_of(arg #~D) of '~A' is too big for the corresponding inductive datatype"
                                         (1+ i) (name-to-string n)))
                                (check-positivity st (binder-dom ty) n i)
                                (setf ty (instantiate1 (binder-body ty)
                                                       (mk-fvar (binder-dom ty) nil (binder-bname ty))))))
                          (incf i))
                 (unless (eql (valid-ind-app-idx st ty) idx)
                   (kfail "invalid return type for '~A'" (name-to-string n))))))))

(defun block-is-rec (st)
  (loop for it across (ist-types st)
          thereis (loop for c in (itype-ctors it)
                        thereis (let ((ty (cdr c)))
                                  (loop while (pi-p ty)
                                        thereis (ind-occ-p st (binder-dom ty))
                                        do (setf ty (binder-body ty)))))))

(defun block-is-reflexive (st)
  (loop for it across (ist-types st)
          thereis (loop for c in (itype-ctors it)
                        thereis (let ((ty (cdr c)))
                                  (loop while (pi-p ty)
                                        thereis (and (pi-p (binder-dom ty)) (ind-occ-p st (binder-dom ty)))
                                        do (setf ty (instantiate1 (binder-body ty) (mk-fvar (binder-dom ty)))))))))

;;; ------------------------------------------------------------------
;;; Elimination level, K

(defun elim-only-at-universe-zero (st)
  (let ((types (ist-types st)))
    (cond ((ist-is-not-zero st) nil)
          ((> (length types) 1) t)
          (t (let ((nintros (length (itype-ctors (svref types 0)))))
               (cond ((> nintros 1) t)
                     ((= nintros 0) nil)
                     (t (let ((ty (cdr (first (itype-ctors (svref types 0)))))
                              (i 0) (to-check '()))
                          (declare (fixnum i))
                          (loop while (pi-p ty)
                                do (let ((fv (mk-fvar (binder-dom ty))))
                                     (when (>= i (ist-nparams st))
                                       (let ((s (ensure-sort (infer (binder-dom ty) t))))
                                         (unless (level-zero-p (sort-level s)) (push fv to-check))))
                                     (setf ty (instantiate1 (binder-body ty) fv))
                                     (incf i)))
                          (multiple-value-bind (f args) (get-app-args ty)
                            (declare (ignore f))
                            (loop for fv in to-check
                                    thereis (not (find fv args :test #'eq))))))))))))

(defun init-elim-level (st)
  (setf (ist-elim-level st)
        (if (elim-only-at-universe-zero st)
            *level-zero*
            (let ((u (mk-name *anonymous* "u")) (i 1))
              (declare (fixnum i))
              (loop while (member u (ist-lparams st))
                    do (setf u (mk-name *anonymous* (format nil "u_~D" i))) (incf i))
              (mk-param u)))))

(defun init-k-target (st)
  (let ((types (ist-types st)))
    (setf (ist-k-target st)
          (and (= (length types) 1)
               (level-zero-p (ist-result-level st))
               (= (length (itype-ctors (svref types 0))) 1)
               (let ((ty (cdr (first (itype-ctors (svref types 0))))) (i 0))
                 (declare (fixnum i))
                 (loop while (pi-p ty)
                       do (when (>= i (ist-nparams st)) (return-from init-k-target
                                                          (setf (ist-k-target st) nil)))
                          (setf ty (binder-body ty)) (incf i))
                 t)))))

;;; ------------------------------------------------------------------
;;; Recursors

(defun rec-levels (st)
  (if (level-param-p (ist-elim-level st))
      (cons (ist-elim-level st) (ist-levels st))
      (ist-levels st)))

(defun get-i-indices (st ty)
  (let ((idx (valid-ind-app-idx st ty)))
    (unless idx (kfail "invalid recursive argument"))
    (multiple-value-bind (f args) (get-app-args ty)
      (declare (ignore f))
      (values idx (coerce (subseq args (ist-nparams st)) 'list)))))

(declaim (ftype (function (t t) (values list list t &optional)) ctor-fields))
(defun ctor-fields (st ctor-type)
  "Instantiate params; return (values fields rec-fields result-type)."
  (let ((ty ctor-type) (i 0) (bu '()) (u '()))
    (declare (fixnum i))
    (loop while (pi-p ty)
          do (if (< i (ist-nparams st))
                 (setf ty (instantiate1 (binder-body ty) (svref (ist-params st) i)))
                 (let ((l (mk-fvar (binder-dom ty) nil (binder-bname ty))))
                   (push l bu)
                   (when (rec-argument-idx st (binder-dom ty)) (push l u))
                   (setf ty (instantiate1 (binder-body ty) l))))
             (incf i))
    (values (nreverse bu) (nreverse u) ty)))

(defun ih-telescope (st u-i)
  "Return (values xs it-idx it-indices) for recursive field U-I."
  (let ((ty (whnf (fvar-type u-i))) (xs '()))
    (loop while (pi-p ty)
          do (let ((x (mk-fvar (binder-dom ty) nil (binder-bname ty))))
               (push x xs)
               (setf ty (whnf (instantiate1 (binder-body ty) x)))))
    (multiple-value-bind (idx indices) (get-i-indices st ty)
      (values (nreverse xs) idx indices))))

(defun mk-rec-infos (st)
  (let* ((types (ist-types st))
         (infos (make-array (length types))))
    (loop for it across types
          for d of-type fixnum from 0
          do (let ((ty (itype-type it)) (i 0) (indices '()))
               (declare (fixnum i))
               (loop while (pi-p (setf ty (whnf ty)))
                     do (if (< i (ist-nparams st))
                            (setf ty (instantiate1 (binder-body ty) (svref (ist-params st) i)))
                            (let ((x (mk-fvar (binder-dom ty) nil (binder-bname ty))))
                              (push x indices)
                              (setf ty (instantiate1 (binder-body ty) x))))
                        (incf i))
               (setf indices (nreverse indices))
               (let* ((major (mk-fvar (mk-app-list (mk-app-vec (svref (ist-ind-consts st) d) (ist-params st))
                                                   indices)
                                      nil (mk-name *anonymous* "t")))
                      (cty (mk-pi-fvars (append indices (list major)) (mk-sort (ist-elim-level st)))))
                 (setf (svref infos d)
                       (make-rec-info :motive (mk-fvar cty nil (mk-name *anonymous* "motive"))
                                      :indices indices :major major)))))
    (setf (ist-rec-infos st) infos)
    ;; minor premises
    (loop for it across types
          for d of-type fixnum from 0
          do (dolist (c (itype-ctors it))
               (multiple-value-bind (bu u rty) (ctor-fields st (cdr c))
                 (multiple-value-bind (it-idx it-indices) (get-i-indices st rty)
                   (let* ((capp (mk-app (mk-app-list (rec-info-motive (svref infos it-idx)) it-indices)
                                        (mk-app-list (mk-app-vec (mk-const (car c) (ist-levels st)) (ist-params st))
                                                     bu)))
                          (v (mapcar (lambda (ui)
                                       (multiple-value-bind (xs idx2 indices2) (ih-telescope st ui)
                                         (mk-fvar (mk-pi-fvars xs (mk-app (mk-app-list (rec-info-motive (svref infos idx2)) indices2)
                                                                          (mk-app-list ui xs))))))
                                     u))
                          (minor-ty (mk-pi-fvars (append bu v) capp)))
                     (setf (rec-info-minors (svref infos d))
                           (append (rec-info-minors (svref infos d)) (list (mk-fvar minor-ty)))))))))
    infos))

(defun generate-recursors (st rec-names)
  "Return a list of (type . rules) per block type; rules = list of (ctor nfields rhs)."
  (let* ((infos (ist-rec-infos st))
         (cs (map 'list #'rec-info-motive infos))
         (minors (loop for inf across infos append (rec-info-minors inf)))
         (levels (rec-levels st))
         (params (coerce (ist-params st) 'list))
         (minor-idx 0))
    (declare (fixnum minor-idx) (simple-vector rec-names))
    (loop for it across (ist-types st)
          for d of-type fixnum from 0
          collect
          (let* ((inf (svref infos d))
                 (capp (mk-app (mk-app-list (rec-info-motive inf) (rec-info-indices inf)) (rec-info-major inf)))
                 (rec-ty (mk-pi-fvars (append params cs minors (rec-info-indices inf) (list (rec-info-major inf)))
                                      capp))
                 (rules
                   (loop for c in (itype-ctors it)
                         collect
                         (multiple-value-bind (bu u) (ctor-fields st (cdr c))
                           (let* ((v (mapcar (lambda (ui)
                                               (multiple-value-bind (xs idx2 indices2) (ih-telescope st ui)
                                                 (mk-lambda-fvars
                                                  xs
                                                  (mk-app (mk-app-list
                                                           (mk-app-list (mk-const (svref rec-names idx2) levels)
                                                                        (append params cs minors))
                                                           indices2)
                                                          (mk-app-list ui xs)))))
                                             u))
                                  (eapp (mk-app-list (mk-app-list (nth minor-idx minors) bu) v))
                                  (rhs (mk-lambda-fvars (append params cs minors bu) eapp)))
                             (incf minor-idx)
                             (list (car c) (length bu) rhs))))))
            (cons rec-ty rules)))))

;;; ------------------------------------------------------------------
;;; Nested inductives

(defstruct (nested-state (:conc-name ns-) (:copier nil))
  block-names                           ; names of types being declared (grows)
  aux                                   ; list of (nested-app . aux-name), in creation order
  (new-types (make-array 0 :adjustable t :fill-pointer 0)
   :type (and (vector t) (not simple-array))) ; of itype
  levels lparams (nparams 0 :type fixnum) prefix (counter 0 :type fixnum))

(defun ns-is-nested-app (ns e)
  (when (app-p e)
    (multiple-value-bind (fn args) (get-app-args e)
      (when (const-p fn)
        (let ((info (find-const (const-name fn))))
          (when (and info (eq (cinfo-kind info) :induct))
            (let ((np (cinfo-nparams info)) (nested nil) (loose nil))
              (when (<= np (length args))
                (dotimes (i np)
                  (when (has-loose-bvars-p (svref args i)) (setf loose t))
                  (when (expr-has-const-p (svref args i)
                                          (lambda (n) (member n (ns-block-names ns) :test #'eq)))
                    (setf nested t)))
                (when nested
                  (when loose
                    (kfail "invalid nested inductive datatype '~A', nested inductive datatypes parameters cannot contain local variables."
                           (name-to-string (const-name fn))))
                  (mk-app-vec fn args 0 np))))))))))

(defun ns-replace-if-nested (ns as e)
  (let ((ias (ns-is-nested-app ns e)))
    (when ias
      (multiple-value-bind (fn args) (get-app-args e)
        (let* ((iname (const-name fn)) (ilvls (const-levels fn))
               (ival (get-const iname))
               (inp (cinfo-nparams ival)))
          (loop for (k . auxn) in (ns-aux ns)
                when (expr-equal k ias)
                  do (return-from ns-replace-if-nested
                       (mk-app-vec (mk-app-list (mk-const auxn (ns-levels ns)) as) args inp)))
          (let ((result nil))
            (dolist (jname (cinfo-all ival))
              (let* ((jinfo (get-const jname))
                     (auxn (mk-name (ns-prefix ns) (format nil "_nested_~D" (incf (ns-counter ns)))))
                     (auxty (instantiate-pi-params
                             (instantiate-lparams (cinfo-type jinfo) (cinfo-lparams jinfo) ilvls)
                             inp args))
                     (auxty (mk-pi-fvars as auxty)))
                (setf (ns-aux ns) (append (ns-aux ns)
                                          (list (cons (mk-app-vec (mk-const jname ilvls) args 0 inp) auxn))))
                (push auxn (ns-block-names ns))
                (when (eq jname iname)
                  (setf result (mk-app-vec (mk-app-list (mk-const auxn (ns-levels ns)) as) args inp)))
                (let ((ctors
                        (mapcar (lambda (cn)
                                  (let* ((ci (get-const cn))
                                         (cty (instantiate-pi-params
                                               (instantiate-lparams (cinfo-type ci) (cinfo-lparams ci) ilvls)
                                               inp args)))
                                    (cons (name-replace-prefix cn jname auxn) (mk-pi-fvars as cty))))
                                (cinfo-ctors jinfo))))
                  (vector-push-extend (make-itype :name auxn :type auxty :ctors ctors) (ns-new-types ns)))))
            result))))))

(defun instantiate-pi-params (ty np args)
  (declare (fixnum np))
  (dotimes (i np)
    (unless (pi-p ty) (kfail "ill-formed nested inductive"))
    (setf ty (binder-body ty)))
  (instantiate-rev ty args np))

(defun replace-pre-node (e d f lookup store)
  (declare (fixnum d) (function f lookup store))
  (or (funcall lookup e d)
      (funcall store e d
               (or (funcall f e d) (replace-pre-children e d f lookup store)))))

(defun replace-pre-children (e d f lookup store)
  (declare (fixnum d) (function f lookup store))
  (typecase e
    (app (mk-app (replace-pre-node (app-fn e) d f lookup store)
          (replace-pre-node (app-arg e) d f lookup store)))
    (lam (mk-lam (replace-pre-node (binder-dom e) d f lookup store)
          (replace-pre-node (binder-body e) (1+ d) f lookup store) (binder-bname e) (binder-bi e)))
    (pi (mk-pi (replace-pre-node (binder-dom e) d f lookup store)
          (replace-pre-node (binder-body e) (1+ d) f lookup store) (binder-bname e) (binder-bi e)))
    (let-e (mk-let (replace-pre-node (let-e-type e) d f lookup store)
             (replace-pre-node (let-e-val e) d f lookup store)
             (replace-pre-node (let-e-body e) (1+ d) f lookup store) (let-e-bname e)))
    (proj (mk-proj (proj-sname e) (proj-idx e) (replace-pre-node (proj-struct e) d f lookup store)))
    (t e)))

(defun replace-pre (e f)
  "Pre-order replace: F gets (node offset) and returns a replacement or nil."
  (declare (function f))
  (with-memo (lookup store)
    (replace-pre-node e 0 f #'lookup #'store)))

(declaim (ftype (function (list list fixnum) (values simple-vector list list &optional)) elim-nested))
(defun elim-nested (types lparams nparams)
  "TYPES: list of itype. Returns (values ext-types-vector aux-alist)."
  (let* ((levels (mapcar #'mk-param lparams))
         (ns (make-nested-state :block-names (mapcar #'itype-name types)
                                :new-types (make-array (length types) :adjustable t :fill-pointer (length types)
                                                                      :initial-contents types)
                                :levels levels :lparams lparams :nparams nparams
                                :prefix (itype-name (first types))))
         (as '()))
    (declare (list as))
    ;; params as fvars, from the first type
    (let ((ty (itype-type (first types))))
      (dotimes (i nparams)
        (unless (pi-p ty) (kfail "number of parameters mismatch in inductive datatype declaration"))
        (let ((a (mk-fvar (instantiate-rev (binder-dom ty) (coerce (reverse as) 'simple-vector)) nil (binder-bname ty))))
          (push a as)
          (setf ty (binder-body ty)))))
    (setf as (nreverse as))
    (let ((asv (coerce as 'simple-vector)) (i 0))
      (loop while (< i (length (ns-new-types ns)))
            do (let ((it (aref (ns-new-types ns) i)))
                 (setf (aref (ns-new-types ns) i)
                       (make-itype :name (itype-name it) :type (itype-type it)
                                   :ctors (mapcar (lambda (c)
                                                    (let* ((cty (instantiate-pi-params (cdr c) nparams asv))
                                                           (cty (replace-pre cty (lambda (e d) (declare (ignore d))
                                                                                   (ns-replace-if-nested ns as e)))))
                                                      (cons (car c) (mk-pi-fvars as cty))))
                                                  (itype-ctors it))))
                 (incf i))))
    (values (coerce (ns-new-types ns) 'simple-vector) (ns-aux ns) as)))

(defun restore-nested (e nparams aux aux-rec-map aux-ctor-map)
  "Undo auxiliary types: AUX = list of (nested-app-with-As . auxname); nested apps
are in terms of fvars AS. aux-ctor-map: aux ctor name -> aux type name."
  (declare (fixnum nparams) (list aux))
  (let ((as '()) (lamp (lam-p e)))
    (dotimes (i nparams)
      (let ((a (mk-fvar (instantiate-rev (binder-dom e) (coerce (reverse as) 'simple-vector)))))
        (setf e (binder-body e))
        (push a as)))
    (setf as (nreverse as))
    (let* ((asv (coerce as 'simple-vector))
           (e (instantiate-rev e asv)))
      (flet ((nested-of (auxname)
               (car (find auxname aux :key #'cdr :test #'eq))))
        (let ((r (replace-pre
                  e (lambda (tm d)
                      (declare (ignore d))
                      (or (and (const-p tm)
                               (let ((rn (cdr (assoc (const-name tm) aux-rec-map :test #'eq))))
                                 (and rn (mk-const rn (const-levels tm)))))
                          (let ((fn (get-app-fn tm)))
                            (when (const-p fn)
                              (let ((nested (nested-of (const-name fn))))
                                (if nested
                                    (multiple-value-bind (f args) (get-app-args tm)
                                      (declare (ignore f))
                                      (when (< (length args) nparams) (kfail "restore: bad aux app"))
                                      (mk-app-vec (instantiate-rev nested args nparams)
                                                  args nparams))
                                    (let ((auxi (cdr (assoc (const-name fn) aux-ctor-map :test #'eq))))
                                      (when auxi
                                        (multiple-value-bind (f args) (get-app-args tm)
                                          (declare (ignore f))
                                          (when (< (length args) nparams) (kfail "restore: bad aux ctor app"))
                                          (let* ((new-nested (instantiate-rev (nested-of auxi) args nparams)))
                                            (multiple-value-bind (hd iargs) (get-app-args new-nested)
                                              (mk-app-vec (mk-app-vec (mk-const (name-replace-prefix (const-name fn) auxi (const-name hd))
                                                                                (const-levels hd))
                                                                      iargs)
                                                          args nparams)))))))))))))))
          (mk-binding-fvars lamp asv r))))))

;;; ------------------------------------------------------------------
;;; Entry point

(defun restore-generated-term (e nparams aux aux-rec-map aux-ctor-map nnested)
  (declare (fixnum nparams nnested))
  (if (zerop nnested) e (restore-nested e nparams aux aux-rec-map aux-ctor-map)))

(defun generated-recursor-signature (st name g nparams aux aux-rec-map aux-ctor-map nnested)
  (make-cinfo :name name :kind :axiom :added t
              :lparams (if (level-param-p (ist-elim-level st))
                           (cons (level-a (ist-elim-level st)) (ist-lparams st))
                           (ist-lparams st))
              :type (restore-generated-term (car g) nparams aux aux-rec-map aux-ctor-map nnested)))

(defun call-with-generated-recursor-signatures
    (fn st final-rec-names gen nparams aux aux-rec-map aux-ctor-map nnested)
  (declare (function fn) (fixnum nparams nnested))
  (let ((saved nil))
    (unwind-protect
         (progn
           (loop for name in final-rec-names for g in gen
                 do (push (cons name (name-decl name)) saved)
                    (setf (name-decl name)
                          (generated-recursor-signature
                           st name g nparams aux aux-rec-map aux-ctor-map nnested)))
           (funcall fn))
      (dolist (pair saved) (setf (name-decl (car pair)) (cdr pair))))))

(defun rec-name-of (n) (mk-name n "rec"))

(defun check-inductive-block (blk)
  (let* ((types (ind-block-types blk))
         (first-t (first types))
         (lparams (cinfo-lparams first-t))
         (nparams (cinfo-nparams first-t))
         (*lparams* lparams) (*check-token* (check-token lparams))
         (orig-names (mapcar #'cinfo-name types))
         (temp-names '()))
    (declare (list types))
    (dolist (ty types)
      (unless (equal (cinfo-lparams ty) lparams) (kfail "inductive types must share universe parameters"))
      (unless (= (cinfo-nparams ty) nparams) (kfail "inductive types must share parameter count"))
      (unless (equal (cinfo-all ty) orig-names) (kfail "bad 'all' for ~A" (name-to-string (cinfo-name ty)))))
    ;; constructors per type, in declared order
    (let ((all-ctors (ind-block-ctors blk)))
      (dolist (ty types)
        (loop for cn in (cinfo-ctors ty)
              for i of-type fixnum from 0
              do (let ((cc (find cn all-ctors :key #'cinfo-name)))
                   (unless (and cc (eq (cinfo-induct cc) (cinfo-name ty)) (= (cinfo-cidx cc) i)
                                (equal (cinfo-lparams cc) lparams) (= (cinfo-nparams cc) nparams))
                     (kfail "bad constructor metadata for ~A" (name-to-string cn))))))
      (unless (= (length all-ctors) (reduce #'+ types :key (lambda (ty) (length (cinfo-ctors ty)))))
        (kfail "constructor count mismatch")))
    (let ((itypes (mapcar (lambda (ty)
                            (make-itype :name (cinfo-name ty) :type (cinfo-type ty)
                                        :ctors (mapcar (lambda (cn) (cons cn (cinfo-type (name-decl cn))))
                                                       (cinfo-ctors ty))))
                          types)))
      (multiple-value-bind (ext aux-fv elim-as) (elim-nested itypes lparams nparams)
        (let ((aux (let ((asv (coerce elim-as 'simple-vector)))
                     (mapcar (lambda (p) (cons (abstract-fvars (car p) asv) (cdr p))) aux-fv))))
        (unwind-protect
             (let* ((n (length ext))
                    (levels (mapcar #'mk-param lparams))
                    (st (make-ind-state :lparams lparams :levels levels :nparams nparams :types ext
                                        :ind-consts (map 'simple-vector (lambda (it) (mk-const (itype-name it) levels)) ext)
                                        :nindices (make-array n :initial-element 0))))
               ;; check types and register them temporarily
               (check-inductive-types st)
               (let ((is-rec (block-is-rec st))
                     (is-refl (block-is-reflexive st)))
                 (loop for it across ext
                       for i of-type fixnum from 0
                       do (let ((c (or (and (< i (length types)) (nth i types))
                                       (let ((c (make-cinfo :kind :induct :name (itype-name it) :type (itype-type it))))
                                         (push (itype-name it) temp-names)
                                         (setf (name-decl (itype-name it)) c)
                                         c))))
                            (setf (cinfo-result-level c) (ist-result-level st))
                            (when (>= i (length types))
                              (setf (cinfo-lparams c) lparams (cinfo-nparams c) nparams
                                    (cinfo-nindices c) (svref (ist-nindices st) i)
                                    (cinfo-all c) (map 'list #'itype-name ext)
                                    (cinfo-ctors c) (mapcar #'car (itype-ctors it))
                                    (cinfo-is-rec c) is-rec))
                            (when (< i (length types))
                              (unless (= (cinfo-nindices c) (the fixnum (svref (ist-nindices st) i)))
                                (kfail "numIndices mismatch for ~A" (name-to-string (cinfo-name c))))
                              (unless (eq (and (cinfo-is-rec c) t) (and is-rec t))
                                (kfail "isRec mismatch for ~A" (name-to-string (cinfo-name c))))
                              (unless (eq (and (cinfo-is-reflexive c) t) (and is-refl t))
                                (kfail "isReflexive mismatch for ~A" (name-to-string (cinfo-name c))))
                              (unless (= (cinfo-nnested c) (- n (length types)))
                                (kfail "numNested mismatch for ~A" (name-to-string (cinfo-name c)))))
                            (setf (cinfo-added c) t))))
               (check-constructors st)
               ;; check constructor field counts and register (aux) constructors
               (loop for it across ext
                     for i of-type fixnum from 0
                     do (loop for (cn . cty) in (itype-ctors it)
                              for ci of-type fixnum from 0
                              do (let ((nf (- (the fixnum (loop for x = cty then (binder-body x) while (pi-p x) count t))
                                              nparams)))
                                   (declare (fixnum nf))
                                   (if (< i (length types))
                                       (let ((c (name-decl cn)))
                                         (unless (= nf (cinfo-nfields c))
                                           (kfail "numFields mismatch for ~A" (name-to-string cn)))
                                         (setf (cinfo-added c) t))
                                       (let ((c (make-cinfo :kind :ctor :name cn :type cty :lparams lparams
                                                            :induct (itype-name it) :cidx ci :nparams nparams
                                                            :nfields nf)))
                                         (when (name-decl cn) (kfail "aux constructor name clash"))
                                         (push cn temp-names)
                                         (setf (name-decl cn) c))))))
               (init-elim-level st)
               (init-k-target st)
               (mk-rec-infos st)
               (let* ((aux-names (map 'list #'itype-name (subseq ext (length types))))
                      (rec-names (map 'simple-vector (lambda (it) (rec-name-of (itype-name it))) ext))
                      (gen (generate-recursors st rec-names))
                      (final-rec-names (loop for i below n
                                             collect (if (< i (length types))
                                                         (svref rec-names i)
                                                         (name-append-index (rec-name-of (first orig-names))
                                                                            (1+ (- i (length types)))))))
                      (aux-rec-map (loop for i from (length types) below n
                                         collect (cons (svref rec-names i) (nth i final-rec-names))))
                      (aux-ctor-map (loop for it across (subseq ext (length types))
                                          append (mapcar (lambda (c) (cons (car c) (itype-name it))) (itype-ctors it))))
                      (exported (ind-block-recs blk)))
                 (declare (ignore aux-names))
                 (unless (= (length exported) n)
                   (kfail "expected ~D recursors, export has ~D" n (length exported)))
                 (let ((nnested (- n (length types))))
                   (flet ((with-signatures (fn)
                            ;; Recursive calls in a computation rule may target any member of this block.
                            (call-with-generated-recursor-signatures
                             fn st final-rec-names gen nparams aux aux-rec-map aux-ctor-map nnested)))
                     (loop for g in gen for i of-type fixnum from 0 for rn in final-rec-names
                           do (let ((rc (find rn exported :key #'cinfo-name)))
                                (unless rc (kfail "missing recursor ~A" (name-to-string rn)))
                                (compare-recursor st rc g rn orig-names aux aux-rec-map aux-ctor-map
                                                  nnested i #'with-signatures)))))
                 (dolist (rc exported) (setf (cinfo-added rc) t))))
          ;; remove temporary aux declarations
          (dolist (tn temp-names) (setf (name-decl tn) nil))))))))

(defun compare-recursor (st rc gen rn orig-names aux aux-rec-map aux-ctor-map nnested d with-signatures)
  (declare (fixnum nnested d) (cons gen) (list aux))
  (let* ((nparams (ist-nparams st))
         (elim (ist-elim-level st))
         (want-lparams (if (level-param-p elim)
                           (cons (level-a elim) (ist-lparams st))
                           (ist-lparams st)))
         (restore (lambda (e) (if (> nnested 0) (restore-nested e nparams aux aux-rec-map aux-ctor-map) e)))
         (gty (funcall restore (car gen)))
         (infos (ist-rec-infos st)))
    (unless (equal (cinfo-lparams rc) want-lparams)
      (kfail "recursor ~A: universe parameters mismatch" (name-to-string rn)))
    (unless (equal (cinfo-all rc) orig-names)
      (kfail "recursor ~A: bad 'all'" (name-to-string rn)))
    (unless (and (= (cinfo-nparams rc) nparams)
                 (= (cinfo-nindices rc) (length (rec-info-indices (svref infos d))))
                 (= (cinfo-nmotives rc) (length infos))
                 (= (cinfo-nminors rc) (loop for inf across infos sum (length (rec-info-minors inf)) of-type fixnum))
                 (eq (and (cinfo-k rc) t) (and (ist-k-target st) t)))
      (kfail "recursor ~A: metadata mismatch" (name-to-string rn)))
    (let ((ty (cinfo-type rc)))
      (unless (or (expr-equal ty gty) (with-lparams (want-lparams)
                                         (ensure-sort (infer ty nil))
                                         (is-def-eq ty gty)))
        (kfail "recursor ~A: type mismatch~%  export:    ~A~%  generated: ~A"
               (name-to-string rn) (expr-to-string ty 30) (expr-to-string gty 30))))
    (let ((rules (cdr gen)))
      (declare (list rules))
      (unless (= (length rules) (length (cinfo-rules rc)))
        (kfail "recursor ~A: rule count mismatch" (name-to-string rn)))
      (loop for (cn nf rhs) in rules
            for rr in (cinfo-rules rc)
            do (let ((cn2 (if (> nnested 0)
                              ;; restore aux constructor names
                              (let ((auxi (cdr (assoc cn aux-ctor-map :test #'eq))))
                                (if auxi
                                    (let* ((nested (car (find auxi aux :key #'cdr :test #'eq)))
                                           (hd (get-app-fn nested)))
                                      (name-replace-prefix cn auxi (const-name hd)))
                                    cn))
                              cn))
                     (grhs (funcall restore rhs)))
                 (unless (and (eq cn2 (rec-rule-ctor rr)) (eql nf (rec-rule-nfields rr)))
                   (kfail "recursor ~A: rule metadata mismatch" (name-to-string rn)))
                 (unless (or (expr-equal grhs (rec-rule-rhs rr))
                             (funcall with-signatures
                                      (lambda ()
                                        (with-lparams (want-lparams)
                                          (and (is-def-eq (infer (rec-rule-rhs rr) nil) (infer grhs nil))
                                               (is-def-eq grhs (rec-rule-rhs rr)))))))
                   (kfail "recursor ~A: rule for ~A mismatch~%  export:    ~A~%  generated: ~A"
                          (name-to-string rn) (name-to-string cn2)
                          (expr-to-string (rec-rule-rhs rr) 30) (expr-to-string grhs 30))))))))
