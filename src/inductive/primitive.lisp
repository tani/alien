(defpackage #:alien/src/inductive/primitive
  (:use #:common-lisp)
  (:import-from #:alien/src/shared/sha256 #:sha256)
  (:import-from #:alien/src/shared/name #:*anonymous* #:name-part #:name-prefix)
  (:import-from #:alien/src/shared/level #:level-a #:level-b #:level-kind)
  (:shadowing-import-from #:alien/src/shared/expr #:pi #:sort)
  (:import-from #:alien/src/shared/expr #:app #:app-arg #:app-fn #:binder-body #:binder-dom #:bvar #:bvar-idx
    #:const #:const-levels #:const-name #:lam #:let-e #:let-e-body #:let-e-type #:let-e-val #:natlit #:natlit-val
    #:proj #:proj-idx #:proj-sname #:proj-struct #:sort-level #:strlit #:strlit-val)
  (:import-from #:alien/src/shared/env #:cinfo-all #:cinfo-block #:cinfo-cidx #:cinfo-ctors #:cinfo-induct
    #:cinfo-is-rec #:cinfo-is-reflexive #:cinfo-k #:cinfo-kind #:cinfo-lparams #:cinfo-name #:cinfo-nfields
    #:cinfo-nindices #:cinfo-nminors #:cinfo-nmotives #:cinfo-nnested #:cinfo-nparams #:cinfo-quot-kind
    #:cinfo-rules #:cinfo-type #:cinfo-value #:get-const #:ind-block-ctors #:ind-block-recs #:ind-block-types
    #:rec-rule-ctor #:rec-rule-nfields #:rec-rule-rhs)
  (:export #:primitive-digest #:known-primitive-p))

(in-package #:alien/src/inductive/primitive)

;; Number the structural DAG in postorder. Neither export IDs, sharing, binder
;; names nor the order of unrelated declarations affect the byte sequence.
(defvar *nodes*)
(defvar *ids*)
(defvar *pending*)
(defvar *seen*)

(defun node (&rest fields)
  "Return a structural node ID and emit each distinct record exactly once."
  (or (gethash fields *nodes*)
      (let ((id (hash-table-count *nodes*)))
        (when (> id 16384) (throw 'unknown-primitive nil))
        (write fields)
        (terpri)
        (setf (gethash fields *nodes*) id))))

(defun name-id (n)
  "Preserve component boundaries and the difference between numeric and string names."
  (cond ((eq n *anonymous*) (node :anonymous))
        ((gethash n *ids*))
        (t (setf (gethash n *ids*) (node :name (name-id (name-prefix n)) (name-part n))))))

(defun reference (n)
  "Schedule each referenced declaration once, including references in projections."
  (unless (gethash n *seen*)
    (setf (gethash n *seen*) t)
    (push (get-const n) *pending*))
  (name-id n))

(defun level-id (l)
  "Record the exact universe expression, including parameter identity."
  (or (gethash l *ids*)
      (setf (gethash l *ids*)
        (ecase (level-kind l)
          (0 (node :zero))
          (1 (node :succ (level-id (level-a l))))
          ((2 3) (node (level-kind l) (level-id (level-a l)) (level-id (level-b l))))
          (4 (node :param (name-id (level-a l))))))))

(defun term-id (e)
  "Encode a term without recursing twice through shared inputs."
  (or (gethash e *ids*)
      (setf (gethash e *ids*)
        (etypecase e
          (bvar (node :bvar (bvar-idx e)))
          (sort (node :sort (level-id (sort-level e))))
          (const (node :const (reference (const-name e)) (mapcar #'level-id (const-levels e))))
          (app (node :app (term-id (app-fn e)) (term-id (app-arg e))))
          (lam (node :lam (term-id (binder-dom e)) (term-id (binder-body e))))
          (pi (node :pi (term-id (binder-dom e)) (term-id (binder-body e))))
          (let-e (node :let (term-id (let-e-type e)) (term-id (let-e-val e)) (term-id (let-e-body e))))
          (proj (node :proj (reference (proj-sname e)) (proj-idx e) (term-id (proj-struct e))))
          (natlit (node :nat (natlit-val e)))
          (strlit (node :str (strlit-val e)))))))

(defun rule-id (rule)
  "Record the constructor, field count and computation rule of one recursor branch."
  (node :rule (reference (rec-rule-ctor rule)) (rec-rule-nfields rule) (term-id (rec-rule-rhs rule))))

(defun block-members (block)
  "Include all members of the checked mutual block in a fixed order."
  (mapcar (lambda (c) (reference (cinfo-name c)))
    (append (ind-block-types block) (ind-block-ctors block) (ind-block-recs block))))

(defun computation (c)
  "Include every computational field. Checked proofs and opaque bodies contribute only their type."
  (ecase (cinfo-kind c)
    (:def (term-id (cinfo-value c)))
    ((:thm :axiom :opaque) nil)
    (:quot (cinfo-quot-kind c))
    (:induct
     (list (mapcar #'name-id (cinfo-all c)) (mapcar #'name-id (cinfo-ctors c))
           (cinfo-nparams c) (cinfo-nindices c) (cinfo-nnested c) (cinfo-is-rec c) (cinfo-is-reflexive c)))
    (:ctor (list (name-id (cinfo-induct c)) (cinfo-cidx c) (cinfo-nparams c) (cinfo-nfields c)))
    (:rec
     (list (mapcar #'name-id (cinfo-all c)) (cinfo-nparams c) (cinfo-nindices c)
           (cinfo-nmotives c) (cinfo-nminors c) (cinfo-k c) (mapcar #'rule-id (cinfo-rules c))))))

(defun emit-declaration (c)
  "Record a declaration and enqueue any dependencies discovered in its type or computation."
  (let ((block (cinfo-block c)))
    (node :decl (name-id (cinfo-name c)) (cinfo-kind c) (mapcar #'name-id (cinfo-lparams c))
      (term-id (cinfo-type c)) (and block (block-members block)) (computation c))))

(defun emit-closure (root)
  "Write ROOT and the transitive closure of its computational dependencies."
  (let ((*nodes* (make-hash-table :test 'equal)) (*ids* (make-hash-table :test 'eq))
        (*pending* (list root)) (*seen* (make-hash-table :test 'eq)))
    (setf (gethash (cinfo-name root) *seen*) t)
    (loop while *pending* do (emit-declaration (pop *pending*)))))

(defun primitive-digest (c)
  "Compute the digest of C, declining unusually large dependency graphs."
  (catch 'unknown-primitive
    (with-standard-io-syntax
      (let* ((*print-readably* nil)
             (data (with-output-to-string (*standard-output*) (emit-closure c))))
        (sha256 (sb-ext:string-to-octets data :external-format :utf-8))))))

;; For each operator, respectively Lean 4.36.0 and 4.29.1. These are
;; digests of the checked declarations, never of filenames or version tags.
(defparameter *primitive-digests*
  '((:mod "e78d448773e39c7f5f6b96691c8577f2d50d4b033bee09b9f462dadc35c66a5c"
       "4f87488b78cb0104d18d63ba0ce1cc0863d488a435bf9520cc1f056be1ea52db")
    (:div "1cf567962f9ff3f9d5fe39da6433cedec3637a3b162c5754d64bdfe32254741a"
       "8f8db1e5eb760b772f5290a35a13c8983e58b91095c758ff0a6f4162d5922404")
    (:land "2ae7507843836c85ebdce4822f7430c1f1880be032ab0ed82aba1b82b63cbed1"
       "d925a9433fd7bcea0d3408fc32abe2db04427299ada259c1be72777486e660a8")
    (:gcd "9efc964890a41f7b5e677c70561ab4bbba1b016c5600e6fbaa352b534d6d2793"
       "5b53baea3050d04ada71647027e9c5607893cd5982b98c8c435af1d245a8c1ea")
    (:lor "4fb40f41ddef2fca1382b9c019110810f856da19d6e8363a0fe0783e84128541"
       "4c501bb29d422ccaa9b04f07b46eeb332e88e908603904e76772a06e3c138466")
    (:xor "7abc086f12e3a6a72185f7a697e9c5d9e537c6d17336f9b64f94a5118a30ef7f"
       "0c547eb91a6ccbf7492362b186b8d5b8ebfa7537e2fa44199786c9baba2d2ec7")))

(defun known-primitive-p (op c)
  "Recognize fuel-based and well-founded definitions from trusted Lean Init exports."
  (member (primitive-digest c) (cdr (assoc op *primitive-digests*)) :test #'equal))
