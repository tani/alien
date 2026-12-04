(in-package #:clean)
(declaim (optimize (speed 3)
                   (safety 0)
                   (debug 0)
                   (space 0)
                   (compilation-speed 0))) ; see package.lisp

;;; Environment: constant infos hang off the interned name object.

(defstruct (cinfo (:copier nil))
  (kind nil :type symbol)           ; :axiom :def :thm :opaque :quot :induct :ctor :rec
  (name nil :type name)
  (lparams nil :type list)          ; list of names
  (type nil)
  (value nil)
  (hints nil)                       ; :opaque | :abbrev | integer height (defs)
  (added nil)                       ; t once checked & added to the environment
  (pos -1 :type fixnum)             ; position of its top-level declaration, see *VISIBLE-LIMIT*
  ;; inductive
  (nparams 0 :type fixnum)
  (nindices 0 :type fixnum)
  (result-level nil)                ; inductive: universe of the type, params abstracted
  (all nil :type list)              ; names
  (ctors nil :type list)            ; names (inductive)
  (is-rec nil)
  (is-reflexive nil)
  (nnested 0 :type fixnum)
  ;; ctor
  (induct nil)                      ; name (ctor)
  (cidx 0 :type fixnum)
  (nfields 0 :type fixnum)
  ;; rec
  (nmotives 0 :type fixnum)
  (nminors 0 :type fixnum)
  (rules nil :type list)            ; list of rec-rule
  (k nil)
  (quot-kind nil)
  ;; block (for inductive declarations): the raw block record
  (block nil)
  ;; misc caches
  (struct-like :unknown)
  ;; argument trials with this head: visits, trials run, successes
  (trial-visits 0 :type fixnum)
  (trial-runs 0 :type fixnum)
  (trial-wins 0 :type fixnum))

(defstruct (rec-rule (:copier nil))
  (ctor nil :type name)
  (nfields 0 :type fixnum)
  (rhs nil))

(defmethod print-object ((c cinfo) s)
  (format s "#<~A ~A>" (cinfo-kind c) (name-to-string (cinfo-name c))))

(defstruct (ind-block (:copier nil))
  (types nil :type list)            ; cinfos
  (ctors nil :type list)
  (recs nil :type list))

(defvar *visible-limit* most-positive-fixnum
  "Only constants of declarations before this position are visible.  The
parallel checker adds every declaration first and then checks declaration
K with the limit K, so a declaration still cannot refer to itself or to a
later one.")
(declaim (type fixnum *visible-limit*) (sb-ext:always-bound *visible-limit*))

(declaim (inline find-const))
(defun find-const (n)
  (let ((c (name-decl n)))
    (and c (cinfo-added c) (< (cinfo-pos c) *visible-limit*) c)))

(defun get-const (n)
  (or (find-const n) (kfail "unknown constant '~A'" (name-to-string n))))

(defun cinfo-has-value-p (c)
  (member (cinfo-kind c) '(:def :thm)))

(defun is-structure-like (indname)
  "Inductive with one constructor, no indices, not recursive."
  (let ((c (find-const indname)))
    (and c (eq (cinfo-kind c) :induct)
         (let ((s (cinfo-struct-like c)))
           (if (eq s :unknown)
               (setf (cinfo-struct-like c)
                     (and (= (length (cinfo-ctors c)) 1)
                          (= (cinfo-nindices c) 0)
                          (not (cinfo-is-rec c))))
               s)))))
