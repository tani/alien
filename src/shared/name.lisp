(defpackage #:alien/src/shared/name
  (:use #:common-lisp)
  (:import-from #:alien/src/shared/package #:fx+ #:generic-arithmetic #:mix #:nat=)
  (:export #:*anonymous* #:*n-bool* #:*n-bool-false* #:*n-bool-true* #:*n-char* #:*n-char-ofnat* #:*n-eq* #:*n-eq-refl*
    #:*n-list-cons* #:*n-list-nil* #:*n-nat* #:*n-nat-succ* #:*n-nat-zero* #:*n-quot* #:*n-quot-ind*
    #:*n-quot-lift* #:*n-quot-mk* #:*n-string* #:*n-string-oflist* #:*name-count* #:*name-counter* #:*name-table*
    #:init-builtin-names #:mk-name #:mk-name-with-hash #:part-hash #:name #:name-append-index #:name-decl
    #:name-hash #:name-id #:name-nat-op
    #:name-part #:name-prefix #:name-replace-prefix #:name-table-reserve #:name-to-string))

(in-package #:alien/src/shared/name)
(declaim (optimize (speed 3) (safety 0) (debug 0)
          (space 0) (compilation-speed 0)))

;;; Hierarchical names, interned. The name object also carries the
;;; environment slot, so constant lookup is a single slot read.

(defstruct (name (:constructor %make-name (prefix part hash id)) (:copier nil))
  (prefix nil)                          ; name or nil (anonymous)
  (part nil)                            ; string, integer or nil
  (hash 0 :type (and fixnum unsigned-byte))
  (id 0 :type fixnum)                   ; creation order, used as a total order
  (decl nil)                            ; constant-info or nil
  (nat-op nil)                          ; keyword for native Nat ops
  (string nil))                         ; cached printed form

(defvar *anonymous* (%make-name nil nil 7 0))
(defvar *name-counter* 1)
(declaim (type fixnum *name-counter*))

(defun fill-nil-words (vec size)
  "Fill SIZE pointer slots of the pinned vector VEC with static NIL."
  (declare (simple-vector vec) (type (unsigned-byte 41) size))
  (let* ((base (sb-sys:int-sap (sb-kernel:get-lisp-obj-address vec)))
         (offset (- (* sb-vm:vector-data-offset sb-vm:n-word-bytes) sb-vm:other-pointer-lowtag))
         (sap (sb-sys:sap+ base offset))
         (word (sb-kernel:get-lisp-obj-address nil))
         (end (* sb-vm:n-word-bytes size))
         (aligned (* sb-vm:n-word-bytes (logand size -4))))
    (declare (type sb-ext:word word) (fixnum end aligned))
    (loop for o of-type fixnum from 0 below aligned by (* 4 sb-vm:n-word-bytes)
      do (setf (sb-sys:sap-ref-word sap o) word
               (sb-sys:sap-ref-word sap (+ o sb-vm:n-word-bytes)) word
               (sb-sys:sap-ref-word sap (+ o (* 2 sb-vm:n-word-bytes))) word
               (sb-sys:sap-ref-word sap (+ o (* 3 sb-vm:n-word-bytes))) word))
    (loop for o of-type fixnum from aligned below end by sb-vm:n-word-bytes
      do (setf (sb-sys:sap-ref-word sap o) word))))

(defun nil-vector (size)
  "Allocate a simple vector of SIZE NILs without write barriers."
  (declare (type (unsigned-byte 41) size))
  (let ((vec (make-array size)))
    (sb-sys:with-pinned-objects (vec)
      (fill-nil-words vec size))
    vec))

;;; The intern table: open addressing on the name hash, compared by prefix
;;; (EQ) and part, so a lookup allocates nothing.
(defvar *name-table* (make-array 4096 :initial-element nil))
(defvar *name-count* 0)
(declaim (type simple-vector *name-table*) (type fixnum *name-count*))

(defun name-table-grow (&optional (size (* 2 (length *name-table*))))
  "Rehash the intern table into SIZE (a power of two) slots."
  (let* ((old *name-table*) (new (nil-vector size))
         (mask (1- (length new))))
    (loop for x across old
      when x
        do (let ((i (logand (name-hash x) mask)))
             (loop while (svref new i) do (setf i (logand (1+ i) mask)))
             (setf (svref new i) x)))
    (setf *name-table* new)))

(defun name-table-reserve (n)
  "Grow the intern table now so that N more names fit without growing it."
  (declare (type (and fixnum unsigned-byte) n))
  (let ((want (the fixnum (* 2 (fx+ *name-count* n))))
        (size (length *name-table*)))
    (declare (fixnum size))
    (when (> want size)
      (loop while (<= size want) do (setf size (the fixnum (* 2 size))))
      (name-table-grow size))))

;;; String parts are always (SIMPLE-ARRAY CHARACTER (*)), so hashing and
;;; comparing them needs no dispatch on the element type.
(deftype part-string () '(simple-array character (*)))

(defun part-equal (q part)
  "Compare two interned-name components, allowing string and integer parts."
  (typecase part
    (part-string (and (typep q 'part-string) (string= q part)))
    (fixnum (eql q part))
    (t (and (integerp q) (integerp part) (nat= q part)))))

(defun to-part-string (s)
  "Convert a string component to the name table's simple character representation."
  (declare (string s))
  (generic-arithmetic (coerce s 'part-string)))

(declaim (inline part-hash name-key-equal-p insert-name))
(defun part-hash (part)
  "Hash a string or integer name component as a nonnegative fixnum."
  (logand
   (typecase part
     (part-string (sxhash part))
     (fixnum (sxhash part))
     (t (sxhash (the integer part))))
   most-positive-fixnum))

(defun name-key-equal-p (entry hash prefix part)
  "Whether ENTRY is the name described by HASH, PREFIX and PART."
  (declare (type name entry) (fixnum hash))
  (and (= (name-hash entry) hash) (eq (name-prefix entry) prefix)
       (part-equal (name-part entry) part)))

(defun insert-name (vec index hash prefix part)
  "Create a name at the free slot INDEX and grow the intern table if needed."
  (declare (simple-vector vec) (fixnum index))
  (let ((n (%make-name prefix part hash (prog1 *name-counter* (incf *name-counter*)))))
    (setf (svref vec index) n)
    (when (> (* 2 (incf *name-count*)) (length vec)) (name-table-grow))
    n))

(defun mk-name (prefix part)
  "Intern PREFIX.PART, where PART is a string or natural number."
  (declare (type name prefix))
  (when (and (stringp part) (not (typep part 'part-string)))
    (setf part (to-part-string part)))
  (mk-name-with-hash prefix part (part-hash part)))

(defun mk-name-with-hash (prefix part raw-hash)
  "Intern canonical PREFIX.PART using its precomputed component RAW-HASH."
  (declare (type name prefix) (type (and fixnum unsigned-byte) raw-hash))
  (let* ((hash (mix (name-hash prefix) raw-hash))
         (vec *name-table*) (mask (1- (length vec))) (i (logand hash mask)))
    (declare (fixnum hash mask i))
    (loop
      (let ((entry (svref vec i)))
        (unless entry (return (insert-name vec i hash prefix part)))
        (when (name-key-equal-p entry hash prefix part) (return entry)))
      (setf i (logand (1+ i) mask)))))

(defun name-from-string (s)
  "Build a name from a dotted string (no escaping; numeric components are not parsed)."
  (declare (string s))
  (let ((s (if (typep s 'part-string) s (to-part-string s))) (n *anonymous*) (start 0))
    (declare (part-string s) (fixnum start))
    (loop for i = (position #\. s :start start)
          do (setf n (mk-name n (subseq s start i)))
             (if i (setf start (1+ i)) (return n)))))

(defun format-name-path (n)
  "Format N's dotted components in root-to-leaf order."
  (if (eq n *anonymous*)
      "[anonymous]"
      (let ((parts '()))
        (loop for x = n then (name-prefix x) until (eq x *anonymous*)
          do (push (name-part x) parts))
        (format nil "~{~A~^.~}" parts))))

(defun name-to-string (n)
  "Return N's dotted spelling, caching it in the name's arena."
  (or (name-string n)
      (setf (name-string n)
            (sb-vm:in-same-arena (n "cached name") (format-name-path n)))))

(defmethod print-object ((n name) s)
  "Print N with a name marker unless readable output was requested."
  (if *print-readably* (call-next-method) (format s "`~A" (name-to-string n))))

(defun name-append-index (n idx)
  "Lean's Name.appendIndexAfter: rec -> rec_1 when the last part is a string."
  (let ((p (name-part n)))
    (if (stringp p)
        (mk-name (name-prefix n) (format nil "~A_~D" p idx))
        (mk-name n (format nil "_~D" idx)))))

(defun name-replace-prefix (n old new)
  "Replace OLD by NEW when OLD is a prefix of N."
  (cond ((eq n old) new)
        ((eq n *anonymous*) n)
        (t (mk-name (name-replace-prefix (name-prefix n) old new) (name-part n)))))

(defvar *n-nat*) (defvar *n-nat-zero*) (defvar *n-nat-succ*) (defvar *n-string*)
(defvar *n-string-oflist*) (defvar *n-char*) (defvar *n-char-ofnat*) (defvar *n-list*)
(defvar *n-list-nil*) (defvar *n-list-cons*) (defvar *n-bool*) (defvar *n-bool-true*)
(defvar *n-bool-false*) (defvar *n-eq*) (defvar *n-eq-refl*) (defvar *n-quot*)
(defvar *n-quot-mk*) (defvar *n-quot-lift*) (defvar *n-quot-ind*)

(defun init-literal-names ()
  "Intern the builtin names used when typing and reducing literals."
  (setf *n-nat* (name-from-string "Nat")
        *n-nat-zero* (name-from-string "Nat.zero")
        *n-nat-succ* (name-from-string "Nat.succ")
        *n-string* (name-from-string "String")
        *n-string-oflist* (name-from-string "String.ofList")
        *n-char* (name-from-string "Char")
        *n-char-ofnat* (name-from-string "Char.ofNat")
        *n-list* (name-from-string "List")
        *n-list-nil* (name-from-string "List.nil")
        *n-list-cons* (name-from-string "List.cons")
        *n-bool* (name-from-string "Bool")
        *n-bool-true* (name-from-string "Bool.true")
        *n-bool-false* (name-from-string "Bool.false")))

(defun init-quotient-names ()
  "Intern equality and the quotient primitive names."
  (setf *n-eq* (name-from-string "Eq")
        *n-eq-refl* (name-from-string "Eq.refl")
        *n-quot* (name-from-string "Quot")
        *n-quot-mk* (name-from-string "Quot.mk")
        *n-quot-lift* (name-from-string "Quot.lift")
        *n-quot-ind* (name-from-string "Quot.ind")))

(defun init-nat-operations ()
  "Associate native natural-number operations with their builtin names."
  (let ((operations
          '(("Nat.add" . :add) ("Nat.sub" . :sub) ("Nat.mul" . :mul)
            ("Nat.div" . :div) ("Nat.mod" . :mod) ("Nat.gcd" . :gcd)
            ("Nat.beq" . :beq) ("Nat.ble" . :ble) ("Nat.land" . :land)
            ("Nat.lor" . :lor) ("Nat.xor" . :xor) ("Nat.shiftLeft" . :shl)
            ("Nat.shiftRight" . :shr) ("Nat.pow" . :pow) ("Nat.succ" . :succ))))
    (loop for (spelling . operation) in operations
      do (setf (name-nat-op (name-from-string spelling)) operation))))

(defun init-builtin-names ()
  "Initialize the names and operations recognized directly by the kernel."
  (init-literal-names)
  (init-quotient-names)
  (init-nat-operations))

