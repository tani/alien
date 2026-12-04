(in-package #:clean)
(declaim (optimize (speed 3)
                   (safety 0)
                   (debug 0)
                   (space 0)
                   (compilation-speed 0))) ; see package.lisp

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

(defun nil-vector (size)
  "A fresh simple vector of SIZE NILs.  The NILs are stored as raw words,
four per iteration: NIL lives in static space, so the stores need no card
marks."
  (declare (type (unsigned-byte 41) size) (optimize (speed 3) (safety 0)))
  (let ((vec (make-array size))
        (w (sb-kernel:get-lisp-obj-address nil)))
    (declare (type sb-ext:word w))
    (sb-sys:with-pinned-objects (vec)
      (let ((sap (sb-sys:sap+ (sb-sys:int-sap (sb-kernel:get-lisp-obj-address vec))
                              (- (* sb-vm:vector-data-offset sb-vm:n-word-bytes)
                                 sb-vm:other-pointer-lowtag)))
            (n4 (* 8 (logand size -4))))
        (declare (fixnum n4))
        (do ((o 0 (+ o 32))) ((>= o n4))
          (declare (fixnum o))
          (setf (sb-sys:sap-ref-word sap o) w
                (sb-sys:sap-ref-word sap (+ o 8)) w
                (sb-sys:sap-ref-word sap (+ o 16)) w
                (sb-sys:sap-ref-word sap (+ o 24)) w))
        (do ((o n4 (+ o 8))) ((>= o (* 8 size)))
          (declare (fixnum o))
          (setf (sb-sys:sap-ref-word sap o) w))))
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
          when x do (let ((i (logand (name-hash x) mask)))
                      (loop while (svref new i) do (setf i (logand (1+ i) mask)))
                      (setf (svref new i) x)))
    (setf *name-table* new)))

(defun name-table-reserve (n)
  "Grow the intern table now so that N more names fit without growing it."
  (declare (fixnum n))
  (let ((want (* 2 (+ *name-count* n))))
    (when (> want (length *name-table*))
      (name-table-grow (ash 1 (integer-length want))))))

;;; String parts are always (SIMPLE-ARRAY CHARACTER (*)), so hashing and
;;; comparing them needs no dispatch on the element type.
(deftype part-string () '(simple-array character (*)))

(defun part-equal (q part)
  (typecase part
    (part-string (and (typep q 'part-string) (string= q part)))
    (fixnum (eql q part))
    (t (and (integerp q) (integerp part) (nat= q part)))))

(defun to-part-string (s)
  (declare (string s))
  (generic-arithmetic (coerce s 'part-string)))

(defun mk-name (prefix part)
  "The name PREFIX.PART, where PART is a string or a natural number."
  (declare (type name prefix))
  (when (and (stringp part) (not (typep part 'part-string)))
    (setf part (to-part-string part)))
  (let* ((h (mix (name-hash prefix)
                 (logand (typecase part
                           (part-string (sxhash part))
                           (fixnum (sxhash part))
                           (t (sxhash (the integer part))))
                         most-positive-fixnum)))
         (vec *name-table*) (mask (1- (length vec))) (i (logand h mask)))
    (declare (fixnum h mask i))
    (loop (let ((x (svref vec i)))
            (cond ((null x) (return))
                  ((and (= (name-hash x) h) (eq (name-prefix x) prefix)
                        (part-equal (name-part x) part))
                   (return-from mk-name x))))
          (setf i (logand (1+ i) mask)))
    (let ((n (%make-name prefix part h (prog1 *name-counter* (incf *name-counter*)))))
      (setf (svref vec i) n)
      (when (> (* 2 (incf *name-count*)) (length vec)) (name-table-grow))
      n)))

(defun name-from-string (s)
  "Build a name from a dotted string (no escaping; numeric components are not parsed)."
  (declare (string s))
  (let ((s (if (typep s 'part-string) s (to-part-string s))) (n *anonymous*) (start 0))
    (declare (part-string s) (fixnum start))
    (loop for i = (position #\. s :start start)
          do (setf n (mk-name n (subseq s start i)))
             (if i (setf start (1+ i)) (return n)))))

(defun name-to-string (n)
  (or (name-string n)
      (setf (name-string n)
            (sb-vm:in-same-arena (n "cached name")
              (if (eq n *anonymous*)
                  "[anonymous]"
                  (let ((parts '()))
                    (loop for x = n then (name-prefix x)
                          until (eq x *anonymous*)
                          do (push (name-part x) parts))
                    (format nil "~{~A~^.~}" parts)))))))

(defmethod print-object ((n name) s)
  (if *print-readably* (call-next-method) (format s "`~A" (name-to-string n))))

(defun name-append-index (n idx)
  "Lean's Name.appendIndexAfter: rec -> rec_1 when the last part is a string."
  (let ((p (name-part n)))
    (if (stringp p)
        (mk-name (name-prefix n) (format nil "~A_~D" p idx))
        (mk-name n (format nil "_~D" idx)))))

(defun name-replace-prefix (n old new)
  (cond ((eq n old) new)
        ((eq n *anonymous*) n)
        (t (mk-name (name-replace-prefix (name-prefix n) old new) (name-part n)))))

(defun name-has-prefix-p (n prefix)
  (loop for x = n then (name-prefix x)
        thereis (eq x prefix)
        until (eq x *anonymous*)))

(defvar *n-nat*) (defvar *n-nat-zero*) (defvar *n-nat-succ*) (defvar *n-string*)
(defvar *n-string-oflist*) (defvar *n-char*) (defvar *n-char-ofnat*) (defvar *n-list*)
(defvar *n-list-nil*) (defvar *n-list-cons*) (defvar *n-bool*) (defvar *n-bool-true*)
(defvar *n-bool-false*) (defvar *n-eq*) (defvar *n-eq-refl*) (defvar *n-quot*)
(defvar *n-quot-mk*) (defvar *n-quot-lift*) (defvar *n-quot-ind*)

(defun init-builtin-names ()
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
        *n-bool-false* (name-from-string "Bool.false")
        *n-eq* (name-from-string "Eq")
        *n-eq-refl* (name-from-string "Eq.refl")
        *n-quot* (name-from-string "Quot")
        *n-quot-mk* (name-from-string "Quot.mk")
        *n-quot-lift* (name-from-string "Quot.lift")
        *n-quot-ind* (name-from-string "Quot.ind"))
  (loop for (str . op) in '(("Nat.add" . :add) ("Nat.sub" . :sub) ("Nat.mul" . :mul)
                            ("Nat.div" . :div) ("Nat.mod" . :mod) ("Nat.gcd" . :gcd)
                            ("Nat.beq" . :beq) ("Nat.ble" . :ble) ("Nat.land" . :land)
                            ("Nat.lor" . :lor) ("Nat.xor" . :xor) ("Nat.shiftLeft" . :shl)
                            ("Nat.shiftRight" . :shr) ("Nat.pow" . :pow) ("Nat.succ" . :succ))
        do (setf (name-nat-op (name-from-string str)) op)))

