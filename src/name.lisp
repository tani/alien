(in-package #:klean)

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
(defvar *name-table* (make-hash-table :test 'equal))

(defun name-key (prefix part) (cons (name-id prefix) part))

(defun mk-name (prefix part)
  (let ((key (name-key prefix part)))
    (or (gethash key *name-table*)
        (setf (gethash key *name-table*)
              (%make-name prefix part
                          (mix (name-hash prefix)
                               (if (integerp part)
                                   (logand (sxhash part) most-positive-fixnum)
                                   (logand (sxhash part) most-positive-fixnum)))
                          (prog1 *name-counter* (incf *name-counter*)))))))

(defun name-from-string (s)
  "Build a name from a dotted string (no escaping; numeric components are not parsed)."
  (let ((n *anonymous*) (start 0))
    (loop for i = (position #\. s :start start)
          do (setf n (mk-name n (subseq s start i)))
             (if i (setf start (1+ i)) (return n)))))

(defun name-to-string (n)
  (or (name-string n)
      (setf (name-string n)
            (if (eq n *anonymous*)
                "[anonymous]"
                (let ((parts '()))
                  (loop for x = n then (name-prefix x)
                        until (eq x *anonymous*)
                        do (push (name-part x) parts))
                  (format nil "~{~A~^.~}" parts))))))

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

