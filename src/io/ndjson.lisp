(defpackage #:alien/src/io/ndjson
  (:use #:common-lisp)
  (:import-from #:alien/src/shared/package #:generic-arithmetic #:kernel-error #:kernel-error-message #:kfail
    #:reject-declaration #:unsupported-export)
  (:import-from #:alien/src/shared/name #:*anonymous* #:mk-name #:mk-name-with-hash #:part-hash #:name
    #:name-decl #:name-table-reserve #:name-to-string)
  (:import-from #:alien/src/shared/level #:*level-zero* #:mk-imax-core #:mk-max-core #:mk-param #:mk-succ)
  (:import-from #:alien/src/shared/expr #:%mk-let #:%mk-proj #:*intern-perm* #:binder-bvr #:expr #:expr-info
    #:info-bvr #:info-flags #:info-hash #:let-hash #:mk-bvar #:mk-const #:mk-natlit #:mk-sort #:mk-strlit
    #:proj-hash #:raw-app #:raw-lam #:raw-node #:raw-pi #:truly-the #:with-support)
  (:import-from #:alien/src/shared/env #:cinfo-block #:cinfo-quot-kind #:make-cinfo #:make-ind-block
    #:make-rec-rule)
  (:import-from #:alien/src/io/nat-reference #:*nat-reference-snapshots*)
  (:export #:load-nat-reference #:load-ndjson #:reset-keys))

(in-package #:alien/src/io/ndjson)
(declaim (optimize (speed 3)
                (safety 0)
                (debug 0)
                (space 0)
                (compilation-speed 0))) ; see package.lisp

;;; A small, allocation-conscious JSON reader specialised for the
;;; olean-export NDJSON format (versions 3.1.0 and 3.2.0).  Each line goes
;;; to the first reader that accepts it:
;;;   FAST-LINE   name, level and expression lines in the exporter's
;;;               canonical spelling (sorted keys, no spaces), in one pass;
;;;   SCAN-LINE   other name, level and expression lines, without allocating;
;;;   JP-OBJECT   everything else (declarations), parsed into plists whose
;;;               keys are keywords.

(deftype octets () '(simple-array (unsigned-byte 8) (*)))

(eval-when (:compile-toplevel :load-toplevel :execute)
 (defparameter *keys*
   '(:meta :in :il :ie :str :num :pre :i :param :succ :max :imax :bvar :sort :const
     :name :us :app :fn :arg :lam :forallE :letE :binderInfo :body :type :value :nondep
     :mdata :expr :proj :typeName :idx :struct :natVal :strVal :def :thm :axiom :opaque
     :quot :inductive :all :hints :regular :levelParams :safety :isUnsafe :kind :ctors :recs
     :types :cidx :induct :numFields :numParams :k :numIndices :numMinors :numMotives :rules
     :ctor :nfields :rhs :isRec :isReflexive :numNested :exporter :format :lean :version
     :githash :isImpredicative :isK :hasProjections :hasEta :hasLargeElim))

 (defun key-index-of (k)
   "Return the fixed scanner index of known keyword K."
   (or (position k (the list *keys*) :test #'eq)
       (error "unknown key ~S" k))))


(defun key-name (k)
  "Return K's case-sensitive JSON spelling when it differs from lowercasing."
  ;; JSON keys are case sensitive; map from the canonical spelling.
  (ecase k
    (:forallE "forallE") (:letE "letE") (:binderInfo "binderInfo")
    (:typeName "typeName") (:natVal "natVal") (:strVal "strVal")
    (:levelParams "levelParams") (:isUnsafe "isUnsafe")
    (:numFields "numFields") (:numParams "numParams")
    (:numIndices "numIndices") (:numMinors "numMinors")
    (:numMotives "numMotives") (:isRec "isRec")
    (:isReflexive "isReflexive") (:numNested "numNested")
    (:isImpredicative "isImpredicative") (:isK "isK")
    (:hasProjections "hasProjections") (:hasEta "hasEta")
    (:hasLargeElim "hasLargeElim")))

;;; Keys are resolved to their index in *KEYS* straight from the input
;;; buffer: a small open-addressed table compared byte by byte, so looking
;;; a key up allocates nothing.

(defmacro kx (k)
  "Expand known key K to its fixed scanner index."
  (key-index-of k))

(defconstant +key-slots+ 512)
(defvar *key-kws* (coerce (the list *keys*) 'simple-vector))
(defvar *key-slot-bytes* (make-array +key-slots+ :initial-element nil))
(defvar *key-slot-idx* (make-array +key-slots+ :element-type 'fixnum :initial-element -1))
(declaim (type simple-vector *key-kws* *key-slot-bytes*)
  (type (simple-array fixnum (#.+key-slots+)) *key-slot-idx*))

(declaim (inline key-hash))
(defun key-hash (buf start end)
  "Hash BUF[START,END) to a key-table slot using only input bytes."
  (declare (type octets buf) (fixnum start end)
    (optimize (speed 3) (safety 0)))
  (let ((h (- end start)))
    (declare (type (unsigned-byte 24) h))
    (loop for i of-type fixnum from start below end
      do (setf h (logand (+ (* h 33) (aref buf i)) #xFFFFFF)))
    (logand (logxor h (ash h -9)) (1- +key-slots+))))

(defun reset-keys ()
  "Release the key byte vectors retained by the previous input."
  (fill *key-slot-bytes* nil))

(defun init-key-slot (k idx)
  "Install K at scanner index IDX in the byte-comparing hash table."
  (let* ((s (handler-case (key-name k)
              (error () (string-downcase (symbol-name k)))))
         (b (sb-ext:string-to-octets s :external-format :utf-8))
         (slot (key-hash b 0 (length b))))
    (loop while (svref *key-slot-bytes* slot)
      do (setf slot (logand (1+ slot) (1- +key-slots+))))
    (setf (svref *key-slot-bytes* slot) b
      (aref *key-slot-idx* slot) idx)))

(defun init-keys ()
  "Rebuild the key lookup table for a new input file."
  (reset-keys)
  (fill *key-slot-idx* -1)
  (loop for k in *keys* for idx of-type fixnum from 0
    do (init-key-slot k idx)))

(declaim (inline key-bytes=))
(defun key-bytes= (kb buf start len)
  "Whether key bytes KB match LEN bytes of BUF beginning at START."
  (declare (type octets kb buf) (fixnum start len))
  (and (= (length kb) len)
    (loop for j of-type fixnum below len
      always (= (aref kb j) (aref buf (+ start j))))))

(defun key-index (buf start end)
  "Index in *KEYS* of the key spelled by BUF[START,END), or -1."
  (declare (type octets buf) (fixnum start end)
    (optimize (speed 3) (safety 0)))
  (let ((slot (key-hash buf start end)) (len (- end start)))
    (declare (fixnum slot len))
    (loop
      (let ((kb (svref *key-slot-bytes* slot)))
        (when (null kb) (return -1))
        (let ((kb kb))
          (declare (type octets kb))
          (when (key-bytes= kb buf start len)
            (return (aref *key-slot-idx* slot))))
        (setf slot (logand (1+ slot) (1- +key-slots+)))))))

(defstruct (jparser (:constructor make-jparser (buf pos end)))
  (buf nil :type octets)
  (pos 0 :type fixnum)
  (end 0 :type fixnum))

(declaim (inline jp-peek jp-skip-ws))
(defun jp-peek (p)
  "Return the byte at P's current parser position."
  (aref (jparser-buf p) (jparser-pos p)))

(defun jp-skip-ws (p)
  "Advance P over spaces, tabs and carriage returns."
  (let ((buf (jparser-buf p)) (i (jparser-pos p)))
    (declare (fixnum i))
    (loop while (let ((c (aref buf i)))
                (or (= c 32) (= c 9) (= c 13)))
      do (incf i))
    (setf (jparser-pos p) i)))

(defun jp-error (p msg)
  "Signal a JSON parse error at P's byte offset with message MSG."
  (kfail "JSON parse error at byte ~D: ~A" (jparser-pos p) msg))

(declaim (inline jp-expect))
(defun jp-expect (p c)
  "Skip JSON whitespace and consume byte C, or signal a parse error."
  (declare (type (unsigned-byte 8) c))
  (jp-skip-ws p)
  (unless (= (jp-peek p) c) (jp-error p (format nil "expected ~C" (code-char c))))
  (incf (jparser-pos p)))

(defun jp-key-index (p)
  "Read a quoted key; return its index in *KEYS*, or -1 for an unknown key."
  (declare (optimize (speed 3) (safety 0)))
  (jp-expect p 34)
  (let* ((buf (jparser-buf p)) (start (jparser-pos p)) (i start))
    (declare (fixnum i start))
    (loop until (= (aref buf i) 34) do (incf i))
    (setf (jparser-pos p) (1+ i))
    (key-index buf start i)))

(defun jp-key (p)
  "Read a quoted object key and return its keyword, rejecting unknown keys."
  (let* ((start (1+ (progn (jp-skip-ws p) (jparser-pos p))))
         (k (jp-key-index p)))
    (declare (fixnum k))
    (if (< k 0)
        (let ((bytes (jparser-buf p)) (end (1- (jparser-pos p))))
          (kfail "unknown JSON key ~S"
            (sb-ext:octets-to-string bytes :start start :end end
              :external-format :utf-8)))
        (svref *key-kws* k))))

(declaim (inline jp-string-body))
(defun jp-string-body (buf start end escaped)
  "Decode BUF[START,END), using escapes only when ESCAPED is true."
  (declare (octets buf) (fixnum start end))
  (if escaped
      (decode-escaped buf start end)
      (if (loop for j from start below end always (< (aref buf j) 128))
          (let ((s (make-string (- end start) :element-type 'base-char)))
            (loop for j from start below end for k from 0
              do (setf (schar s k) (code-char (aref buf j))))
            s)
          (sb-ext:octets-to-string buf :start start :end end :external-format :utf-8))))

(defun jp-string (p)
  "Read one JSON string, retaining the input position and escape behavior."
  (declare (optimize (speed 3) (safety 0)))
  (jp-expect p 34)
  (let* ((buf (jparser-buf p)) (start (jparser-pos p)) (i start) (esc nil))
    (declare (fixnum i start))
    (loop
      (let ((c (aref buf i)))
        (cond ((= c 34) (return))
          ((= c 92) (setf esc t) (incf i 2))
          (t (incf i)))))
    (setf (jparser-pos p) (1+ i))
    (jp-string-body buf start i esc)))

(defun escaped-codepoint (buf i)
  "Decode the four hexadecimal bytes at BUF[I,I+4)."
  (declare (octets buf) (fixnum i))
  (parse-integer (map 'string #'code-char (subseq buf i (+ i 4))) :radix 16))

(defun write-unicode-escape (buf i end out)
  "Write the Unicode escape at I to OUT and return the next input index."
  (declare (octets buf) (fixnum i end))
  (let ((cp (escaped-codepoint buf i)))
    (incf i 4)
    (when (and (<= #xD800 cp #xDBFF) (< (+ i 1) end)
           (= (aref buf i) 92) (= (aref buf (1+ i)) (char-code #\u)))
      (let ((lo (escaped-codepoint buf (+ i 2))))
        (when (<= #xDC00 lo #xDFFF)
          (setf cp (+ #x10000 (ash (- cp #xD800) 10) (- lo #xDC00)))
          (incf i 6))))
    (write-char (code-char cp) out))
  i)

(defun write-simple-escape (e out)
  "Write non-Unicode JSON escape byte E's character to OUT."
  (case (code-char e)
    (#\n (write-char #\Newline out))
    (#\t (write-char #\Tab out))
    (#\r (write-char #\Return out))
    (#\b (write-char (code-char 8) out))
    (#\f (write-char (code-char 12) out))
    (t (write-char (code-char e) out))))

(defun decode-escaped (buf start end)
  "The string of the JSON string body BUF[START,END), which has escapes.
Each run of bytes between escapes is decoded as UTF-8 by itself."
  (declare (octets buf) (fixnum start end))
  (let ((out (make-string-output-stream :element-type 'character)) (i start))
    (declare (fixnum i))
    (loop while (< i end)
      do (let ((j (or (position 92 buf :start i :end end) end)))
          (declare (fixnum j))
          (decode-unescaped-run buf i j out)
          (setf i j)
          (when (< i end)
            (let ((e (aref buf (1+ i))))
              (incf i 2)
              (if (= e (char-code #\u))
                (setf i (write-unicode-escape buf i end out))
                (write-simple-escape e out))))))
    (coerce (get-output-stream-string out) '(simple-array character (*)))))

(defun decode-unescaped-run (buf i j out)
  "UTF-8 decode BUF[I,J) to OUT when that run is nonempty."
  (declare (octets buf) (fixnum i j))
  (when (< i j)
    (write-string
      (sb-ext:octets-to-string buf :start i :end j :external-format :utf-8)
      out)))

(defun jp-number (p)
  "Integers of up to 18 digits are read as fixnums; longer ones as integers."
  (declare (optimize (speed 3) (safety 0)))
  (jp-skip-ws p)
  (let* ((buf (jparser-buf p)) (i (jparser-pos p)) (neg nil) (n 0))
    (declare (fixnum i) (type (unsigned-byte 60) n))
    (when (= (aref buf i) 45) (setf neg t) (incf i))
    (let ((start i))
      (declare (fixnum start))
      (loop for c = (aref buf i)
            while (<= 48 c 57)
            ;; at most 17 digits so far, so n < 10^17 < 2^57 and n*10+9 stays a fixnum
            do (when (< (- i start) 18)
                (setf n (the (unsigned-byte 60) (+ (* (the (unsigned-byte 57) n) 10) (- c 48)))))
               (incf i))
      (when (= i start) (jp-error p "number expected"))
      (setf (jparser-pos p) i)
      (let ((v (if (<= (- i start) 18)
                n
                (parse-integer (map 'string #'code-char (subseq buf start i))))))
        (if neg (if (typep v 'fixnum) (- v) (generic-arithmetic (- v))) v)))))

(defun jp-value (p)
  "Read one generic JSON value from P."
  (jp-skip-ws p)
  (let ((c (jp-peek p)))
    (case c
      (123 (jp-object p))
      (91 (jp-array p))
      (34 (jp-string p))
      (116 (incf (jparser-pos p) 4) t)
      (102 (incf (jparser-pos p) 5) :false)
      (110 (incf (jparser-pos p) 4) :null)
      (t (jp-number p)))))

(defun jp-array (p)
  "Read a generic JSON array into a freshly allocated list."
  (jp-expect p 91)
  (jp-skip-ws p)
  (if (= (jp-peek p) 93)
      (progn (incf (jparser-pos p)) '())
      (let ((items '()))
        (loop (push (jp-value p) items)
              (jp-skip-ws p)
              (let ((c (jp-peek p)))
                (incf (jparser-pos p))
                (cond ((= c 44))
                ((= c 93) (return (nreverse items)))
                (t (jp-error p "bad array"))))))))

(declaim (inline jp-object-entry))
(defun jp-object-entry (p items)
  "Push one key and its value onto reverse object plist ITEMS."
  (declare (jparser p) (list items))
  (let ((k (jp-key p)))
    (jp-expect p 58)
    (push k items)
    (push (jp-value p) items)))

(declaim (inline jp-object-separator))
(defun jp-object-separator (p)
  "Consume an object comma or closing brace; true only at the closing brace."
  (declare (jparser p))
  (jp-skip-ws p)
  (let ((c (jp-peek p)))
    (incf (jparser-pos p))
    (cond ((= c 44) nil) ((= c 125) t) (t (jp-error p "bad object")))))

(defun jp-object (p)
  "Read a generic JSON object into a keyword plist."
  (jp-expect p 123)
  (jp-skip-ws p)
  (if (= (jp-peek p) 125)
      (progn (incf (jparser-pos p)) '())
      (let ((items '()))
        (loop
          (setf items (jp-object-entry p items))
          (when (jp-object-separator p) (return (nreverse items)))))))

(defun jbool (v)
  "Translate the generic reader's true marker V to a Lisp boolean."
  (eq v t))

;;; ------------------------------------------------------------------
;;; Import

;; ID tables and parser buffers may point into the import arena, but
;; imported declarations and their terms must never point back to scratch.
(defvar *import-scratch-arena* nil)

(defmacro with-import-scratch (&body body)
  "Allocate BODY's bookkeeping in scratch and restore the caller's allocation context."
  (let ((previous (gensym "ARENA")))
    `(if *import-scratch-arena*
         (let ((,previous (sb-vm:thread-current-arena)))
           (sb-vm:unuse-arena)
           (unwind-protect
               (progn (sb-vm:switch-to-arena *import-scratch-arena*) ,@body)
             (sb-vm:unuse-arena)
             (when (sb-vm:arena-p ,previous) (sb-vm:switch-to-arena ,previous))))
         (progn ,@body))))

;;; Only the first COUNT ids have been initialized.  TABLE-STORE fills gaps
;;; before exposing them, so unused capacity need not be initialized to NIL.
(defstruct (itab
            (:constructor make-itab
                (&optional (size 1024)
                &aux (vec (make-array (the (and fixnum unsigned-byte) size))))))
  (vec nil :type simple-vector)
  (count 0 :type (and fixnum unsigned-byte)))

(defstruct (importer
            (:copier nil)
            (:constructor make-importer (&optional (expr-size 1024))))
  (names (make-itab))
  (levels (make-itab))
  (exprs (make-itab (the (and fixnum unsigned-byte) expr-size)))
  (decls '() :type list)) ; top-level declarations, last first

(declaim (inline table-set imp-name imp-level imp-expr)
         (ftype (function (itab fixnum) (values simple-vector &optional)) grow-itab))
(defun grow-itab (tab k)
  "Grow TAB to hold index K, copying only its defined prefix."
  (declare (fixnum k))
  (let* ((vec (itab-vec tab))
         (new (with-import-scratch (make-array (max (* 2 (length vec)) (1+ k))))))
    (replace new vec :end2 (itab-count tab))
    (setf (itab-vec tab) new)))

(declaim (inline table-store))
(defun table-store (tab id val what)
  "Store VAL at sparse ID in TAB, rejecting duplicates and filling gaps."
  (declare (type (and fixnum unsigned-byte) id))
  (let* ((vec (itab-vec tab))
         (vec (if (< id (length vec)) vec (grow-itab tab id)))
         (count (itab-count tab)))
    (if (< id count)
        (when (svref vec id) (kfail "duplicate ~A id ~D" what id))
        (progn
          (when (> id count) (fill vec nil :start count :end id))
          (setf (itab-count tab) (1+ id))))
    (setf (svref vec id) val)))

(defun table-set (tab id val what)
  "Validate external ID before storing VAL in sparse table TAB."
  (unless (typep id '(and fixnum unsigned-byte)) (kfail "bad ~A id ~S" what id))
  (table-store tab id val what))

(declaim (inline table-get))
(defun table-get (tab id what)
  "Resolve initialized sparse ID in TAB or signal an undefined-ID error."
  (declare (optimize (speed 3) (safety 0)))
  (or (and (typep id 'fixnum) (< -1 id (itab-count tab)) (svref (itab-vec tab) id))
      (kfail "undefined ~A id ~D" what id)))

;;; Compound nodes of the export are already shared through ids, so the
;;; importer builds them without indexing them; only leaves (sorts,
;;; constants, bound variables, literals) are interned, as the checker
;;; compares those with EQ.  A node the checker builds may then equal an
;;; imported one without being EQ to it; definitional equality falls back
;;; to structural comparison in that case.

(declaim (inline raw-let raw-proj))
(defun raw-let (type ti val vi body bi* bname)
  "Construct an uninterned let node from imported components and info words."
  (declare (type expr type val body) (type fixnum ti vi bi*) (inline %mk-let))
  (let ((bvr (max (info-bvr ti) (info-bvr vi) (binder-bvr 0 (info-bvr bi*)))))
    (with-support ((raw-node (lambda (info) (%mk-let info type val body bname))
                (let-hash (info-hash ti) (info-hash vi) (info-hash bi*)) bvr
                (logior (info-flags ti) (info-flags vi) (info-flags bi*)))
                bvr)
      (type ti) (val vi) (body bi* 1))))

(defun raw-proj (sname idx struct si)
  "Construct an uninterned projection after validating its field index."
  (declare (type expr struct) (type name sname) (type fixnum si) (inline %mk-proj))
  (unless (typep idx '(and fixnum unsigned-byte)) (kfail "bad projection index ~S" idx))
  (with-support ((raw-node (lambda (info) (%mk-proj info sname idx struct))
                (proj-hash sname idx (info-hash si)) (info-bvr si) (info-flags si))
                (info-bvr si))
    (struct si)))

(defun imp-name (imp id)
  "Resolve name ID in IMP."
  (table-get (importer-names imp) id "name"))

(defun imp-level (imp id)
  "Resolve universe level ID in IMP."
  (table-get (importer-levels imp) id "level"))

(declaim (inline expr-set)
         (ftype (function (importer t) (values expr &optional)) imp-expr))
(defun expr-set (imp id e)
  "Validate and store expression E at ID in IMP's sparse expression table."
  (declare (type expr e))
  (unless (typep id '(unsigned-byte 40)) (kfail "bad expr id ~S" id))
  (table-store (importer-exprs imp) id e "expr"))

(defun imp-expr (imp id)
  "Resolve expression ID in IMP, returning a typed expression node."
  (the expr (table-get (importer-exprs imp) id "expr")))

(defmacro with-exprs (imp bindings &body body)
  "Bind each (NODE INFO ID) of BINDINGS to expression ID and its info word."
  `(let* ,(loop for (node info id) in bindings
                for k = (gensym)
                append `((,k ,id) (,node (imp-expr ,imp ,k)) (,info (expr-info ,node))))
     ,@body))

(defun binder-info-of (s)
  "Translate generic binder annotation string S to its internal keyword."
  (cond ((equal s "default") :default) ((equal s "implicit") :implicit)
        ((equal s "instImplicit") :inst-implicit) ((equal s "strictImplicit") :strict-implicit)
        (t (kfail "bad binderInfo ~S" s))))

(defun import-name-line (imp obj)
  "Import a generic string or numeric name plist OBJ."
  (let ((id (getf obj :in)))
    (table-set (importer-names imp) id
      (let ((str (getf obj :str)) (num (getf obj :num)))
        (cond
          (str (mk-name (imp-name imp (getf str :pre)) (getf str :str)))
          (num (mk-name (imp-name imp (getf num :pre)) (getf num :i)))
          (t (kfail "bad name record"))))
      "name")))

(defun import-level-line (imp obj first-key)
  "Import a generic level plist OBJ whose initial key is FIRST-KEY."
  (let* ((id (getf obj :il))
         (o (if (eq first-key :il) (cddr obj) obj))
         (tag (first o)) (v (second o)))
    (table-set (importer-levels imp) id
      (case tag
        (:succ (mk-succ (imp-level imp v)))
        (:max (mk-max-core (imp-level imp (first v)) (imp-level imp (second v))))
        (:imax (mk-imax-core (imp-level imp (first v)) (imp-level imp (second v))))
        (:param (mk-param (imp-name imp v)))
        (t (kfail "bad level record ~S" obj)))
      "level")))

(defun import-application (imp v)
  "Import application fields V using IDs from IMP."
  (with-exprs imp ((f fi (getf v :fn)) (a ai (getf v :arg)))
    (raw-app f fi a ai)))

(defun import-lambda (imp v)
  "Import lambda binder and body fields V using IDs from IMP."
  (with-exprs imp ((d di (getf v :type)) (b bi (getf v :body)))
    (raw-lam d di b bi (imp-name imp (getf v :name))
      (binder-info-of (getf v :binderInfo)))))

(defun import-forall (imp v)
  "Import dependent function binder and body fields V."
  (with-exprs imp ((d di (getf v :type)) (b bi (getf v :body)))
    (raw-pi d di b bi (imp-name imp (getf v :name))
      (binder-info-of (getf v :binderInfo)))))

(defun import-let-expression (imp v)
  "Import let type, value and body fields V using IDs from IMP."
  (with-exprs imp ((ty ti (getf v :type)) (val vi (getf v :value))
                (b bi (getf v :body)))
    (raw-let ty ti val vi b bi (imp-name imp (getf v :name)))))

(defun import-projection (imp v)
  "Import projection structure, type name and index fields V."
  (with-exprs imp ((st si (getf v :struct)))
    (raw-proj (imp-name imp (getf v :typeName)) (getf v :idx) st si)))

(defun import-natural (v)
  "Validate a nonempty decimal natural literal V and construct its node."
  (unless (and (stringp v) (> (length v) 0) (every #'digit-char-p v))
    (kfail "bad natVal ~S" v))
  (mk-natlit (parse-integer v)))

(defun import-expression (imp obj tag v)
  "Build generic expression TAG from V, retaining OBJ for error reports."
  (case tag
    (:bvar (mk-bvar v))
    (:sort (mk-sort (imp-level imp v)))
    (:const (mk-const (imp-name imp (getf v :name))
              (mapcar (lambda (l) (imp-level imp l)) (getf v :us))))
    (:app (import-application imp v))
    (:lam (import-lambda imp v))
    (:forallE (import-forall imp v))
    (:letE (import-let-expression imp v))
    (:mdata (imp-expr imp (getf v :expr)))
    (:proj (import-projection imp v))
    (:natVal (import-natural v))
    (:strVal (mk-strlit v))
    (t (kfail "bad expr record ~S" obj))))

(defun import-expression-line (imp obj first-key)
  "Import a generic expression plist OBJ whose initial key is FIRST-KEY."
  (let* ((id (getf obj :ie))
         (o (if (eq first-key :ie) (cddr obj) obj))
         (tag (first o)) (v (second o)))
    (expr-set imp id (import-expression imp obj tag v))))

(defun export-format-version-p (version)
  "Whether VERSION has three nonempty decimal fields separated by dots."
  (and (typep version 'simple-string)
       (let ((dots 0) (digits 0))
         (declare (fixnum dots digits))
         (loop for char across version do
           (cond
             ((digit-char-p char) (incf digits))
             ((and (char= char #\.) (plusp digits) (< dots 2))
              (incf dots) (setf digits 0))
             (t (return nil)))
           finally (return (and (= dots 2) (plusp digits)))))))

(defun check-format-version (obj)
  "Accept supported metadata OBJ; decline valid future versions, not malformed ones."
  (let ((version (getf (getf (second obj) :format) :version)))
    (cond ((member version '("3.1.0" "3.2.0") :test #'equal))
          ((export-format-version-p version)
           (error 'unsupported-export :message (format nil "unsupported format version ~S" version)))
          (t (kfail "malformed format version ~S" version)))))

(defun import-line (imp obj)
  "Route one generic name, level, expression, metadata or declaration plist."
  (let ((k (first obj)))
    (cond
      ((getf obj :in) (import-name-line imp obj))
      ((getf obj :il) (import-level-line imp obj k))
      ((getf obj :ie) (import-expression-line imp obj k))
      ((eq k :meta) (check-format-version obj))
      (t (push (import-decl imp k (second obj)) (importer-decls imp))))))

(defun imp-lparams (imp ids)
  "Resolve universe parameter IDS, rejecting duplicate interned names."
  (let ((ps (mapcar (lambda (i) (imp-name imp i)) ids)))
    ;; Names are interned: a duplicate is an EQ one.
    (loop for (p . rest) on ps
          when (member p rest :test #'eq)
            do (reject-declaration "duplicate universe parameters"))
    ps))

(defun enter-cinfo (n v c)
  "Check and record C, the declaration of N read from V."
  (when (name-decl n) (reject-declaration "duplicate declaration ~A" (name-to-string n)))
  (when (jbool (getf v :isUnsafe)) (reject-declaration "unsafe declaration ~A" (name-to-string n)))
  (setf (name-decl n) c)
  c)

(defmacro new-cinfo (imp kind v &rest args)
  "The declaration of kind KIND read from the plist V, with the further
slots ARGS (keyword and form).  The forms of ARGS are evaluated first, in
order, as when they were the arguments of a function; then the name,
universe parameters and type."
  (let ((temps (loop for (k form) on args by #'cddr collect (list (gensym) k form)))
        (vv (gensym)) (n (gensym)))
    `(let* (,@(loop for (g nil form) in temps collect `(,g ,form))
            (,vv ,v)
            (,n (imp-name ,imp (getf ,vv :name))))
       (enter-cinfo ,n ,vv
                (make-cinfo :kind ,kind :name ,n
                :lparams (imp-lparams ,imp (getf ,vv :levelParams))
                :type (imp-expr ,imp (getf ,vv :type))
                ,@(loop for (g k) in temps append (list k g)))))))

(defun import-hints (hints)
  "Translate the definition reduction HINTS from their JSON spelling."
  (cond
    ((equal hints "opaque") :opaque)
    ((equal hints "abbrev") :abbrev)
    ((and (consp hints)
      (typep (getf hints :regular) '(and fixnum unsigned-byte)))
     (getf hints :regular))
    (t (kfail "bad hints ~S" hints))))

(defun import-definition (imp v)
  "Import the definition plist V into IMP's declaration tables."
  (unless (equal (getf v :safety) "safe")
    (reject-declaration "non-safe definition ~A"
      (name-to-string (imp-name imp (getf v :name)))))
  (new-cinfo imp :def v
    :value (imp-expr imp (getf v :value))
    :all (mapcar (lambda (i) (imp-name imp i)) (getf v :all))
    :hints (import-hints (getf v :hints))))

(defun import-quot (imp v)
  "Import a quotient declaration plist V and attach its quotient kind."
  (let ((c (new-cinfo imp :quot v)) (kind (getf v :kind)))
    (setf (cinfo-quot-kind c)
      (cond
        ((equal kind "type") :type) ((equal kind "ctor") :ctor)
        ((equal kind "lift") :lift) ((equal kind "ind") :ind)
        (t (kfail "bad quot kind ~S" kind))))
    c))

(defun import-inductive-type (imp v)
  "Import one inductive type declaration plist V."
  (new-cinfo imp :induct v
    :nparams (getf v :numParams) :nindices (getf v :numIndices)
    :all (mapcar (lambda (i) (imp-name imp i)) (getf v :all))
    :ctors (mapcar (lambda (i) (imp-name imp i)) (getf v :ctors))
    :is-rec (jbool (getf v :isRec)) :is-reflexive (jbool (getf v :isReflexive))
    :nnested (getf v :numNested)))

(defun import-constructor (imp v)
  "Import one constructor declaration plist V."
  (new-cinfo imp :ctor v
    :induct (imp-name imp (getf v :induct)) :cidx (getf v :cidx)
    :nparams (getf v :numParams) :nfields (getf v :numFields)))

(defun import-recursor-rule (imp v)
  "Import one recursor rule plist V."
  (make-rec-rule :ctor (imp-name imp (getf v :ctor))
    :nfields (getf v :nfields) :rhs (imp-expr imp (getf v :rhs))))

(defun import-recursor (imp v)
  "Import one recursor declaration plist V."
  (new-cinfo imp :rec v
    :all (mapcar (lambda (i) (imp-name imp i)) (getf v :all))
    :nparams (getf v :numParams) :nindices (getf v :numIndices)
    :nmotives (getf v :numMotives) :nminors (getf v :numMinors)
    :k (jbool (getf v :k))
    :rules (mapcar (lambda (r) (import-recursor-rule imp r)) (getf v :rules))))

(defun import-inductive (imp v)
  "Import a mutual inductive block and return its first type declaration."
  (let* ((types (mapcar (lambda (tv) (import-inductive-type imp tv)) (getf v :types)))
         (ctors (mapcar (lambda (cv) (import-constructor imp cv)) (getf v :ctors)))
         (recs (mapcar (lambda (rv) (import-recursor imp rv)) (getf v :recs)))
         (blk (make-ind-block :types types :ctors ctors :recs recs)))
    (when (null types) (kfail "empty inductive block"))
    (dolist (c (append types ctors recs)) (setf (cinfo-block c) blk))
    (first types)))

(defun import-decl (imp kind v)
  "Import one declaration of KIND from plist V into IMP."
  (ecase kind
    (:axiom (new-cinfo imp :axiom v))
    (:def (import-definition imp v))
    (:thm (new-cinfo imp :thm v :value (imp-expr imp (getf v :value)) :hints :opaque))
    (:opaque (new-cinfo imp :opaque v :value (imp-expr imp (getf v :value))))
    (:quot (import-quot imp v))
    (:inductive (import-inductive imp v))))

;;; ------------------------------------------------------------------
;;; Fast path for name, level and expression records (over 99% of the
;;; lines).  Keys may come in any order; payload fields are parsed into a
;;; reusable slot vector indexed by key, so no plist is built.  Any other
;;; line (declarations, metadata, mdata/natVal/strVal) is left to the
;;; generic reader.

(defstruct (scanner (:constructor make-scanner ()))
  (slots (make-array (length (the list *keys*)) :initial-element nil) :type simple-vector)
  (touched (make-array 16 :element-type 'fixnum) :type (simple-array fixnum (16)))
  (ntouched 0 :type fixnum))

(declaim (inline scan-set))
(defun scan-set (sc k v)
  "Record key K's scanned value V and retain K for subsequent clearing."
  (declare (fixnum k))
  (let ((n (scanner-ntouched sc)))
    (when (>= n 16) (kfail "too many fields in record"))
    (setf (aref (scanner-touched sc) n) k
          (scanner-ntouched sc) (1+ n)
          (svref (scanner-slots sc) k) v)))

(defun scan-clear (sc)
  "Clear exactly the scanner slots touched by the preceding record."
  (let ((slots (scanner-slots sc)) (touched (scanner-touched sc)))
    (dotimes (i (scanner-ntouched sc))
      (setf (svref slots (aref touched i)) nil))
    (setf (scanner-ntouched sc) 0)))

(declaim (inline scan-string=))
(defun scan-string= (buf start end string)
  "Whether BUF[START,END) contains exactly STRING's character codes."
  (declare (octets buf) (fixnum start end) (simple-string string))
  (and (= (length string) (- end start))
    (loop for j from 0 below (length string)
      always (= (char-code (char string j)) (aref buf (+ start j))))))

(defun scan-binder-info (p)
  "Read a binderInfo string without allocating."
  (jp-expect p 34)
  (let* ((buf (jparser-buf p)) (start (jparser-pos p)) (i start))
    (declare (fixnum i start))
    (loop until (= (aref buf i) 34) do (incf i))
    (setf (jparser-pos p) (1+ i))
    (cond
      ((scan-string= buf start i "default") :default)
      ((scan-string= buf start i "implicit") :implicit)
      ((scan-string= buf start i "instImplicit") :inst-implicit)
      ((scan-string= buf start i "strictImplicit") :strict-implicit)
      (t (kfail "bad binderInfo")))))

(declaim (inline scan-field-value))
(defun scan-field-value (p k)
  "Read the scanned payload value associated with key index K."
  (declare (jparser p) (fixnum k))
  (if (= k (kx :binderInfo)) (scan-binder-info p) (jp-value p)))

(defun scan-fields (p sc)
  "Parse a payload object into the scanner slots."
  (jp-expect p 123)
  (jp-skip-ws p)
  (if (= (jp-peek p) 125)
      (incf (jparser-pos p))
      (loop
        (let ((k (jp-key-index p)))
          (declare (fixnum k))
          (when (< k 0) (kfail "unknown JSON key in record"))
          (jp-expect p 58)
          (scan-set sc k (scan-field-value p k)))
        (when (jp-object-separator p) (return)))))

(defmacro with-fields ((sc &rest specs) &body body)
  "Bind each (var key) to the slot of KEY, which must be present."
  (let ((slots (gensym)))
    `(let* ((,slots (scanner-slots ,sc))
            ,@(loop for (var key) in specs
                collect `(,var (or (svref ,slots (kx ,key))
                (kfail "missing field ~A" ,(symbol-name key))))))
       ,@body)))

(defun scan-id (v)
  "Require V to be a nonnegative fixnum record identifier."
  (if (typep v '(and fixnum unsigned-byte)) v (kfail "bad id ~S" v)))

(declaim (inline scan-field-kind))
(defun scan-field-kind (k)
  "Classify key index K without consuming its value, or NIL if unsupported."
  (declare (fixnum k))
  (cond
    ((or (= k (kx :ie)) (= k (kx :in)) (= k (kx :il))) :id)
    ((or (= k (kx :app)) (= k (kx :lam)) (= k (kx :forallE))
      (= k (kx :letE)) (= k (kx :proj)) (= k (kx :const))
      (= k (kx :str)) (= k (kx :num))) :object)
    ((or (= k (kx :bvar)) (= k (kx :sort)) (= k (kx :succ))
      (= k (kx :param))) :scalar)
    ((or (= k (kx :max)) (= k (kx :imax))) :array)
    (t nil)))

(declaim (inline scan-record-fields)
  (ftype (function (jparser scanner fixnum)
          (values fixnum fixnum fixnum t &optional)) scan-record-fields))
(defun scan-record-fields (p sc start)
  "Scan one record, rewinding to START and returning a negative key if unsupported."
  (let ((idk -1) (id -1) (tag -1) (scalar nil))
    (declare (fixnum idk id tag))
    (jp-expect p 123)
    (loop
      (let ((k (jp-key-index p)))
        (declare (fixnum k))
        (jp-expect p 58)
        (case (scan-field-kind k)
          (:id (setf idk k id (scan-id (jp-number p))))
          (:object (setf tag k) (scan-fields p sc))
          (:scalar (setf tag k scalar (scan-id (jp-number p))))
          (:array (setf tag k scalar (jp-array p)))
          (t (setf (jparser-pos p) start)
            (return-from scan-record-fields (values -2 -1 -1 nil)))))
      (when (jp-object-separator p) (return)))
    (values idk id tag scalar)))

(defmacro scan-tag-case (tag &rest clauses)
  "Dispatch scanned key TAG over key lists CLAUSES, rejecting other records."
  `(cond
    ,@(loop for (keys . body) in clauses
       collect `((or ,@(loop for k in (if (listp keys) keys (list keys))
                collect `(= ,tag (kx ,k))))
                ,@body))
    (t (kfail "bad record"))))

(declaim (inline scan-name-record scan-level-record scan-application scan-binder
                scan-let-expression scan-projection scan-constant scan-expression-record))
(defun scan-name-record (imp sc id tag)
  "Store a scanned name record in IMP."
  (declare (importer imp) (scanner sc) (fixnum id tag))
  (table-set (importer-names imp) id
    (scan-tag-case tag
      (:str
       (with-fields (sc (pre :pre) (str :str))
         (unless (stringp str) (kfail "bad name string"))
         (mk-name (imp-name imp pre) str)))
      (:num
       (with-fields (sc (pre :pre) (i :i))
         (unless (if (typep i 'fixnum) (>= i 0)
                (generic-arithmetic (typep i 'unsigned-byte)))
           (kfail "bad name index"))
         (mk-name (imp-name imp pre) i))))
    "name"))

(defun scan-level-record (imp id tag scalar)
  "Store a scanned level record in IMP."
  (declare (importer imp) (fixnum id tag))
  (table-set (importer-levels imp) id
    (scan-tag-case tag
      (:succ (mk-succ (imp-level imp scalar)))
      (:param (mk-param (imp-name imp scalar)))
      ((:max :imax)
       (unless (and (consp scalar) (consp (cdr scalar)) (null (cddr scalar)))
         (kfail "bad level record"))
       (let ((a (imp-level imp (scan-id (first scalar))))
             (b (imp-level imp (scan-id (second scalar)))))
         (if (= tag (kx :max)) (mk-max-core a b) (mk-imax-core a b)))))
    "level"))

(defun scan-application (imp sc)
  "Build a scanned application record."
  (declare (importer imp) (scanner sc))
  (with-fields (sc (fn :fn) (arg :arg))
    (with-exprs imp ((f fi (scan-id fn)) (a ai (scan-id arg)))
      (raw-app f fi a ai))))

(defun scan-binder (imp sc tag)
  "Build a scanned lambda or dependent function record."
  (declare (importer imp) (scanner sc) (fixnum tag))
  (with-fields (sc (ty :type) (body :body) (name :name) (bi :binderInfo))
    (with-exprs imp ((d di (scan-id ty)) (b bdi (scan-id body)))
      (let ((n (imp-name imp (scan-id name))))
        (if (= tag (kx :lam))
            (raw-lam d di b bdi n bi)
            (raw-pi d di b bdi n bi))))))

(defun scan-let-expression (imp sc)
  "Build a scanned let expression record."
  (declare (importer imp) (scanner sc))
  (with-fields (sc (ty :type) (val :value) (body :body) (name :name))
    (with-exprs imp ((ty* ti (scan-id ty)) (val* vi (scan-id val))
                (b bdi (scan-id body)))
      (raw-let ty* ti val* vi b bdi (imp-name imp (scan-id name))))))

(defun scan-projection (imp sc)
  "Build a scanned projection record."
  (declare (importer imp) (scanner sc))
  (with-fields (sc (tn :typeName) (idx :idx) (st :struct))
    (with-exprs imp ((s si (scan-id st)))
      (raw-proj (imp-name imp (scan-id tn)) (scan-id idx) s si))))

(defun scan-constant (imp sc)
  "Build a scanned constant record."
  (declare (importer imp) (scanner sc))
  (with-fields (sc (name :name))
    (let ((us (svref (scanner-slots sc) (kx :us))))
      (unless (listp us) (kfail "bad universe list"))
      (mk-const (imp-name imp (scan-id name))
        (mapcar (lambda (l) (imp-level imp (scan-id l))) us)))))

(defun scan-expression-record (imp sc id tag scalar)
  "Store a scanned expression record in IMP."
  (declare (importer imp) (scanner sc) (fixnum id tag))
  (expr-set imp id
    (scan-tag-case tag
      (:app (scan-application imp sc))
      ((:lam :forallE) (scan-binder imp sc tag))
      (:letE (scan-let-expression imp sc))
      (:proj (scan-projection imp sc))
      (:const (scan-constant imp sc))
      (:bvar (mk-bvar scalar))
      (:sort (mk-sort (imp-level imp scalar))))))

(defun scan-line (imp p sc)
  "Import one name/level/expression line; reject other kinds unread."
  (declare (importer imp) (jparser p) (scanner sc))
  (let ((start (jparser-pos p)))
    (declare (fixnum start))
    (scan-clear sc)
    (multiple-value-bind (idk id tag scalar) (scan-record-fields p sc start)
      (declare (fixnum idk id tag))
      (when (< idk 0)
        (setf (jparser-pos p) start)
        (return-from scan-line nil))
      (cond
        ((= idk (kx :in)) (scan-name-record imp sc id tag))
        ((= idk (kx :il)) (scan-level-record imp id tag scalar))
        (t (scan-expression-record imp sc id tag scalar))))
    t))

;;; ------------------------------------------------------------------
;;; Fastest path: lines in the exporter's canonical form (keys in sorted
;;; order, no blanks, plain strings, ids below 10^9) are matched against
;;; fixed patterns through a pointer that moves along the line.  A line that
;;; deviates in any way is left unread for SCAN-LINE or the generic reader.
;;; Every check of a line comes before its first effect.  Little-endian
;;; only: elsewhere every line takes the slower paths.

(defstruct (fast-state (:constructor make-fast-state ()) (:copier nil))
  ;; Byte offset of the current line, or -1 outside FAST-LINES.
  (line -1 :type fixnum)
  ;; Direct-mapped components use four words per bucket for shift indexing.
  (names (make-array (* 4 4096) :initial-element nil) :type simple-vector))

(eval-when (:compile-toplevel :load-toplevel :execute)
  (defun literal-word (str start width)
    "The little-endian word of the WIDTH bytes of STR from START."
    (declare (simple-string str) (fixnum start width) (optimize (speed 1)))
    (loop for j below width sum (ash (char-code (char str (+ start j))) (* 8 j)))))

;;; Load frequently used wide constants instead of rebuilding their immediate
;;; values at every match.  The table is populated after macro expansion.
(declaim (type (simple-array (unsigned-byte 64) (*)) **fast-words**))
(sb-ext:defglobal **fast-words** (make-array 0 :element-type '(unsigned-byte 64)))

(eval-when (:compile-toplevel :load-toplevel :execute)
  (defparameter *fast-words* nil "Wide literals collected in index order during this file's expansion.")
  (defun fast-word-index (word)
    "Return WORD's index in the literal table, adding it if necessary."
    (declare (optimize (speed 1)))
    (or (position word *fast-words*)
        (progn (setf *fast-words* (append *fast-words* (list word)))
          (1- (length *fast-words*)))))
  (defun fast-word-form (word)
    "Generate a literal or table read for WORD."
    (declare (type (unsigned-byte 64) word))
    (if (< word (ash 1 16)) word
        `(aref (the (simple-array (unsigned-byte 64) (*)) words) ,(fast-word-index word)))))

(defmacro fast-word (word)
  "Generate the load of an integer or an eight-byte literal word."
  (fast-word-form (if (stringp word) (literal-word word 0 8) word)))

(defmacro digits8 (x)
  "Convert eight decimal digits in X from byte lanes to an integer."
  `(let* ((x ,x)
          (d (ash (logand (* x 2561) #xff00ff00ff00ff00) -8))
          (d (ash (logand (* d (fast-word 6553601)) #xffff0000ffff0000) -16)))
    (declare (type (unsigned-byte 64) x d))
    (ash (logand (* d (fast-word 42949672960001)) #xffffffffffffffff) -32)))

(defun count-lines-between (buf start end)
  "The number of non-blank lines that begin in BUF[START, END]."
  (declare (type octets buf) (fixnum start end))
  (let ((n 0) (bol t))
    (declare (fixnum n))
    (loop for i of-type fixnum from start to (min end (1- (length buf)))
          do (let ((c (aref buf i)))
               (cond ((= c 10) (setf bol t))
                (bol (setf bol nil) (unless (member c '(32 9 13)) (incf n))))))
    n))

(declaim (inline finish-fast-run))
(defun finish-fast-run (st at n)
  "Finish a canonical run at AT with N lines and clear ST's error offset."
  (declare (type fast-state st) (fixnum at n))
  (setf (fast-state-line st) -1)
  (values at n))

(defmacro fast-failure ()
  "Return the current line unread from the enclosing FAST-LINES."
  '(progn
     (setf (itab-count tab) count)
     (return-from fast-lines (finish-fast-run st (fast-state-line st) n))))

(eval-when (:compile-toplevel :load-toplevel :execute)
  (defun literal-word-checks (str skip)
    "Generate whole-word checks for STR, starting at offset SKIP."
    (declare (simple-string str) (fixnum skip))
    (let ((last (- (length str) 8)))
      (loop for off = (min skip last) then (min (+ off 8) last)
        collect `(unless (= (sb-sys:sap-ref-64 q ,off)
                ,(fast-word-form (literal-word str off 8)))
                (fast-failure))
        until (= off last))))

  (defun literal-check-forms (str skip)
    "Generate the appropriately sized reads checking literal STR at Q."
    (declare (simple-string str) (fixnum skip))
    (let ((len (length str)))
      (cond
        ((> skip 0) (literal-word-checks str skip))
        ((member len '(1 2 4))
         (let ((ref (ecase len (1 'sb-sys:sap-ref-8)
                (2 'sb-sys:sap-ref-16) (4 'sb-sys:sap-ref-32))))
           `((unless (= (,ref q 0) ,(literal-word str 0 len))
               (fast-failure)))))
        ((< len 8)
         `((unless (= (logand (sb-sys:sap-ref-64 q 0) ,(1- (ash 1 (* 8 len))))
                ,(fast-word-form (literal-word str 0 len)))
             (fast-failure))))
        (t (literal-word-checks str 0))))))

(defmacro fast-literal (str &optional (skip 0))
  "Match literal STR at Q and advance Q past it, or reject the line."
  (declare (simple-string str) (fixnum skip))
  `(progn
    ,@(literal-check-forms str skip)
    (setf q (sb-sys:sap+ q ,(length str)))))

(defmacro fast-eol (str)
  "Match literal STR followed by a newline and advance to the next line."
  `(fast-literal ,(concatenate 'string str (string #\Newline))))

(defmacro fast-eight-digit-value (x)
  "Finish the all-eight-digits case of FAST-NUMBER using digit word X."
  `(let ((v (digits8 ,x))
         (c (logand (- (sb-sys:sap-ref-8 q 8) 48) #xffffffffffffffff)))
    (declare (type (unsigned-byte 27) v) (type (unsigned-byte 64) c))
    (if (< c 10)
        (progn
          (when (< (logand (- (sb-sys:sap-ref-8 q 9) 48) #xffffffffffffffff) 10)
            (fast-failure))
          (setf q (sb-sys:sap+ q 9))
          (the (unsigned-byte 30) (+ (* v 10) c)))
        (progn (setf q (sb-sys:sap+ q 8)) v))))

(defmacro fast-seven-digit-value (x)
  "Finish FAST-NUMBER when its first seven bytes are digits and its eighth is not."
  `(progn
    (setf q (sb-sys:sap+ q 7))
    (digits8 (logand (ash ,x 8) #xffffffffffffffff))))

(defmacro fast-short-number (x bad)
  "Finish FAST-NUMBER when BAD locates its first nondigit after word X."
  `(let ((k (ash (sb-kernel:count-trailing-zeros ,bad) -3)))
    (declare (type (integer 0 7) k))
    (when (= k 0) (fast-failure))
    (setf q (sb-sys:sap+ q k))
    (digits8
      (logand (ash ,x (- 64 (* 8 (truly-the (integer 1 7) k))))
        #xffffffffffffffff))))

(defmacro fast-number-branches (x bad)
  "Select the eight-digit, seven-digit or general shorter branch of FAST-NUMBER."
  `(if (zerop ,bad)
       (fast-eight-digit-value ,x)
       (if (zerop (logand ,bad #x00ffffffffffffff))
           (fast-seven-digit-value ,x)
           (fast-short-number ,x ,bad))))

(defmacro fast-number ()
  "Read a decimal of one to nine digits at Q, which moves past it."
  '(let* ((w (sb-sys:sap-ref-64 q 0))
          (x (logxor w #x3030303030303030))
          (bad (logand
                (logior x (logand (+ x #x0606060606060606) #xffffffffffffffff))
                #xf0f0f0f0f0f0f0f0)))
    (declare (type (unsigned-byte 64) w x bad))
    (fast-number-branches x bad)))

(defmacro fast-long-number ()
  "Read one to eighteen digits at Q, rejecting an overflowing name index."
  '(let ((v 0) (k 0))
    (declare (type (unsigned-byte 60) v) (type (integer 0 19) k))
    (loop
      (let ((c (logand (- (sb-sys:sap-ref-8 q k) 48) #xffffffffffffffff)))
        (declare (type (unsigned-byte 64) c))
        (unless (< c 10) (return))
        (when (= k 18) (fast-failure))
        (setf v (+ (* (the (unsigned-byte 57) v) 10) c) k (1+ k))))
    (when (= k 0) (fast-failure))
    (setf q (sb-sys:sap+ q k))
    v))

(defmacro fast-binder-info ()
  "Read one canonical quoted binder annotation at Q without allocating."
  '(let ((w (sb-sys:sap-ref-64 q 0)))
    (cond
      ((= w (fast-word "default\""))
       (setf q (sb-sys:sap+ q 8)) :default)
      ((= w (fast-word "implicit"))
       (fast-literal "implicit\"") :implicit)
      ((= w (fast-word "instImpl"))
       (fast-literal "instImplicit\"") :inst-implicit)
      (t (fast-literal "strictImplicit\"") :strict-implicit))))

(defmacro fast-store-direct (id children form)
  "Expand the sequential-ID, available-children branch of FAST-STORE."
  `(let ,(loop for (node nil c) in children collect `(,node (svref vec ,c)))
    (unless (and ,@(mapcar #'first children))
      (kfail "undefined expr id ~D"
        (cond ,@(loop for (node nil c) in children collect `((null ,node) ,c)))))
    (let* ,(loop for (node info) in children
            append `((,node (the expr ,node)) (,info (expr-info ,node))))
      (setf (svref vec ,id) ,form count (1+ ,id)))))

(defmacro fast-store (id children form)
  "Store FORM under a sequential expression ID, or replay general sparse checks."
  `(if (and (= ,id count) (< ,id (length vec))
            ,@(loop for (nil nil c) in children collect `(< ,c count)))
       (fast-store-direct ,id ,children ,form)
       (progn
         (setf (itab-count tab) count)
         (with-exprs imp ,children (expr-set imp ,id ,form))
         (setf vec (itab-vec tab) count (itab-count tab) ))))

(defmacro fast-set-name (id form)
  "Store a canonical name FORM at ID."
  `(table-set (importer-names imp) ,id ,form "name"))

(defmacro fast-set-level (id form)
  "Store a canonical level FORM at ID."
  `(table-set (importer-levels imp) ,id ,form "level"))

(defmacro fast-app-line ()
  "Parse and store one canonical application record."
  '(progn
    (fast-literal "{\"app\":{\"arg\":" 8)
    (let ((a (fast-number)))
      (fast-literal ",\"fn\":")
      (let ((f (fast-number)))
        (fast-literal "},\"ie\":")
        (let ((id (fast-number)))
          (fast-eol "}")
          (fast-store id ((f* fi f) (a* ai a)) (raw-app f* fi a* ai)))))))

(defmacro fast-forall-line ()
  "Parse and store one canonical dependent function record."
  '(progn
    (fast-literal "{\"forallE\":{\"binderInfo\":\"" 8)
    (let ((b (fast-binder-info)))
      (fast-literal ",\"body\":")
      (let ((body (fast-number)))
        (fast-literal ",\"name\":")
        (let ((nm (fast-number)))
          (fast-literal ",\"type\":")
          (let ((ty (fast-number)))
            (fast-literal "},\"ie\":")
            (let ((id (fast-number)))
              (fast-eol "}")
              (let ((bname (imp-name imp nm)))
                (fast-store id ((d di ty) (bd bdi body))
                (raw-pi d di bd bdi bname b))))))))))

(defmacro fast-lambda-tail (id)
  "Parse the lambda payload following expression identifier ID."
  `(progn
    (fast-literal ",\"lam\":{\"binderInfo\":\"")
    (let ((b (fast-binder-info)))
      (fast-literal ",\"body\":")
      (let ((body (fast-number)))
        (fast-literal ",\"name\":")
        (let ((nm (fast-number)))
          (fast-literal ",\"type\":")
          (let ((ty (fast-number)))
            (fast-eol "}}")
            (let ((bname (imp-name imp nm)))
              (fast-store ,id ((d di ty) (bd bdi body))
                (raw-lam d di bd bdi bname b)))))))))

(defmacro fast-sort-tail (id)
  "Parse the sort payload following expression identifier ID."
  `(progn
    (fast-literal ",\"sort\":")
    (let ((level (fast-number)))
      (fast-eol "}")
      (fast-store ,id () (mk-sort (imp-level imp level))))))

(defmacro fast-projection-tail (id)
  "Parse the projection payload following expression identifier ID."
  `(progn
    (fast-literal ",\"proj\":{\"idx\":")
    (let ((index (fast-number)))
      (fast-literal ",\"struct\":")
      (let ((struct (fast-number)))
        (fast-literal ",\"typeName\":")
        (let ((type-name (fast-number)))
          (fast-eol "}}")
          (let ((sname (imp-name imp type-name)))
            (fast-store ,id ((st* si struct)) (raw-proj sname index st* si))))))))

(defmacro fast-let-tail (id)
  "Parse the let payload following expression identifier ID."
  `(progn
    (fast-literal ",\"letE\":{\"body\":")
    (let ((body (fast-number)))
      (fast-literal ",\"name\":")
      (let ((nm (fast-number)))
        (fast-literal ",\"nondep\":")
        (if (= (sb-sys:sap-ref-8 q 0) 116)
            (fast-literal "true")
            (fast-literal "false"))
        (fast-literal ",\"type\":")
        (fast-let-type-tail ,id body nm)))))

(defmacro fast-let-type-tail (id body nm)
  "Parse type and value fields after the let nondependency flag."
  `(let ((ty (fast-number)))
    (fast-literal ",\"value\":")
    (let ((value (fast-number)))
      (fast-eol "}}")
      (let ((bname (imp-name imp ,nm)))
        (fast-store ,id ((ty* ti ty) (v* vi value) (bd bdi ,body))
          (raw-let ty* ti v* vi bd bdi bname))))))

(defmacro fast-expression-tail (id)
  "Dispatch the payload spelling after canonical expression identifier ID."
  `(case (sb-sys:sap-ref-8 q 3)
    (97 (fast-lambda-tail ,id))
    (111 (fast-sort-tail ,id))
    (114 (fast-projection-tail ,id))
    (101 (fast-let-tail ,id))
    (t (fast-failure))))

(defmacro fast-id-expression-line ()
  "Parse a record whose expression identifier precedes its payload."
  '(progn
    (setf q (sb-sys:sap+ q 6))
    (let ((id (fast-number)))
      (fast-expression-tail id))))

(defmacro fast-bvar-line ()
  "Parse and store one canonical bound variable record."
  '(progn
    (setf q (sb-sys:sap+ q 8))
    (let ((index (fast-number)))
      (fast-literal ",\"ie\":")
      (let ((id (fast-number)))
        (fast-eol "}")
        (fast-store id () (mk-bvar index))))))

(defmacro fast-constant-levels (ids)
  "Resolve the reverse-collected universe IDS in their original order."
  `(let ((levels '()))
    (dolist (id ,ids levels) (push (imp-level imp id) levels))))

(defmacro fast-constant-line ()
  "Parse and store one canonical constant record and universe list."
  '(progn
    (fast-literal "{\"const\":{\"name\":" 8)
    (let ((nm (fast-number)) (us '()))
      (fast-literal ",\"us\":[")
      (unless (= (sb-sys:sap-ref-8 q 0) 93)
        (loop
          (push (fast-number) us)
          (if (= (sb-sys:sap-ref-8 q 0) 44)
              (setf q (sb-sys:sap+ q 1))
              (return))))
      (fast-literal "]},\"ie\":")
      (fast-constant-tail nm us))))

(defmacro fast-constant-tail (nm us)
  "Parse the expression ID after a canonical constant universe list."
  `(let ((id (fast-number)))
    (fast-eol "}")
    (fast-store id ()
      (mk-const (imp-name imp ,nm) (fast-constant-levels ,us)))))

(declaim (inline import-ascii-part))
(defun import-ascii-part (ptr len)
  "Decode LEN validated ASCII bytes at PTR into a canonical name component."
  (declare (type sb-sys:system-area-pointer ptr) (fixnum len))
  (let ((s (make-string len :element-type 'character)))
    (dotimes (i len s) (setf (schar s i) (code-char (sb-sys:sap-ref-8 ptr i))))))

(declaim (inline ascii-tail=))
(defun ascii-tail= (part ptr len)
  "Whether PART's characters from seven onward match PTR's LEN ASCII bytes."
  (declare (simple-string part) (type sb-sys:system-area-pointer ptr) (fixnum len))
  (loop for i of-type fixnum from 7 below len
    always (= (char-code (schar part i)) (sb-sys:sap-ref-8 ptr i))))

(declaim (inline ascii-part-mask)
  (ftype (function ((integer 0 7)) (values (unsigned-byte 56) &optional)) ascii-part-mask))
(defun ascii-part-mask (len)
  "Return a mask retaining LEN bytes of a packed short name component."
  (declare (type (integer 0 7) len))
  (aref (load-time-value
          (make-array 8 :element-type '(unsigned-byte 56)
            :initial-contents (loop for i below 8 collect (1- (ash 1 (* 8 i))))) t) len))

(declaim (inline fast-intern-ascii))
(defun fast-intern-ascii (st pre ptr len)
  "Intern an ASCII name, reusing exact short components after observation."
  (declare (fast-state st) (type sb-sys:system-area-pointer ptr) (fixnum len))
  (when (> len 24) (return-from fast-intern-ascii (mk-name pre (import-ascii-part ptr len))))
  (let* ((bytes (logand (sb-sys:sap-ref-64 ptr 0) (ascii-part-mask (min 7 len))))
         (key (logior bytes (ash len 56)))
         (slot (ash (logand #xfff (logxor key (ash key -20) (ash key -40))) 2))
         (vec (fast-state-names st)))
    (declare (fixnum key slot))
    (if (and (eql key (svref vec slot))
             (or (<= len 7)
                (ascii-tail= (truly-the simple-string (svref vec (+ 1 slot))) ptr len)))
        (mk-name-with-hash pre (svref vec (+ 1 slot)) (truly-the fixnum (svref vec (+ 2 slot))))
        (let ((part (import-ascii-part ptr len)))
          (setf (svref vec slot) key (svref vec (+ 1 slot)) part)
          (let ((hash (part-hash part)))
            (setf (svref vec (+ 2 slot)) hash)
            (mk-name-with-hash pre part hash))))))

(defmacro fast-intern-name (pre s0 len ascii)
  "Intern a validated name component, sharing learned ASCII spellings."
  `(if ,ascii
       (fast-intern-ascii st ,pre ,s0 ,len)
       (let ((offset (truly-the fixnum (sb-sys:sap- ,s0 ptr))))
         (mk-name ,pre (sb-ext:octets-to-string buf :start offset :end (truly-the fixnum (+ offset ,len))
           :external-format :utf-8)))))

(defmacro fast-name-string-tail (id pre)
  "Scan, terminate and store a canonical string name record."
  `(let ((s0 q) (len 0) (ascii t))
    (declare (fixnum len))
    (loop
      (let ((c (sb-sys:sap-ref-8 q len)))
        (cond
          ((= c 34) (return))
          ((or (= c 92) (= c 10)) (fast-failure))
          ((>= c 128) (setf ascii nil))))
      (incf len))
    (setf q (sb-sys:sap+ q len))
    (fast-eol "\"}}")
    (fast-set-name ,id
      (fast-intern-name (imp-name imp ,pre) s0 len ascii))))

(defmacro fast-string-name-tail (id)
  "Parse the payload after a canonical string name identifier ID."
  `(progn
    (fast-literal ",\"str\":{\"pre\":")
    (let ((pre (fast-number)))
      (fast-literal ",\"str\":\"")
      (fast-name-string-tail ,id pre))))

(defmacro fast-numeric-name-tail (id)
  "Parse the payload after a canonical numeric name identifier ID."
  `(progn
    (fast-literal ",\"num\":{\"i\":")
    (let ((index (fast-long-number)))
      (fast-literal ",\"pre\":")
      (let ((pre (fast-number)))
        (fast-eol "}}")
        (fast-set-name ,id (mk-name (imp-name imp pre) index))))))

(defmacro fast-name-line ()
  "Parse and store a canonical string or numeric name record."
  '(progn
    (setf q (sb-sys:sap+ q 6))
    (let ((id (fast-number)))
      (case (sb-sys:sap-ref-8 q 2)
        (115 (fast-string-name-tail id))
        (110 (fast-numeric-name-tail id))
        (t (fast-failure))))))

(defmacro fast-succ-level-tail (id)
  "Parse a successor level payload after identifier ID."
  `(progn
    (fast-literal ",\"succ\":")
    (let ((child (fast-number)))
      (fast-eol "}")
      (fast-set-level ,id (mk-succ (imp-level imp child))))))

(defmacro fast-param-level-tail (id)
  "Parse a universe parameter payload after identifier ID."
  `(progn
    (fast-literal ",\"param\":")
    (let ((name-id (fast-number)))
      (fast-eol "}")
      (fast-set-level ,id (mk-param (imp-name imp name-id))))))

(defmacro fast-max-level-tail (id)
  "Parse a maximum level pair after identifier ID."
  `(progn
    (fast-literal ",\"max\":[")
    (let ((a (fast-number)))
      (fast-literal ",")
      (let ((b (fast-number)))
        (fast-eol "]}")
        (fast-set-level ,id (mk-max-core (imp-level imp a) (imp-level imp b)))))))

(defmacro fast-imax-level-tail (id)
  "Parse an impredicative maximum level pair after identifier ID."
  `(progn
    (fast-literal ",\"imax\":[")
    (let ((a (fast-number)))
      (fast-literal ",")
      (let ((b (fast-number)))
        (fast-eol "]}")
        (fast-set-level ,id (mk-imax-core (imp-level imp a) (imp-level imp b)))))))

(defmacro fast-level-line ()
  "Parse and store a canonical successor, parameter, max or imax level."
  '(progn
    (setf q (sb-sys:sap+ q 6))
    (let ((id (fast-number)))
      (case (sb-sys:sap-ref-8 q 2)
        (115 (fast-succ-level-tail id))
        (112 (fast-param-level-tail id))
        (109 (fast-max-level-tail id))
        (105 (fast-imax-level-tail id))
        (t (fast-failure))))))

(defmacro fast-dispatch-line ()
  "Dispatch one canonical line in the original hottest-first branch order."
  '(let ((w (sb-sys:sap-ref-64 q 0)))
    (declare (type (unsigned-byte 64) w))
    (cond
      ((= w (fast-word "{\"app\":{")) (fast-app-line))
      ((= (logand w #xff) 10)
       (setf q (sb-sys:sap+ q 1)) (decf n))
      ((= w (fast-word "{\"forall")) (fast-forall-line))
      ((= (logand w #xffffffffffff) #.(literal-word "{\"ie\":" 0 6))
       (fast-id-expression-line))
      ((= w (fast-word "{\"bvar\":")) (fast-bvar-line))
      ((= w (fast-word "{\"const\"")) (fast-constant-line))
      ((= (logand w #xffffffffffff) #.(literal-word "{\"in\":" 0 6))
       (fast-name-line))
      ((= (logand w #xffffffffffff) #.(literal-word "{\"il\":" 0 6))
       (fast-level-line))
      (t (fast-failure)))))

(defun fast-lines (imp st buf pos lim)
  "Import the canonical lines from POS on; return the position of the first
line that is not (or LIM), and the number of lines read.  While a line is
read, the slot LINE of ST holds its byte offset."
  (declare (type octets buf) (fixnum pos lim) (type fast-state st)
    (type importer imp) (ignorable imp) (optimize (speed 3) (safety 0) (debug 0)))
  #-little-endian (progn st lim (values pos 0))
  #+little-endian
  (let* ((ptr (sb-sys:vector-sap buf)) (q (sb-sys:sap+ ptr pos)) (words **fast-words**)
         (end (sb-sys:sap+ ptr lim)) (n 0)
         (tab (importer-exprs imp)) (vec (itab-vec tab)) (count (itab-count tab)))
    (declare (type sb-sys:system-area-pointer ptr q end) (fixnum n count) (simple-vector vec))
    ;; Failure hands the entire unconsumed line back to the general parser.
    (loop while (sb-sys:sap< q end)
      do (setf (fast-state-line st) (truly-the fixnum (sb-sys:sap- q ptr)))
        (fast-dispatch-line)
        (incf n))
    (setf (itab-count tab) count)
    (finish-fast-run st (truly-the fixnum (sb-sys:sap- q ptr)) n)))


;;; The file is read in chunks.  Each chunk is cut after its last newline and
;;; followed by +BUFFER-PADDING+ newlines, so the line matchers may read a
;;; fixed distance ahead without bounds checks and never see a partial line.
;;; The partial line after the cut is moved to the front for the next chunk.

(defconstant +buffer-padding+ 256)
(defconstant +chunk-size+ (* 8 1024 1024))

(defun last-newline (buf start end)
  "The index just after the last newline in BUF[START, END), or NIL."
  (declare (type octets buf) (fixnum start end))
  (loop for i of-type fixnum from (1- end) downto start
        when (= (aref buf i) 10) return (1+ i)))

(declaim (inline import-nonfast-line import-complete-lines))
(defun import-nonfast-line (imp sc p lines)
  "Import the noncanonical line at P, accounting for it in the LINES cons."
  (declare (importer imp) (scanner sc) (jparser p) (type (cons fixnum) lines))
  (incf (the fixnum (car lines)))
  (jp-skip-ws p)
  (unless (= (jp-peek p) 10)
    (or (scan-line imp p sc)
        (import-line imp (jp-object p)))))

(defun import-complete-lines (imp sc st p buf lim lines)
  "Import canonical runs and their following general lines up to LIM."
  (declare (importer imp) (scanner sc) (fast-state st) (jparser p) (octets buf)
    (fixnum lim) (type (cons fixnum) lines))
  (loop while (< (jparser-pos p) lim)
    do (multiple-value-bind (pos count)
           (fast-lines imp st buf (jparser-pos p) lim)
        (declare (fixnum pos count))
        (incf (the fixnum (car lines)) count)
        (setf (jparser-pos p) pos)
        (when (< pos lim)
          (import-nonfast-line imp sc p lines)))))

(defun report-chunk-error (e buf st p lines)
  "Report kernel error E with its one-based input line, reset error state."
  (let ((at (fast-state-line st)))
    (unless (minusp at)
      (setf (fast-state-line st) -1)
      (incf (the fixnum (car lines))
        (count-lines-between buf (jparser-pos p) at))))
  (error (type-of e) :message
    (format nil "line ~D: ~A" (car lines) (kernel-error-message e))))

(defun import-chunk (imp sc st p lim line)
  "Import P's complete lines before LIM; LINE counts preceding lines."
  (declare (fixnum lim line))
  (let ((buf (jparser-buf p)) (lines (list line)))
    (setf (jparser-pos p) 0 (jparser-end p) lim)
    (sb-sys:with-pinned-objects (buf)
      (handler-case
          (import-complete-lines imp sc st p buf lim lines)
        (kernel-error (e) (report-chunk-error e buf st p lines))))
    (car lines)))

(defun load-ndjson (path &key discard-importer)
  "Parse PATH and return declarations in file order and, unless discarded, the importer.
When DISCARD-IMPORTER is true in an import arena, release temporary ID tables
and parser buffers after parsing."
  (init-keys)
  (cond
    ((and discard-importer (sb-vm:arena-p (sb-vm:thread-current-arena)))
     (let ((*import-scratch-arena* (sb-vm:new-arena (ash 1 23) (ash 1 24) (ash 1 24))))
       (unwind-protect
           (values (import-file path))
         (sb-sys:without-gcing (sb-vm:destroy-arena *import-scratch-arena*)))))
    (discard-importer (values (import-file path)))
    (t (import-file path))))

(defun read-nat-reference (imp records)
  "Read the bundled prelude fragment using the normal export reader."
  (let* ((bytes (sb-ext:string-to-octets records :external-format :utf-8))
         (end (length bytes))
         (buf (make-array (+ end +buffer-padding+) :element-type '(unsigned-byte 8) :initial-element 10))
         (*intern-perm* t))
    (replace buf bytes)
    (init-keys)
    (table-set (importer-names imp) 0 *anonymous* "name")
    (table-set (importer-levels imp) 0 *level-zero* "level")
    (import-chunk imp (make-scanner) (make-fast-state) (make-jparser buf 0 end) end 0)))

(defun nat-reference-group (imp ids)
  "Resolve the reference declaration followed by the declarations it depends on."
  (mapcar (lambda (id) (name-decl (imp-name imp id))) ids))

(defun unbind-nat-reference (names)
  "Clear the bindings for interned names in the reference export."
  (let ((vec (itab-vec names)))
    (dotimes (i (itab-count names))
      (let ((name (svref vec i)))
        (when name (setf (name-decl name) nil))))))

(defun load-nat-reference-snapshot (snapshot)
  "Read one snapshot and return its operation groups with no environment bindings."
  (let ((imp (make-importer 4096)))
    (unwind-protect
         (progn
           (read-nat-reference imp (car snapshot))
           (loop for ids in (cdr snapshot) collect (nat-reference-group imp ids)))
      (unbind-nat-reference (importer-names imp)))))

(defun load-nat-reference ()
  "Load the reference groups before any input declarations enter the environment."
  (mapcan #'load-nat-reference-snapshot *nat-reference-snapshots*))

(defun grow-import-buffer (p buf cap end)
  "Double BUF's unpadded capacity and carry its unread bytes through END."
  (declare (jparser p) (octets buf) (fixnum cap end))
  (let ((new (with-import-scratch
               (make-array (+ (* 2 cap) +buffer-padding+) :element-type '(unsigned-byte 8)))))
    (replace new buf :end2 end)
    (setf (jparser-buf p) new)
    new))

(defun import-buffer-tail (imp sc st p buf have line eof lim end)
  "Import a complete buffer prefix and retain its unread partial line."
  (declare (importer imp) (scanner sc) (fast-state st) (jparser p) (octets buf)
    (fixnum have line lim end))
  (let ((rest (with-import-scratch (subseq buf lim end))))
    (fill buf 10 :start lim :end (+ lim +buffer-padding+))
    (setf line (import-chunk imp sc st p lim line))
    (when eof (return-from import-buffer-tail (values buf have line t)))
    (replace buf rest)
    (values buf (length rest) line nil)))

(defun read-import-buffer (imp in sc st p buf have line eof)
  "Read more input and return new BUF, HAVE, LINE and EOF state values."
  (declare (importer imp) (scanner sc) (fast-state st) (jparser p) (octets buf)
    (fixnum have line) (stream in))
  (let* ((cap (- (length buf) +buffer-padding+))
         (end (read-sequence buf in :start have :end cap)))
    (when (< end cap) (setf eof t))
    (let ((lim (if eof end (last-newline buf have end))))
      (if (null lim)
          (values (grow-import-buffer p buf cap end) end line nil)
          (import-buffer-tail imp sc st p buf have line eof lim end)))))

(defun make-import-state (size)
  "Allocate the importer's tables and parser bookkeeping, with room for SIZE expression IDs."
  (with-import-scratch
    (let* ((imp (make-importer size))
           (sc (make-scanner))
           (st (make-fast-state))
           (buf (make-array (+ +chunk-size+ +buffer-padding+) :element-type '(unsigned-byte 8))))
      (values imp sc st buf (make-jparser buf 0 0)))))

(defun import-file (path)
  "Parse PATH into permanent tables, returning declarations and the importer."
  ;; HAVE: bytes of a partial line kept at the front of BUF.
  (with-open-file (in path :element-type '(unsigned-byte 8))
    (multiple-value-bind (imp sc st buf p)
        (make-import-state (+ 1024 (floor (the (unsigned-byte 50) (file-length in)) 50)))
      (let ((*intern-perm* t) (have 0) (line 0) (eof nil))
        (declare (fixnum have line))
        ;; Reserve roughly one name per kilobyte instead of growing repeatedly.
        (name-table-reserve (floor (the (unsigned-byte 50) (file-length in)) 1024))
        (table-set (importer-names imp) 0 *anonymous* "name")
        (table-set (importer-levels imp) 0 *level-zero* "level")
        (loop
          (multiple-value-setq (buf have line eof)
            (read-import-buffer imp in sc st p buf have line eof))
          (when eof (return)))
        (values (reverse (importer-decls imp)) imp)))))

(setf **fast-words**
  (make-array #.(length *fast-words*) :element-type '(unsigned-byte 64)
    :initial-contents '#.*fast-words*))
