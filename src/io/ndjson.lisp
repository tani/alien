(defpackage #:clean/src/io/ndjson
  (:use #:common-lisp)
  (:import-from #:clean
                #:%mk-let #:%mk-proj
                #:*anonymous* #:*intern-perm* #:*level-zero*
                #:binder-bvr
                #:cinfo-block #:cinfo-quot-kind
                #:expr #:expr-info
                #:generic-arithmetic
                #:info-bvr #:info-flags #:info-hash
                #:kernel-error #:kernel-error-message #:kfail
                #:let-hash
                #:make-cinfo #:make-ind-block #:make-rec-rule
                #:mk-bvar #:mk-const #:mk-imax-core #:mk-max-core #:mk-name
                #:mk-natlit #:mk-param #:mk-sort #:mk-strlit #:mk-succ
                #:name #:name-decl #:name-table-reserve #:name-to-string #:nil-vector
                #:proj-hash
                #:raw-app #:raw-lam #:raw-node #:raw-pi #:reject-declaration
                #:truly-the #:with-support)
  (:export #:load-ndjson #:reset-keys))

(in-package #:clean/src/io/ndjson)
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
  '(:meta :in :il :ie :str :num :pre :i :param :succ :max :imax :bvar :sort :const :name :us
    :app :fn :arg :lam :forallE :letE :binderInfo :body :type :value :nondep :mdata :expr
    :proj :typeName :idx :struct :natVal :strVal :def :thm :axiom :opaque :quot :inductive
    :all :hints :regular :levelParams :safety :isUnsafe :kind :ctors :recs :types :cidx
    :induct :numFields :numParams :k :numIndices :numMinors :numMotives :rules :ctor :nfields
    :rhs :isRec :isReflexive :numNested :exporter :format :lean :version :githash
    :isImpredicative :isK :hasProjections :hasEta :hasLargeElim))

(defun key-index-of (k) (or (position k (the list *keys*) :test #'eq) (error "unknown key ~S" k))))


(defun key-name (k)
  ;; JSON keys are case sensitive; map from the canonical spelling.
  (ecase k
    (:forallE "forallE") (:letE "letE") (:binderInfo "binderInfo") (:typeName "typeName")
    (:natVal "natVal") (:strVal "strVal") (:levelParams "levelParams") (:isUnsafe "isUnsafe")
    (:numFields "numFields") (:numParams "numParams") (:numIndices "numIndices")
    (:numMinors "numMinors") (:numMotives "numMotives") (:isRec "isRec")
    (:isReflexive "isReflexive") (:numNested "numNested") (:isImpredicative "isImpredicative")
    (:isK "isK") (:hasProjections "hasProjections") (:hasEta "hasEta") (:hasLargeElim "hasLargeElim")))

;;; Keys are resolved to their index in *KEYS* straight from the input
;;; buffer: a small open-addressed table compared byte by byte, so looking
;;; a key up allocates nothing.

(defmacro kx (k) (key-index-of k))

(defconstant +key-slots+ 512)
(defvar *key-kws* (coerce (the list *keys*) 'simple-vector))
(defvar *key-slot-bytes* (make-array +key-slots+ :initial-element nil))
(defvar *key-slot-idx* (make-array +key-slots+ :element-type 'fixnum :initial-element -1))
(declaim (type simple-vector *key-kws* *key-slot-bytes*)
         (type (simple-array fixnum (#.+key-slots+)) *key-slot-idx*))

(declaim (inline key-hash))
(defun key-hash (buf start end)
  (declare (type (simple-array (unsigned-byte 8) (*)) buf) (fixnum start end)
           (optimize (speed 3) (safety 0)))
  (let ((h (- end start)))
    (declare (type (unsigned-byte 24) h))
    (loop for i of-type fixnum from start below end
          do (setf h (logand (+ (* h 33) (aref buf i)) #xFFFFFF)))
    (logand (logxor h (ash h -9)) (1- +key-slots+))))

(defun reset-keys ()
  "Release the key byte vectors retained by the previous input."
  (fill *key-slot-bytes* nil))

(defun init-keys ()
  (reset-keys)
  (fill *key-slot-idx* -1)
  (loop for k in *keys* for idx of-type fixnum from 0
        do (let* ((s (handler-case (key-name k) (error () (string-downcase (symbol-name k)))))
                  (b (sb-ext:string-to-octets s :external-format :utf-8))
                  (slot (key-hash b 0 (length b))))
             (loop while (svref *key-slot-bytes* slot)
                   do (setf slot (logand (1+ slot) (1- +key-slots+))))
             (setf (svref *key-slot-bytes* slot) b
                   (aref *key-slot-idx* slot) idx))))

(defun key-index (buf start end)
  "Index in *KEYS* of the key spelled by BUF[START,END), or -1."
  (declare (type (simple-array (unsigned-byte 8) (*)) buf) (fixnum start end)
           (optimize (speed 3) (safety 0)))
  (let ((slot (key-hash buf start end)) (len (- end start)))
    (declare (fixnum slot len))
    (loop (let ((kb (svref *key-slot-bytes* slot)))
            (when (null kb) (return -1))
            (let ((kb kb))
              (declare (type (simple-array (unsigned-byte 8) (*)) kb))
              (when (and (= (length kb) len)
                         (loop for j of-type fixnum below len
                               always (= (aref kb j) (aref buf (+ start j)))))
                (return (aref *key-slot-idx* slot))))
            (setf slot (logand (1+ slot) (1- +key-slots+)))))))

(defstruct (jparser (:constructor make-jparser (buf pos end)))
  (buf nil :type octets)
  (pos 0 :type fixnum)
  (end 0 :type fixnum))

(declaim (inline jp-peek jp-skip-ws))
(defun jp-peek (p) (aref (jparser-buf p) (jparser-pos p)))

(defun jp-skip-ws (p)
  (let ((buf (jparser-buf p)) (i (jparser-pos p)))
    (declare (fixnum i))
    (loop while (let ((c (aref buf i))) (or (= c 32) (= c 9) (= c 13))) do (incf i))
    (setf (jparser-pos p) i)))

(defun jp-error (p msg)
  (kfail "JSON parse error at byte ~D: ~A" (jparser-pos p) msg))

(declaim (inline jp-expect))
(defun jp-expect (p c)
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
  (let* ((start (1+ (progn (jp-skip-ws p) (jparser-pos p))))
         (k (jp-key-index p)))
    (declare (fixnum k))
    (if (< k 0)
        (kfail "unknown JSON key ~S"
               (sb-ext:octets-to-string (jparser-buf p) :start start :end (1- (jparser-pos p))
                                                        :external-format :utf-8))
        (svref *key-kws* k))))

(defun jp-string (p)
  (declare (optimize (speed 3) (safety 0)))
  (jp-expect p 34)
  (let* ((buf (jparser-buf p)) (start (jparser-pos p)) (i start) (esc nil))
    (declare (fixnum i start))
    (loop (let ((c (aref buf i)))
            (cond ((= c 34) (return))
                  ((= c 92) (setf esc t) (incf i 2))
                  (t (incf i)))))
    (setf (jparser-pos p) (1+ i))
    (if (not esc)
        (if (loop for j from start below i always (< (aref buf j) 128))
            (let ((s (make-string (- i start) :element-type 'base-char)))
              (loop for j from start below i for k from 0
                    do (setf (schar s k) (code-char (aref buf j))))
              s)
            (sb-ext:octets-to-string buf :start start :end i :external-format :utf-8))
        (decode-escaped buf start i))))

(defun decode-escaped (buf start end)
  "The string of the JSON string body BUF[START,END), which has escapes.
Each run of bytes between escapes is decoded as UTF-8 by itself."
  (declare (octets buf) (fixnum start end))
  (let ((out (make-string-output-stream :element-type 'character))
        (i start))
    (declare (fixnum i))
    (loop while (< i end)
          do (let ((j (or (position 92 buf :start i :end end) end)))
               (declare (fixnum j))
               (when (< i j)
                 (write-string (sb-ext:octets-to-string buf :start i :end j :external-format :utf-8) out))
               (setf i j)
               (when (< i end)
                 (let ((e (aref buf (1+ i))))
                   (incf i 2)
                   (case (code-char e)
                     (#\n (write-char #\Newline out))
                     (#\t (write-char #\Tab out))
                     (#\r (write-char #\Return out))
                     (#\b (write-char (code-char 8) out))
                     (#\f (write-char (code-char 12) out))
                     (#\u (let ((cp (parse-integer (map 'string #'code-char (subseq buf i (+ i 4))) :radix 16)))
                            (incf i 4)
                            (when (and (<= #xD800 cp #xDBFF) (< (+ i 1) end) (= (aref buf i) 92)
                                       (= (aref buf (1+ i)) (char-code #\u)))
                              (let ((lo (parse-integer (map 'string #'code-char (subseq buf (+ i 2) (+ i 6))) :radix 16)))
                                (when (<= #xDC00 lo #xDFFF)
                                  (setf cp (+ #x10000 (ash (- cp #xD800) 10) (- lo #xDC00)))
                                  (incf i 6))))
                            (write-char (code-char cp) out)))
                     (t (write-char (code-char e) out)))))))
    (coerce (get-output-stream-string out) '(simple-array character (*)))))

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

(defun jp-object (p)
  (jp-expect p 123)
  (jp-skip-ws p)
  (if (= (jp-peek p) 125)
      (progn (incf (jparser-pos p)) '())
      (let ((items '()))
        (loop (let ((k (jp-key p)))
                (jp-expect p 58)
                (push k items)
                (push (jp-value p) items))
              (jp-skip-ws p)
              (let ((c (jp-peek p)))
                (incf (jparser-pos p))
                (cond ((= c 44))
                      ((= c 125) (return (nreverse items)))
                      (t (jp-error p "bad object"))))))))

(defun jbool (v) (eq v t))

;;; ------------------------------------------------------------------
;;; Import

;;; ID tables: a simple vector and a fill count (export IDs are dense).
;;; The expression table is the exception: only its first 2*COUNT entries
;;; are defined, the rest is never read, so it starts as MAKE-ARRAY leaves
;;; it and EXPR-SET fills the ids it skips with NIL.
(defstruct (itab (:constructor make-itab (&optional (size 1024) &aux (vec (nil-vector size))))
                 (:constructor make-open-itab (size &aux (vec (make-array (the (unsigned-byte 41) size))))))
  (vec nil :type simple-vector)
  (count 0 :type fixnum))

(defstruct (importer (:copier nil) (:constructor make-importer (&optional (expr-size 1024))))
  (names (make-itab))
  (levels (make-itab))
  (exprs (make-open-itab (* 2 (the (unsigned-byte 40) expr-size)))) ; node and info word per id, see EXPR-SET
  (decls '() :type list))                ; top-level declarations, last first

(declaim (inline itab-ensure table-set imp-name imp-level imp-expr))
(defun itab-ensure (tab k)
  "Make room for index K."
  (declare (fixnum k) (optimize (speed 3) (safety 0)))
  (let ((vec (itab-vec tab)))
    (when (>= k (length vec))
      (let ((new (nil-vector (max (* 2 (length vec)) (1+ k)))))
        (replace new vec)
        (setf (itab-vec tab) new)))))

(defun table-set (tab id val what)
  (declare (optimize (speed 3) (safety 0)))
  (unless (typep id '(and fixnum unsigned-byte)) (kfail "bad ~A id ~S" what id))
  (itab-ensure tab id)
  (let ((vec (itab-vec tab)))
    (when (svref vec id) (kfail "duplicate ~A id ~D" what id))
    (setf (svref vec id) val)
    (when (>= id (itab-count tab)) (setf (itab-count tab) (1+ id)))
    val))

(declaim (inline table-get))
(defun table-get (tab id what)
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
  (declare (type expr type val body) (type (unsigned-byte 62) ti vi bi*) (inline %mk-let))
  (let ((bvr (max (info-bvr ti) (info-bvr vi) (binder-bvr 0 (info-bvr bi*)))))
    (with-support ((raw-node (lambda (info) (%mk-let info type val body bname))
                             (let-hash (info-hash ti) (info-hash vi) (info-hash bi*)) bvr
                             (logior (info-flags ti) (info-flags vi) (info-flags bi*)))
                   bvr)
      (type ti) (val vi) (body bi* 1))))

(defun raw-proj (sname idx struct si)
  (declare (type expr struct) (type name sname) (type (unsigned-byte 62) si) (inline %mk-proj))
  (unless (typep idx '(and fixnum unsigned-byte)) (kfail "bad projection index ~S" idx))
  (with-support ((raw-node (lambda (info) (%mk-proj info sname idx struct))
                           (proj-hash sname idx (info-hash si)) (info-bvr si) (info-flags si))
                 (info-bvr si))
    (struct si)))

(defun imp-name (imp id) (table-get (importer-names imp) id "name"))
(defun imp-level (imp id) (table-get (importer-levels imp) id "level"))

;;; The expression table keeps each node's info word next to it.
(declaim (inline expr-set imp-expr imp-expr-info))
(defun expr-set (imp id e)
  (declare (type expr e) (optimize (speed 3) (safety 0)))
  (let ((tab (importer-exprs imp)))
    (unless (typep id '(unsigned-byte 40)) (kfail "bad expr id ~S" id))
    (itab-ensure tab (1+ (* 2 id)))
    (let ((vec (itab-vec tab)) (count (itab-count tab)))
      (declare (fixnum count))
      (if (< id count)
          (when (svref vec (* 2 id)) (kfail "duplicate expr id ~D" id))
          ;; Ids from COUNT on are undefined: NIL for those skipped.
          (progn (fill vec nil :start (* 2 count) :end (* 2 id))
                 (setf (itab-count tab) (1+ id))))
      (setf (svref vec (* 2 id)) e
            (svref vec (1+ (* 2 id))) (expr-info e))
      e)))

(defun imp-expr (imp id)
  (declare (optimize (speed 3) (safety 0)))
  (let ((tab (importer-exprs imp)))
    (or (and (typep id 'fixnum) (< -1 id (itab-count tab)) (svref (itab-vec tab) (* 2 id)))
        (kfail "undefined expr id ~D" id))))

(defun imp-expr-info (imp id)
  "The info word of expression ID, which IMP-EXPR has found defined."
  (declare (fixnum id) (optimize (speed 3) (safety 0)))
  (the (unsigned-byte 62) (svref (itab-vec (importer-exprs imp)) (1+ (* 2 id)))))

(defmacro with-exprs (imp bindings &body body)
  "Bind each (NODE INFO ID) of BINDINGS to expression ID and its info word."
  `(let* ,(loop for (node info id) in bindings
                for k = (gensym)
                append `((,k ,id) (,node (imp-expr ,imp ,k)) (,info (imp-expr-info ,imp ,k))))
     ,@body))

(defun binder-info-of (s)
  (cond ((equal s "default") :default) ((equal s "implicit") :implicit)
        ((equal s "instImplicit") :inst-implicit) ((equal s "strictImplicit") :strict-implicit)
        (t (kfail "bad binderInfo ~S" s))))

(defun import-line (imp obj)
  (let ((k (first obj)))
    (cond
      ((getf obj :in)
       (let ((id (getf obj :in)))
         (table-set (importer-names imp) id
                    (let ((str (getf obj :str)) (num (getf obj :num)))
                      (cond (str (mk-name (imp-name imp (getf str :pre)) (getf str :str)))
                            (num (mk-name (imp-name imp (getf num :pre)) (getf num :i)))
                            (t (kfail "bad name record"))))
                    "name")))
      ((getf obj :il)
       (let ((id (getf obj :il)) (o (if (eq k :il) (cddr obj) obj)))
         (table-set (importer-levels imp) id
                    (let ((tag (first o)) (v (second o)))
                      (case tag
                        (:succ (mk-succ (imp-level imp v)))
                        (:max (mk-max-core (imp-level imp (first v)) (imp-level imp (second v))))
                        (:imax (mk-imax-core (imp-level imp (first v)) (imp-level imp (second v))))
                        (:param (mk-param (imp-name imp v)))
                        (t (kfail "bad level record ~S" obj))))
                    "level")))
      ((getf obj :ie)
       (let* ((id (getf obj :ie))
              (o (if (eq k :ie) (cddr obj) obj))
              (tag (first o)) (v (second o)))
         (expr-set
          imp id
          (case tag
            (:bvar (mk-bvar v))
            (:sort (mk-sort (imp-level imp v)))
            (:const (mk-const (imp-name imp (getf v :name))
                              (mapcar (lambda (l) (imp-level imp l)) (getf v :us))))
            (:app (with-exprs imp ((f fi (getf v :fn)) (a ai (getf v :arg)))
                    (raw-app f fi a ai)))
            (:lam (with-exprs imp ((d di (getf v :type)) (b bi (getf v :body)))
                    (raw-lam d di b bi (imp-name imp (getf v :name)) (binder-info-of (getf v :binderInfo)))))
            (:forallE (with-exprs imp ((d di (getf v :type)) (b bi (getf v :body)))
                        (raw-pi d di b bi (imp-name imp (getf v :name)) (binder-info-of (getf v :binderInfo)))))
            (:letE (with-exprs imp ((ty ti (getf v :type)) (val vi (getf v :value)) (b bi (getf v :body)))
                     (raw-let ty ti val vi b bi (imp-name imp (getf v :name)))))
            (:mdata (imp-expr imp (getf v :expr)))
            (:proj (with-exprs imp ((st si (getf v :struct)))
                     (raw-proj (imp-name imp (getf v :typeName)) (getf v :idx) st si)))
            (:natVal (let ((s v))
                       (unless (and (stringp s) (> (length s) 0) (every #'digit-char-p s))
                         (kfail "bad natVal ~S" s))
                       (mk-natlit (parse-integer s))))
            (:strVal (mk-strlit v))
            (t (kfail "bad expr record ~S" obj))))))
      ((eq k :meta)
       (let ((ver (getf (getf (second obj) :format) :version)))
         (unless (member ver '("3.1.0" "3.2.0") :test #'equal)
           (kfail "unsupported format version ~S" ver))))
      (t (push (import-decl imp k (second obj)) (importer-decls imp))))))

(defun imp-lparams (imp ids)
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

(defun import-decl (imp kind v)
  (ecase kind
    (:axiom (new-cinfo imp :axiom v))
    (:def
     (unless (equal (getf v :safety) "safe")
       (reject-declaration "non-safe definition ~A" (name-to-string (imp-name imp (getf v :name)))))
     (let ((h (getf v :hints)))
       (new-cinfo imp :def v :value (imp-expr imp (getf v :value))
                             :all (mapcar (lambda (i) (imp-name imp i)) (getf v :all))
                             :hints (cond ((equal h "opaque") :opaque)
                                          ((equal h "abbrev") :abbrev)
                                          ((and (consp h)
                                                (typep (getf h :regular) '(and fixnum unsigned-byte)))
                                           (getf h :regular))
                                          (t (kfail "bad hints ~S" h))))))
    (:thm (new-cinfo imp :thm v :value (imp-expr imp (getf v :value)) :hints :opaque))
    (:opaque (new-cinfo imp :opaque v :value (imp-expr imp (getf v :value))))
    (:quot (let ((c (new-cinfo imp :quot v)))
             (setf (cinfo-quot-kind c)
                   (let ((k (getf v :kind)))
                     (cond ((equal k "type") :type) ((equal k "ctor") :ctor)
                           ((equal k "lift") :lift) ((equal k "ind") :ind)
                           (t (kfail "bad quot kind ~S" k)))))
             c))
    (:inductive
     (let* ((types (mapcar (lambda (tv)
                             (new-cinfo imp :induct tv
                                        :nparams (getf tv :numParams)
                                        :nindices (getf tv :numIndices)
                                        :all (mapcar (lambda (i) (imp-name imp i)) (getf tv :all))
                                        :ctors (mapcar (lambda (i) (imp-name imp i)) (getf tv :ctors))
                                        :is-rec (jbool (getf tv :isRec))
                                        :is-reflexive (jbool (getf tv :isReflexive))
                                        :nnested (getf tv :numNested)))
                           (getf v :types)))
            (ctors (mapcar (lambda (cv)
                             (new-cinfo imp :ctor cv
                                        :induct (imp-name imp (getf cv :induct))
                                        :cidx (getf cv :cidx)
                                        :nparams (getf cv :numParams)
                                        :nfields (getf cv :numFields)))
                           (getf v :ctors)))
            (recs (mapcar (lambda (rv)
                            (new-cinfo imp :rec rv
                                       :all (mapcar (lambda (i) (imp-name imp i)) (getf rv :all))
                                       :nparams (getf rv :numParams)
                                       :nindices (getf rv :numIndices)
                                       :nmotives (getf rv :numMotives)
                                       :nminors (getf rv :numMinors)
                                       :k (jbool (getf rv :k))
                                       :rules (mapcar (lambda (r)
                                                        (make-rec-rule :ctor (imp-name imp (getf r :ctor))
                                                                       :nfields (getf r :nfields)
                                                                       :rhs (imp-expr imp (getf r :rhs))))
                                                      (getf rv :rules))))
                          (getf v :recs)))
            (blk (make-ind-block :types types :ctors ctors :recs recs)))
       (when (null types) (kfail "empty inductive block"))
       (dolist (c (append types ctors recs)) (setf (cinfo-block c) blk))
       (first types)))))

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
  (declare (fixnum k))
  (let ((n (scanner-ntouched sc)))
    (when (>= n 16) (kfail "too many fields in record"))
    (setf (aref (scanner-touched sc) n) k
          (scanner-ntouched sc) (1+ n)
          (svref (scanner-slots sc) k) v)))

(defun scan-clear (sc)
  (let ((slots (scanner-slots sc)) (touched (scanner-touched sc)))
    (dotimes (i (scanner-ntouched sc))
      (setf (svref slots (aref touched i)) nil))
    (setf (scanner-ntouched sc) 0)))

(defun scan-binder-info (p)
  "Read a binderInfo string without allocating."
  (jp-expect p 34)
  (let* ((buf (jparser-buf p)) (start (jparser-pos p)) (i start))
    (declare (fixnum i start))
    (loop until (= (aref buf i) 34) do (incf i))
    (setf (jparser-pos p) (1+ i))
    (flet ((is (str) (and (= (length str) (- i start))
                          (loop for j from 0 below (length str)
                                always (= (char-code (char str j)) (aref buf (+ start j)))))))
      (cond ((is "default") :default) ((is "implicit") :implicit)
            ((is "instImplicit") :inst-implicit) ((is "strictImplicit") :strict-implicit)
            (t (kfail "bad binderInfo"))))))

(defun scan-fields (p sc)
  "Parse a payload object into the scanner slots."
  (jp-expect p 123)
  (jp-skip-ws p)
  (if (= (jp-peek p) 125)
      (incf (jparser-pos p))
      (loop (let ((k (jp-key-index p)))
              (declare (fixnum k))
              (when (< k 0) (kfail "unknown JSON key in record"))
              (jp-expect p 58)
              (scan-set sc k (if (= k (kx :binderInfo)) (scan-binder-info p) (jp-value p))))
            (jp-skip-ws p)
            (let ((c (jp-peek p)))
              (incf (jparser-pos p))
              (cond ((= c 44))
                    ((= c 125) (return))
                    (t (jp-error p "bad object")))))))

(defmacro with-fields ((sc &rest specs) &body body)
  "Bind each (var key) to the slot of KEY, which must be present."
  (let ((slots (gensym)))
    `(let* ((,slots (scanner-slots ,sc))
            ,@(loop for (var key) in specs
                    collect `(,var (or (svref ,slots (kx ,key))
                                       (kfail "missing field ~A" ,(symbol-name key))))))
       ,@body)))

(defun scan-id (v)
  (if (typep v '(and fixnum unsigned-byte)) v (kfail "bad id ~S" v)))

(defun scan-line (imp p sc)
  "Import one name/level/expression line. Return NIL, with the position
unchanged, for any other kind of line."
  (let ((start (jparser-pos p)) (idk -1) (id -1) (tag -1) (scalar nil))
    (declare (fixnum start idk id tag))
    (scan-clear sc)
    (jp-expect p 123)
    (loop
      (let ((k (jp-key-index p)))
        (declare (fixnum k))
        (jp-expect p 58)
        (cond ((or (= k (kx :ie)) (= k (kx :in)) (= k (kx :il)))
               (setf idk k id (scan-id (jp-number p))))
              ((or (= k (kx :app)) (= k (kx :lam)) (= k (kx :forallE)) (= k (kx :letE))
                   (= k (kx :proj)) (= k (kx :const)) (= k (kx :str)) (= k (kx :num)))
               (setf tag k) (scan-fields p sc))
              ((or (= k (kx :bvar)) (= k (kx :sort)) (= k (kx :succ)) (= k (kx :param)))
               (setf tag k scalar (scan-id (jp-number p))))
              ((or (= k (kx :max)) (= k (kx :imax)))
               (setf tag k scalar (jp-array p)))
              (t (setf (jparser-pos p) start)
                 (return-from scan-line nil))))
      (jp-skip-ws p)
      (let ((c (jp-peek p)))
        (incf (jparser-pos p))
        (cond ((= c 44))
              ((= c 125) (return))
              (t (jp-error p "bad object")))))
    (when (< idk 0) (setf (jparser-pos p) start) (return-from scan-line nil))
    (macrolet ((tag-case (&rest clauses)
                 `(cond ,@(loop for (keys . body) in clauses
                                collect `((or ,@(loop for k in (if (listp keys) keys (list keys))
                                                      collect `(= tag (kx ,k))))
                                          ,@body))
                        (t (kfail "bad record")))))
      (cond
        ((= idk (kx :in))
         (table-set (importer-names imp) id
                    (tag-case
                     (:str (with-fields (sc (pre :pre) (str :str))
                             (unless (stringp str) (kfail "bad name string"))
                             (mk-name (imp-name imp pre) str)))
                     (:num (with-fields (sc (pre :pre) (i :i))
                             (unless (if (typep i 'fixnum) (>= i 0) (generic-arithmetic (typep i 'unsigned-byte)))
                               (kfail "bad name index"))
                             (mk-name (imp-name imp pre) i))))
                    "name"))
        ((= idk (kx :il))
         (table-set (importer-levels imp) id
                    (tag-case
                     (:succ (mk-succ (imp-level imp scalar)))
                     (:param (mk-param (imp-name imp scalar)))
                     ((:max :imax)
                      (unless (and (consp scalar) (consp (cdr scalar)) (null (cddr scalar)))
                        (kfail "bad level record"))
                      (let ((a (imp-level imp (scan-id (first scalar))))
                            (b (imp-level imp (scan-id (second scalar)))))
                        (if (= tag (kx :max)) (mk-max-core a b) (mk-imax-core a b)))))
                    "level"))
        (t
         (expr-set imp id
                    (tag-case
                     (:app (with-fields (sc (fn :fn) (arg :arg))
                             (with-exprs imp ((f fi (scan-id fn)) (a ai (scan-id arg)))
                               (raw-app f fi a ai))))
                     ((:lam :forallE)
                      (with-fields (sc (ty :type) (body :body) (name :name) (bi :binderInfo))
                        (with-exprs imp ((d di (scan-id ty)) (b bdi (scan-id body)))
                          (let ((n (imp-name imp (scan-id name))))
                            (if (= tag (kx :lam)) (raw-lam d di b bdi n bi) (raw-pi d di b bdi n bi))))))
                     (:letE (with-fields (sc (ty :type) (val :value) (body :body) (name :name))
                              (with-exprs imp ((ty* ti (scan-id ty)) (val* vi (scan-id val))
                                               (b bdi (scan-id body)))
                                (raw-let ty* ti val* vi b bdi (imp-name imp (scan-id name))))))
                     (:proj (with-fields (sc (tn :typeName) (idx :idx) (st :struct))
                              (with-exprs imp ((s si (scan-id st)))
                                (raw-proj (imp-name imp (scan-id tn)) (scan-id idx) s si))))
                     (:const (with-fields (sc (name :name))
                               (let ((us (svref (scanner-slots sc) (kx :us))))
                                 (unless (listp us) (kfail "bad universe list"))
                                 (mk-const (imp-name imp (scan-id name))
                                           (mapcar (lambda (l) (imp-level imp (scan-id l))) us)))))
                     (:bvar (mk-bvar scalar))
                     (:sort (mk-sort (imp-level imp scalar))))))))
    t))

;;; ------------------------------------------------------------------
;;; Fastest path: lines in the exporter's canonical form (keys in sorted
;;; order, no blanks, plain strings, ids below 10^9) are matched against
;;; fixed patterns through a pointer that moves along the line.  A line that
;;; deviates in any way is left unread for SCAN-LINE or the generic reader.
;;; Every check of a line comes before its first effect.  Little-endian
;;; only: elsewhere every line takes the slower paths.

(defstruct (fast-state (:constructor make-fast-state ()) (:copier nil))
  ;; The address of the line FAST-LINES is reading, or 0 outside it, so
  ;; that an error can be put on its line.
  (line 0 :type sb-ext:word))

(eval-when (:compile-toplevel :load-toplevel :execute)
  (defun literal-word (str start width)
    "The little-endian word of the WIDTH bytes of STR from START."
    (declare (optimize (speed 1)))
    (loop for j below width sum (ash (char-code (char str (+ start j))) (* 8 j))))
  ;; Words of literals that take more than two MOVZ/MOVK instructions are
  ;; loaded from **LITERAL-WORDS** instead; the macro LWORD assigns their
  ;; indices while FAST-LINES is compiled.
  (defvar *literal-words* (make-array 0 :element-type '(unsigned-byte 64) :adjustable t :fill-pointer t)))

(sb-ext:defglobal **literal-words** (make-array 0 :element-type '(unsigned-byte 64)))
(declaim (type (simple-array (unsigned-byte 64) (*)) **literal-words**))

(defmacro lword (value)
  "VALUE, an (UNSIGNED-BYTE 64) constant: inline when it has at most two
non-zero 16-bit pieces, else read from the vector bound to LW."
  (declare (optimize (speed 1)))
  (if (<= (loop for k below 4 count (/= 0 (ldb (byte 16 (* 16 k)) value))) 2)
      value
      `(aref lw ,(or (position value *literal-words*)
                     (vector-push-extend value *literal-words*)))))

(defmacro vword (value)
  "VALUE, an (UNSIGNED-BYTE 64) constant, read from the vector bound to LW
(also when it would take only two instructions to build)."
  (declare (optimize (speed 1)))
  `(the (unsigned-byte 64)
        (aref lw ,(or (position value *literal-words*)
                      (vector-push-extend value *literal-words*)))))

(declaim (inline digits8))
(defun digits8 (x &optional (m2 6553601) (m3 42949672960001))
  "The value of eight decimal digits, one per byte of X (0-9 each, the most
significant in the lowest byte): three multiplications, each folding
adjacent groups (digits, pairs, quads).  Masks come before shifts so that
every step stays in word arithmetic.  M2 and M3 are the second and third
multipliers, which a caller may load from memory: one load instead of two
instructions that build each."
  (declare (type (unsigned-byte 64) x) (type (unsigned-byte 32) m2) (type (unsigned-byte 64) m3))
  (let* ((d (ash (logand (* x 2561) #xff00ff00ff00ff00) -8))
         (d (ash (logand (* d (the (unsigned-byte 32) m2)) #xffff0000ffff0000) -16)))
    (ash (logand (* d (the (unsigned-byte 64) m3)) #xffffffffffffffff) -32)))

(declaim (inline id-text))
(defun id-text (n)
  "The decimal digits of N as a little-endian word (the first digit in the
lowest byte), its mask and the number of digits; for N of more than eight
digits, a word and mask that match nothing."
  (declare (fixnum n))
  (if (< -1 n 100000000)
      (multiple-value-bind (hi lo) (floor n 10000)
        ;; Two 32-bit lanes of four digits, then four 16-bit lanes of two,
        ;; then eight bytes of one: x/100 = (x*5243)>>19 below 43699, x/10 =
        ;; (x*103)>>10 below 179, and no product leaves its lane.
        (let* ((v (logior hi (ash lo 32)))
               (q (logand (ash (logand (* v 5243) #xffffffffffffffff) -19) #x0000007F0000007F))
               (v (logior q (logand (ash (logand (- v (* q 100)) #xffffffffffffffff) 16)
                                    #xffffffffffffffff)))
               (q (logand (ash (logand (* v 103) #xffffffffffffffff) -10) #x000F000F000F000F))
               (v (logior q (logand (ash (logand (- v (* q 10)) #xffffffffffffffff) 8)
                                    #xffffffffffffffff)))
               ;; Leading zeros, at most seven.
               (z (logand (sb-kernel:count-trailing-zeros (logior v #x0100000000000000)) -8)))
          (declare (type (unsigned-byte 64) v q) (type (integer 0 56) z))
          (values (ash (logior v #x3030303030303030) (- z))
                  (ash #xffffffffffffffff (- z))
                  (- 8 (ash z -3)))))
      (values 1 0 8)))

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

(defun fast-lines (imp st buf pos lim)
  "Import the canonical lines from POS on; return the position of the first
line that is not (or LIM), and the number of lines read.  While a line is
read, the slot LINE of ST holds its address."
  (declare (type octets buf) (fixnum pos lim) (type fast-state st)
           (ignorable imp)
           (optimize (speed 3) (safety 0) (debug 0)))
  #-little-endian (progn st lim (values pos 0))
  #+little-endian
  (let* ((ptr (sb-sys:vector-sap buf))
         (q (sb-sys:sap+ ptr pos))
         (end (sb-sys:sap+ ptr lim))
         (n 0)
         (lw **literal-words**))
    (declare (type sb-sys:system-area-pointer ptr q end) (fixnum n)
             (type (simple-array (unsigned-byte 64) (*)) lw))
    (macrolet ((fail () `(return-from fast-lines
                           (finish (sb-sys:int-sap (fast-state-line st)))))
               ;; The literal STR at Q, which then moves past it.  Words are
               ;; compared whole: literals of 8 bytes or more as overlapping
               ;; words, shorter ones masked, both reading at most 7 bytes
               ;; past the literal (the line's rest, or the padding).
               (lit (str &optional (skip 0))
                 ;; SKIP: the bytes already compared.
                 (let ((len (length str)))
                   `(progn
                      ,@(cond ((> skip 0)
                               (loop for off = (min skip (- len 8)) then (min (+ off 8) (- len 8))
                                     collect `(unless (= (sb-sys:sap-ref-64 q ,off)
                                                         (lword ,(literal-word str off 8)))
                                                (fail))
                                     until (= off (- len 8))))
                              ((member len '(1 2 4))
                               (let ((ref (ecase len (1 'sb-sys:sap-ref-8) (2 'sb-sys:sap-ref-16)
                                            (4 'sb-sys:sap-ref-32))))
                                 `((unless (= (,ref q 0) ,(literal-word str 0 len)) (fail)))))
                              ((< len 8)
                               `((unless (= (logand (sb-sys:sap-ref-64 q 0) ,(1- (ash 1 (* 8 len))))
                                            (lword ,(literal-word str 0 len)))
                                   (fail))))
                              (t (loop for off = 0 then (min (+ off 8) (- len 8))
                                       collect `(unless (= (sb-sys:sap-ref-64 q ,off)
                                                           (lword ,(literal-word str off 8)))
                                                  (fail))
                                       until (= off (- len 8)))))
                      (setf q (sb-sys:sap+ q ,len)))))
               ;; A decimal number of 1 to 9 digits at Q, which moves past it.
               (num ()
                 `(let* ((w (sb-sys:sap-ref-64 q 0))
                         (x (logxor w #x3030303030303030))
                         ;; Bytes that are not digits: X above 9.
                         (bad (logand (logior x (logand (+ x #x0606060606060606) #xffffffffffffffff))
                                      #xf0f0f0f0f0f0f0f0)))
                    (declare (type (unsigned-byte 64) w x bad))
                    (if (zerop bad)
                        (let ((v (digits8 x (vword 6553601) (vword 42949672960001)))
                              (c (logand (- (sb-sys:sap-ref-8 q 8) 48) #xffffffffffffffff)))
                          (declare (type (unsigned-byte 27) v) (type (unsigned-byte 64) c))
                          (if (< c 10)
                              (progn (when (< (logand (- (sb-sys:sap-ref-8 q 9) 48) #xffffffffffffffff) 10)
                                       (fail))
                                     (setf q (sb-sys:sap+ q 9))
                                     (the (unsigned-byte 30) (+ (* v 10) c)))
                              (progn (setf q (sb-sys:sap+ q 8)) v)))
                        (let ((k (ash (sb-kernel:count-trailing-zeros bad) -3)))
                          (declare (type (integer 0 7) k))
                          (when (= k 0) (fail))
                          (setf q (sb-sys:sap+ q k))
                          (digits8 (logand (ash x (- 64 (* 8 (truly-the (integer 1 7) k))))
                                           #xffffffffffffffff)
                                   (vword 6553601) (vword 42949672960001))))))
               ;; A decimal number of 1 to 18 digits (a fixnum, as JP-NUMBER
               ;; reads it), digit by digit: numeric name parts, which are
               ;; often hashes of 10 digits.
               (long-num ()
                 `(let ((v 0) (k 0))
                    (declare (type (unsigned-byte 60) v) (type (integer 0 19) k))
                    (loop (let ((c (logand (- (sb-sys:sap-ref-8 q k) 48) #xffffffffffffffff)))
                            (declare (type (unsigned-byte 64) c))
                            (unless (< c 10) (return))
                            (when (= k 18) (fail))
                            (setf v (+ (* (the (unsigned-byte 57) v) 10) c)
                                  k (1+ k))))
                    (when (= k 0) (fail))
                    (setf q (sb-sys:sap+ q k))
                    v))
               ;; The numbers of a list whose "[" Q has passed, and its "]".
               (numlist ()
                 `(if (= (sb-sys:sap-ref-8 q 0) 93)
                      (progn (setf q (sb-sys:sap+ q 1)) '())
                      (let ((items '()))
                        (loop (push (num) items)
                              (let ((c (sb-sys:sap-ref-8 q 0)))
                                (setf q (sb-sys:sap+ q 1))
                                (cond ((= c 44))
                                      ((= c 93) (return (nreverse items)))
                                      (t (fail))))))))
               (bi ()
                 `(let ((w (sb-sys:sap-ref-64 q 0)))
                    (cond ((= w (lword ,(literal-word "default\"" 0 8)))
                           (setf q (sb-sys:sap+ q 8)) :default)
                          ((= w (lword ,(literal-word "implicit" 0 8)))
                           (lit "implicit\"") :implicit)
                          ((= w (lword ,(literal-word "instImpl" 0 8)))
                           (lit "instImplicit\"") :inst-implicit)
                          (t (lit "strictImplicit\"") :strict-implicit))))
               ;; The end of the line: Q moves to the next one.
               (eol (str) `(lit ,(concatenate 'string str (string #\Newline))))
               ;; Store node ID, made by FORM from the CHILDREN (NODE INFO ID);
               ;; a node whose id is the next one, with children before it,
               ;; skips the general checks.
               (store (id children form)
                 `(let* ((tab (importer-exprs imp)) (vec (itab-vec tab)) (count (itab-count tab)))
                    (declare (fixnum count))
                    (if (and (= ,id count) (< (1+ (* 2 ,id)) (length vec))
                             ,@(loop for (nil nil c) in children collect `(< ,c count)))
                        (let ,(loop for (node nil c) in children collect `(,node (svref vec (* 2 ,c))))
                          (unless (and ,@(mapcar #'first children))
                            (kfail "undefined expr id ~D"
                                   (cond ,@(loop for (node nil c) in children collect `((null ,node) ,c)))))
                          (let ,(loop for (nil info c) in children
                                      collect `(,info (the (unsigned-byte 62) (svref vec (1+ (* 2 ,c))))))
                            (let ((e (let ,(loop for (node) in children collect `(,node (the expr ,node)))
                                       ,form)))
                              (setf (svref vec (* 2 ,id)) e
                                    (svref vec (1+ (* 2 ,id))) (expr-info e)
                                    (itab-count tab) (1+ ,id)))))
                        (with-exprs imp ,children (expr-set imp ,id ,form)))))
               (set-name (id form) `(table-set (importer-names imp) ,id ,form "name"))
               (set-level (id form) `(table-set (importer-levels imp) ,id ,form "level")))
      (flet ((finish (&optional (at q))
               ;; AT: the line to return to, which a failed line has left in ST.
               (setf (fast-state-line st) 0)
               (values (truly-the fixnum (sb-sys:sap- at ptr)) n)))
        (declare (inline finish))
        (loop
          (unless (sb-sys:sap< q end) (return (finish)))
          (setf (fast-state-line st) (sb-sys:sap-int q))
          (let ((w (sb-sys:sap-ref-64 q 0)))
            (declare (type (unsigned-byte 64) w))
            (cond
              ((= w (lword #.(literal-word "{\"app\":{" 0 8)))
               ;; {"app":{"arg":A,"fn":F},"ie":I}: most lines, read by an
               ;; inner loop while they follow each other.  It keeps the
               ;; expression table in registers, and the text of its next
               ;; id (COUNT) in PW/PM/PL: an id with that text is COUNT.
               (let* ((tab (importer-exprs imp)) (vec (itab-vec tab)) (count (itab-count tab))
                      (top (ash (length vec) -1)))
                 (declare (fixnum count top))
                 (multiple-value-bind (pw pm pl) (id-text count)
                   (declare (type (unsigned-byte 64) pw pm) (type (integer 1 8) pl))
                   (loop
                     (unless (= (sb-sys:sap-ref-64 q 6) (lword #.(literal-word ":{\"arg\":" 0 8))) (fail))
                     (setf q (sb-sys:sap+ q 14))
                     (let ((a (num))) (lit ",\"fn\":")
                       (let ((f (num))) (lit "},\"ie\":")
                         (if (and (= (logand (sb-sys:sap-ref-64 q 0) pm) pw)
                                  (= (sb-sys:sap-ref-16 q pl) #.(+ 125 (* 10 256))) ; "}\n"
                                  (< count top) (< a count) (< f count))
                             (let ((f* (svref vec (* 2 f))) (a* (svref vec (* 2 a))))
                               (setf q (sb-sys:sap+ q (+ pl 2)))
                               (unless (and f* a*) (kfail "undefined expr id ~D" (if f* a f)))
                               (let ((e (raw-app f* (the (unsigned-byte 62) (svref vec (1+ (* 2 f))))
                                                 a* (the (unsigned-byte 62) (svref vec (1+ (* 2 a)))))))
                                 (setf (svref vec (* 2 count)) e
                                       (svref vec (1+ (* 2 count))) (expr-info e)
                                       count (1+ count)
                                       (itab-count tab) count))
                               ;; The text of the new COUNT: add one to the
                               ;; last digit unless it is a 9.
                               (let ((s (* 8 (1- pl))))
                                 (if (< (ldb (byte 8 s) pw) #x39)
                                     (setf pw (+ pw (ash 1 s)))
                                     (multiple-value-setq (pw pm pl) (id-text count)))))
                             (let ((id (num))) (eol "}")
                               (store id ((f* fi f) (a* ai a)) (raw-app f* fi a* ai))
                               (setf tab (importer-exprs imp) vec (itab-vec tab) count (itab-count tab)
                                     top (ash (length vec) -1))
                               (multiple-value-setq (pw pm pl) (id-text count))))))
                     (incf n)
                     (unless (and (sb-sys:sap< q end)
                                  (= (sb-sys:sap-ref-64 q 0) (lword #.(literal-word "{\"app\":{" 0 8))))
                       (return))
                     (setf (fast-state-line st) (sb-sys:sap-int q)))))
               (decf n))                ; counted again by the outer loop
              ((= (logand w #xff) 10)       ; a blank line
               (setf q (sb-sys:sap+ q 1))
               (decf n))
              ((= w (lword #.(literal-word "{\"forall" 0 8)))
               ;; {"forallE":{"binderInfo":"..","body":B,"name":N,"type":T},"ie":I}
               (lit "{\"forallE\":{\"binderInfo\":\"" 8)
               (let ((b (bi))) (lit ",\"body\":")
                 (let ((body (num))) (lit ",\"name\":")
                   (let ((nm (num))) (lit ",\"type\":")
                     (let ((ty (num))) (lit "},\"ie\":")
                       (let ((id (num))) (eol "}")
                         (let ((bname (imp-name imp nm)))
                           (store id ((d di ty) (bd bdi body)) (raw-pi d di bd bdi bname b)))))))))
              ((= (logand w #xffffffffffff) (lword #.(literal-word "{\"ie\":" 0 6)))
               (setf q (sb-sys:sap+ q 6))
               (let ((id (num)))
                 (case (sb-sys:sap-ref-8 q 3)
                   (97                  ; ,"lam":{"binderInfo":"..","body":B,"name":N,"type":T}}
                    (lit ",\"lam\":{\"binderInfo\":\"")
                    (let ((b (bi))) (lit ",\"body\":")
                      (let ((body (num))) (lit ",\"name\":")
                        (let ((nm (num))) (lit ",\"type\":")
                          (let ((ty (num))) (eol "}}")
                            (let ((bname (imp-name imp nm)))
                              (store id ((d di ty) (bd bdi body)) (raw-lam d di bd bdi bname b))))))))
                   (111                 ; ,"sort":L}
                    (lit ",\"sort\":")
                    (let ((l (num))) (eol "}")
                      (expr-set imp id (mk-sort (imp-level imp l)))))
                   (114                 ; ,"proj":{"idx":K,"struct":S,"typeName":T}}
                    (lit ",\"proj\":{\"idx\":")
                    (let ((k (num))) (lit ",\"struct\":")
                      (let ((s (num))) (lit ",\"typeName\":")
                        (let ((tn (num))) (eol "}}")
                          (let ((sname (imp-name imp tn)))
                            (store id ((st* si s)) (raw-proj sname k st* si)))))))
                   (101                 ; ,"letE":{"body":B,"name":N,"nondep":..,"type":T,"value":V}}
                    (lit ",\"letE\":{\"body\":")
                    (let ((body (num))) (lit ",\"name\":")
                      (let ((nm (num))) (lit ",\"nondep\":")
                        (if (= (sb-sys:sap-ref-8 q 0) 116) (lit "true") (lit "false"))
                        (lit ",\"type\":")
                        (let ((ty (num))) (lit ",\"value\":")
                          (let ((v (num))) (eol "}}")
                            (let ((bname (imp-name imp nm)))
                              (store id ((ty* ti ty) (v* vi v) (bd bdi body))
                                     (raw-let ty* ti v* vi bd bdi bname))))))))
                   (t (fail)))))
              ((= w (lword #.(literal-word "{\"bvar\":" 0 8)))
               ;; {"bvar":K,"ie":I}
               (setf q (sb-sys:sap+ q 8))
               (let ((k (num))) (lit ",\"ie\":")
                 (let ((id (num))) (eol "}")
                   (expr-set imp id (mk-bvar k)))))
              ((= w (lword #.(literal-word "{\"const\"" 0 8)))
               ;; {"const":{"name":N,"us":[..]},"ie":I}
               (lit "{\"const\":{\"name\":" 8)
               (let ((nm (num)) (us '())) (lit ",\"us\":[")
                 (unless (= (sb-sys:sap-ref-8 q 0) 93)
                   (loop (push (num) us)
                         (if (= (sb-sys:sap-ref-8 q 0) 44) (setf q (sb-sys:sap+ q 1)) (return))))
                 (lit "]},\"ie\":")
                 (let ((id (num))) (eol "}")
                   (expr-set imp id (mk-const (imp-name imp nm)
                                              (let ((ls '()))
                                                (dolist (u us ls) (push (imp-level imp u) ls))))))))
              ((= (logand w #xffffffffffff) (lword #.(literal-word "{\"in\":" 0 6)))
               ;; {"in":I,"str":{"pre":P,"str":"S"}} / {"in":I,"num":{"i":K,"pre":P}}
               (setf q (sb-sys:sap+ q 6))
               (let ((id (num)))
                 (case (sb-sys:sap-ref-8 q 2)
                   (115
                    (lit ",\"str\":{\"pre\":")
                    (let ((pre (num))) (lit ",\"str\":\"")
                      (let ((s0 q) (len 0) (ascii t))
                        (declare (fixnum len))
                        (loop (let ((c (sb-sys:sap-ref-8 q len)))
                                (cond ((= c 34) (return))
                                      ((or (= c 92) (= c 10)) (fail))
                                      ((>= c 128) (setf ascii nil)))
                                (incf len)))
                        (setf q (sb-sys:sap+ q len))
                        (eol "\"}}")
                        (let ((str (if ascii
                                       (let ((s (make-string len :element-type 'character)))
                                         (dotimes (j len s)
                                           (setf (schar s j) (code-char (sb-sys:sap-ref-8 s0 j)))))
                                       (let ((o (sb-sys:sap- s0 ptr)))
                                         (sb-ext:octets-to-string buf :start o :end (+ o len)
                                                                      :external-format :utf-8)))))
                          (set-name id (mk-name (imp-name imp pre) str))))))
                   (110
                    (lit ",\"num\":{\"i\":")
                    (let ((k (long-num))) (lit ",\"pre\":")
                      (let ((pre (num))) (eol "}}")
                        (set-name id (mk-name (imp-name imp pre) k)))))
                   (t (fail)))))
              ((= (logand w #xffffffffffff) (lword #.(literal-word "{\"il\":" 0 6)))
               ;; {"il":I,"succ":X} / "param" / "max":[A,B] / "imax"
               (setf q (sb-sys:sap+ q 6))
               (let ((id (num)))
                 (case (sb-sys:sap-ref-8 q 2)
                   (115 (lit ",\"succ\":")
                        (let ((x (num))) (eol "}") (set-level id (mk-succ (imp-level imp x)))))
                   (112 (lit ",\"param\":")
                        (let ((x (num))) (eol "}") (set-level id (mk-param (imp-name imp x)))))
                   (109 (lit ",\"max\":[")
                        (let ((a (num))) (lit ",")
                          (let ((b (num))) (eol "]}")
                            (set-level id (mk-max-core (imp-level imp a) (imp-level imp b))))))
                   (105 (lit ",\"imax\":[")
                        (let ((a (num))) (lit ",")
                          (let ((b (num))) (eol "]}")
                            (set-level id (mk-imax-core (imp-level imp a) (imp-level imp b))))))
                   (t (fail)))))
              ;; Theorems and definitions: the plist JP-OBJECT would make
              ;; goes to IMPORT-DECL.  Other hints and safeties, and the
              ;; other declarations, take the generic reader.
              ((= w (lword #.(literal-word "{\"thm\":{" 0 8)))
               ;; {"thm":{"all":[..],"levelParams":[..],"name":N,"type":T,"value":V}}
               (lit "{\"thm\":{\"all\":[" 8)
               (let ((all (numlist))) (lit ",\"levelParams\":[")
                 (let ((lps (numlist))) (lit ",\"name\":")
                   (let ((nm (num))) (lit ",\"type\":")
                     (let ((ty (num))) (lit ",\"value\":")
                       (let ((v (num))) (eol "}}")
                         (push (import-decl imp :thm (list :all all :levelParams lps :name nm :type ty :value v))
                               (importer-decls imp))))))))
              ((= w (lword #.(literal-word "{\"def\":{" 0 8)))
               ;; {"def":{"all":[..],"hints":H,"levelParams":[..],"name":N,"safety":"safe","type":T,"value":V}}
               (lit "{\"def\":{\"all\":[" 8)
               (let ((all (numlist))) (lit ",\"hints\":")
                 (let ((h (case (sb-sys:sap-ref-8 q 1)
                            (34 (lit "{\"regular\":")
                                (let ((k (num))) (lit "}") (list :regular k)))
                            (97 (lit "\"abbrev\"") "abbrev")
                            (111 (lit "\"opaque\"") "opaque")
                            (t (fail)))))
                   (lit ",\"levelParams\":[")
                   (let ((lps (numlist))) (lit ",\"name\":")
                     (let ((nm (num))) (lit ",\"safety\":\"safe\",\"type\":")
                       (let ((ty (num))) (lit ",\"value\":")
                         (let ((v (num))) (eol "}}")
                           (push (import-decl imp :def (list :all all :hints h :levelParams lps :name nm
                                                             :safety "safe" :type ty :value v))
                                 (importer-decls imp)))))))))
              (t (fail))))
          (incf n))))))

;; The words LWORD assigned while FAST-LINES was compiled.
(macrolet ((literal-words () (coerce *literal-words* '(simple-array (unsigned-byte 64) (*)))))
  (setf **literal-words** (literal-words)))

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

(defun import-chunk (imp sc st p lim line)
  "Import the complete lines in the buffer of P up to LIM.  LINE counts the
lines before this chunk; return the count after it."
  (declare (fixnum lim line))
  (let ((buf (jparser-buf p)) (lines (list line)))
    (setf (jparser-pos p) 0 (jparser-end p) lim)
    (sb-sys:with-pinned-objects (buf)
      (handler-case
          (loop while (< (jparser-pos p) lim)
                do (multiple-value-bind (pos k) (fast-lines imp st buf (jparser-pos p) lim)
                     (declare (fixnum pos k))
                     (incf (the fixnum (car lines)) k)
                     (setf (jparser-pos p) pos)
                     (when (< pos lim)
                       (incf (the fixnum (car lines)))
                       (jp-skip-ws p)
                       (unless (= (jp-peek p) 10)
                         (or (scan-line imp p sc)
                             (import-line imp (jp-object p)))))))
        (kernel-error (e)
          ;; An error in FAST-LINES leaves its line's address in ST; the
          ;; lines it read before are counted from where it started.
          (let ((at (fast-state-line st)))
            (unless (= at 0)
              (setf (fast-state-line st) 0)
              (incf (the fixnum (car lines))
                    (count-lines-between buf (jparser-pos p)
                                         (- at (sb-sys:sap-int (sb-sys:vector-sap buf)))))))
          (error (type-of e) :message (format nil "line ~D: ~A" (car lines) (kernel-error-message e))))))
    (car lines)))

(defun load-ndjson (path)
  "Parse PATH, intern everything into the permanent tables, return the
list of top-level declarations (cinfos) in file order."
  (init-keys)
  (import-file path))

(defun import-file (path)
  ;; HAVE: bytes of a partial line kept at the front of BUF.
  (with-open-file (in path :element-type '(unsigned-byte 8))
    (let* ((imp (make-importer (+ 1024 (floor (the (unsigned-byte 50) (file-length in)) 50))))
           (sc (make-scanner))
           (st (make-fast-state))
           (buf (make-array (+ +chunk-size+ +buffer-padding+) :element-type '(unsigned-byte 8)))
           (p (make-jparser buf 0 0))
           (*intern-perm* t)
           (have 0) (line 0) (eof nil))
      (declare (fixnum have line))
      ;; Exports hold about one name per kilobyte: make room for them at
      ;; once instead of growing the intern table step by step.
      (name-table-reserve (floor (the (unsigned-byte 50) (file-length in)) 1024))
      (table-set (importer-names imp) 0 *anonymous* "name")
      (table-set (importer-levels imp) 0 *level-zero* "level")
      (loop
        (let* ((cap (- (length buf) +buffer-padding+))
               (end (read-sequence buf in :start have :end cap)))
          (when (< end cap) (setf eof t))
          (let ((lim (if eof end (last-newline buf have end))))
            (cond ((null lim)
                   ;; No line ends in the buffer: grow it and read on.
                   (let ((new (make-array (+ (* 2 cap) +buffer-padding+) :element-type '(unsigned-byte 8))))
                     (replace new buf :end2 end)
                     (setf buf new (jparser-buf p) new have end)))
                  (t
                   (let ((rest (subseq buf lim end)))
                     (fill buf 10 :start lim :end (+ lim +buffer-padding+))
                     (setf line (import-chunk imp sc st p lim line))
                     (when eof (return))
                     (replace buf rest)
                     (setf have (length rest))))))))
      (values (reverse (importer-decls imp)) imp))))


