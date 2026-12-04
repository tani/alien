(in-package #:clean)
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

(defun init-keys ()
  (fill *key-slot-bytes* nil)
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
  (declare (octets buf) (fixnum start end))
  (let ((out (make-array 16 :element-type '(unsigned-byte 8) :adjustable t :fill-pointer 0))
        (chars (make-array 16 :element-type 'character :adjustable t :fill-pointer 0))
        (i start))
    (declare (fixnum i))
    (flet ((flush ()
             (when (> (fill-pointer out) 0)
               (loop for c across (sb-ext:octets-to-string (coerce out 'octets) :external-format :utf-8)
                     do (vector-push-extend c chars))
               (setf (fill-pointer out) 0))))
      (loop while (< i end)
            do (let ((c (aref buf i)))
                 (if (/= c 92)
                     (progn (vector-push-extend c out) (incf i))
                     (let ((e (aref buf (1+ i))))
                       (flush)
                       (incf i 2)
                       (case (code-char e)
                         (#\n (vector-push-extend #\Newline chars))
                         (#\t (vector-push-extend #\Tab chars))
                         (#\r (vector-push-extend #\Return chars))
                         (#\b (vector-push-extend (code-char 8) chars))
                         (#\f (vector-push-extend (code-char 12) chars))
                         (#\u (let ((cp (parse-integer (map 'string #'code-char (subseq buf i (+ i 4))) :radix 16)))
                                (incf i 4)
                                (when (and (<= #xD800 cp #xDBFF) (< (+ i 1) end) (= (aref buf i) 92)
                                           (= (aref buf (1+ i)) (char-code #\u)))
                                  (let ((lo (parse-integer (map 'string #'code-char (subseq buf (+ i 2) (+ i 6))) :radix 16)))
                                    (when (<= #xDC00 lo #xDFFF)
                                      (setf cp (+ #x10000 (ash (- cp #xD800) 10) (- lo #xDC00)))
                                      (incf i 6))))
                                (vector-push-extend (code-char cp) chars)))
                         (t (vector-push-extend (code-char e) chars)))))))
      (flush))
    (coerce chars 'simple-string)))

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
(defstruct (itab (:constructor make-itab (&optional (size 1024) &aux (vec (make-array (the (unsigned-byte 41) size) :initial-element nil)))))
  (vec nil :type simple-vector)
  (count 0 :type fixnum))

(defstruct (importer (:copier nil) (:constructor make-importer (&optional (expr-size 1024))))
  (names (make-itab))
  (levels (make-itab))
  (exprs (make-itab (* 2 (the (unsigned-byte 40) expr-size))))   ; node and info word per id, see EXPR-SET
  (decls (make-array 1024 :adjustable t :fill-pointer 0)
         :type (and (vector t) (not simple-array))))

(declaim (inline itab-ensure table-set imp-name imp-level imp-expr))
(defun itab-ensure (tab k)
  "Make room for index K."
  (declare (fixnum k) (optimize (speed 3) (safety 0)))
  (let ((vec (itab-vec tab)))
    (when (>= k (length vec))
      (let ((new (make-array (max (* 2 (length vec)) (1+ k)) :initial-element nil)))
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
    (let ((vec (itab-vec tab)))
      (when (svref vec (* 2 id)) (kfail "duplicate expr id ~D" id))
      (setf (svref vec (* 2 id)) e
            (svref vec (1+ (* 2 id))) (expr-info e))
      (when (>= id (itab-count tab)) (setf (itab-count tab) (1+ id)))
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
      (t (vector-push-extend (import-decl imp k (second obj)) (importer-decls imp))))))

(defun imp-lparams (imp ids)
  (let ((ps (mapcar (lambda (i) (imp-name imp i)) ids)))
    (unless (= (length ps) (length (remove-duplicates ps)))
      (reject-declaration "duplicate universe parameters"))
    ps))

(defun new-cinfo (imp kind v &rest args)
  (let* ((n (imp-name imp (getf v :name)))
         (c (apply #'make-cinfo :kind kind :name n
                   :lparams (imp-lparams imp (getf v :levelParams))
                   :type (imp-expr imp (getf v :type))
                   args)))
    (when (name-decl n) (reject-declaration "duplicate declaration ~A" (name-to-string n)))
    (when (jbool (getf v :isUnsafe)) (reject-declaration "unsafe declaration ~A" (name-to-string n)))
    (setf (name-decl n) c)
    c))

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
;;; order, no blanks, plain strings, ids below 10^9) are matched byte by byte
;;; against fixed patterns.  A line that deviates in any way returns NIL and
;;; is read by SCAN-LINE or the generic reader instead.

(declaim (inline eight-digit-value))
(defun eight-digit-value (word)
  "Decode eight ASCII digits in a little-endian word. Leading zero bytes are allowed."
  (declare (type (unsigned-byte 64) word))
  (let* ((digits (logand word #x0f0f0f0f0f0f0f0f))
         (pairs (logand (+ (* digits 10) (ash digits -8)) #x00ff00ff00ff00ff))
         (quads (logand (+ (* pairs 100) (ash pairs -16)) #x0000ffff0000ffff)))
    (+ (* (ldb (byte 16 0) quads) 10000) (ash quads -32))))

(declaim (inline word-digits))
(defun word-digits (word)
  "EIGHT-DIGIT-VALUE by three multiplications, each folding adjacent groups
(digits, pairs, quads) in modular word arithmetic."
  (declare (type (unsigned-byte 64) word))
  (let* ((d (ash (logand (* (logand word #x0f0f0f0f0f0f0f0f) 2561) #xffffffffffffffff) -8))
         (d (ash (logand (* (logand d #x00ff00ff00ff00ff) 6553601) #xffffffffffffffff) -16)))
    (ash (logand (* (logand d #x0000ffff0000ffff) 42949672960001) #xffffffffffffffff) -32)))

(declaim (inline fast-line))
(defun fast-line (imp buf start)
  "Import the line at START if it has a canonical shape; return the position
of its terminating newline, or NIL.  Reads stop at the line's newline (every
literal and scanned character differs from it) or within the padding."
  (declare (type octets buf) (fixnum start)
           (optimize (speed 3) (safety 0) (debug 0)))
  (let ((i start) (ptr (sb-sys:vector-sap buf)))
    (declare (fixnum i))
    (macrolet ((fail () `(return-from fast-line nil))
               (lit (str)
                 (let ((parts '()) (offset 0))
                   (dolist (width '(8 4 2 1))
                     (loop while (<= (+ offset width) (length str))
                           do (let* ((reader (ecase width (8 'sb-sys:sap-ref-64) (4 'sb-sys:sap-ref-32)
                                                         (2 'sb-sys:sap-ref-16) (1 'sb-sys:sap-ref-8)))
                                     (bits (loop for j below width sum
                                                 (ash (char-code (char str (+ offset j)))
                                                      (* 8 #+little-endian j #-little-endian (- width j 1))))))
                                (push `(= (,reader ptr (+ i ,offset)) ,bits) parts)
                                (incf offset width))))
                   `(if (and ,@(nreverse parts)) (incf i ,(length str)) (fail))))
               (num ()
                 #+little-endian
                 `(let* ((word (sb-sys:sap-ref-64 ptr i))
                         (bad (logand #x8080808080808080
                                      (logior (- word #x3030303030303030)
                                              (+ word #x4646464646464646))))
                         (n (if (zerop bad) 8 (ash (1- (integer-length (logand bad (- bad)))) -3))))
                    (declare (type (integer 0 8) n))
                    (when (zerop n) (fail))
                    (let ((v (eight-digit-value (ldb (byte 64 0) (ash word (* 8 (- 8 n)))))))
                      (incf i n)
                      (when (and (= n 8) (<= 48 (aref buf i) 57))
                        (setf v (+ (* v 10) (- (aref buf i) 48)))
                        (incf i)
                        (when (<= 48 (aref buf i) 57) (fail)))
                      v))
                 #-little-endian
                 `(let ((v 0) (s i))
                    (declare (type (unsigned-byte 40) v) (fixnum s))
                    (loop while (<= 48 (aref buf i) 57)
                          do (when (= (- i s) 9) (fail))
                             (setf v (+ (* v 10) (- (aref buf i) 48)))
                             (incf i))
                    (when (= i s) (fail))
                    v))
               (bi ()
                 `(case (aref buf i)
                    (100 (lit "default\"") :default)
                    (105 (if (= (aref buf (1+ i)) 109)
                             (progn (lit "implicit\"") :implicit)
                             (progn (lit "instImplicit\"") :inst-implicit)))
                    (115 (lit "strictImplicit\"") :strict-implicit)
                    (t (fail))))
               (eol () `(if (= (aref buf i) 10) i (fail)))
               ;; The same on a pointer Q, at constant offsets from it.
               (slit (str)
                 (let ((parts '()) (offset 0))
                   (dolist (width '(8 4 2 1))
                     (loop while (<= (+ offset width) (length str))
                           do (let* ((reader (ecase width (8 'sb-sys:sap-ref-64) (4 'sb-sys:sap-ref-32)
                                                         (2 'sb-sys:sap-ref-16) (1 'sb-sys:sap-ref-8)))
                                     (bits (loop for j below width sum
                                                 (ash (char-code (char str (+ offset j)))
                                                      (* 8 #+little-endian j #-little-endian (- width j 1))))))
                                (push `(= (,reader q ,offset) ,bits) parts)
                                (incf offset width))))
                   `(if (and ,@(nreverse parts)) (setf q (sb-sys:sap+ q ,(length str))) (fail))))
               (snum ()
                 #+little-endian
                 `(let* ((w (sb-sys:sap-ref-64 q 0))
                         (bad (logand #x8080808080808080
                                      (logior (logand (- w #x3030303030303030) #xffffffffffffffff)
                                              (logand (+ w #x4646464646464646) #xffffffffffffffff)))))
                    (declare (type (unsigned-byte 64) w bad))
                    (if (zerop bad)
                        (let ((v (word-digits w)) (c (sb-sys:sap-ref-8 q 8)))
                          (if (<= 48 c 57)
                              (progn (when (<= 48 (sb-sys:sap-ref-8 q 9) 57) (fail))
                                     (setf q (sb-sys:sap+ q 9))
                                     (+ (* v 10) (- c 48)))
                              (progn (setf q (sb-sys:sap+ q 8)) v)))
                        (let ((n (ash (1- (integer-length (logand bad (logand (- bad) #xffffffffffffffff)))) -3)))
                          (declare (type (integer 0 7) n))
                          (when (zerop n) (fail))
                          (setf q (sb-sys:sap+ q n))
                          (word-digits (logand (ash w (* 8 (- 8 n))) #xffffffffffffffff)))))
                 #-little-endian
                 `(let ((v 0) (n 0))
                    (declare (type (unsigned-byte 40) v) (fixnum n))
                    (loop while (<= 48 (sb-sys:sap-ref-8 q n) 57)
                          do (when (= n 9) (fail))
                             (setf v (+ (* v 10) (- (sb-sys:sap-ref-8 q n) 48)))
                             (incf n))
                    (when (= n 0) (fail))
                    (setf q (sb-sys:sap+ q n))
                    v))
               (set-expr (id val) `(expr-set imp ,id ,val)))
      (case (aref buf (+ i 2))
        (97                                ; {"app":{"arg":A,"fn":F},"ie":I}
         ;; Most lines: read through a pointer, and store a node whose id
         ;; is the next one without the general checks.
         (let ((q (sb-sys:sap+ ptr i)))
           (declare (type sb-sys:system-area-pointer q))
           (slit "{\"app\":{\"arg\":")
           (let ((a (snum))) (slit ",\"fn\":")
             (let ((f (snum))) (slit "},\"ie\":")
               (let ((id (snum)))
                 (declare (type (unsigned-byte 40) a f id))
                 (unless (= (sb-sys:sap-ref-16 q 0) #.(+ 125 (* 10 256))) (fail)) ; "}\n"
                 (setf i (1+ (the fixnum (sb-sys:sap- q ptr))))
                 (let* ((tab (importer-exprs imp)) (vec (itab-vec tab)) (count (itab-count tab)))
                   (declare (fixnum count))
                   (if (and (= id count) (< (1+ (* 2 id)) (length vec)) (< a count) (< f count))
                       (let ((f* (svref vec (* 2 f))) (a* (svref vec (* 2 a))))
                         (unless (and f* a*) (kfail "undefined expr id ~D" (if f* a f)))
                         (let ((e (raw-app f* (the (unsigned-byte 62) (svref vec (1+ (* 2 f))))
                                           a* (the (unsigned-byte 62) (svref vec (1+ (* 2 a)))))))
                           (setf (svref vec (* 2 id)) e
                                 (svref vec (1+ (* 2 id))) (expr-info e)
                                 (itab-count tab) (1+ id))))
                       (with-exprs imp ((f* fi f) (a* ai a)) (set-expr id (raw-app f* fi a* ai)))))
                 i)))))
        (102                               ; {"forallE":{"binderInfo":"..","body":B,"name":N,"type":T},"ie":I}
         (lit "{\"forallE\":{\"binderInfo\":\"")
         (let ((b (bi))) (lit ",\"body\":")
           (let ((body (num))) (lit ",\"name\":")
             (let ((n (num))) (lit ",\"type\":")
               (let ((ty (num))) (lit "},\"ie\":")
                 (let ((id (num))) (lit "}") (eol)
                   (with-exprs imp ((d di ty) (bd bdi body))
                     (set-expr id (raw-pi d di bd bdi (imp-name imp n) b)))))))))
        (99                                ; {"const":{"name":N,"us":[..]},"ie":I}
         (lit "{\"const\":{\"name\":")
         (let ((n (num)) (us '())) (lit ",\"us\":[")
           (unless (= (aref buf i) 93)
             (loop (push (imp-level imp (num)) us)
                   (if (= (aref buf i) 44) (incf i) (return))))
           (lit "]},\"ie\":")
           (let ((id (num))) (lit "}") (eol)
             (set-expr id (mk-const (imp-name imp n) (nreverse us))))))
        (98                                ; {"bvar":K,"ie":I}
         (lit "{\"bvar\":")
         (let ((k (num))) (lit ",\"ie\":")
           (let ((id (num))) (lit "}") (eol)
             (set-expr id (mk-bvar k)))))
        (105
         (case (aref buf (+ i 3))
           (101                            ; {"ie":I,...}
            (lit "{\"ie\":")
            (let ((id (num)))
              (case (aref buf (+ i 3))
                (97                        ; ,"lam":{"binderInfo":"..","body":B,"name":N,"type":T}}
                 (lit ",\"lam\":{\"binderInfo\":\"")
                 (let ((b (bi))) (lit ",\"body\":")
                   (let ((body (num))) (lit ",\"name\":")
                     (let ((n (num))) (lit ",\"type\":")
                       (let ((ty (num))) (lit "}}") (eol)
                         (with-exprs imp ((d di ty) (bd bdi body))
                           (set-expr id (raw-lam d di bd bdi (imp-name imp n) b))))))))
                (111                       ; ,"sort":L}
                 (lit ",\"sort\":")
                 (let ((l (num))) (lit "}") (eol)
                   (set-expr id (mk-sort (imp-level imp l)))))
                (114                       ; ,"proj":{"idx":K,"struct":S,"typeName":T}}
                 (lit ",\"proj\":{\"idx\":")
                 (let ((k (num))) (lit ",\"struct\":")
                   (let ((st (num))) (lit ",\"typeName\":")
                     (let ((tn (num))) (lit "}}") (eol)
                       (with-exprs imp ((s si st)) (set-expr id (raw-proj (imp-name imp tn) k s si)))))))
                (101                       ; ,"letE":{"body":B,"name":N,"nondep":..,"type":T,"value":V}}
                 (lit ",\"letE\":{\"body\":")
                 (let ((body (num))) (lit ",\"name\":")
                   (let ((n (num))) (lit ",\"nondep\":")
                     (if (= (aref buf i) 116) (lit "true") (lit "false"))
                     (lit ",\"type\":")
                     (let ((ty (num))) (lit ",\"value\":")
                       (let ((v (num))) (lit "}}") (eol)
                         (with-exprs imp ((ty* ti ty) (v* vi v) (bd bdi body))
                           (set-expr id (raw-let ty* ti v* vi bd bdi (imp-name imp n)))))))))
                (t (fail)))))
           (110                            ; {"in":I,"str":{..}} / {"in":I,"num":{..}}
            (lit "{\"in\":")
            (let ((id (num)))
              (case (aref buf (+ i 2))
                (115                       ; ,"str":{"pre":P,"str":"S"}}
                 (lit ",\"str\":{\"pre\":")
                 (let ((pre (num))) (lit ",\"str\":\"")
                   (let ((s0 i) (ascii t))
                     (declare (fixnum s0))
                     (loop (let ((c (aref buf i)))
                             (cond ((= c 34) (return))
                                   ((or (= c 92) (= c 10)) (fail))
                                   ((>= c 128) (setf ascii nil)))
                             (incf i)))
                     (let ((str (if ascii
                                    (let ((s (make-string (- i s0) :element-type 'character)))
                                      (loop for j from s0 below i for k from 0
                                            do (setf (schar s k) (code-char (aref buf j))))
                                      s)
                                    (sb-ext:octets-to-string buf :start s0 :end i :external-format :utf-8))))
                       (lit "\"}}") (eol)
                       (table-set (importer-names imp) id (mk-name (imp-name imp pre) str) "name")))))
                (110                       ; ,"num":{"i":K,"pre":P}}
                 (lit ",\"num\":{\"i\":")
                 (let ((k (num))) (lit ",\"pre\":")
                   (let ((pre (num))) (lit "}}") (eol)
                     (table-set (importer-names imp) id (mk-name (imp-name imp pre) k) "name"))))
                (t (fail)))))
           (108                            ; {"il":I,"succ":X} / "param" / "max":[A,B] / "imax"
            (lit "{\"il\":")
            (let ((id (num)))
              (table-set (importer-levels imp) id
                         (case (aref buf (+ i 2))
                           (115 (lit ",\"succ\":")
                                (let ((x (num))) (lit "}") (eol) (mk-succ (imp-level imp x))))
                           (112 (lit ",\"param\":")
                                (let ((x (num))) (lit "}") (eol) (mk-param (imp-name imp x))))
                           (109 (lit ",\"max\":[")
                                (let ((a (num))) (lit ",")
                                  (let ((b (num))) (lit "]}") (eol)
                                    (mk-max-core (imp-level imp a) (imp-level imp b)))))
                           (105 (lit ",\"imax\":[")
                                (let ((a (num))) (lit ",")
                                  (let ((b (num))) (lit "]}") (eol)
                                    (mk-imax-core (imp-level imp a) (imp-level imp b)))))
                           (t (fail)))
                         "level")))
           (t (fail))))
        (t (fail)))
      i)))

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

(defun fast-lines (imp buf pos lim lines)
  "Import the lines from POS while FAST-LINE reads them; return the position
of the first line it does not (or LIM).  LINES (a cons) counts the lines,
also when an error leaves."
  (declare (type octets buf) (fixnum pos lim) (cons lines)
           (optimize (speed 3) (safety 0) (debug 0)))
  (let ((n 0))
    (declare (fixnum n))
    (unwind-protect
         (loop (cond ((>= pos lim) (return pos))
                     ((= (aref buf pos) 10) (incf pos))
                     (t (incf n)
                        (let ((end (fast-line imp buf pos)))
                          (if end
                              (setf pos (1+ (the fixnum end)))
                              (progn (decf n) (return pos)))))))
      (setf (car lines) (+ (the fixnum (car lines)) n)))))

(defun import-chunk (imp sc p lim line)
  "Import the complete lines in the buffer of P up to LIM.  LINE counts the
lines before this chunk; return the count after it."
  (declare (fixnum lim line))
  (let ((buf (jparser-buf p)) (lines (list line)))
    (setf (jparser-pos p) 0 (jparser-end p) lim)
    (sb-sys:with-pinned-objects (buf)
      (handler-case
          (loop while (< (jparser-pos p) lim)
                do (let ((pos (fast-lines imp buf (jparser-pos p) lim lines)))
                     (declare (fixnum pos))
                     (setf (jparser-pos p) pos)
                     (when (< pos lim)
                       (incf (the fixnum (car lines)))
                       (jp-skip-ws p)
                       (unless (= (jp-peek p) 10)
                         (or (scan-line imp p sc)
                             (import-line imp (jp-object p)))))))
        (kernel-error (e)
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
           (buf (make-array (+ +chunk-size+ +buffer-padding+) :element-type '(unsigned-byte 8)))
           (p (make-jparser buf 0 0))
           (*intern-perm* t)
           (have 0) (line 0) (eof nil))
      (declare (fixnum have line))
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
                     (setf line (import-chunk imp sc p lim line))
                     (when eof (return))
                     (replace buf rest)
                     (setf have (length rest))))))))
      (values (coerce (importer-decls imp) 'list) imp))))


