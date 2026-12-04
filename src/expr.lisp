(in-package #:clean)
(declaim (optimize (speed 3)
                   (safety 0)
                   (debug 0)
                   (space 0)
                   (compilation-speed 0))) ; see package.lisp

;;; Expressions. All non-fvar nodes are hash-consed into one of two tables:
;;; the permanent table (imported terms) and a per-declaration scratch table
;;; that is reset after each declaration is checked. Within one declaration,
;;; structurally equal terms are EQ. Binder names / binder info are carried
;;; for printing only and are ignored by hashing and equality.

(defconstant +has-fvar+ 1)
(defconstant +has-lparam+ 2)
(defconstant +has-free-fvar+ 4)
(defconstant +temp+ 8)           ; node (or a descendant) lives in the scratch table / is an fvar  ; an fvar that is not a let with a closed value

;;; Every node keeps its hash (32 bits), its loose bound variable range (24
;;; bits; Lean itself limits it to 20), its flags (4 bits) and, for binders,
;;; the binder info (2 bits) in one fixnum, so an application takes 48 bytes.

(defconstant +bvr-limit+ (ash 1 24))

(defmacro pack-info (hash bvr flags &optional (bi 0))
  `(logior (ash (logand ,hash #xFFFFFFFF) 30) (ash ,bvr 6) (ash ,bi 4) ,flags))

;; The importer and the hash-consing constructors inline these.
(declaim (sb-ext:maybe-inline %mk-app %mk-lam %mk-pi %mk-let %mk-proj))

(defstruct (expr (:constructor nil) (:copier nil))
  (info 0 :type (unsigned-byte 62))
  checked-type)                     ; (checking scope . inferred type)

(defmacro info-hash (info) `(ldb (byte 32 30) ,info))
(defmacro info-bvr (info) `(ldb (byte 24 6) ,info))
(defmacro info-flags (info) `(ldb (byte 4 0) ,info))

(declaim (inline expr-hash expr-bvr expr-flags))
(defun expr-hash (e) (info-hash (expr-info e)))
(defun expr-bvr (e) (info-bvr (expr-info e)))
(defun expr-flags (e) (info-flags (expr-info e)))

(defstruct (bvar (:include expr) (:constructor %mk-bvar (info idx)) (:copier nil))
  (idx 0 :type fixnum))
(defstruct (sort (:include expr) (:constructor %mk-sort (info level)) (:copier nil))
  (level nil :type level))
(defstruct (const (:include expr) (:constructor %mk-const (info name levels)) (:copier nil))
  (name nil :type name)
  (levels nil :type list))
(defstruct (app (:include expr) (:constructor %mk-app (info fn arg)) (:copier nil))
  (fn nil :type expr)
  (arg nil :type expr))
(defstruct (binder (:include expr) (:constructor nil) (:copier nil))
  (dom nil :type expr)
  (body nil :type expr)
  (bname nil))
(defstruct (lam (:include binder) (:constructor %mk-lam (info dom body bname))
                (:copier nil)))
(defstruct (pi (:include binder) (:constructor %mk-pi (info dom body bname))
               (:copier nil)))

(declaim (inline binder-bi bi-code))
(defun binder-bi (e)
  (svref #(:default :implicit :strict-implicit :inst-implicit) (ldb (byte 2 4) (expr-info e))))
(defun bi-code (bi)
  (case bi (:default 0) (:implicit 1) (:strict-implicit 2) (:inst-implicit 3) (t 0)))

(defstruct (let-e (:include expr) (:constructor %mk-let (info type val body bname)) (:copier nil))
  (type nil :type expr)
  (val nil :type expr)
  (body nil :type expr)
  (bname nil))
;; VAL is a natural number, possibly a bignum; the slot comparisons that
;; DEFSTRUCT generates are generic.
(generic-arithmetic
  (defstruct (natlit (:include expr) (:constructor %mk-natlit (info val)) (:copier nil))
    (val 0 :type unsigned-byte)))
(defstruct (strlit (:include expr) (:constructor %mk-strlit (info val)) (:copier nil))
  (val "" :type (simple-array character (*))))
(defstruct (proj (:include expr) (:constructor %mk-proj (info sname idx struct)) (:copier nil))
  (sname nil :type name)
  (idx 0 :type fixnum)
  (struct nil :type expr))
(defstruct (fvar (:include expr) (:constructor %mk-fvar (info id type value bname)) (:copier nil))
  (id 0 :type fixnum)
  (type nil)
  (value nil)
  (bname nil))

(declaim (inline has-fvar-p has-lparam-p has-loose-bvars-p has-free-fvar-p))
(defun has-free-fvar-p (e) (logtest (expr-flags e) +has-free-fvar+))
(defun has-fvar-p (e) (logtest (expr-flags e) +has-fvar+))
(defun has-lparam-p (e) (logtest (expr-flags e) +has-lparam+))
(defun has-loose-bvars-p (e) (/= 0 (expr-bvr e)))

;;; ------------------------------------------------------------------
;;; Hash-consing tables (open addressing, linear probing)

(deftype hvec () '(simple-array fixnum (*)))
(deftype hash-words () '(simple-array (signed-byte 32) (*)))

(defstruct (htab (:constructor %make-htab (vec hashes log)))
  (vec nil :type simple-vector)
  (hashes nil :type hash-words)               ; parallel hash array, -1 = empty
  (log nil :type (or null hvec))        ; slots in use, so the table can be cleared cheaply
  (count 0 :type fixnum))

(defun make-htab (&optional (size 1024) logged)
  (declare (type (integer 2 #.(ash most-positive-fixnum -8)) size))
  (%make-htab (make-array size :initial-element nil)
              (make-array size :element-type '(signed-byte 32) :initial-element -1)
              (and logged (make-array (+ 2 (ash size -1)) :element-type 'fixnum))))

;; Workers share the imported index and add entries to their own permanent table.
(defvar *input-tab* nil)
(declaim (type (or null htab) *input-tab*) (sb-ext:always-bound *input-tab*))
(defvar *perm-tab* (make-htab (expt 2 16)))
(defvar *temp-tab* (make-htab 4096 t))
(defvar *intern-perm* t "When true, new nodes go into the permanent table.")
;;; Always bound (each worker thread rebinds them), so reads skip the
;;; unbound-variable check.
(declaim (type htab *perm-tab* *temp-tab*)
         (sb-ext:always-bound *perm-tab* *temp-tab* *intern-perm*))

(defun htab-grow (tab)
  (let* ((old (htab-vec tab))
         (oldh (htab-hashes tab))
         (n (* 2 (length old)))
         (new (make-array n :initial-element nil))
         (newh (make-array n :element-type '(signed-byte 32) :initial-element -1))
         (mask (1- n)))
    (declare (simple-vector old new) (hash-words oldh newh) (fixnum n mask))
    (loop for i fixnum below (length old)
          for x = (svref old i)
          when x do (let* ((h (aref oldh i)) (j (logand h mask)))
                      (declare (fixnum j h))
                      (loop while (svref new j) do (setf j (logand (1+ j) mask)))
                      (setf (svref new j) x (aref newh j) h)))
    (when (htab-log tab)
      (let ((log (make-array (+ 2 (ash n -1)) :element-type 'fixnum)) (k 0))
        (declare (fixnum k))
        (dotimes (j n) (when (svref new j) (setf (aref log k) j) (incf k)))
        (setf (htab-log tab) log)))
    (setf (htab-vec tab) new (htab-hashes tab) newh)))

(defvar *recent-applications* nil)
(declaim (type (or null simple-vector) *recent-applications*))

(defun reset-temp-tab ()
  "Empty the scratch table: clear the logged slots, or shrink the table
after an unusually large declaration."
  (let* ((tab *temp-tab*) (n (htab-count tab)) (size (length (htab-vec tab))))
    (declare (type (unsigned-byte 40) n) (fixnum size))
    (when (and *recent-applications* (plusp n))
      (fill *recent-applications* nil))
    (cond ((= n 0))
          ((and (> size 65536) (< (* 64 n) size))
           (setf *temp-tab* (make-htab (max 4096 (ash 1 (integer-length (* 4 n)))) t)))
          (t (let ((vec (htab-vec tab)) (hs (htab-hashes tab)) (log (htab-log tab)))
               (declare (simple-vector vec) (hash-words hs) (hvec log))
               (dotimes (j n)
                 (let ((i (aref log j)))
                   (setf (svref vec i) nil (aref hs i) -1)))
               (setf (htab-count tab) 0))))))

(defmacro probe-tab (tab h (x) test)
  "Search TAB for an entry with hash H satisfying TEST (with X bound)."
  (let ((vec (gensym)) (hs (gensym)) (mask (gensym)) (i (gensym)) (eh (gensym)))
    `(let* ((,vec (htab-vec ,tab)) (,hs (htab-hashes ,tab))
            (,mask (1- (length ,vec))) (,i (logand ,h ,mask #x7fffffff)))
       ;; I stays below the power-of-two table length, which HS shares.
       (declare (fixnum ,i ,mask) (simple-vector ,vec) (hash-words ,hs)
                (optimize (speed 3) (safety 0)))
       (loop (let ((,eh (aref ,hs ,i)))
               (declare (fixnum ,eh))
               (cond ((= ,eh -1) (return nil))
                     ((= ,eh (logand ,h #x7fffffff))
                      (let ((,x (svref ,vec ,i)))
                        (when ,test (return ,x))))))
             (setf ,i (logand (1+ ,i) ,mask))))))

(defmacro truly-the (type x) `(sb-ext:truly-the ,type ,x))

(defmacro probe-or-insert-tab (tab h (x) test make)
  "Search TAB for an entry with hash H satisfying TEST (with X bound); when
there is none, put MAKE's value in the empty slot the search ended at."
  (let ((tb (gensym)) (vec (gensym)) (hs (gensym)) (mask (gensym)) (i (gensym)) (eh (gensym)) (new (gensym)))
    `(let ((,tb ,tab))
       (when (> (htab-count ,tb) (ash (length (htab-vec ,tb)) -1)) (htab-grow ,tb))
       (let* ((,vec (htab-vec ,tb)) (,hs (htab-hashes ,tb))
              (,mask (1- (length ,vec))) (,i (logand ,h ,mask #x7fffffff)))
         (declare (fixnum ,i ,mask) (simple-vector ,vec) (hash-words ,hs)
                  (optimize (speed 3) (safety 0)))
         (loop (let ((,eh (aref ,hs ,i)))
                 (declare (fixnum ,eh))
                 (cond ((= ,eh -1)
                        (let ((,new ,make))
                          (setf (svref ,vec ,i) ,new (aref ,hs ,i) (logand ,h #x7fffffff))
                          (let ((log (htab-log ,tb)))
                            (when log (setf (aref log (htab-count ,tb)) ,i)))
                          (incf (htab-count ,tb))
                          (return ,new)))
                       ((= ,eh (logand ,h #x7fffffff))
                        (let ((,x (svref ,vec ,i)))
                          (when ,test (return ,x))))))
               (setf ,i (logand (1+ ,i) ,mask)))))))

(defmacro hashcons (hashform type (x) test make &optional (child-flags 0) (input t))
  "MAKE is evaluated with X bound to the hash and FL bound to the node flags
(child flags, plus +temp+ when the node goes to the scratch table).
INPUT is false for compound nodes: the importer does not index those, so
the shared input table rarely holds one and probing it only misses."
  (let ((h (gensym)) (cf (gensym)))
    `(let ((,h (logand ,hashform #xFFFFFFFF)) (,cf ,child-flags))
       (declare (type (and fixnum unsigned-byte) ,h) (type fixnum ,cf))
       (flet ((test (,x) (and (typep ,x ',type) (let ((,x (truly-the ,type ,x))) ,test)))
              (make (fl) (declare (type fixnum fl))
                (let ((,x ,h))
                  (declare (ignorable ,x) (inline %mk-app %mk-lam %mk-pi %mk-let %mk-proj))
                  ,make)))
         (declare (inline test make))
         (or (and ,input *input-tab* (not (logtest ,cf +temp+))
                  (probe-tab *input-tab* ,h (,x) (test ,x)))
             (if *intern-perm*
                 (probe-or-insert-tab *perm-tab* ,h (,x) (test ,x) (make ,cf))
                 (or (and (not (logtest ,cf +temp+))
                          (probe-tab *perm-tab* ,h (,x) (test ,x)))
                     (probe-or-insert-tab *temp-tab* ,h (,x) (test ,x) (make (logior ,cf +temp+))))))))))

;;; Hashes and loose bound variable ranges of compound nodes, from those of
;;; their children; shared with the importer, which builds these nodes
;;; without indexing them.
;; Fold two 32-bit child hashes into one word. The high half of the
;; product feeds the low bits used by the power-of-two probe tables.
(declaim (inline app-hash))
(defun app-hash (hf ha)
  (declare (type (unsigned-byte 32) hf ha))
  (let ((word (logand (+ (* hf #x9e3779b1) (* ha #x85ebca77) 9)
                      #xffffffffffffffff)))
    (ldb (byte 32 0) (logxor word (ash word -32)))))
(defmacro lam-hash (hdom hbody) `(mix (mix 15 ,hdom) ,hbody))
(defmacro pi-hash (hdom hbody) `(mix (mix 17 ,hdom) ,hbody))
(defmacro let-hash (htype hval hbody) `(mix (mix (mix 19 ,htype) ,hval) ,hbody))
(defmacro proj-hash (sname idx hstruct) `(mix (mix (mix 25 (name-hash ,sname)) ,idx) ,hstruct))
(defmacro binder-bvr (rdom rbody)
  `(max ,rdom (let ((b ,rbody)) (if (> b 0) (1- b) 0))))

;;; ------------------------------------------------------------------
;;; Constructors

;;; The constructors take the children's info words (hash, bound variable
;;; range, flags). The importer reads these from its expression table.

(defmacro raw-node (make hash bvr flags &optional (bi 0))
  `(locally (declare (optimize (speed 3) (safety 0)))
     (,make (pack-info ,hash ,bvr ,flags ,bi))))

;;; Supports.  When **IMPORT-SUPPORTS** is set (by clean-nbe, whose
;;; inductive checker then keeps its types in tables), the importer stores
;;; in CHECKED-TYPE the mask of the loose bound variables of each term whose
;;; range is at most +SUPPORT-BITS+ (bit I for variable I), when its
;;; children's masks are known.  Other terms are left for clean-nbe to
;;; compute when it first needs them.

(sb-ext:defglobal **import-supports** nil)
(defconstant +support-bits+ 60)

(defmacro child-support (child info &optional (shift 0))
  "The mask of CHILD shifted right by SHIFT (under a binder), or NIL."
  `(if (= 0 (info-bvr ,info))
       0
       (let ((s (expr-checked-type ,child)))
         (and (typep s 'fixnum) (ash (the (and fixnum unsigned-byte) s) ,(- shift))))))

(defmacro with-support ((node bvr) &rest children)
  "NODE, with its support stored when each child's mask (CHILD INFO [SHIFT])
is known.  The mask is computed before NODE is made, so that fewer values
stay live across its allocation."
  (let ((e (gensym)) (b (gensym)) (s (gensym)) (ms (loop repeat (length children) collect (gensym))))
    `(let* ((,s (when **import-supports**
                  (let ((,b ,bvr))
                    (when (<= 1 ,b +support-bits+)
                      (let ,(loop for m in ms for c in children collect `(,m (child-support ,@c)))
                        (when (and ,@ms)
                          (logior ,@(loop for m in ms collect `(the (and fixnum unsigned-byte) ,m)))))))))
            (,e ,node))
       (when ,s (setf (expr-checked-type ,e) (the (and fixnum unsigned-byte) ,s)))
       ,e)))

(declaim (inline raw-app raw-lam raw-pi))
(defun raw-app (f fi a ai)
  (declare (type expr f a) (type (unsigned-byte 62) fi ai) (inline %mk-app))
  (let ((bvr (max (info-bvr fi) (info-bvr ai))))
    (with-support ((raw-node (lambda (info) (%mk-app info f a))
                             (app-hash (info-hash fi) (info-hash ai)) bvr
                             (logior (info-flags fi) (info-flags ai)))
                   bvr)
      (f fi) (a ai))))

(defun raw-lam (dom di body bi* bname bi)
  (declare (type expr dom body) (type (unsigned-byte 62) di bi*) (inline %mk-lam))
  (let ((bvr (binder-bvr (info-bvr di) (info-bvr bi*))))
    (with-support ((raw-node (lambda (info) (%mk-lam info dom body bname))
                             (lam-hash (info-hash di) (info-hash bi*)) bvr
                             (logior (info-flags di) (info-flags bi*)) (bi-code bi))
                   bvr)
      (dom di) (body bi* 1))))

(defun raw-pi (dom di body bi* bname bi)
  (declare (type expr dom body) (type (unsigned-byte 62) di bi*) (inline %mk-pi))
  (let ((bvr (binder-bvr (info-bvr di) (info-bvr bi*))))
    (with-support ((raw-node (lambda (info) (%mk-pi info dom body bname))
                             (pi-hash (info-hash di) (info-hash bi*)) bvr
                             (logior (info-flags di) (info-flags bi*)) (bi-code bi))
                   bvr)
      (dom di) (body bi* 1))))

(defun mk-bvar (i)
  (declare (fixnum i))
  (unless (< -1 i (1- +bvr-limit+)) (kfail "bound variable index ~D out of range" i))
  (let ((i i))
    (declare (type (integer 0 (#.(1- +bvr-limit+))) i))
   (hashcons (mix 3 i) bvar (x) (= (bvar-idx x) i)
            (let ((v (%mk-bvar (pack-info x (1+ i) fl) i)))
              (when (and **import-supports** (< i +support-bits+))
                (setf (expr-checked-type v) (ash 1 i)))
              v))))

(defun levels-hash (ls)
  (let ((h 29))
    (dolist (l ls h) (setf h (mix h (level-hash l))))))

(defun mk-sort (l)
  (hashcons (mix 5 (level-hash l)) sort (x) (eq (sort-level x) l)
            (%mk-sort (pack-info x 0 fl) l)
            (if (level-has-param l) +has-lparam+ 0)))

;; Constants have tables of their own: the imported ones, and those a worker
;; makes (universe instances), which stay far smaller than the tables of
;; compound nodes and so mostly in cache.
(defvar *const-tab* (make-htab 1024))
(defvar *const-input-tab* nil)
(declaim (type htab *const-tab*) (type (or null htab) *const-input-tab*)
         (sb-ext:always-bound *const-tab* *const-input-tab*))

(defun mk-const (n ls)
  "Constants are leaves; they always go to the permanent table, so they can
key caches that outlive a declaration."
  (let ((h (logand (mix (mix 7 (name-hash n)) (levels-hash ls)) #xFFFFFFFF)))
    (declare (type (unsigned-byte 32) h))
    (flet ((test (x)
             (let ((x (truly-the const x)))
               (and (eq (const-name x) n)
                    (let ((a (const-levels x)) (b ls))
                      (loop (cond ((null a) (return (null b)))
                                  ((null b) (return nil))
                                  ((not (eq (pop a) (pop b))) (return nil)))))))))
      (declare (inline test))
      (or (let ((in *const-input-tab*)) (and in (probe-tab in h (x) (test x))))
          (probe-or-insert-tab *const-tab* h (x) (test x)
                               (%mk-const (pack-info h 0 (if (some #'level-has-param ls) +has-lparam+ 0))
                                          n ls))))))

(defun intern-app (f a hash)
  (declare (type expr f a) (type (unsigned-byte 32) hash))
  (hashcons hash app (x)
            (and (eq (app-fn x) f) (eq (app-arg x) a))
            (%mk-app (pack-info x (max (expr-bvr f) (expr-bvr a)) fl) f a)
            (logior (expr-flags f) (expr-flags a)) nil))

;; Most applications built while checking were built moments before (the
;; same subterm instantiated again), so the recent table answers about 70% of
;; calls.  That path is inlined into the callers.
(declaim (inline mk-app))
(defun mk-app (f a)
  (declare (type expr f a))
  (let ((hash (app-hash (expr-hash f) (expr-hash a)))
        (tab (and (not *intern-perm*) *recent-applications*)))
    (if tab
        (let* ((i (logand hash 4095)) (app (svref tab i)))
          (if (and app (eq (app-fn (truly-the app app)) f) (eq (app-arg (truly-the app app)) a))
              app
              (setf (svref tab i) (intern-app f a hash))))
        (intern-app f a hash))))

(defun mk-lam (dom body &optional bname (bi :default))
  (declare (type expr dom body))
  (hashcons (lam-hash (expr-hash dom) (expr-hash body)) lam (x)
            (and (eq (binder-dom x) dom) (eq (binder-body x) body))
            (%mk-lam (pack-info x (binder-bvr (expr-bvr dom) (expr-bvr body)) fl (bi-code bi)) dom body bname)
            (logior (expr-flags dom) (expr-flags body)) nil))

(defun mk-pi (dom body &optional bname (bi :default))
  (declare (type expr dom body))
  (hashcons (pi-hash (expr-hash dom) (expr-hash body)) pi (x)
            (and (eq (binder-dom x) dom) (eq (binder-body x) body))
            (%mk-pi (pack-info x (binder-bvr (expr-bvr dom) (expr-bvr body)) fl (bi-code bi)) dom body bname)
            (logior (expr-flags dom) (expr-flags body)) nil))

(defun mk-binder (lamp dom body &optional bname (bi :default))
  (if lamp (mk-lam dom body bname bi) (mk-pi dom body bname bi)))

(defun mk-let (type val body &optional bname)
  (declare (type expr type val body))
  (hashcons (let-hash (expr-hash type) (expr-hash val) (expr-hash body)) let-e (x)
            (and (eq (let-e-type x) type) (eq (let-e-val x) val) (eq (let-e-body x) body))
            (%mk-let (pack-info x (max (expr-bvr type) (expr-bvr val) (binder-bvr 0 (expr-bvr body))) fl)
                     type val body bname)
            (logior (expr-flags type) (expr-flags val) (expr-flags body)) nil))

(defun mk-natlit (n)
  (declare (type unsigned-byte n))
  (generic-arithmetic
  (hashcons (mix 21 (logand (sxhash n) most-positive-fixnum)) natlit (x) (nat= (natlit-val x) n)
            (%mk-natlit (pack-info x 0 fl) n))))

(declaim (ftype (function (string) (values (simple-array character (*)) &optional))
                to-character-string))
(defun mk-strlit (s)
  (declare (string s))
  (let ((s (if (typep s '(simple-array character (*))) s (to-character-string s))))
    (hashcons (mix 23 (logand (sxhash s) most-positive-fixnum)) strlit (x) (string= (strlit-val x) s)
              (%mk-strlit (pack-info x 0 fl) s))))

(defun to-character-string (s)
  "S as a (SIMPLE-ARRAY CHARACTER (*)), copied unless it already is one."
  (declare (string s))
  (generic-arithmetic (coerce s '(simple-array character (*)))))

(defun mk-proj (sname idx struct)
  (declare (type expr struct) (fixnum idx))
  (hashcons (proj-hash sname idx (expr-hash struct)) proj (x)
            (and (eq (proj-sname x) sname) (= (proj-idx x) idx) (eq (proj-struct x) struct))
            (%mk-proj (pack-info x (expr-bvr struct) fl) sname idx struct)
            (expr-flags struct) nil))

(defvar *fvar-counter* 0)
(declaim (type fixnum *fvar-counter*))

(defun mk-fvar (type &optional value bname)
  (let ((id (incf *fvar-counter*)))
    (%mk-fvar (pack-info (mix 27 id) 0
                         (if (and value (not (logtest (expr-flags value) +has-free-fvar+)))
                             (logior +has-fvar+ +temp+)
                             (logior +has-fvar+ +has-free-fvar+ +temp+)))
              id type value bname)))

(defvar *fvar-depth* 0
  "Number of canonical free variables in scope.  Every function that opens
binders with MK-LOCAL rebinds it, so variables in scope at the same time
have different depths.")
(declaim (fixnum *fvar-depth*) (sb-ext:always-bound *fvar-depth*))

(defun mk-local (type &optional value bname)
  "The free variable for the next opened binder, of type TYPE (and VALUE for
a let).  It is identified by its depth, type and value, so opening the same
binder again, in this declaration or a later one, gives the same variable
and the terms built under it are shared and cached.  Two variables in scope
at the same time differ in depth.  When TYPE and VALUE are permanent nodes,
so is the variable."
  (declare (type expr type))
  (let* ((d *fvar-depth*)
         (cf (logior +has-fvar+
                     (logand (expr-flags type) (logior +has-lparam+ +temp+))
                     (if value (expr-flags value) +has-free-fvar+)))
         (*intern-perm* (not (logtest cf +temp+))))
    (declare (fixnum d cf))
    (setf *fvar-depth* (1+ d))
    (hashcons (mix (mix (mix 27 d) (expr-hash type)) (if value (expr-hash value) 1)) fvar (x)
              (and (= (fvar-id x) d) (eq (fvar-type x) type) (eq (fvar-value x) value))
              (%mk-fvar (pack-info x 0 fl) d type value bname)
              cf)))

(defvar *prop* nil)
(defvar *type0* nil)

;;; ------------------------------------------------------------------
;;; Application helpers

(defun mk-app-list (f args)
  (dolist (a args f) (setf f (mk-app f a))))

(defun mk-app-vec (f args &optional (start 0) (end (length args)))
  (declare (simple-vector args) (fixnum start end))
  (loop for i from start below end do (setf f (mk-app f (svref args i))))
  f)

(declaim (inline get-app-fn))
(defun get-app-fn (e)
  (loop while (app-p e) do (setf e (app-fn e)))
  e)

(declaim (ftype (function (t) (values (unsigned-byte 32) &optional)) get-app-num-args)
         (ftype (function (t) (values t simple-vector &optional)) get-app-args))
(defun get-app-num-args (e)
  (let ((n 0)) (declare (fixnum n))
    (loop while (app-p e) do (setf e (app-fn e)) (incf n))
    n))

(defun get-app-args (e)
  "Return (values head args-simple-vector)."
  (let* ((n (get-app-num-args e))
         (v (make-array n)))
    (loop for i downfrom (1- n) to 0
          do (setf (svref v i) (app-arg e) e (app-fn e)))
    (values e v)))

(defun get-app-args-list (e)
  (let ((args '()))
    (loop while (app-p e) do (push (app-arg e) args) (setf e (app-fn e)))
    (values e args)))

(defun is-const-of (e n) (and (const-p e) (eq (const-name e) n)))

(defun is-app-of (e n nargs)
  (declare (fixnum nargs))
  (and (= (get-app-num-args e) nargs) (is-const-of (get-app-fn e) n)))

;;; ------------------------------------------------------------------
;;; Substitution. A tiny per-call memo is only allocated when the
;;; traversal gets large, so small instantiations stay allocation-light.

;;; STAB: an open-addressed table keyed by (K1, K2), K1 an expr compared
;;; with EQ, K2 an expr, a fixnum or NIL.  Used for traversal memos and the
;;; type checker caches.  Slots in use are logged, so clearing costs only
;;; the number of entries and the table is reused without reallocation.

(deftype index-log () '(simple-array fixnum (*)))

(defstruct (stab (:constructor %make-stab (k1 k2 vals log)))
  (k1 nil :type simple-vector)          ; NIL marks an empty slot
  (k2 nil :type simple-vector)
  (vals nil :type simple-vector)
  (log nil :type index-log)             ; indices of the slots in use
  (count 0 :type fixnum))

(defun make-stab (&optional (size 256))
  (declare (type (integer 2 #.(ash most-positive-fixnum -8)) size))
  (%make-stab (make-array size :initial-element nil)
              (make-array size :initial-element nil)
              (make-array size :initial-element nil)
              (make-array (ash size -1) :element-type 'fixnum)))

(declaim (inline stab-index))
(defun stab-index (k1 k2 mask)
  (declare (fixnum mask))
  (let ((h2 (typecase k2
              (fixnum (logand k2 #xFFFF))
              (null 0)
              (t (logand (expr-hash k2) #xFFFFFFFFFF)))))
    (declare (type (unsigned-byte 40) h2))
    (logand (+ (logand (expr-hash k1) #xFFFFFFFFFF) (* 40503 h2)) mask)))

(declaim (sb-ext:maybe-inline stab-get))
(defun stab-get (tab k1 k2)
  (declare (optimize (speed 3) (safety 0)))
  (let* ((keys (stab-k1 tab)) (mask (1- (length keys)))
         (i (stab-index k1 k2 mask)))
    (declare (fixnum i mask))
    (loop (let ((k (svref keys i)))
            (cond ((null k) (return nil))
                  ((and (eq k k1) (eq (svref (stab-k2 tab) i) k2))
                   (return (svref (stab-vals tab) i)))))
          (setf i (logand (1+ i) mask)))))

(defun stab-rehash (tab size)
  (let ((k1 (stab-k1 tab)) (k2 (stab-k2 tab)) (vals (stab-vals tab))
        (log (stab-log tab)) (n (stab-count tab))
        (new (make-stab size)))
    (dotimes (j n)
      (let ((i (aref log j)))
        (stab-put new (svref k1 i) (svref k2 i) (svref vals i))))
    (setf (stab-k1 tab) (stab-k1 new) (stab-k2 tab) (stab-k2 new)
          (stab-vals tab) (stab-vals new) (stab-log tab) (stab-log new)
          (stab-count tab) (stab-count new))))

(defun stab-put (tab k1 k2 val)
  (declare (optimize (speed 3) (safety 0)))
  (when (>= (1+ (stab-count tab)) (ash (length (stab-k1 tab)) -1))
    (stab-rehash tab (* 2 (length (stab-k1 tab)))))
  (let* ((keys (stab-k1 tab)) (mask (1- (length keys)))
         (i (stab-index k1 k2 mask)))
    (declare (fixnum i mask))
    (loop (let ((k (svref keys i)))
            (cond ((null k)
                   (setf (svref keys i) k1 (svref (stab-k2 tab) i) k2 (svref (stab-vals tab) i) val
                         (aref (stab-log tab) (stab-count tab)) i)
                   (incf (stab-count tab))
                   (return val))
                  ((and (eq k k1) (eq (svref (stab-k2 tab) i) k2))
                   (setf (svref (stab-vals tab) i) val)
                   (return val))))
          (setf i (logand (1+ i) mask)))))

(defun stab-clear (tab)
  (declare (optimize (speed 3) (safety 0)))
  (let ((n (stab-count tab)) (size (length (stab-k1 tab))))
    (declare (type (unsigned-byte 40) n) (fixnum size))
    (if (and (> size 65536) (< (* 64 n) size))
        ;; shrink after an unusually large declaration
        (let ((new (make-stab (max 256 (ash 1 (integer-length (* 4 n)))))))
          (setf (stab-k1 tab) (stab-k1 new) (stab-k2 tab) (stab-k2 new)
                (stab-vals tab) (stab-vals new) (stab-log tab) (stab-log new)))
        (let ((k1 (stab-k1 tab)) (k2 (stab-k2 tab)) (vals (stab-vals tab)) (log (stab-log tab)))
          (dotimes (j n)
            (let ((i (aref log j)))
              (setf (svref k1 i) nil (svref k2 i) nil (svref vals i) nil)))))
    (setf (stab-count tab) 0)
    tab))

;;; Traversal memos: one STAB per nesting depth, reused across calls.

(defvar *memo-pool* (make-array 8 :adjustable t :fill-pointer 0))
(defvar *memo-depth* 0)
(declaim (fixnum *memo-depth*)
         (type (and (vector t) (not simple-array)) *memo-pool*)
         (sb-ext:always-bound *memo-pool* *memo-depth*))

(defun memo-acquire (depth)
  (declare (fixnum depth))
  (loop while (<= (fill-pointer *memo-pool*) depth)
        do (vector-push-extend (make-stab 1024) *memo-pool*))
  (stab-clear (aref *memo-pool* depth)))

(defmacro with-memo ((lookup store) &body body)
  "Provide (LOOKUP node off) and (STORE node off result) local functions.
Memoisation starts once the traversal has visited 128 nodes."
  (let ((m (gensym)) (cnt (gensym)))
    `(let* ((*memo-depth* (1+ *memo-depth*))
            (,m nil) (,cnt 0))
       (declare (fixnum ,cnt))
       (flet ((,lookup (node off)
                (if ,m
                    (locally (declare (inline stab-get)) (stab-get ,m node off))
                    (progn (when (> (incf ,cnt) 64) (setf ,m (memo-acquire *memo-depth*)))
                           nil)))
              (,store (node off r)
                (if ,m (stab-put ,m node off r) r)))
         (declare (inline ,lookup ,store) (ignorable #',lookup #',store))
         ,@body))))

(defun lift-loose (e s &optional (d 0))
  "Increase loose bvars >= d by s."
  (declare (fixnum s d))
  (if (or (= s 0) (<= (expr-bvr e) d))
      e
      (with-memo (lookup store)
        (labels ((go1 (e d)
                   ;; E is always a node and D a binder depth (callers of
                   ;; INSTANTIATE-REV keep START+N within SUBST).
                   (declare (fixnum d) (optimize (speed 3) (safety 0)))
                   (if (<= (expr-bvr e) d)
                       e
                       (or (lookup e d)
                           (store e d
                                  (etypecase e
                                    (bvar (mk-bvar (+ (bvar-idx e) s)))
                                    (app (mk-app (go1 (app-fn e) d) (go1 (app-arg e) d)))
                                    (lam (mk-lam (go1 (binder-dom e) d) (go1 (binder-body e) (1+ d))
                                                 (binder-bname e) (binder-bi e)))
                                    (pi (mk-pi (go1 (binder-dom e) d) (go1 (binder-body e) (1+ d))
                                               (binder-bname e) (binder-bi e)))
                                    (let-e (mk-let (go1 (let-e-type e) d) (go1 (let-e-val e) d)
                                                   (go1 (let-e-body e) (1+ d)) (let-e-bname e)))
                                    (proj (mk-proj (proj-sname e) (proj-idx e) (go1 (proj-struct e) d)))))))))
          (go1 e d)))))

(defun instantiate-slice (e subst n start)
  "Replace loose bvar j (relative) by subst[start+n-1-j] for j<n; lower others by n.
SUBST[START..START+N) lists the values outermost binder first."
  (declare (simple-vector subst) (fixnum n start))
  (if (or (= n 0) (not (has-loose-bvars-p e)))
      e
      (with-memo (lookup store)
        (labels ((go1 (e d)
                   (declare (fixnum d))
                   (cond ((<= (expr-bvr e) d) e)
                         ((bvar-p e)
                          (let ((j (the fixnum (- (bvar-idx e) d))))
                            (if (< j n)
                                (let ((v (svref subst (the fixnum (+ start (- n 1 j))))))
                                  (if (or (zerop d) (not (has-loose-bvars-p v))) v (lift-loose v d)))
                                (mk-bvar (the fixnum (- (bvar-idx e) n))))))
                         (t (walk e d))))
                 (walk (e d)
                   (declare (fixnum d))
                   ;; A child without loose bvars at this depth is kept; test
                   ;; that here rather than in a call.
                   (macrolet ((sub (x dd) `(let ((y ,x) (dd ,dd))
                                             (declare (fixnum dd))
                                             (if (<= (expr-bvr y) dd) y (go1 y dd)))))
                     (or (lookup e d)
                         (store e d
                                (etypecase e
                                  (app (mk-app (sub (app-fn e) d) (sub (app-arg e) d)))
                                  (lam (mk-lam (sub (binder-dom e) d) (sub (binder-body e) (1+ d))
                                               (binder-bname e) (binder-bi e)))
                                  (pi (mk-pi (sub (binder-dom e) d) (sub (binder-body e) (1+ d))
                                             (binder-bname e) (binder-bi e)))
                                  (let-e (mk-let (sub (let-e-type e) d) (sub (let-e-val e) d)
                                                 (sub (let-e-body e) (1+ d)) (let-e-bname e)))
                                  (proj (mk-proj (proj-sname e) (proj-idx e) (sub (proj-struct e) d)))))))))
          (go1 e 0)))))


;; Records contain the immutable expression, substitution length, result
;; and up to thirteen arguments (innermost first). A collision evicts a record.
(defconstant +subst-record+ 16)
(defun make-subst-cache () (make-array (* +subst-record+ 32768) :initial-element nil))
(defvar *subst-cache* (make-subst-cache))
(declaim (type simple-vector *subst-cache*) (sb-ext:always-bound *subst-cache*))
;; The records fill 4 MB, so reading one usually misses the L2 cache, and
;; most probes find another substitution there.  A 32-bit tag per record,
;; kept apart in 128 KB, turns those probes away without the record.
(deftype subst-tags () '(simple-array (unsigned-byte 32) (32768)))
(defun make-subst-tags () (make-array 32768 :element-type '(unsigned-byte 32) :initial-element 0))
(defvar *subst-tags* (make-subst-tags))
(declaim (type subst-tags *subst-tags*) (sb-ext:always-bound *subst-tags*))

(declaim (inline expr-hash*))
(defun expr-hash* (v) (if v (expr-hash v) 0))

(defun instantiate-rev (e subst &optional (n (length subst)) (start 0))
  (declare (simple-vector subst) (fixnum n start))
  (let* ((bvr (expr-bvr e)) (k (min n bvr)))
    (declare (fixnum k))
    (cond ((zerop k) e)
          ((or (> k 13) *intern-perm*) (instantiate-slice e subst n start))
          ((bvar-p e)
           (let ((idx (bvar-idx e)))
             (if (< idx n) (svref subst (- (+ start n) 1 idx))
                 (mk-bvar (- idx n)))))
          (t
           (let* ((end (+ start n))
                  (h1 (expr-hash e)) (h2 (expr-hash* (svref subst (- end 1))))
                  (slot (logand 32767 (logxor h1 h2)))
                  (tag (logand #xFFFFFFFF (+ h1 (* 40503 h2) k)))
                  (tags *subst-tags*)
                  (i (* +subst-record+ slot))
                  (tab *subst-cache*))
             (declare (fixnum end i slot) (type (unsigned-byte 32) h1 h2 tag))
             (if (and (= (aref tags slot) tag)
                      (eq (svref tab i) e) (eql (svref tab (+ i 1)) k)
                      (loop for j of-type fixnum from 0 below k
                            always (eq (svref tab (+ i 3 j)) (svref subst (- end 1 j)))))
                 (svref tab (+ i 2))
                 (let ((r (instantiate-slice e subst n start)))
                   (setf (aref tags slot) tag
                         (svref tab i) e (svref tab (+ i 1)) k (svref tab (+ i 2)) r)
                   (dotimes (j k) (setf (svref tab (+ i 3 j)) (svref subst (- end 1 j))))
                   r)))))))

(declaim (inline binder-telescope-length))
(defun binder-telescope-length (e pred)
  "Number of leading binders of E satisfying PRED.  Inlined, so that the
predicate (LAM-P, PI-P or LET-E-P) is open-coded."
  (declare (function pred))
  (let ((n 0))
    (declare (fixnum n))
    (loop while (funcall pred e) do (incf n) (setf e (if (let-e-p e) (let-e-body e) (binder-body e))))
    n))

(defun instantiate1 (e v)
  (let ((s (make-array 1))) (setf (svref s 0) v) (instantiate-rev e s 1)))

(defun abstract-fvars (e fvars &optional (n (length fvars)))
  "Replace fvars[k] by bvar (d + n-1-k)."
  (declare (simple-vector fvars) (fixnum n))
  (if (or (= n 0) (not (has-fvar-p e)))
      e
      (with-memo (lookup store)
        (labels ((go1 (e d)
                   ;; E is always a node and D a binder depth (callers of
                   ;; INSTANTIATE-REV keep START+N within SUBST).
                   (declare (fixnum d) (optimize (speed 3) (safety 0)))
                   (if (not (has-fvar-p e))
                       e
                       (or (lookup e d)
                           (store e d
                                  (etypecase e
                                    (fvar (let ((k (position e fvars :end n :test #'eq)))
                                            (if k (mk-bvar (+ d (- n 1 k))) e)))
                                    (app (mk-app (go1 (app-fn e) d) (go1 (app-arg e) d)))
                                    (lam (mk-lam (go1 (binder-dom e) d) (go1 (binder-body e) (1+ d))
                                                 (binder-bname e) (binder-bi e)))
                                    (pi (mk-pi (go1 (binder-dom e) d) (go1 (binder-body e) (1+ d))
                                               (binder-bname e) (binder-bi e)))
                                    (let-e (mk-let (go1 (let-e-type e) d) (go1 (let-e-val e) d)
                                                   (go1 (let-e-body e) (1+ d)) (let-e-bname e)))
                                    (proj (mk-proj (proj-sname e) (proj-idx e) (go1 (proj-struct e) d)))))))))
          (go1 e 0)))))

(defun replace-fvars (e fvars vals)
  "Substitute closed-ish values for fvars."
  (instantiate-rev (abstract-fvars e fvars) vals))

(defun mk-binding-fvars (lamp fvars body)
  "Close BODY over FVARS (vector, outermost first) as lambdas or pis."
  (declare (simple-vector fvars))
  (let* ((n (length fvars))
         (r (abstract-fvars body fvars n)))
    (loop for i downfrom (1- n) to 0
          do (let* ((fv (svref fvars i))
                    (ty (abstract-fvars (fvar-type fv) fvars i)))
               (setf r (if (fvar-value fv)
                           (mk-let ty (abstract-fvars (fvar-value fv) fvars i) r (fvar-bname fv))
                           (mk-binder lamp ty r (fvar-bname fv))))))
    r))

(defun mk-pi-fvars (fvars body)
  (declare (list fvars))
  (mk-binding-fvars nil (coerce fvars 'simple-vector) body))
(defun mk-lambda-fvars (fvars body)
  (declare (list fvars))
  (mk-binding-fvars t (coerce fvars 'simple-vector) body))

;; Each worker reuses permanent subtrees across constant instantiations.
;; Identity checks on both the source node and the complete substitution
;; distinguish collisions. The per-traversal memo still handles large DAGs.
(defvar *universe-substitutions* nil)
(defvar *universe-keys* nil)
(declaim (type (or null simple-vector) *universe-substitutions* *universe-keys*))

(defun universe-substitution-key (params levels)
  (let* ((hash (logxor (name-hash (first params)) (levels-hash levels)))
         (i (logand 1023 hash)) (old (svref *universe-keys* i)))
    (if (and old (equal params (cadr old)) (equal levels (cddr old))) old
        (setf (svref *universe-keys* i) (list* hash params levels)))))

(defun instantiate-lparams (e params levels)
  (declare (list params levels))
  (if (or (null params) (not (has-lparam-p e))
          (and (= (length params) (length levels))
               (every (lambda (p l) (and (level-param-p l) (eq (level-a l) p)))
                      params levels)))
      e
      (let* ((cache (and *intern-perm* *universe-substitutions*))
             (tag (when cache (universe-substitution-key params levels)))
             (seed (if tag (car tag) 0)))
        (declare (fixnum seed))
        (with-memo (lookup store)
          (labels ((lv (l) (level-instantiate l params levels))
                   (go1 (e)
                     (declare (optimize (speed 3) (safety 0)))
                     (if (not (has-lparam-p e))
                         e
                         (if cache
                             (let ((i (* 4 (logand 8191 (logxor (expr-hash e) seed)))))
                               (if (and (eq (svref cache i) e) (eq (svref cache (+ i 1)) tag))
                                   (svref cache (+ i 2))
                                   (let ((r (compute e)))
                                     (setf (svref cache i) e (svref cache (+ i 1)) tag
                                           (svref cache (+ i 2)) r))))
                             (compute e))))
                   (compute (e)
                     (or (lookup e 0)
                         (store e 0 (etypecase e
                                     (sort (let ((l (lv (sort-level e))))
                                             (if (eq l (sort-level e)) e (mk-sort l))))
                                     (const (let* ((old (const-levels e)) (new (mapcar #'lv old)))
                                              (if (equal old new) e (mk-const (const-name e) new))))
                                     (app (let ((f (go1 (app-fn e))) (a (go1 (app-arg e))))
                                            (cond ((and (eq f (app-fn e)) (eq a (app-arg e))) e)
                                                  (*intern-perm*
                                                   (raw-app f (expr-info f) a (expr-info a)))
                                                  (t (mk-app f a)))))
                                     (binder (let ((d (go1 (binder-dom e))) (b (go1 (binder-body e))))
                                               (cond ((and (eq d (binder-dom e)) (eq b (binder-body e))) e)
                                                     (*intern-perm*
                                                      (if (lam-p e)
                                                          (raw-lam d (expr-info d) b (expr-info b) (binder-bname e) (binder-bi e))
                                                          (raw-pi d (expr-info d) b (expr-info b) (binder-bname e) (binder-bi e))))
                                                     ((lam-p e) (mk-lam d b (binder-bname e) (binder-bi e)))
                                                     (t (mk-pi d b (binder-bname e) (binder-bi e))))))
                                     (let-e (let ((ty (go1 (let-e-type e))) (v (go1 (let-e-val e))) (b (go1 (let-e-body e))))
                                              (if (and (eq ty (let-e-type e)) (eq v (let-e-val e)) (eq b (let-e-body e))) e
                                                  (mk-let ty v b (let-e-bname e)))))
                                     (proj (let ((st (go1 (proj-struct e))))
                                             (if (eq st (proj-struct e)) e (mk-proj (proj-sname e) (proj-idx e) st))))
                                     (fvar e))))))
            (go1 e))))))

(defun expr-has-const-p (e pred)
  "Does E contain a constant whose name satisfies PRED?"
  (declare (function pred))
  (let ((seen (make-hash-table :test 'eq)))
    (labels ((go1 (e)
               (unless (gethash e seen)
                 (setf (gethash e seen) t)
                 (typecase e
                   (const (when (funcall pred (const-name e)) (return-from expr-has-const-p t)))
                   (app (go1 (app-fn e)) (go1 (app-arg e)))
                   (binder (go1 (binder-dom e)) (go1 (binder-body e)))
                   (let-e (go1 (let-e-type e)) (go1 (let-e-val e)) (go1 (let-e-body e)))
                   (proj (go1 (proj-struct e)))))))
      (go1 e) nil)))

(defun expr-has-fvar-in (e fvset)
  "Does E contain any fvar in the list FVSET?"
  (and (has-fvar-p e)
       (let ((seen (make-hash-table :test 'eq)))
         (labels ((go1 (e)
                    (when (and (has-fvar-p e) (not (gethash e seen)))
                      (setf (gethash e seen) t)
                      (typecase e
                        (fvar (when (member e fvset :test #'eq) (return-from expr-has-fvar-in t)))
                        (app (go1 (app-fn e)) (go1 (app-arg e)))
                        (binder (go1 (binder-dom e)) (go1 (binder-body e)))
                        (let-e (go1 (let-e-type e)) (go1 (let-e-val e)) (go1 (let-e-body e)))
                        (proj (go1 (proj-struct e)))))))
           (go1 e) nil))))

;;; Structural equality (EQ fast path; full check needed across the temp-table reset).
(defun expr-equal (a b)
  (or (eq a b)
      (and (= (expr-hash a) (expr-hash b))
           (typecase a
             (bvar (and (bvar-p b) (= (bvar-idx a) (bvar-idx b))))
             (sort (and (sort-p b) (eq (sort-level a) (sort-level b))))
             (const (and (const-p b) (eq (const-name a) (const-name b))
                         (equal (const-levels a) (const-levels b))))
             (app (and (app-p b) (expr-equal (app-fn a) (app-fn b)) (expr-equal (app-arg a) (app-arg b))))
             (lam (and (lam-p b) (expr-equal (binder-dom a) (binder-dom b))
                       (expr-equal (binder-body a) (binder-body b))))
             (pi (and (pi-p b) (expr-equal (binder-dom a) (binder-dom b))
                      (expr-equal (binder-body a) (binder-body b))))
             (let-e (and (let-e-p b) (expr-equal (let-e-type a) (let-e-type b))
                         (expr-equal (let-e-val a) (let-e-val b)) (expr-equal (let-e-body a) (let-e-body b))))
             (natlit (and (natlit-p b) (nat= (natlit-val a) (natlit-val b))))
             (strlit (and (strlit-p b) (string= (strlit-val a) (strlit-val b))))
             (proj (and (proj-p b) (eq (proj-sname a) (proj-sname b)) (= (proj-idx a) (proj-idx b))
                        (expr-equal (proj-struct a) (proj-struct b))))
             (t nil)))))

;;; ------------------------------------------------------------------
;;; Printing (for diagnostics only)

(defun expr-to-string (e &optional (depth 12))
  (declare (fixnum depth))
  (with-output-to-string (s)
    (labels ((p (e d)
               (declare (fixnum d))
               (if (<= d 0)
                   (write-string "…" s)
                   (etypecase e
                     (bvar (format s "#~D" (bvar-idx e)))
                     (fvar (format s "~A@~D" (or (fvar-bname e) "x") (fvar-id e)))
                     (sort (format s "Sort ~A" (level-to-string (sort-level e))))
                     (const (format s "~A" (name-to-string (const-name e)))
                      (when (const-levels e)
                        (format s ".{~{~A~^, ~}}" (mapcar #'level-to-string (const-levels e)))))
                     (app (multiple-value-bind (f args) (get-app-args-list e)
                            (write-string "(" s) (p f (1- d))
                            (dolist (a args) (write-string " " s) (p a (1- d)))
                            (write-string ")" s)))
                     (lam (write-string "(fun " s) (p (binder-dom e) (1- d)) (write-string " => " s)
                      (p (binder-body e) (1- d)) (write-string ")" s))
                     (pi (write-string "((" s) (p (binder-dom e) (1- d)) (write-string ") -> " s)
                      (p (binder-body e) (1- d)) (write-string ")" s))
                     (let-e (write-string "(let " s) (p (let-e-type e) (1- d)) (write-string " := " s)
                      (p (let-e-val e) (1- d)) (write-string "; " s) (p (let-e-body e) (1- d))
                      (write-string ")" s))
                     (natlit (format s "~D" (natlit-val e)))
                     (strlit (format s "~S" (strlit-val e)))
                     (proj (p (proj-struct e) (1- d)) (format s ".~D" (1+ (proj-idx e))))))))
      (p e depth))))

(defmethod print-object ((e expr) s) (write-string (expr-to-string e 6) s))
