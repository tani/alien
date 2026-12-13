(defpackage #:alien/src/shared/expr
  (:use #:common-lisp)
  (:shadow #:pi #:sort)
  (:import-from #:alien/src/shared/package #:*import-arena* #:generic-arithmetic #:kfail #:mix #:nat=)
  (:import-from #:alien/src/shared/name #:name #:name-hash #:name-to-string)
  (:import-from #:alien/src/shared/level #:level #:level-a #:level-has-param #:level-hash #:level-instantiate
    #:level-param-p #:level-to-string)
  (:export #:%mk-let #:%mk-proj #:*const-tab* #:*fvar-counter* #:*fvar-depth* #:*intern-perm* #:*memo-pool*
    #:*perm-tab* #:*prop* #:*recent-applications* #:*subst-cache* #:*subst-tags* #:*temp-tab* #:*universe-keys*
    #:*universe-substitutions* #:+app-kind+ #:+bvar-kind+ #:+const-kind+ #:+fvar-kind+ #:+lam-kind+
    #:+let-kind+ #:+natlit-kind+ #:+pi-kind+ #:+proj-kind+ #:+sort-kind+ #:+strlit-kind+ #:+temp+
    #:abstract-fvars #:app #:app-arg #:app-cache-slot #:app-expression-p #:app-fn #:app-p #:binder #:binder-bi
    #:binder-bname #:binder-body #:binder-bvr #:binder-dom #:binder-telescope-length #:bvar #:bvar-expression-p
    #:bvar-idx #:bvar-p #:const #:const-levels #:const-name #:const-p #:expr #:expr-bvr #:expr-checked-type
    #:expr-equal #:expr-flags #:expr-has-const-p #:expr-has-fvar-in #:expr-hash #:expr-info #:expr-kind
    #:expr-to-string #:fvar #:fvar-p #:fvar-type #:fvar-value #:get-app-args #:get-app-args-list #:get-app-fn
    #:get-app-num-args #:has-free-fvar-p #:has-fvar-p #:has-loose-bvars-p #:has-lparam-p #:htab-count
    #:htab-hashes #:htab-vec #:info-bvr #:info-flags #:info-hash #:info-kind #:instantiate-lparams
    #:instantiate-rev #:instantiate1 #:is-app-of #:is-const-of #:lam #:lam-expression-p #:lam-p #:let-e
    #:let-e-bname #:let-e-body #:let-e-p #:let-e-type #:let-e-val #:let-hash #:lift-loose #:make-htab #:make-stab
    #:make-subst-cache #:make-subst-tags #:mk-app #:mk-app-list #:mk-app-vec #:mk-binding-fvars #:mk-bvar
    #:mk-const #:mk-fvar #:mk-lam #:mk-lambda-fvars #:mk-let #:mk-local #:mk-natlit #:mk-pi #:mk-pi-fvars
    #:mk-proj #:mk-sort #:mk-strlit #:natlit #:natlit-p #:natlit-val #:pi #:pi-p #:proj #:proj-hash #:proj-idx
    #:permanent-copy #:shared-spine-p #:proj-p #:proj-sname #:proj-struct #:raw-app #:raw-lam
    #:raw-node #:raw-pi #:reset-temp-tab #:sort
    #:sort-level #:sort-p #:stab #:stab-clear #:stab-get #:stab-put #:strlit #:strlit-p #:strlit-val
    #:to-character-string #:truly-the #:with-memo #:with-support))

(in-package #:alien/src/shared/expr)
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
(defconstant +temp+ 8)           ; node (or a descendant) lives in the scratch table / is an fvar
;; An fvar that is not a let with a closed value.

;;; Every node keeps a four-bit kind, a 29-bit hash, its loose bound
;;; variable range (24 bits; Lean itself limits it to 20), its flags (4
;;; bits) and two bits for binder info or application reuse in one signed fixnum.

(defconstant +bvr-limit+ (ash 1 24))
(defconstant +bvar-kind+ 0)
(defconstant +sort-kind+ 1)
(defconstant +const-kind+ 2)
(defconstant +app-kind+ 3)
(defconstant +lam-kind+ 4)
(defconstant +pi-kind+ 5)
(defconstant +let-kind+ 6)
(defconstant +natlit-kind+ 7)
(defconstant +strlit-kind+ 8)
(defconstant +proj-kind+ 9)
(defconstant +fvar-kind+ 10)

(defmacro pack-info (hash bvr flags &optional (bi 0))
  "Pack an expression's hash, bound-variable range, flags and binder info."
  `(logior (ash (logand ,hash #x1FFFFFFF) 30) (ash ,bvr 6) (ash ,bi 4) ,flags))

(defmacro kind-info (raw-info kind)
  "Add expression KIND to RAW-INFO, using the signed fixnum's top bit."
  `(logior (the fixnum ,raw-info) (ash (ldb (byte 3 0) ,kind) 59)
           (if (logbitp 3 ,kind) most-negative-fixnum 0)))

;; The importer and the hash-consing constructors inline these.
(declaim (sb-ext:maybe-inline %mk-app %mk-lam %mk-pi %mk-let %mk-proj))

(defstruct (expr (:constructor nil) (:copier nil))
  (info 0 :type fixnum)
  checked-type)                     ; (checking scope . inferred type)

(defmacro info-kind (info)
  "Extract the four-bit expression kind from packed INFO."
  `(ldb (byte 4 59) ,info))
(defmacro info-hash (info)
  "Extract the hash field from packed expression INFO."
  `(ldb (byte 29 30) ,info))
(defmacro info-bvr (info)
  "Extract the bound-variable range from packed expression INFO."
  `(ldb (byte 24 6) ,info))
(defmacro info-flags (info)
  "Extract the flags field from packed expression INFO."
  `(ldb (byte 4 0) ,info))

(declaim (inline expr-kind expr-hash expr-bvr expr-flags))
(defun expr-kind (e)
  "Return the dense expression kind of E."
  (declare (type expr e))
  (info-kind (expr-info e)))
(defun expr-hash (e)
  "Return the cached structural hash of expression E."
  (info-hash (expr-info e)))
(defun expr-bvr (e)
  "Return one plus the largest loose bound-variable index in E."
  (info-bvr (expr-info e)))
(defun expr-flags (e)
  "Return the cached free-variable and allocation flags of E."
  (info-flags (expr-info e)))

(defstruct (bvar (:include expr)
                (:constructor %mk-bvar
                (raw-info idx &aux (info (kind-info raw-info +bvar-kind+)))) (:copier nil))
  (idx 0 :type fixnum))
(defstruct (sort (:include expr)
                (:constructor %mk-sort
                (raw-info level &aux (info (kind-info raw-info +sort-kind+)))) (:copier nil))
  (level nil :type level))
(defstruct (const (:include expr)
                (:constructor %mk-const
                (raw-info name levels &aux (info (kind-info raw-info +const-kind+)))) (:copier nil))
  (name nil :type name)
  (levels nil :type list))

(defun permanent-copy (v)
  "A copy of the vector V that lives as long as the imported terms: in the
import arena, which the collector does not trace (so a heap object that
only a term points to would be collected), or in the heap without one."
  (declare (simple-vector v))
  (let ((imp *import-arena*))
    (if (typep imp 'sb-vm:arena)
        ;; SBCL switches between an arena and the heap only.
        (let ((cur (sb-vm::thread-current-arena)))
          (sb-vm:unuse-arena)
          (sb-vm:switch-to-arena imp)
          (unwind-protect (copy-seq v)
            (sb-vm:unuse-arena)
            (when (sb-vm::arena-p cur) (sb-vm:switch-to-arena cur))))
        (sb-vm:without-arena (copy-seq v)))))

;; The arity and the worker's absolute row token share one slot. On 64-bit
;; SBCL this saves 16 bytes per application after object alignment. Very
;; large arities or tokens fall back to a pair with the same fixnum range.
(defconstant +arity-bits+ 20)
(defconstant +token-bits+ (- (integer-length most-positive-fixnum) +arity-bits+))

(declaim (inline app-metadata-for))
(defun app-metadata-for (arity token)
  "Encode ARITY and TOKEN without truncating either field."
  (declare (type (and fixnum unsigned-byte) arity token))
  (if (and (typep arity '(unsigned-byte #.+arity-bits+))
           (typep token '(unsigned-byte #.+token-bits+)))
      (logior arity (ash token +arity-bits+))
      (vector arity token)))

(defstruct (app (:include expr)
                (:constructor %mk-app
                (raw-info fn arg arity &optional checked-type
                &aux (info (kind-info raw-info +app-kind+)) (metadata (app-metadata-for arity 0))))
                (:copier nil))
  (fn nil :type expr)
  (arg nil :type expr)
  (metadata 1 :type (or (and fixnum unsigned-byte) simple-vector)))

(declaim (inline app-arity app-cache-slot))
(defun app-arity (e)
  "Return the argument count of E, independently of its worker token."
  (let ((m (app-metadata e)))
    (if (typep m 'fixnum) (ldb (byte #.+arity-bits+ 0) m) (the fixnum (svref m 0)))))

(defun app-cache-slot (e)
  "Read an absolute row token, never a pointer into the worker arena."
  (let ((m (app-metadata e)))
    (if (typep m 'fixnum) (ash m (- +arity-bits+)) (the fixnum (svref m 1)))))

(declaim (inline (setf app-cache-slot)))
(defun (setf app-cache-slot) (token e)
  "Update E's row token while retaining its arity and allocation lifetime."
  (declare (type (and fixnum unsigned-byte) token))
  (let ((old (app-metadata e)))
    (if (simple-vector-p old)
        (setf (svref old 1) token)
        (let ((m (app-metadata-for (app-arity e) token)))
          (setf (app-metadata e) (if (simple-vector-p m) (permanent-copy m) m)))))
  token)

(declaim (ftype (function (t) (values fixnum &optional)) get-app-num-args)
         (inline get-app-num-args app-expression-p bvar-expression-p lam-expression-p))
(defun app-expression-p (e)
  "Whether the known expression E is an application."
  (declare (type expr e))
  (= (expr-kind e) +app-kind+))
(defun bvar-expression-p (e)
  "Whether the known expression E is a bound variable."
  (declare (type expr e))
  (= (expr-kind e) +bvar-kind+))
(defun lam-expression-p (e)
  "Whether the known expression E is a lambda."
  (declare (type expr e))
  (= (expr-kind e) +lam-kind+))
(defun get-app-num-args (e)
  "Return E's application arity, or zero when E is not an application."
  (if (app-p e) (app-arity e) 0))

(defstruct (binder (:include expr) (:constructor nil) (:copier nil))
  (dom nil :type expr)
  (body nil :type expr)
  (bname nil))
(defstruct (lam (:include binder)
                (:constructor %mk-lam
                (raw-info dom body bname &aux (info (kind-info raw-info +lam-kind+)))) (:copier nil)))
(defstruct (pi (:include binder)
               (:constructor %mk-pi
               (raw-info dom body bname &aux (info (kind-info raw-info +pi-kind+)))) (:copier nil)))

(declaim (inline binder-bi bi-code))
(defun binder-bi (e)
  "Decode the binder annotation stored in E."
  (svref #(:default :implicit :strict-implicit :inst-implicit)
         (ldb (byte 2 4) (expr-info e))))
(defun bi-code (bi)
  "Encode binder annotation BI in two bits, defaulting unknown annotations."
  (case bi
    (:default 0) (:implicit 1) (:strict-implicit 2) (:inst-implicit 3) (t 0)))

(defstruct (let-e (:include expr)
                (:constructor %mk-let
                (raw-info type val body bname &aux (info (kind-info raw-info +let-kind+))))
                (:copier nil))
  (type nil :type expr)
  (val nil :type expr)
  (body nil :type expr)
  (bname nil))
;; VAL is a natural number, possibly a bignum; the slot comparisons that
;; DEFSTRUCT generates are generic.
(generic-arithmetic
  (defstruct (natlit (:include expr)
                (:constructor %mk-natlit
                (raw-info val &aux (info (kind-info raw-info +natlit-kind+)))) (:copier nil))
    (val 0 :type unsigned-byte)))
(defstruct (strlit (:include expr)
                (:constructor %mk-strlit
                (raw-info val &aux (info (kind-info raw-info +strlit-kind+)))) (:copier nil))
  (val "" :type (simple-array character (*))))
(defstruct (proj (:include expr)
                (:constructor %mk-proj
                (raw-info sname idx struct &aux (info (kind-info raw-info +proj-kind+)))) (:copier nil))
  (sname nil :type name)
  (idx 0 :type fixnum)
  (struct nil :type expr))
(defstruct (fvar (:include expr)
                (:constructor %mk-fvar
                (raw-info id type value bname &aux (info (kind-info raw-info +fvar-kind+)))) (:copier nil))
  (id 0 :type fixnum)
  (type nil)
  (value nil)
  (bname nil))

(declaim (inline has-fvar-p has-lparam-p has-loose-bvars-p has-free-fvar-p))
(defun has-free-fvar-p (e)
  "Whether E depends on a free variable without a closed value."
  (logtest (expr-flags e) +has-free-fvar+))
(defun has-fvar-p (e)
  "Whether E contains a free-variable node."
  (logtest (expr-flags e) +has-fvar+))
(defun has-lparam-p (e)
  "Whether E contains a universe parameter."
  (logtest (expr-flags e) +has-lparam+))
(defun has-loose-bvars-p (e)
  "Whether E contains a loose bound variable."
  (/= 0 (expr-bvr e)))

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
  "Allocate a hash-consing table with SIZE slots and an optional clearing log."
  (declare (type (integer 2 #.(ash most-positive-fixnum -8)) size))
  (%make-htab (make-array size :initial-element nil)
              (make-array size :element-type '(signed-byte 32) :initial-element -1)
              (and logged (make-array (+ 2 (ash size -1)) :element-type 'fixnum))))

(defvar *perm-tab* (make-htab (expt 2 16)))
(defvar *temp-tab* (make-htab 4096 t))
(defvar *intern-perm* t "When true, new nodes go into the permanent table.")
;;; Always bound (each worker thread rebinds them), so reads skip the
;;; unbound-variable check.
(declaim (type htab *perm-tab* *temp-tab*)
         (sb-ext:always-bound *perm-tab* *temp-tab* *intern-perm*))

(defun make-occupied-slot-log (vec)
  "Build the clearing log for the occupied slots of hash table vector VEC."
  (declare (simple-vector vec))
  (let ((log (make-array (+ 2 (ash (length vec) -1)) :element-type 'fixnum))
        (k 0))
    (declare (fixnum k))
    (dotimes (j (length vec))
      (when (svref vec j)
        (setf (aref log k) j)
        (incf k)))
    log))

(defun htab-grow (tab)
  "Double TAB's storage and rehash its entries, preserving its clearing log."
  (let* ((old (htab-vec tab)) (oldh (htab-hashes tab))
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
      (setf (htab-log tab) (make-occupied-slot-log new)))
    (setf (htab-vec tab) new (htab-hashes tab) newh)))

(defvar *recent-applications* nil)
(declaim (type (or null simple-vector) *recent-applications*))

(defun reset-temp-tab ()
  "Empty the scratch table: clear the logged slots, or shrink the table
after an unusually large declaration."
  (let* ((tab *temp-tab*) (n (htab-count tab)) (size (length (htab-vec tab))))
    (declare (type (unsigned-byte 40) n) (fixnum size))
    (let ((recent *recent-applications*))
      (when (and recent (plusp n))
        (fill recent nil)))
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

(defmacro truly-the (type x)
  "Assert that X has TYPE without emitting a runtime type check."
  `(sb-ext:truly-the ,type ,x))

(defmacro insert-htab-value (tab vec hs index hash make)
  "Evaluate MAKE, install its value at an empty hash-table slot, and return it."
  (let ((new (gensym)))
    `(let ((,new ,make))
      (setf (svref ,vec ,index) ,new
            (aref ,hs ,index) (logand ,hash #x7fffffff))
      (let ((log (htab-log ,tab)))
        (when log
          (setf (aref log (htab-count ,tab)) ,index)))
      (incf (htab-count ,tab))
      ,new)))

(defmacro probe-or-insert-tab (tab h (x) test make)
  "Search TAB for an entry with hash H satisfying TEST (with X bound); when
there is none, put MAKE's value in the empty slot the search ended at."
  (let ((tb (gensym)) (vec (gensym)) (hs (gensym)) (mask (gensym))
        (i (gensym)) (eh (gensym)))
    `(let ((,tb ,tab))
       (when (> (htab-count ,tb) (ash (length (htab-vec ,tb)) -1)) (htab-grow ,tb))
       (let* ((,vec (htab-vec ,tb)) (,hs (htab-hashes ,tb))
              (,mask (1- (length ,vec))) (,i (logand ,h ,mask #x7fffffff)))
         (declare (fixnum ,i ,mask) (simple-vector ,vec) (hash-words ,hs)
                (optimize (speed 3) (safety 0)))
         (loop (let ((,eh (aref ,hs ,i)))
                (declare (fixnum ,eh))
                (cond ((= ,eh -1)
                (return (insert-htab-value ,tb ,vec ,hs ,i ,h ,make)))
                ((= ,eh (logand ,h #x7fffffff))
                (let ((,x (svref ,vec ,i)))
                (when ,test (return ,x))))))
               (setf ,i (logand (1+ ,i) ,mask)))))))

(defmacro hashcons (hashform type (x) test make &optional (child-flags 0))
  "MAKE is evaluated with X bound to the hash and FL bound to the node flags
(child flags, plus +temp+ when the node goes to the scratch table)."
  (let ((h (gensym)) (cf (gensym)))
    `(let ((,h (logand ,hashform #x1FFFFFFF)) (,cf ,child-flags))
       (declare (type (and fixnum unsigned-byte) ,h) (type fixnum ,cf))
       (flet ((test (,x) (and (typep ,x ',type) (let ((,x (truly-the ,type ,x))) ,test)))
              (make (fl) (declare (type fixnum fl))
                (let ((,x ,h))
                (declare (ignorable ,x) (inline %mk-app %mk-lam %mk-pi %mk-let %mk-proj))
                ,make)))
         (declare (inline test make))
         (if *intern-perm*
             (probe-or-insert-tab *perm-tab* ,h (,x) (test ,x) (make ,cf))
             (or (and (not (logtest ,cf +temp+))
                (probe-tab *perm-tab* ,h (,x) (test ,x)))
                (probe-or-insert-tab *temp-tab* ,h (,x) (test ,x) (make (logior ,cf +temp+)))))))))

;;; Hashes and loose bound variable ranges of compound nodes, from those of
;;; their children; shared with the importer, which builds these nodes
;;; without indexing them.
;; Fold two 32-bit child hashes into one word. The high half of the
;; product feeds the low bits used by the power-of-two probe tables.
(declaim (inline app-hash))
(defun app-hash (hf ha)
  "Combine the 32-bit hashes of an application's function and argument."
  (declare (type (unsigned-byte 32) hf ha))
  (let ((word (logand (+ (* hf #x9e3779b1) (* ha #x85ebca77) 9)
                #xffffffffffffffff)))
    (ldb (byte 32 0) (logxor word (ash word -32)))))
(defmacro lam-hash (hdom hbody)
  "Hash a lambda from its domain and body hashes."
  `(mix (mix 15 ,hdom) ,hbody))
(defmacro pi-hash (hdom hbody)
  "Hash a dependent function type from its domain and body hashes."
  `(mix (mix 17 ,hdom) ,hbody))
(defmacro let-hash (htype hval hbody)
  "Hash a let expression from its type, value and body hashes."
  `(mix (mix (mix 19 ,htype) ,hval) ,hbody))
(defmacro proj-hash (sname idx hstruct)
  "Hash a projection from its structure name, field index and structure hash."
  `(mix (mix (mix 25 (name-hash ,sname)) ,idx) ,hstruct))
(defmacro binder-bvr (rdom rbody)
  "Combine domain and body bound-variable ranges across one binder."
  `(max ,rdom (let ((b ,rbody)) (if (> b 0) (1- b) 0))))

;;; ------------------------------------------------------------------
;;; Constructors

;;; The constructors take the children's info words (hash, bound variable
;;; range, flags). The importer reads these from its expression table.

(defmacro raw-node (make hash bvr flags &optional (bi 0))
  "Call MAKE with expression metadata packed from HASH, BVR, FLAGS and BI."
  `(locally (declare (optimize (speed 3) (safety 0)))
     (,make (pack-info ,hash ,bvr ,flags ,bi))))

;;; Supports.  The importer stores in CHECKED-TYPE the mask of the loose
;;; bound variables of each term whose range is at most +SUPPORT-BITS+ (bit
;;; I for variable I), when its children's masks are known.  Other terms are
;;; left for NbE to compute when it first needs them.

(defconstant +support-bits+ 60)

(defmacro child-support (child info &optional (shift 0))
  "The mask of CHILD shifted right by SHIFT (under a binder), or NIL."
  (declare (type (integer 0 #.+support-bits+) shift))
  `(if (= 0 (info-bvr ,info))
       0
       (let ((s (expr-checked-type ,child)))
         (and (typep s 'fixnum) (ash (the (and fixnum unsigned-byte) s) ,(- shift))))))

(defmacro combined-support (bvr &rest children)
  "Union the known CHILDREN supports when BVR fits a nonempty mask, or return NIL."
  (let ((masks (loop for child in children collect (gensym "MASK"))))
    `(when (<= 1 ,bvr +support-bits+)
       (let ,(loop for mask in masks for child in children collect `(,mask (child-support ,@child)))
         (when (and ,@masks)
           (logior ,@(loop for mask in masks collect `(the (and fixnum unsigned-byte) ,mask))))))))

(defmacro with-support ((node bvr) &rest children)
  "Compute the combined support before allocating NODE, then store it when known."
  (let ((e (gensym "NODE")) (s (gensym "SUPPORT")))
    `(let* ((,s (combined-support ,bvr ,@children)) (,e ,node))
       (when ,s (setf (expr-checked-type ,e) (the (and fixnum unsigned-byte) ,s)))
       ,e)))

;; Bits 4 and 5 are binder annotations only on binders. On an application
;; they count uses as a function in the imported DAG, saturating at two.
;; This hint never participates in equality or in a cache key.
(declaim (inline note-spine-use shared-spine-p))
(defun note-spine-use (f info)
  "Record one use of application F as a longer spine's prefix."
  (declare (type app f) (fixnum info))
  (unless (logbitp 5 info)
    (setf (expr-info f) (the fixnum (+ info (ash 1 4))))))

(defun shared-spine-p (prefix)
  "Whether application PREFIX branches into at least two longer spines."
  (declare (type app prefix))
  (logbitp 5 (expr-info prefix)))

(declaim (inline raw-app raw-lam raw-pi))
(defun raw-app (f fi a ai)
  "Construct an uninterned application from children F, A and their info FI, AI."
  (declare (type expr f a) (type fixnum fi ai) (inline %mk-app))
  (let* ((bvr (max (info-bvr fi) (info-bvr ai)))
         (support (combined-support bvr (f fi) (a ai)))
         (arity (if (= (info-kind fi) +app-kind+) (1+ (app-arity (truly-the app f))) 1)))
    (when (> arity 2) (note-spine-use (truly-the app f) fi))
    (raw-node (lambda (info) (%mk-app info f a arity support))
      (app-hash (info-hash fi) (info-hash ai)) bvr
      (logior (info-flags fi) (info-flags ai)))))

(defun raw-lam (dom di body bi* bname bi)
  "Construct an uninterned lambda with explicitly supplied child info words."
  (declare (type expr dom body) (type fixnum di bi*) (inline %mk-lam))
  (let ((bvr (binder-bvr (info-bvr di) (info-bvr bi*))))
    (with-support ((raw-node (lambda (info) (%mk-lam info dom body bname))
                (lam-hash (info-hash di) (info-hash bi*)) bvr
                (logior (info-flags di) (info-flags bi*)) (bi-code bi))
                bvr)
      (dom di) (body bi* 1))))

(defun raw-pi (dom di body bi* bname bi)
  "Construct an uninterned dependent function type with supplied child info."
  (declare (type expr dom body) (type fixnum di bi*) (inline %mk-pi))
  (let ((bvr (binder-bvr (info-bvr di) (info-bvr bi*))))
    (with-support ((raw-node (lambda (info) (%mk-pi info dom body bname))
                (pi-hash (info-hash di) (info-hash bi*)) bvr
                (logior (info-flags di) (info-flags bi*)) (bi-code bi))
                bvr)
      (dom di) (body bi* 1))))

(defun mk-bvar (i)
  "Return the interned bound variable with de Bruijn index I."
  (declare (fixnum i))
  (unless (< -1 i (1- +bvr-limit+)) (kfail "bound variable index ~D out of range" i))
  (let ((i i))
    (declare (type (integer 0 (#.(1- +bvr-limit+))) i))
   (hashcons (mix 3 i) bvar (x) (= (bvar-idx x) i)
            (let ((v (%mk-bvar (pack-info x (1+ i) fl) i)))
              (when (< i +support-bits+)
                (setf (expr-checked-type v) (ash 1 i)))
              v))))

(defun levels-hash (ls)
  "Fold the hashes of universe levels LS into one fixnum."
  (let ((h 29))
    (dolist (l ls h)
      (setf h (mix h (level-hash l))))))

(defun mk-sort (l)
  "Return the interned sort at universe level L."
  (hashcons (mix 5 (level-hash l)) sort (x) (eq (sort-level x) l)
            (%mk-sort (pack-info x 0 fl) l)
            (if (level-has-param l) +has-lparam+ 0)))

;; Constant instances stay far smaller than the tables of compound nodes and
;; so mostly in cache.
(defvar *const-tab* (make-htab 1024))
(declaim (type htab *const-tab*) (sb-ext:always-bound *const-tab*))

(defun mk-const (n ls)
  "Intern constant N at levels LS permanently for use in persistent caches."
  (let ((h (logand (mix (mix 7 (name-hash n)) (levels-hash ls)) #x1FFFFFFF)))
    (declare (type (unsigned-byte 29) h))
    (flet ((test (x)
             (let ((x (truly-the const x)))
               (and (eq (const-name x) n)
                (let ((a (const-levels x)) (b ls))
                (loop (cond ((null a) (return (null b)))
                ((null b) (return nil))
                ((not (eq (pop a) (pop b))) (return nil)))))))))
      (declare (inline test))
      (probe-or-insert-tab *const-tab* h (x) (test x)
                (%mk-const
                (pack-info h 0 (if (some #'level-has-param ls) +has-lparam+ 0))
                n ls)))))

(defun intern-app (f a hash)
  "Intern application F A using its precomputed 32-bit HASH."
  (declare (type expr f a) (type (unsigned-byte 32) hash))
  (hashcons hash app (x)
            (and (eq (app-fn x) f) (eq (app-arg x) a))
            (%mk-app (pack-info x (max (expr-bvr f) (expr-bvr a)) fl) f a
                (1+ (get-app-num-args f)))
            (logior (expr-flags f) (expr-flags a))))

;; Most applications built while checking were built moments before (the
;; same subterm instantiated again), so the recent table answers about 70% of
;; calls.  That path is inlined into the callers.
(declaim (inline mk-app))
(defun mk-app (f a)
  "Return the interned application of F to A, using the recent-entry cache."
  (declare (type expr f a))
  (let ((hash (app-hash (expr-hash f) (expr-hash a)))
        (tab (and (not *intern-perm*) *recent-applications*)))
    (if tab
        (let* ((i (logand hash 4095)) (app (svref tab i)))
          (if (and app
                (eq (app-fn (truly-the app app)) f)
                (eq (app-arg (truly-the app app)) a))
              app
              (setf (svref tab i) (intern-app f a hash))))
        (intern-app f a hash))))

(defun mk-lam (dom body &optional bname (bi :default))
  "Intern a lambda with domain DOM, BODY and optional presentation metadata."
  (declare (type expr dom body))
  (hashcons (lam-hash (expr-hash dom) (expr-hash body)) lam (x)
            (and (eq (binder-dom x) dom) (eq (binder-body x) body))
            (%mk-lam (pack-info x (binder-bvr (expr-bvr dom) (expr-bvr body)) fl (bi-code bi))
                dom body bname)
            (logior (expr-flags dom) (expr-flags body))))

(defun mk-pi (dom body &optional bname (bi :default))
  "Intern a dependent function type with domain DOM and BODY."
  (declare (type expr dom body))
  (hashcons (pi-hash (expr-hash dom) (expr-hash body)) pi (x)
            (and (eq (binder-dom x) dom) (eq (binder-body x) body))
            (%mk-pi (pack-info x (binder-bvr (expr-bvr dom) (expr-bvr body)) fl (bi-code bi))
                dom body bname)
            (logior (expr-flags dom) (expr-flags body))))

(defun mk-binder (lamp dom body &optional bname (bi :default))
  "Intern a lambda when LAMP is true, otherwise a dependent function type."
  (if lamp (mk-lam dom body bname bi) (mk-pi dom body bname bi)))

(defun mk-let (type val body &optional bname)
  "Intern a let expression with TYPE, value VAL, BODY and optional name."
  (declare (type expr type val body))
  (hashcons (let-hash (expr-hash type) (expr-hash val) (expr-hash body)) let-e (x)
            (and (eq (let-e-type x) type)
                (eq (let-e-val x) val)
                (eq (let-e-body x) body))
            (%mk-let
             (pack-info x (max (expr-bvr type) (expr-bvr val) (binder-bvr 0 (expr-bvr body))) fl)
             type val body bname)
            (logior (expr-flags type) (expr-flags val) (expr-flags body))))

(defun mk-natlit (n)
  "Intern the natural-number literal N."
  (declare (type unsigned-byte n))
  (generic-arithmetic
    (hashcons (mix 21 (logand (sxhash n) most-positive-fixnum)) natlit (x)
              (nat= (natlit-val x) n)
              (%mk-natlit (pack-info x 0 fl) n))))

(declaim (ftype (function (string) (values (simple-array character (*)) &optional))
                to-character-string))
(defun mk-strlit (s)
  "Intern string literal S using simple character storage."
  (declare (string s))
  (let ((s (if (typep s '(simple-array character (*))) s (to-character-string s))))
    (hashcons (mix 23 (logand (sxhash s) most-positive-fixnum)) strlit (x)
              (string= (strlit-val x) s)
              (%mk-strlit (pack-info x 0 fl) s))))

(defun to-character-string (s)
  "S as a (SIMPLE-ARRAY CHARACTER (*)), copied unless it already is one."
  (declare (string s))
  (generic-arithmetic (coerce s '(simple-array character (*)))))

(defun mk-proj (sname idx struct)
  "Intern projection IDX of structure name SNAME applied to STRUCT."
  (declare (type expr struct) (fixnum idx))
  (hashcons (proj-hash sname idx (expr-hash struct)) proj (x)
            (and (eq (proj-sname x) sname)
                (= (proj-idx x) idx)
                (eq (proj-struct x) struct))
            (%mk-proj (pack-info x (expr-bvr struct) fl) sname idx struct)
            (expr-flags struct)))

(defvar *fvar-counter* 0)
(declaim (type fixnum *fvar-counter*))

(defun mk-fvar (type &optional value bname)
  "Allocate a fresh free variable with TYPE, optional VALUE and display name."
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

;;; ------------------------------------------------------------------
;;; Application helpers

(defun mk-app-list (f args)
  "Apply F successively to the expressions in list ARGS."
  (dolist (a args f)
    (setf f (mk-app f a))))

(defun mk-app-vec (f args &optional (start 0) (end (length args)))
  "Apply F to ARGS in the index interval [START, END)."
  (declare (simple-vector args) (fixnum start end))
  (loop for i from start below end
        do (setf f (mk-app f (svref args i))))
  f)

(declaim (inline get-app-fn))
(defun get-app-fn (e)
  "Return the head at the beginning of E's application spine."
  (loop while (app-p e)
        do (setf e (app-fn e)))
  e)

(declaim (ftype (function (t) (values t simple-vector &optional)) get-app-args))

(defun get-app-args (e)
  "Return E's head and a simple vector of its arguments, leftmost first."
  (let* ((n (get-app-num-args e))
         (v (make-array n)))
    (loop for i downfrom (1- n) to 0
          do (setf (svref v i) (app-arg e) e (app-fn e)))
    (values e v)))

(defun get-app-args-list (e)
  "Return E's head and a list of its arguments, leftmost first."
  (let ((args '()))
    (loop while (app-p e)
          do (push (app-arg e) args)
             (setf e (app-fn e)))
    (values e args)))

(defun is-const-of (e n)
  "Whether E is the constant named N."
  (and (const-p e) (eq (const-name e) n)))

(defun is-app-of (e n nargs)
  "Whether E applies constant N to exactly NARGS arguments."
  (declare (fixnum nargs))
  (and (= (get-app-num-args e) nargs)
       (is-const-of (get-app-fn e) n)))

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
  "Allocate a substitution table with SIZE slots and a reusable clearing log."
  (declare (type (integer 2 #.(ash most-positive-fixnum -8)) size))
  (%make-stab (make-array size :initial-element nil)
              (make-array size :initial-element nil)
              (make-array size :initial-element nil)
              (make-array (ash size -1) :element-type 'fixnum)))

(declaim (inline stab-index))
(defun stab-index (k1 k2 mask)
  "Hash expression K1 and secondary key K2 into a table with MASK."
  (declare (fixnum mask))
  (let ((h2 (typecase k2
              (fixnum (logand k2 #xFFFF))
              (null 0)
              (t (logand (expr-hash k2) #xFFFFFFFFFF)))))
    (declare (type (unsigned-byte 40) h2))
    (logand (+ (logand (expr-hash k1) #xFFFFFFFFFF) (* 40503 h2)) mask)))

(declaim (sb-ext:maybe-inline stab-get))
(defun stab-get (tab k1 k2)
  "Look up K1 and K2 in TAB, returning NIL when the entry is absent."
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
  "Move TAB's entries into new storage of SIZE slots."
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
  "Associate K1 and K2 with VAL in TAB, returning VAL."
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
  "Empty TAB while retaining its storage when its size remains reasonable."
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
  "Return a cleared substitution memo reserved for traversal DEPTH."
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

(defmacro rebuild-expr-children (e d)
  "Rebuild a node's children using the local DESCEND macro."
  `(etypecase ,e
     (app (mk-app (descend (app-fn ,e) ,d)
                (descend (app-arg ,e) ,d)))
     (lam (mk-lam (descend (binder-dom ,e) ,d)
           (descend (binder-body ,e) (1+ ,d))
           (binder-bname ,e) (binder-bi ,e)))
     (pi (mk-pi (descend (binder-dom ,e) ,d)
          (descend (binder-body ,e) (1+ ,d))
          (binder-bname ,e) (binder-bi ,e)))
     (let-e (mk-let (descend (let-e-type ,e) ,d)
             (descend (let-e-val ,e) ,d)
             (descend (let-e-body ,e) (1+ ,d))
             (let-e-bname ,e)))
     (proj (mk-proj (proj-sname ,e) (proj-idx ,e)
             (descend (proj-struct ,e) ,d)))))

(defun lift-loose-node (e s d lookup store)
  "Lift loose variables in E at depth D, memoizing through LOOKUP and STORE."
  (declare (fixnum s d) (function lookup store)
           (optimize (speed 3) (safety 0)))
  (macrolet ((descend (child depth)
               `(lift-loose-node ,child s ,depth lookup store)))
    (if (<= (expr-bvr e) d)
        e
        (or (funcall lookup e d)
            (funcall store e d
              (etypecase e
                (bvar (mk-bvar (+ (bvar-idx e) s)))
                (t (rebuild-expr-children e d))))))))

(defun lift-loose (e s &optional (d 0))
  "Increase loose bvars >= d by s."
  (declare (fixnum s d))
  (if (or (= s 0) (<= (expr-bvr e) d))
      e
      (with-memo (lookup store)
        (lift-loose-node e s d #'lookup #'store))))

(defun instantiate-slice-node (e subst n start d lookup store)
  "Instantiate one node of E from a reversed substitution slice."
  (declare (simple-vector subst) (fixnum n start d)
           (function lookup store))
  (cond ((<= (expr-bvr e) d) e)
        ((bvar-p e)
         (let ((j (the fixnum (- (bvar-idx e) d))))
           (if (< j n)
               (let ((v (svref subst (the fixnum (+ start (- n 1 j))))))
                (if (or (zerop d) (not (has-loose-bvars-p v))) v (lift-loose v d)))
               (mk-bvar (the fixnum (- (bvar-idx e) n))))))
        (t (instantiate-slice-children e subst n start d lookup store))))

(defun instantiate-slice-children (e subst n start d lookup store)
  "Rebuild E's substituted children with memoized recursive calls."
  (declare (simple-vector subst) (fixnum n start d)
           (function lookup store))
  ;; Keep children without loose bvars at this depth without a recursive call.
  (macrolet ((descend (child depth)
               `(let ((child ,child) (depth ,depth))
                (declare (fixnum depth))
                (if (<= (expr-bvr child) depth)
                child
                (instantiate-slice-node child subst n start depth lookup store)))))
    (or (funcall lookup e d)
        (funcall store e d (rebuild-expr-children e d)))))

(defun instantiate-slice (e subst n start)
  "Replace loose bvar j (relative) by subst[start+n-1-j] for j<n; lower others by n.
SUBST[START..START+N) lists the values outermost binder first."
  (declare (simple-vector subst) (fixnum n start))
  (if (or (= n 0) (not (has-loose-bvars-p e)))
      e
      (with-memo (lookup store)
        (instantiate-slice-node e subst n start 0 #'lookup #'store))))


;; Records contain the immutable expression, substitution length, result
;; and up to thirteen arguments (innermost first). A collision evicts a record.
(defconstant +subst-record+ 16)
(defun make-subst-cache ()
  "Allocate the direct-mapped reverse-substitution result cache."
  (make-array (* +subst-record+ 32768) :initial-element nil))
(defvar *subst-cache* (make-subst-cache))
(declaim (type simple-vector *subst-cache*) (sb-ext:always-bound *subst-cache*))
;; The records fill 4 MB, so reading one usually misses the L2 cache, and
;; most probes find another substitution there.  A 32-bit tag per record,
;; kept apart in 128 KB, turns those probes away without the record.
(deftype subst-tags () '(simple-array (unsigned-byte 32) (32768)))
(defun make-subst-tags ()
  "Allocate zeroed cache tags for rejecting substitution collisions cheaply."
  (make-array 32768 :element-type '(unsigned-byte 32) :initial-element 0))
(defvar *subst-tags* (make-subst-tags))
(declaim (type subst-tags *subst-tags*) (sb-ext:always-bound *subst-tags*))

(declaim (inline expr-hash*))
(defun expr-hash* (v)
  "Return V's expression hash, treating an uninitialized cache slot as zero."
  (if v (expr-hash v) 0))

(declaim (inline substitution-cache-hit-p))
(defun substitution-cache-hit-p (tab tags slot i e k subst end tag)
  "Whether the selected cache record contains exactly this substitution."
  (declare (simple-vector tab subst) (subst-tags tags)
           (fixnum slot i k end) (type (unsigned-byte 32) tag))
  (and (= (aref tags slot) tag)
       (eq (svref tab i) e)
       (eql (svref tab (+ i 1)) k)
       (loop for j of-type fixnum from 0 below k
             always (eq (svref tab (+ i 3 j)) (svref subst (- end 1 j))))))

(declaim (inline record-substitution-result))
(defun record-substitution-result (tab tags slot i e k subst end tag result)
  "Record RESULT and all key expressions in the selected substitution slot."
  (declare (simple-vector tab subst) (subst-tags tags)
           (fixnum slot i k end) (type (unsigned-byte 32) tag))
  (setf (aref tags slot) tag
        (svref tab i) e (svref tab (+ i 1)) k (svref tab (+ i 2)) result)
  (dotimes (j k)
    (setf (svref tab (+ i 3 j)) (svref subst (- end 1 j))))
  result)

(declaim (inline instantiate-rev-cached))
(defun instantiate-rev-cached (e subst n start k)
  "Instantiate a small temporary substitution through the direct-mapped cache."
  (declare (simple-vector subst) (fixnum n start k))
  (let* ((end (+ start n))
         (h1 (expr-hash e)) (h2 (expr-hash* (svref subst (- end 1))))
         (slot (logand 32767 (logxor h1 h2)))
         (tag (logand #xFFFFFFFF (+ h1 (* 40503 h2) k)))
         (tags *subst-tags*) (i (* +subst-record+ slot)) (tab *subst-cache*))
    (declare (fixnum end i slot) (type (unsigned-byte 32) h1 h2 tag))
    (if (substitution-cache-hit-p tab tags slot i e k subst end tag)
        (svref tab (+ i 2))
        (record-substitution-result
         tab tags slot i e k subst end tag (instantiate-slice e subst n start)))))

(defun instantiate-rev (e subst &optional (n (length subst)) (start 0))
  "Replace the N outermost variables using reversed SUBST from index START."
  (declare (simple-vector subst) (fixnum n start))
  (let* ((bvr (expr-bvr e)) (k (min n bvr)))
    (declare (fixnum k))
    (cond ((zerop k) e)
          ((or (> k 13) *intern-perm*) (instantiate-slice e subst n start))
          ((bvar-p e)
           (let ((idx (bvar-idx e)))
             (if (< idx n)
                (svref subst (- (+ start n) 1 idx))
                (mk-bvar (- idx n)))))
          (t (instantiate-rev-cached e subst n start k)))))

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
  "Replace the outermost loose variable of E with V."
  (let ((s (make-array 1)))
    (setf (svref s 0) v)
    (instantiate-rev e s 1)))

(defun abstract-fvars-node (e fvars n d lookup store)
  "Abstract free variables in one node at binder depth D with memoization."
  (declare (simple-vector fvars) (fixnum n d) (function lookup store)
           (optimize (speed 3) (safety 0)))
  (macrolet ((descend (child depth)
               `(abstract-fvars-node ,child fvars n ,depth lookup store)))
    (if (not (has-fvar-p e))
        e
        (or (funcall lookup e d)
            (funcall store e d
              (etypecase e
                (fvar (let ((k (position e fvars :end n :test #'eq)))
                (if k (mk-bvar (+ d (- n 1 k))) e)))
                (t (rebuild-expr-children e d))))))))

(defun abstract-fvars (e fvars &optional (n (length fvars)))
  "Replace fvars[k] by bvar (d + n-1-k)."
  (declare (simple-vector fvars) (fixnum n))
  (if (or (= n 0) (not (has-fvar-p e)))
      e
      (with-memo (lookup store)
        (abstract-fvars-node e fvars n 0 #'lookup #'store))))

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
  "Close BODY over list FVARS using dependent function types."
  (declare (list fvars))
  (mk-binding-fvars nil (coerce fvars 'simple-vector) body))
(defun mk-lambda-fvars (fvars body)
  "Close BODY over list FVARS using lambda binders."
  (declare (list fvars))
  (mk-binding-fvars t (coerce fvars 'simple-vector) body))

;; Each worker reuses permanent subtrees across constant instantiations.
;; Identity checks on both the source node and the complete substitution
;; distinguish collisions. The per-traversal memo still handles large DAGs.
(defvar *universe-substitutions* nil)
(defvar *universe-keys* nil)
(declaim (type (or null simple-vector) *universe-substitutions* *universe-keys*))

(defun universe-substitution-key (params levels)
  "Return a stable cache key for universe PARAMS paired with LEVELS."
  (let* ((hash (logxor (name-hash (first params)) (levels-hash levels)))
         (i (logand 1023 hash)) (old (svref *universe-keys* i)))
    (if (and old (equal params (cadr old)) (equal levels (cddr old))) old
        (setf (svref *universe-keys* i) (list* hash params levels)))))

(defun instantiate-level-list (old params levels)
  "Instantiate every universe level in list OLD."
  (loop for level in old
        collect (level-instantiate level params levels)))

(defmacro with-lparams-descent (&body body)
  "Provide a local DESCEND form for universe substitution in expression nodes."
  `(macrolet ((descend (node)
                `(instantiate-lparams-node ,node params levels cache tag seed lookup store)))
     ,@body))

(defun instantiate-lparams-app (e params levels cache tag seed lookup store)
  "Instantiate universe parameters below an application without changing its identity unnecessarily."
  (with-lparams-descent
    (let ((fn (descend (app-fn e)))
          (arg (descend (app-arg e))))
      (cond ((and (eq fn (app-fn e)) (eq arg (app-arg e))) e)
            (*intern-perm* (raw-app fn (expr-info fn) arg (expr-info arg)))
            (t (mk-app fn arg))))))

(defun instantiate-lparams-binder (e params levels cache tag seed lookup store)
  "Instantiate a lambda or pi's domain and body, preserving its binder metadata."
  (with-lparams-descent
    (let ((dom (descend (binder-dom e)))
          (body (descend (binder-body e))))
      (cond ((and (eq dom (binder-dom e)) (eq body (binder-body e))) e)
            (*intern-perm*
             (if (lam-p e)
                (raw-lam dom (expr-info dom) body (expr-info body) (binder-bname e) (binder-bi e))
                (raw-pi dom (expr-info dom) body (expr-info body) (binder-bname e) (binder-bi e))))
            ((lam-p e) (mk-lam dom body (binder-bname e) (binder-bi e)))
            (t (mk-pi dom body (binder-bname e) (binder-bi e)))))))

(defun instantiate-lparams-let (e params levels cache tag seed lookup store)
  "Instantiate universe parameters in a let's type, value and body."
  (with-lparams-descent
    (let ((type (descend (let-e-type e)))
          (value (descend (let-e-val e)))
          (body (descend (let-e-body e))))
      (if (and (eq type (let-e-type e)) (eq value (let-e-val e)) (eq body (let-e-body e)))
          e
          (mk-let type value body (let-e-bname e))))))

(defun instantiate-lparams-proj (e params levels cache tag seed lookup store)
  "Instantiate universe parameters in a projection's structure expression."
  (with-lparams-descent
    (let ((struct (descend (proj-struct e))))
      (if (eq struct (proj-struct e))
          e
          (mk-proj (proj-sname e) (proj-idx e) struct)))))

(defun instantiate-lparams-compute (e params levels cache tag seed lookup store)
  "Instantiate one expression node after its traversal memo has missed."
  (declare (list params levels) (fixnum seed) (function lookup store))
  (or (funcall lookup e 0)
      (funcall store e 0
        (etypecase e
          (sort (let ((level (level-instantiate (sort-level e) params levels)))
                (if (eq level (sort-level e)) e (mk-sort level))))
          (const (let* ((old (const-levels e)) (new (instantiate-level-list old params levels)))
                (if (equal old new) e (mk-const (const-name e) new))))
          (app (instantiate-lparams-app e params levels cache tag seed lookup store))
          (binder (instantiate-lparams-binder e params levels cache tag seed lookup store))
          (let-e (instantiate-lparams-let e params levels cache tag seed lookup store))
          (proj (instantiate-lparams-proj e params levels cache tag seed lookup store))
          (fvar e)))))

(declaim (inline instantiate-lparams-cached))
(defun instantiate-lparams-cached (e params levels cache tag seed lookup store)
  "Instantiate E using the identity-and-tag universe substitution cache."
  (declare (simple-vector cache) (list params levels) (fixnum seed)
           (function lookup store) (optimize (speed 3) (safety 0)))
  (let ((i (* 4 (logand 8191 (logxor (expr-hash e) seed)))))
    (if (and (eq (svref cache i) e) (eq (svref cache (+ i 1)) tag))
        (svref cache (+ i 2))
        (let ((result
                (instantiate-lparams-compute e params levels cache tag seed lookup store)))
          (setf (svref cache i) e
                (svref cache (+ i 1)) tag
                (svref cache (+ i 2)) result)))))

(defun instantiate-lparams-node (e params levels cache tag seed lookup store)
  "Instantiate universe parameters below E when its cached flags require it."
  (declare (list params levels) (fixnum seed) (function lookup store)
           (optimize (speed 3) (safety 0)))
  (if (not (has-lparam-p e))
      e
      (if cache
          (instantiate-lparams-cached e params levels cache tag seed lookup store)
          (instantiate-lparams-compute e params levels cache tag seed lookup store))))

(defun instantiate-lparams (e params levels)
  "Substitute LEVELS for universe parameter names PARAMS throughout E."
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
          (instantiate-lparams-node e params levels cache tag seed #'lookup #'store)))))

(defmacro push-expr-children (node work)
  "Push NODE's children on WORK rightmost first for depth-first traversal."
  `(typecase ,node
    (app (vector-push-extend (app-arg ,node) ,work)
         (vector-push-extend (app-fn ,node) ,work))
    (binder (vector-push-extend (binder-body ,node) ,work)
            (vector-push-extend (binder-dom ,node) ,work))
    (let-e (vector-push-extend (let-e-body ,node) ,work)
           (vector-push-extend (let-e-val ,node) ,work)
           (vector-push-extend (let-e-type ,node) ,work))
    (proj (vector-push-extend (proj-struct ,node) ,work))))

(defmacro do-expr-nodes ((node root &key (prune t)) &body body)
  "Visit unseen expression nodes depth-first, from left to right.
PRUNE is evaluated with NODE bound before the node is recorded as seen."
  (let ((work (gensym "WORK")) (seen (gensym "SEEN")))
    `(let ((,work (make-array 32 :adjustable t :fill-pointer 0))
           (,seen (make-hash-table :test 'eq)))
       (vector-push-extend ,root ,work)
       (loop until (zerop (fill-pointer ,work))
             do (let ((,node (vector-pop ,work)))
                (when (and ,prune (not (gethash ,node ,seen)))
                (setf (gethash ,node ,seen) t)
                ,@body
                (push-expr-children ,node ,work)))))))

(defun expr-has-const-p (e pred)
  "Does E contain a constant whose name satisfies PRED?"
  (declare (function pred))
  (do-expr-nodes (node e)
    (when (and (const-p node) (funcall pred (const-name node)))
      (return-from expr-has-const-p t)))
  nil)

(defun expr-has-fvar-in (e fvset)
  "Does E contain any fvar in the list FVSET?"
  (and (has-fvar-p e)
       (progn
         (do-expr-nodes (node e :prune (has-fvar-p node))
           (when (and (fvar-p node) (member node fvset :test #'eq))
             (return-from expr-has-fvar-in t)))
         nil)))

;;; Structural equality (EQ fast path; full check needed across the temp-table reset).
(declaim (inline binder-expr-equal))
(defun binder-expr-equal (a b)
  "Whether binders A and B have structurally equal domains and bodies."
  (and (expr-equal (binder-dom a) (binder-dom b))
       (expr-equal (binder-body a) (binder-body b))))

(defun expr-equal (a b)
  "Whether expressions A and B have the same kernel-level structure."
  (or (eq a b)
      (and (= (expr-hash a) (expr-hash b))
           (typecase a
             (bvar (and (bvar-p b) (= (bvar-idx a) (bvar-idx b))))
             (sort (and (sort-p b) (eq (sort-level a) (sort-level b))))
             (const (and (const-p b) (eq (const-name a) (const-name b))
                (equal (const-levels a) (const-levels b))))
             (app (and (app-p b) (expr-equal (app-fn a) (app-fn b)) (expr-equal (app-arg a) (app-arg b))))
             (lam (and (lam-p b) (binder-expr-equal a b)))
             (pi (and (pi-p b) (binder-expr-equal a b)))
             (let-e (and (let-e-p b) (expr-equal (let-e-type a) (let-e-type b))
                (expr-equal (let-e-val a) (let-e-val b)) (expr-equal (let-e-body a) (let-e-body b))))
             (natlit (and (natlit-p b) (nat= (natlit-val a) (natlit-val b))))
             (strlit (and (strlit-p b) (string= (strlit-val a) (strlit-val b))))
             (proj (and (proj-p b) (eq (proj-sname a) (proj-sname b)) (= (proj-idx a) (proj-idx b))
                (expr-equal (proj-struct a) (proj-struct b))))
             (t nil)))))

;;; ------------------------------------------------------------------
;;; Printing (for diagnostics only)

(defun write-const-expr (e stream)
  "Print constant E and any universe arguments to STREAM."
  (format stream "~A" (name-to-string (const-name e)))
  (when (const-levels e)
    (format stream ".{~{~A~^, ~}}" (mapcar #'level-to-string (const-levels e)))))

(defun write-app-expr (e depth stream)
  "Print E as an application spine, decreasing the remaining DEPTH."
  (declare (fixnum depth))
  (multiple-value-bind (fn args) (get-app-args-list e)
    (write-string "(" stream)
    (write-expr fn (1- depth) stream)
    (dolist (arg args)
      (write-string " " stream)
      (write-expr arg (1- depth) stream))
    (write-string ")" stream)))

(defun write-lam-expr (e depth stream)
  "Print lambda E using its domain as diagnostic binder information."
  (declare (fixnum depth))
  (write-string "(fun " stream)
  (write-expr (binder-dom e) (1- depth) stream)
  (write-string " => " stream)
  (write-expr (binder-body e) (1- depth) stream)
  (write-string ")" stream))

(defun write-pi-expr (e depth stream)
  "Print dependent function type E with an arrow."
  (declare (fixnum depth))
  (write-string "((" stream)
  (write-expr (binder-dom e) (1- depth) stream)
  (write-string ") -> " stream)
  (write-expr (binder-body e) (1- depth) stream)
  (write-string ")" stream))

(defun write-let-expr (e depth stream)
  "Print the type, value and body of let expression E."
  (declare (fixnum depth))
  (write-string "(let " stream)
  (write-expr (let-e-type e) (1- depth) stream)
  (write-string " := " stream)
  (write-expr (let-e-val e) (1- depth) stream)
  (write-string "; " stream)
  (write-expr (let-e-body e) (1- depth) stream)
  (write-string ")" stream))

(defun write-proj-expr (e depth stream)
  "Print projection E using Lean's one-based field index."
  (declare (fixnum depth))
  (write-expr (proj-struct e) (1- depth) stream)
  (format stream ".~D" (1+ (proj-idx e))))

(defun write-expr (e depth stream)
  "Print expression E to STREAM, replacing nodes below DEPTH with an ellipsis."
  (declare (fixnum depth))
  (if (<= depth 0)
      (write-string "…" stream)
      (etypecase e
        (bvar (format stream "#~D" (bvar-idx e)))
        (fvar (format stream "~A@~D" (or (fvar-bname e) "x") (fvar-id e)))
        (sort (format stream "Sort ~A" (level-to-string (sort-level e))))
        (const (write-const-expr e stream))
        (app (write-app-expr e depth stream))
        (lam (write-lam-expr e depth stream))
        (pi (write-pi-expr e depth stream))
        (let-e (write-let-expr e depth stream))
        (natlit (format stream "~D" (natlit-val e)))
        (strlit (format stream "~S" (strlit-val e)))
        (proj (write-proj-expr e depth stream)))))

(defun expr-to-string (e &optional (depth 12))
  "Render E as a diagnostic string with the specified printing DEPTH."
  (declare (fixnum depth))
  (with-output-to-string (stream)
    (write-expr e depth stream)))

(defmethod print-object ((e expr) s)
  "Print a bounded diagnostic rendering of expression E to S."
  (write-string (expr-to-string e 6) s))
