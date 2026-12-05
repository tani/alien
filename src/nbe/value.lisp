(in-package #:clean-nbe)
(declaim (optimize (speed 3) (safety 0) (debug 0) (space 0) (compilation-speed 0)))

;;; Values, environments, universe substitutions and the tables that
;;; hash-cons them.
;;;
;;; The checker runs on one thread, so its state lives in global variables
;;; (DEFGLOBAL reads cost one load, where a special variable costs a
;;; thread-local lookup).  Every table is rebuilt by NBE-RESET: when a
;;; worker arena is rewound, after a rejection, and before the first
;;; declaration.

(defmacro defglobal (name value &optional type)
  `(progn (sb-ext:define-load-time-global ,name ,value)
          ,@(when type `((declaim (type ,type ,name))))))

(defmacro expr-case (e &body clauses)
  "TYPECASE on the expression variable E, testing the clauses in order.
SBCL compiles a TYPECASE over many structure types into a cached
dispatch whose misses go through a full call; a chain of layout tests
ordered by frequency is cheaper."
  (check-type e symbol)
  `(cond ,@(loop for (type . body) in clauses
                 collect (if (eq type t) `(t ,@body) `((typep ,e ',type) ,@body)))))

(defmacro symbolicate (&rest parts)
  `(intern (format nil "~{~A~}" (list ,@parts)) '#:clean-nbe))

;;; Counters for profiling, compiled in when :NBE-STATS is on *FEATURES*.
(eval-when (:compile-toplevel :load-toplevel :execute)
  (defparameter *stat-names*
    '(:ev-closed :ev-closed-miss :ev-open :ev-open-miss :app :app-miss :push :push-miss
      :frame :frame-miss :grow :infer :infer-miss :deq :deq-slow :whnf :whnf-miss
      :whnf-core-miss :unfold :lam :lam-miss :trim :prune-miss :inst :inst-miss :type-miss
      :session :probe :probe-fail :eproj :eproj-hit :iproj :iproj-hit :app-probe :frame-probe :grow-slots :grow-probe :app-len :app-old :frame-len
      :derive :derive-fail :fire :fire-miss)))
(defglobal **stats** (make-array 64 :element-type 'fixnum :initial-element 0))
(defmacro stat (name)
  (if (member :nbe-stats *features*)
      `(incf (aref (the (simple-array fixnum (64)) **stats**) ,(position name *stat-names*)))
      nil))
(defmacro stat-add (name k)
  (if (member :nbe-stats *features*)
      `(incf (aref (the (simple-array fixnum (64)) **stats**) ,(position name *stat-names*)) ,k)
      nil))
(defun report-stats ()
  (when (member :nbe-stats *features*)
    (loop for n in *stat-names* for i from 0
          do (format *error-output* "~&stat ~(~A~) ~D~%" n (aref **stats** i)))))

;;; ------------------------------------------------------------------
;;; Identities.  Every value, environment, substitution and thunk has an
;;; id, which keys the tables (addresses would move under the collector).
;;; Ids from different sessions may coincide; tables compare keys with EQ.

(defglobal **next-id** 1 (unsigned-byte 56))

(declaim (inline new-id))
(defun new-id ()
  (let ((i **next-id**))
    (setf **next-id** (logand (1+ i) #xFFFFFFFFFFFFFF))
    i))

;; Table hashes fold words FxHash-style, an add and a multiply each, and
;; finish by folding the high half into the low bits the tables index by.
(defconstant +hk+ #xf1357aea2e62a9c5)
;; The multiplier is read from a constant vector: two loads, where an
;; immediate takes four instructions to build on arm64.
(defmacro hk ()
  `(aref (the (simple-array (unsigned-byte 64) (1))
              (load-time-value (make-array 1 :element-type '(unsigned-byte 64)
                                             :initial-element +hk+)
                               t))
         0))
(declaim (inline hfold hfin))
(defun hfold (h w)
  (declare (type (unsigned-byte 64) h) (type (and fixnum unsigned-byte) w))
  (logand (* (logand (+ h w) #xFFFFFFFFFFFFFFFF) (hk)) #xFFFFFFFFFFFFFFFF))
(defun hfin (h)
  (declare (type (unsigned-byte 64) h))
  (logand (logxor h (ash h -32)) most-positive-fixnum))
;; HFOLD with the multiplier K in a variable, loaded once per hash.
(defmacro hfold-k (h w k)
  `(logand (* (logand (+ ,h (the (and fixnum unsigned-byte) ,w)) #xFFFFFFFFFFFFFFFF) ,k)
           #xFFFFFFFFFFFFFFFF))
(defmacro with-hk ((k) &body body)
  `(let ((,k (hk))) (declare (type (unsigned-byte 64) ,k)) ,@body))
(defmacro hash2 (a b)
  `(with-hk (%k) (hfin (hfold-k (hfold-k 0 ,a %k) ,b %k))))
(defmacro hash3 (a b c)
  `(with-hk (%k) (hfin (hfold-k (hfold-k (hfold-k 0 ,a %k) ,b %k) ,c %k))))
(defmacro hash4 (a b c d)
  `(with-hk (%k) (hfin (hfold-k (hfold-k (hfold-k (hfold-k 0 ,a %k) ,b %k) ,c %k) ,d %k))))

;;; ------------------------------------------------------------------
;;; Values

(defconstant +sort+ 0)
(defconstant +pi+ 1)
(defconstant +lam+ 2)
(defconstant +nat+ 3)
(defconstant +str+ 4)
(defconstant +const+ 5)
(defconstant +local+ 6)
(defconstant +proj+ 7)
(defconstant +app+ 8)

;; BITS packs the id, the kind (4 bits) and whether the value mentions a
;; local (OPEN).
(defmacro value-bits (kind open)
  `(logior (ash (new-id) 5) (ash ,kind 1) (if ,open 1 0)))

(defstruct (val (:constructor nil) (:copier nil) (:predicate nil))
  (bits 0 :type fixnum)
  (ty nil))                             ; memoized type

(declaim (inline vkind vopen vid neutral-p))
(defun vkind (v) (ldb (byte 4 1) (val-bits v)))
(defun vopen (v) (logbitp 0 (val-bits v)))
(defun vid (v) (ash (val-bits v) -5))
(defun neutral-p (v) (>= (vkind v) +const+))

(defstruct (vsort (:include val) (:constructor %vsort (bits level)) (:copier nil) (:predicate nil))
  (level nil :type level))

;;; A closure: the body is evaluated (or, when TYPED, inferred) in ENV
;;; extended with the argument, under the universe substitution SUB.
(defstruct (vpi (:include val) (:constructor %vpi (bits dom env sub body typed))
                (:copier nil) (:predicate nil))
  (dom nil :type val)
  (env nil)
  (sub nil)
  (body nil :type expr)
  (typed nil)
  (inst-arg nil)
  (inst-result nil))

(defstruct (vlam (:include val) (:constructor %vlam (bits dom env sub body typed))
                 (:copier nil) (:predicate nil))
  (dom nil)                             ; a LAZY
  (env nil)
  (sub nil)
  (body nil :type expr)
  (typed nil))

(defstruct (vnat (:include val) (:constructor %vnat (bits n)) (:copier nil) (:predicate nil))
  (n 0 :type unsigned-byte))

(defstruct (vstr (:include val) (:constructor %vstr (bits s)) (:copier nil) (:predicate nil))
  (s (make-string 0 :element-type 'character) :type (simple-array character (*))))

;;; Neutrals: a head (a constant, a local or a projection) or an application
;;; of one to arguments.  Each keeps memos of its weak head normal forms and
;;; its delta unfolding (0 while unknown).
(defstruct (vneu (:include val) (:constructor nil) (:copier nil) (:predicate nil))
  (wc nil)
  (wh nil)
  (uf 0))

(defstruct (vconst (:include vneu) (:constructor %vconst (bits name levels))
                   (:copier nil) (:predicate nil))
  (name nil :type name)
  (levels nil :type list)
  (body 0)                              ; the definition's body at these levels
  ;; Unfoldings so far (a fixnum), then the derived rule (see derive.lisp)
  ;; or :NEVER.
  (hot 0)
  (delta 0))                            ; see UNFOLDABLE

(defstruct (vlocal (:include vneu) (:constructor %vlocal (bits type value))
                   (:copier nil) (:predicate nil))
  (type nil)
  (value nil))

(defstruct (vproj (:include vneu) (:constructor %vproj (bits sname idx struct))
                  (:copier nil) (:predicate nil))
  (sname nil :type name)
  (idx 0 :type fixnum)
  (struct nil :type val))

(defstruct (vapp (:include vneu) (:constructor %vapp (bits head args hash))
                 (:copier nil) (:predicate nil))
  (head nil :type vneu)                 ; a constant, local or projection
  (args #() :type simple-vector)
  (hash 0 :type (unsigned-byte 64) :read-only t))

(declaim (sb-ext:freeze-type val vsort vpi vlam vnat vstr vneu vconst vlocal vproj vapp))

(declaim (inline head-of args-of nargs))
(defun head-of (v) (if (= (vkind v) +app+) (vapp-head (truly-the vapp v)) v))
(defun args-of (v) (if (= (vkind v) +app+) (vapp-args (truly-the vapp v)) #()))
(defun nargs (v) (if (= (vkind v) +app+) (length (vapp-args (truly-the vapp v))) 0))

(defun dummy-value () (%vsort (value-bits +sort+ nil) *level-zero*))
(defglobal **dummy** (dummy-value))

;;; Thunks for lambda domains, forced only when a type is needed.
(defstruct (lazy (:constructor %lazy (id env sub expr)) (:copier nil) (:predicate nil))
  (id 0 :type fixnum)
  (env nil)
  (sub nil)
  (expr nil :type expr)
  (val nil))

;;; ------------------------------------------------------------------
;;; Environments.  A run of up to +RUN+ pushed values (ENODE, HEAD the
;;; innermost) sits on a frame (EFRAME, VALS innermost first) or the empty
;;; environment.  Pushes are hash-consed, so environments are compared by
;;; identity.

(defconstant +run+ 64)

;;; DEPTH, the nodes in the run down to the frame (0 for a frame), tells
;;; the two apart without a layout test.
(defstruct (env (:constructor nil) (:copier nil) (:predicate nil))
  (bits 0 :type fixnum)                 ; id and OPEN
  (depth 0 :type fixnum))

(defstruct (enode (:include env) (:constructor %enode (bits depth head tail base)) (:copier nil)
                  (:predicate nil))
  (head nil :type val)
  (tail nil :type env)
  (base nil :type env))                 ; the frame below the run

(defstruct (eframe (:include env) (:constructor %eframe (bits vals)) (:copier nil))
  (vals #() :type simple-vector))

(declaim (sb-ext:freeze-type env enode eframe))

(declaim (inline env-id env-open enode-p))
(defun env-id (e) (ash (env-bits e) -1))
(defun env-open (e) (logbitp 0 (env-bits e)))
(defun enode-p (e) (/= 0 (env-depth (truly-the env e))))

(defglobal **empty-env** (%eframe 0 #()))

(declaim (inline env-size))
(defun env-size (e)
  (let ((d (env-depth e)))
    (if (/= d 0)
        (fx+ d (length (eframe-vals (truly-the eframe (enode-base (truly-the enode e))))))
        (length (eframe-vals (truly-the eframe e))))))

(declaim (ftype (function (t) nil) unbound-bvar))
(defun unbound-bvar (i)
  (declare (ignore i))
  (kfail "unexpected bound variable"))

(declaim (inline env-get))
(defun env-get (env i)
  (declare (fixnum i))
  (loop
    (let ((d (env-depth (truly-the env env))))
      (declare (fixnum d))
      (cond ((< i d)
             (loop repeat i do (setf env (enode-tail (truly-the enode env))))
             (return (enode-head (truly-the enode env))))
            ((/= d 0) (setf i (- i d) env (enode-base (truly-the enode env))))
            (t (let ((vals (eframe-vals (truly-the eframe env))))
                 (return (if (< i (length vals)) (svref vals i) (unbound-bvar i)))))))))

;;; ------------------------------------------------------------------
;;; Universe substitutions.  The identity is the empty substitution: the
;;; declaration's own parameters stay symbolic, so values evaluated under it
;;; are shared by every declaration.

(defstruct (sub (:constructor %sub (id params levels)) (:copier nil) (:predicate nil))
  (id 0 :type fixnum)
  (params nil :type list)               ; names
  (levels nil :type list))

(defglobal **id-sub** (%sub 0 nil nil))

(declaim (inline id-sub-p))
(defun id-sub-p (s) (eq s **id-sub**))

(declaim (inline levels=))
(defun levels= (a b)
  (loop (cond ((null a) (return (null b)))
              ((null b) (return nil))
              ((not (eq (pop a) (pop b))) (return nil)))))

(defun levels-hash (ls)
  (let ((h 29))
    (declare (type (unsigned-byte 64) h))
    (dolist (l ls) (setf h (hfold h (level-hash l))))
    (hfin h)))

;;; ------------------------------------------------------------------
;;; Stores without the collector's card mark, for vectors it scans whole
;;; anyway: those in an arena (the session tables: NBE-RESET puts them in
;;; one), on the stack, or allocated since the last allocation point.  The
;;; value passes through a raw register, which is sound while no other
;;; thread can move it meanwhile: the checker runs on one thread, and most
;;; values are in arenas, where nothing moves.

(defmacro raw-set (vec i val)
  `(setf (sb-kernel:%vector-raw-bits ,vec ,i) (sb-kernel:get-lisp-obj-address ,val)))
(defmacro svref-set (vec i val) `(setf (svref ,vec ,i) ,val))

;;; When no arena is current (a small input is checked without a worker
;;; arena), the tables go to the checker's own.
(defglobal **table-arena** nil)

(defun table-arena ()
  (or **table-arena** (setf **table-arena** (sb-vm:new-arena (ash 1 26) (ash 1 26) 1000))))

(defmacro in-table-arena (&body body)
  "BODY's value, allocated in the current arena, or in the table arena."
  `(flet ((body () ,@body))
     (declare (dynamic-extent #'body))
     (if (sb-vm::arena-p (sb-vm::thread-current-arena))
         (body)
         (sb-vm:with-arena ((table-arena)) (body)))))

;;; ------------------------------------------------------------------
;;; Tables.  An MTAB is open-addressed on a flat vector of entries
;;; [hash key... value]; 0 in the hash slot marks a free entry, so a new
;;; vector needs no fill (fresh memory is zeroed).  Stored hashes carry
;;; +HASH-TAG+, which keeps them nonzero.

(defconstant +hash-tag+ (ash 1 61))
(defmacro tag-hash (h) `(logior ,h +hash-tag+))

;;; A table emptied after every declaration logs where its first +LOG+
;;; entries went: [count index...], a count above +LOG+ meaning that some
;;; went unlogged or moved (the table grew).  While the log holds every
;;; entry, emptying the table clears those entries alone.
(defconstant +log+ 16)
(deftype mtab-log () '(simple-array fixnum (#.(1+ +log+))))

(defmacro grow-limit (mask) `(ash ,mask -1)) ; grow at half full

(defstruct (mtab (:constructor %make-mtab (vec mask stride &aux (limit (grow-limit mask))))
                 (:copier nil) (:predicate nil))
  (vec #() :type simple-vector)
  (mask 0 :type fixnum)                 ; entries - 1
  (stride 0 :type fixnum)
  (count 0 :type fixnum)
  (limit 0 :type fixnum)                ; the count at which it grows
  (log nil))                            ; see MTAB-CLEAR

;;; The entries each session table held at the last session handoff let the
;;; next session start with enough room instead of regrowing.  Remember the
;;; counts, not the capacities, so growth overshoot does not accumulate.
;;; DEFINE-SESSION-ROOTS below derives these arrays' common size and indices.

(defun make-mtab (stride &optional (entries 1024))
  (declare (type (unsigned-byte 4) stride) (type (unsigned-byte 48) entries))
  (%make-mtab (make-array (* stride entries) :initial-element 0) (1- entries) stride))

(defun mtab-grow (tab)
  (stat :grow)
  #+nbe-stats (format *error-output* "~&grow stride ~D to ~D count ~D~%" (mtab-stride tab) (* 2 (1+ (mtab-mask tab))) (mtab-count tab))
  (let* ((old (mtab-vec tab)) (stride (mtab-stride tab))
         (n (* 2 (1+ (mtab-mask tab)))) (mask (1- n))
         (new (in-table-arena (make-array (* stride n) :initial-element 0))))
    (declare (simple-vector old new) (fixnum stride n mask))
    (when (mtab-log tab) (setf (aref (the mtab-log (mtab-log tab)) 0) (1+ +log+)))
    (loop for b of-type fixnum from 0 below (length old) by stride
          for h = (svref old b)
          unless (eql h 0)
            do (stat :grow-slots)
               (let ((i (logand (the fixnum h) mask)))
                 (declare (fixnum i))
                 (loop until (eql (svref new (* i stride)) 0)
                       do (stat :grow-probe)
                          (setf i (logand (1+ i) mask)))
                 (let ((d (* i stride)))
                   (declare (fixnum d))
                   (if (= stride 2)
                       (progn (raw-set new d h)
                              (raw-set new (1+ d) (svref old (1+ b))))
                       (dotimes (k stride)
                         (raw-set new (+ d k) (svref old (+ b k))))))))
    (setf (mtab-vec tab) new (mtab-mask tab) mask (mtab-limit tab) (grow-limit mask))))

(defun mtab-clear (tab)
  (let ((log (mtab-log tab)) (n (mtab-count tab)))
    (declare (type (or null mtab-log) log) (fixnum n))
    (when (plusp n)
      (if (and log (<= n +log+) (= (aref log 0) n))
          (let ((vec (mtab-vec tab)) (stride (mtab-stride tab)))
            (declare (simple-vector vec) (fixnum stride))
            (loop for j of-type fixnum from 1 to n
                  do (let ((b (aref log j)))
                       (dotimes (k stride) (setf (svref vec (+ b k)) 0)))))
          (fill (mtab-vec tab) 0))
      (setf (mtab-count tab) 0))
    (when log (setf (aref log 0) 0))))

(defmacro define-mtab (spec &rest keys)
  "Define NAME-GET (TAB HASH KEY...) and NAME-PUT (TAB HASH KEY... VALUE).
SPEC is NAME, or (NAME :BARRIER T) for a table that may live on the heap
(stores into the others skip the card mark), or (NAME :LOG T) for a table
that logs its first entries for MTAB-CLEAR.  Each key is a variable or
(VARIABLE TEST TYPE); TEST defaults to EQ and TYPE may be omitted."
  (let* ((name (if (consp spec) (first spec) spec))
         (barrier (and (consp spec) (getf (rest spec) :barrier)))
         (logged (and (consp spec) (getf (rest spec) :log)))
         (set (if barrier 'svref-set 'raw-set))
         (n (length keys)) (stride (+ n 2))
         (vars (mapcar (lambda (k) (if (consp k) (first k) k)) keys))
         (tests (mapcar (lambda (k) (if (consp k) (second k) 'eq)) keys))
         (types (mapcar (lambda (k) (and (consp k) (third k))) keys))
         (get (symbolicate name "-GET")) (put (symbolicate name "-PUT"))
         (make (symbolicate "MAKE-" name)))
    `(progn
       (defun ,make (&optional (entries 1024))
         (let ((tab (make-mtab ,stride entries)))
           ,@(when logged
               `((setf (mtab-log tab) (make-array ,(1+ +log+) :element-type 'fixnum :initial-element 0))))
           tab))
       (declaim (inline ,get))
       (defun ,get (%tab %h ,@vars)
         (declare (type mtab %tab) (type (and fixnum unsigned-byte) %h)
                ,@(loop for v in vars for ty in types when ty collect `(type ,ty ,v)))
         (let* ((%h (tag-hash %h)) (%vec (mtab-vec %tab)) (%mask (mtab-mask %tab)) (%i (logand %h %mask)))
           (declare (fixnum %i %mask) (simple-vector %vec))
           (loop (let* ((%b (* %i ,stride)) (%eh (svref %vec %b)))
                   (declare (fixnum %b))
                   (cond ((eql %eh 0) (return nil))
                         ((and (eq %eh %h)
                               ,@(loop for v in vars for tst in tests for j from 1
                                       collect `(,tst (svref %vec (+ %b ,j)) ,v)))
                          (return (svref %vec (+ %b ,(1+ n)))))))
                 (setf %i (logand (1+ %i) %mask)))))
       (defun ,put (%tab %h ,@vars %value)
         (declare (type mtab %tab) (type (and fixnum unsigned-byte) %h)
                ,@(loop for v in vars for ty in types when ty collect `(type ,ty ,v)))
         (when (>= (mtab-count %tab) (mtab-limit %tab)) (mtab-grow %tab))
         (let* ((%h (tag-hash %h)) (%vec (mtab-vec %tab)) (%mask (mtab-mask %tab)) (%i (logand %h %mask)))
           (declare (fixnum %i %mask) (simple-vector %vec))
           (loop (let* ((%b (* %i ,stride)) (%eh (svref %vec %b)))
                   (declare (fixnum %b))
                   (cond ((eql %eh 0)
                          (setf (svref %vec %b) %h)
                          ,@(loop for v in vars for j from 1 collect `(,set %vec (+ %b ,j) ,v))
                          (,set %vec (+ %b ,(1+ n)) %value)
                          (incf (mtab-count %tab))
                          ,@(when logged
                              `((let* ((%log (the mtab-log (mtab-log %tab))) (%n (aref %log 0)))
                                  (declare (fixnum %n))
                                  (if (< %n +log+)
                                      (setf (aref %log (1+ %n)) %b (aref %log 0) (1+ %n))
                                      (setf (aref %log 0) (1+ +log+))))))
                          (return %value))
                         ((and (eq %eh %h)
                               ,@(loop for v in vars for tst in tests for j from 1
                                       collect `(,tst (svref %vec (+ %b ,j)) ,v)))
                          (,set %vec (+ %b ,(1+ n)) %value)
                          (return %value))))
                 (setf %i (logand (1+ %i) %mask))))))))

;;; A lossy table is direct-mapped: a colliding entry replaces the old one.
;;; A free entry holds 0, which no key (an object) is EQ to, so a new
;;; vector needs no fill.
(defmacro define-lossy (name bits &rest vars)
  (let* ((n (length vars)) (stride (1+ n)) (size (ash 1 bits))
         (get (symbolicate name "-GET")) (put (symbolicate name "-PUT"))
         (make (symbolicate "MAKE-" name)))
    `(progn
       (defun ,make () (make-array ,(* stride size) :initial-element 0))
       (declaim (inline ,get ,put))
       (defun ,get (%vec %h ,@vars)
         (declare (simple-vector %vec) (type (and fixnum unsigned-byte) %h))
         (let ((%b (* (logand %h ,(1- size)) ,stride)))
           (declare (fixnum %b))
           (and ,@(loop for v in vars for j from 0 collect `(eq (svref %vec (+ %b ,j)) ,v))
                (svref %vec (+ %b ,n)))))
       (defun ,put (%vec %h ,@vars %value)
         (declare (simple-vector %vec) (type (and fixnum unsigned-byte) %h))
         (let ((%b (* (logand %h ,(1- size)) ,stride)))
           (declare (fixnum %b))
           ,@(loop for v in vars for j from 0 collect `(raw-set %vec (+ %b ,j) ,v))
           (raw-set %vec (+ %b ,n) %value)
           %value)))))

(define-mtab sorts level)
(define-mtab consts name (levels levels=))
(define-mtab nats (n nat=))
(define-mtab strs (s string= (simple-array character (*))))
(define-mtab projs name idx struct)
(define-mtab lams dom env sub body typed)
(define-mtab subs (params levels=) (levels levels=))
(define-mtab lazies expr env sub)
(define-mtab eval-closed expr sub)
(define-mtab infer-closed expr sub mode)
(define-mtab infer-open expr sub env mode)
(define-mtab verdicts a b)
(define-mtab (fails :log t) a b)
(define-mtab conv-locals depth dom)
(define-mtab arg-masks name count)
(define-mtab rec-rules name idx (levels levels=))
(define-mtab (included :log t) (params levels=))
(define-mtab uparams-lists (params levels=))
(define-mtab level-substs level sub)
(define-mtab rec-inducts name)
(define-lossy env-cache 22 val env)
(define-lossy eval-open 20 expr sub env)
(define-lossy inst-cache 20 pi arg)
(define-lossy prune-cache 18 env mask)

;; Applications and frames are keyed by their argument vectors; their
;; tables keep [hash value].
(defun make-vtab (&optional (entries 4096)) (make-mtab 2 entries))

;;; ------------------------------------------------------------------
;;; Checker state

;;; A few cold-start size classes replace independently tuned multipliers.
;;; Rarely populated tables start small; the busy value and memo tables keep
;;; the capacities used by a normal large run.  Session history adapts them.
(defconstant +table-rare+ 64)
(defconstant +table-tiny+ 256)
(defconstant +table-small+ 1024)
(defconstant +table-medium+ 65536)
(defconstant +table-large+ 262144)
(defconstant +table-huge+ 1048576)

(defun hinted-table-size (minimum count)
  "The least power-of-two multiple of MINIMUM whose growth limit holds COUNT."
  (declare (type (unsigned-byte 48) minimum) (type (unsigned-byte 40) count))
  (let ((entries minimum))
    (declare (type (unsigned-byte 48) entries))
    (loop until (> (ash entries -1) count)
          do (setf entries (ash entries 1)))
    entries))

(defmacro sized (hint make n)
  "MAKE a table with at least N entries, using HINT's previous count to avoid
regrowth.  Hint indices are generated by DEFINE-SESSION-ROOTS."
  (let ((tab (gensym "TAB")) (count (gensym "COUNT")))
    `(let ((,count (aref **last-counts** ,hint)))
       (declare (type (unsigned-byte 40) ,count))
       (let ((,tab (,make (hinted-table-size ,n ,count))))
         (setf (svref **hinted** ,hint) ,tab)
         ,tab))))

(defmacro define-session-roots (&rest specs)
  "Define the session roots in SPECS and their common reset/release operations.
Each spec is (NAME MAKE :ENTRIES n :HINT t :EMPTY value :TYPE type).  MAKE is
a constructor name or a complete allocation form.  A hinted table's index is
its position among the hinted specs; no numeric index or unrelated size is
repeated elsewhere.  EMPTY is both the load-time and released value."
  (let ((definitions '()) (resets '()) (releases '()) (hint-count 0))
    (declare (type (unsigned-byte 8) hint-count))
    (dolist (spec specs)
      (destructuring-bind (name make &key (entries nil entries-p) hint (empty nil) type) spec
        (let ((root (symbolicate "**" name "**")))
          (push `(defglobal ,root ,empty ,@(when type (list type))) definitions)
          (push (list root
                      (cond (hint `(sized ,hint-count ,make ,entries))
                            ((consp make) make)
                            (entries-p `(,make ,entries))
                            (t `(,make))))
                resets)
          (push (list root empty) releases)
          (when hint (incf hint-count)))))
    `(progn
       (defglobal **last-counts**
         (make-array ,hint-count :element-type 'fixnum :initial-element 0))
       (declaim (type (simple-array fixnum (,hint-count)) **last-counts**))
       (defglobal **hinted** #() simple-vector) ; tables by derived hint, or 0
       ,@(nreverse definitions)
       (defun reset-session-roots ()
         (setf **hinted** (make-array ,hint-count :initial-element 0)
               ,@(loop for (root value) in (nreverse resets)
                       append `(,root ,value))))
       (defun release-session-roots ()
         (setf **hinted** #()
               ,@(loop for (root value) in (nreverse releases)
                       append `(,root ,value)))))))

(defconstant +eval-proj-bits+ 18)
(defconstant +infer-proj-bits+ 20)

(define-session-roots
  (sorts make-sorts :entries +table-tiny+ :hint t)
  (consts make-consts :entries +table-large+ :hint t)
  (nats make-nats :entries +table-tiny+ :hint t)
  (strs make-strs :entries +table-rare+ :hint t)
  (projs make-projs :entries +table-medium+ :hint t)
  (lams make-lams :entries +table-large+ :hint t)
  (apps make-vtab :entries +table-huge+ :hint t)
  (frames make-vtab :entries +table-medium+ :hint t)
  (subs make-subs :entries +table-small+ :hint t)
  (lazies make-lazies :entries +table-medium+ :hint t)
  (eval-closed make-eval-closed :entries +table-huge+ :hint t)
  (eval-open make-eval-open :empty #() :type simple-vector)
  (infer-closed make-infer-closed :entries +table-large+ :hint t)
  (infer-open make-infer-open :entries +table-large+ :hint t)
  (verdicts make-verdicts :entries +table-large+ :hint t)
  (fails make-fails :entries +table-rare+)
  (conv-locals make-conv-locals :entries +table-small+ :hint t)
  (arg-masks make-arg-masks :entries +table-small+ :hint t)
  (rec-rules make-rec-rules :entries +table-small+ :hint t)
  (included make-included :entries +table-rare+)
  (uparams-lists make-uparams-lists :entries +table-rare+)
  (rec-inducts make-rec-inducts :entries +table-small+ :hint t)
  (env-cache make-env-cache :empty #() :type simple-vector)
  (inst-cache make-inst-cache :empty #() :type simple-vector)
  (prune-cache make-prune-cache :empty #() :type simple-vector)
  ;; Open applications in their last evaluation/inference environment:
  ;; [expr sub env value], or [expr sub env entry mode].
  (eval-proj (make-array (* 4 (ash 1 +eval-proj-bits+)) :initial-element 0)
             :empty #() :type simple-vector)
  (infer-proj (make-array (* 5 (ash 1 +infer-proj-bits+)) :initial-element 0)
              :empty #() :type simple-vector)
  (level-subst make-level-substs :entries +table-small+ :hint t)
  ;; TRIM-MASK scratch (at most +MASK-BITS+ slots) and the argument stack.
  (trim-buf (make-array 64 :initial-element 0) :empty #() :type simple-vector)
  (arg-stack (make-array 4096 :initial-element 0) :empty #() :type simple-vector))

;;; Application spines occupy **ARG-STACK**[base, base + n), above
;;; **ARG-TOP**.  A frame owns its slots until it restores the top; growing
;;; installs a fresh vector for outer frames while inner ones retain the old.
;;; Non-local exits restore the top in WITH-BUDGET or at declaration/reset.
(defglobal **arg-top** 0 fixnum)

(defglobal **uparams** nil list)        ; the universe parameters in scope
(defglobal **scoped** 0 fixnum)         ; bumped when a check depends on them
(defglobal **depth** 0 fixnum)          ; binders opened by conversion and inference
(defglobal **steps** most-positive-fixnum fixnum)
(defglobal **probing** nil)
(defglobal **ready** nil)
(defglobal **deriving** nil)            ; set while a rule is derived over fresh locals
(defglobal **derivations** 0 fixnum)    ; rules derived this session

(defun record-counts ()
  (let ((v **hinted**))
    (dotimes (i (length v))
      (let ((tab (svref v i)))
        (unless (eql tab 0)
          (setf (aref **last-counts** i) (mtab-count (sb-ext:truly-the mtab tab))))))))

(defun nbe-start ()
  "Start a logical run without sizing history from earlier runs."
  (fill **last-counts** 0)
  (setf **hinted** #() **ready** nil))

(defun nbe-release ()
  "Record session sizes, drop every arena-bearing root, then destroy the
private table arena.  Safe before worker teardown and when called repeatedly."
  (record-counts)
  (release-session-roots)
  (setf **arg-top** 0 **uparams** nil **dummy** nil **ready** nil)
  (let ((arena **table-arena**))
    (setf **table-arena** nil)
    (when (typep arena 'sb-vm:arena)
      (sb-sys:without-gcing (sb-vm:destroy-arena arena)))))

(defun nbe-reset ()
  "Fresh tables: before the first declaration, in a new worker arena, and
after a rejection.  Save sizes before rewinding an arena; tables must be in
an arena (see RAW-SET)."
  (record-counts)
  (unless (sb-vm::arena-p (sb-vm::thread-current-arena))
    (sb-sys:without-gcing (sb-vm:rewind-arena (table-arena))))
  (in-table-arena (reset-tables)))

(defun reset-tables ()
  (reset-session-roots)
  (setf **arg-top** 0 **dummy** (dummy-value)
        **scoped** 0 **depth** 0 **steps** most-positive-fixnum **probing** nil
        **deriving** nil **derivations** 0 **ready** t)
  (stat :session))

(defun canonical-uparams (params)
  "The session's one list of the universe parameter names PARAMS: the first
declaration's own list, which the session's tables already keep."
  (if (null params)
      nil
      (let ((h (let ((h 37)) (declare (type (unsigned-byte 64) h))
                 (dolist (p params) (setf h (hfold h (name-hash p))))
                 (hfin h))))
        (or (uparams-lists-get **uparams-lists** h params)
            (uparams-lists-put **uparams-lists** h params params)))))

(defun nbe-declaration-reset ()
  "Clear declaration-local state without discarding session sizing history."
  (mtab-clear **fails**)
  (mtab-clear **included**)
  (setf **depth** 0 **steps** most-positive-fixnum **probing** nil
        **arg-top** 0 **deriving** nil))

(declaim (ftype (function (fixnum) simple-vector) grow-arg-stack))
(defun grow-arg-stack (need)
  "A fresh argument stack with room for NEED slots, for the frames above
the current top (the frames below keep the vector they reserved in)."
  (declare (fixnum need))
  (setf **arg-stack**
        (in-table-arena (make-array (max (* 2 (length **arg-stack**)) (+ need 1024))
                                    :initial-element 0))))

(defmacro with-args ((stk base end n) &body body)
  "BODY's (single) value, run with STK[BASE, END), END = BASE + N, reserved
on the argument stack."
  (let ((v (gensym "V")))
    `(let* ((,base **arg-top**) (,end (+ ,base ,n))
            (,stk (let ((%s **arg-stack**))
                    (if (> ,end (length %s)) (grow-arg-stack ,end) %s))))
       (declare (fixnum ,base ,end) (simple-vector ,stk))
       (setf **arg-top** ,end)
       (let ((,v (progn ,@body)))
         (setf **arg-top** ,base)
         ,v))))

;;; ------------------------------------------------------------------
;;; Steps.  Argument probes run on a budget of steps; running out ends the
;;; probe, which then answers "not shown equal".

(declaim (ftype (function () nil) exhausted))
(defun exhausted () (throw '%exhausted :exhausted))

(defmacro tick ()
  `(when (minusp (setf **steps** (the fixnum (1- **steps**)))) (exhausted)))

(defmacro with-budget ((budget) &body body)
  "BODY's value, or :EXHAUSTED when it ran out of BUDGET steps.  Nested
budgets share the outermost one."
  `(if **probing**
       (progn ,@body)
       (let ((saved **steps**) (%top **arg-top**))
         (setf **steps** ,budget **probing** t)
         (unwind-protect (catch '%exhausted ,@body)
           (setf **steps** saved **probing** nil **arg-top** %top)))))

;;; ------------------------------------------------------------------
;;; Constructors.  Everything but Pi values and locals is hash-consed.

(defun mk-sort (l)
  (let ((h (level-hash l)))
    (or (sorts-get **sorts** h l)
        (sorts-put **sorts** h l (%vsort (value-bits +sort+ nil) l)))))

(defun konst (name levels)
  "The neutral constant NAME at LEVELS."
  (let ((h (hash2 (name-hash name) (levels-hash levels))))
    (or (consts-get **consts** h name levels)
        (consts-put **consts** h name levels (%vconst (value-bits +const+ nil) name levels)))))

(defun mk-nat (n)
  (declare (type unsigned-byte n))
  (let ((h (if (typep n 'fixnum) (logand n most-positive-fixnum) (logand (sxhash n) most-positive-fixnum))))
    (or (nats-get **nats** h n)
        (nats-put **nats** h n (%vnat (value-bits +nat+ nil) n)))))

(defun mk-str (s)
  (declare (type (simple-array character (*)) s))
  (let ((h (logand (sxhash s) most-positive-fixnum)))
    (or (strs-get **strs** h s)
        (strs-put **strs** h s (%vstr (value-bits +str+ nil) s)))))

(defun mk-proj-head (sname idx struct)
  (declare (fixnum idx) (type val struct))
  (let ((h (hash3 (name-hash sname) idx (vid struct))))
    (or (projs-get **projs** h sname idx struct)
        (projs-put **projs** h sname idx struct
                   (%vproj (value-bits +proj+ (vopen struct)) sname idx struct)))))

(declaim (inline sub-key))
(defun sub-key (s) (sub-id s))

(defun mk-lam (dom env sub body typed)
  (declare (type lazy dom) (type env env) (type sub sub) (type expr body))
  (stat :lam)
  (let ((h (hash4 (lazy-id dom) (env-id env) (sub-id sub) (logxor (expr-hash body) (if typed 1 0)))))
    (or (lams-get **lams** h dom env sub body typed)
        (lams-put **lams** h dom env sub body typed
                  (progn (stat :lam-miss)
                         (%vlam (value-bits +lam+ (env-open env)) dom env sub body typed))))))

(declaim (inline mk-pi))
(defun mk-pi (dom env sub body typed)
  (%vpi (value-bits +pi+ (or (vopen dom) (env-open env))) dom env sub body typed))

(defun fresh-local (type &optional value)
  (%vlocal (value-bits +local+ t) type value))

(defun mk-lazy (env sub e)
  (declare (type env env) (type sub sub) (type expr e))
  (let ((h (hash3 (expr-hash e) (env-id env) (sub-id sub))))
    (or (lazies-get **lazies** h e env sub)
        (lazies-put **lazies** h e env sub (%lazy (new-id) env sub e)))))

;;; Applications: F applied to ARGS[START, END).  If F is a VAPP, its head,
;;; arguments and raw hash accumulator are reused as the prefix.
(defun mk-app (f args start end)
  (declare (type vneu f) (simple-vector args) (fixnum start end))
  (stat :app)
  (when (= start end) (return-from mk-app f))
  (let* ((k (hk))
         (ob (val-bits f))
         (prefixp (= (vkind f) +app+))
         (head (if prefixp (vapp-head (truly-the vapp f)) f))
         (sp (if prefixp (vapp-args (truly-the vapp f)) #()))
         (m (length sp))
         (n (fx+ m (- end start)))
         (acc (if prefixp
                  (vapp-hash (truly-the vapp f))
                  (hfold-k 0 ob k))))
    (declare (type (unsigned-byte 64) acc k)
             (type (and fixnum unsigned-byte) ob)
             (type vneu head)
             (simple-vector sp)
             (fixnum m n))
    (stat-add :app-len n) (stat-add :app-old m)
    ;; OB gathers the OPEN bits too.
    (loop for i of-type fixnum from start below end
          do (let ((b (val-bits (truly-the val (svref args i)))))
               (setf acc (hfold-k acc b k) ob (logior ob b))))
    (let* ((h (tag-hash (hfin acc)))
           (tab **apps**) (vec (mtab-vec tab)) (mask (mtab-mask tab))
           (i (logand h mask)) (b (* i 2)))
      (declare (type (and fixnum unsigned-byte) h) (fixnum i mask b) (simple-vector vec))
      (loop (let ((eh (svref vec b)))
              (cond ((eql eh 0) (return))
                    ((eq eh h)
                     (let* ((v (truly-the vapp (svref vec (1+ b)))) (va (vapp-args v)))
                       (when (and (eq (vapp-head v) head) (= (length va) n)
                                  (loop for j of-type fixnum below m
                                        always (eq (svref va j) (svref sp j)))
                                  (loop for j of-type fixnum from m below n
                                        for k of-type fixnum from start
                                        always (eq (svref va j) (svref args k))))
                         (return-from mk-app v))))))
            (stat :app-probe)
            (setf i (logand (1+ i) mask) b (* i 2)))
      (stat :app-miss)
      (let ((va (make-array n)))
        (dotimes (j m) (raw-set va j (svref sp j)))
        (loop for j of-type fixnum from m below n
              for k of-type fixnum from start
              do (raw-set va j (svref args k)))
        (let ((v (%vapp (value-bits +app+ (logbitp 0 ob)) head va acc)))
          ;; The probe ended at a free entry, still free: the allocations
          ;; since do not touch the table.
          (if (< (mtab-count tab) (mtab-limit tab))
              (progn (setf (svref vec b) h)
                     (raw-set vec (1+ b) v)
                     (incf (mtab-count tab)))
              (vtab-insert tab h v))
          v)))))

(defun vtab-insert (tab h v)
  (declare (type mtab tab) (type (and fixnum unsigned-byte) h))
  (when (>= (mtab-count tab) (mtab-limit tab)) (mtab-grow tab))
  (let* ((vec (mtab-vec tab)) (mask (mtab-mask tab)) (i (logand h mask)))
    (declare (fixnum i mask) (simple-vector vec))
    (loop (when (eql (svref vec (* i 2)) 0)
            (setf (svref vec (* i 2)) h)
            (raw-set vec (1+ (* i 2)) v)
            (incf (mtab-count tab))
            (return v))
          (setf i (logand (1+ i) mask)))))

(declaim (ftype (function (simple-vector fixnum t (and fixnum unsigned-byte)) eframe) mk-frame-hashed))

(defun mk-frame (buf n open)
  "The frame holding BUF[0, N)."
  (declare (simple-vector buf) (fixnum n))
  (when (= n 0) (return-from mk-frame **empty-env**))
  (let ((acc n) (k (hk)))
    (declare (type (unsigned-byte 64) acc k))
    (dotimes (i n) (setf acc (hfold-k acc (val-bits (truly-the val (svref buf i))) k)))
    (mk-frame-hashed buf n open (hfin acc))))

(defun mk-frame-hashed (buf n open h)
  "MK-FRAME for N > 0, given the hash H: HFIN of the BITS of BUF[0, N)
folded with HFOLD-K onto N."
  (declare (simple-vector buf) (fixnum n) (type (and fixnum unsigned-byte) h))
  (stat :frame) (stat-add :frame-len n)
  (let* ((h (tag-hash h))
         (tab **frames**) (vec (mtab-vec tab)) (mask (mtab-mask tab)) (i (logand h mask)))
    (declare (type (and fixnum unsigned-byte) h) (fixnum i mask) (simple-vector vec))
    (loop (let* ((b (* i 2)) (eh (svref vec b)))
            (declare (fixnum b))
            (cond ((eql eh 0) (return))
                  ((eq eh h)
                   (let* ((f (truly-the eframe (svref vec (1+ b)))) (fv (eframe-vals f)))
                     (when (and (= (length fv) n)
                                (loop for j of-type fixnum below n
                                      always (eq (svref fv j) (svref buf j))))
                       (return-from mk-frame-hashed f))))))
          (stat :frame-probe)
          (setf i (logand (1+ i) mask)))
    (stat :frame-miss)
    (let ((f (%eframe (logior (ash (new-id) 1) (if open 1 0))
                      (let ((fv (make-array n)))
                        (dotimes (j n fv) (raw-set fv j (svref buf j)))))))
      ;; As in MK-APP: the probe's free entry is still free.
      (if (< (mtab-count tab) (mtab-limit tab))
          (progn (setf (svref vec (* i 2)) h)
                 (raw-set vec (1+ (* i 2)) f)
                 (incf (mtab-count tab)))
          (vtab-insert tab h f))
      f)))

(defun env-collapse (env v)
  "A frame for V pushed on ENV, whose run is full."
  (let* ((n (1+ (env-size env))) (buf (make-array n)) (open (vopen v)))
    (raw-set buf 0 v)
    (loop for i of-type fixnum from 1 below n
          do (let ((x (env-get env (1- i))))
               (raw-set buf i x)
               (when (vopen x) (setf open t))))
    (mk-frame buf n open)))

(defun env-push-miss (env v h)
  (declare (type env env) (type val v) (type (and fixnum unsigned-byte) h))
  (stat :push-miss)
  (env-cache-put
   **env-cache** h v env
   (let ((open (or (vopen v) (env-open env))) (d (env-depth env)))
     (cond ((= d 0) (%enode (logior (ash (new-id) 1) (if open 1 0)) 1 v env env))
           ((>= d +run+) (env-collapse env v))
           (t (%enode (logior (ash (new-id) 1) (if open 1 0)) (1+ d) v env
                      (enode-base (truly-the enode env))))))))

;;; Inline: the cache hits about half the time.
(declaim (inline env-push))
(defun env-push (env v)
  (declare (type env env) (type val v))
  (stat :push)
  (let ((h (hash2 (vid v) (env-id env))))
    (or (env-cache-get **env-cache** h v env)
        (env-push-miss env v h))))

;;; ------------------------------------------------------------------
;;; Universe levels

(defun mk-sub (params levels)
  "The substitution of LEVELS for PARAMS, the identity when it changes nothing."
  (when (or (null params)
            (loop for p in params for l in levels
                  always (and (level-param-p l) (eq (level-a l) p))))
    (return-from mk-sub **id-sub**))
  (let ((h (let ((h 31))
             (declare (type (unsigned-byte 64) h))
             (dolist (p params) (setf h (hfold h (name-hash p))))
             (hfin h))))
    (declare (type (and fixnum unsigned-byte) h))
    (setf h (hash2 h (levels-hash levels)))
    (or (subs-get **subs** h params levels)
        (subs-put **subs** h params levels (%sub (new-id) params levels)))))

(defun subst-level (l sub)
  (if (or (id-sub-p sub) (not (level-has-param l)))
      l
      (let ((h (hash2 (level-hash l) (sub-id sub))))
        (or (level-substs-get **level-subst** h l sub)
            (level-substs-put **level-subst** h l sub
                              (level-instantiate l (sub-params sub) (sub-levels sub)))))))

(defun subst-levels (ls sub)
  (if (or (id-sub-p sub) (notany #'level-has-param ls))
      ls
      (mapcar (lambda (l) (subst-level l sub)) ls)))
