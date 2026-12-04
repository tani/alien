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
      :session :probe :probe-fail :eproj :eproj-hit :iproj :iproj-hit :app-probe :frame-probe :grow-slots :grow-probe :app-len :app-old :frame-len)))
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
(defmacro hash2 (a b) `(hfin (hfold (hfold 0 ,a) ,b)))
(defmacro hash3 (a b c) `(hfin (hfold (hfold (hfold 0 ,a) ,b) ,c)))
(defmacro hash4 (a b c d) `(hfin (hfold (hfold (hfold (hfold 0 ,a) ,b) ,c) ,d)))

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
  (typed nil))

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
  (s "" :type simple-string))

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
  (body 0))                             ; the definition's body at these levels

(defstruct (vlocal (:include vneu) (:constructor %vlocal (bits type value))
                   (:copier nil) (:predicate nil))
  (type nil)
  (value nil))

(defstruct (vproj (:include vneu) (:constructor %vproj (bits sname idx struct))
                  (:copier nil) (:predicate nil))
  (sname nil :type name)
  (idx 0 :type fixnum)
  (struct nil :type val))

(defstruct (vapp (:include vneu) (:constructor %vapp (bits head args))
                 (:copier nil) (:predicate nil))
  (head nil :type vneu)                 ; a constant, local or projection
  (args #() :type simple-vector))

(declaim (sb-ext:freeze-type val vsort vpi vlam vnat vstr vneu vconst vlocal vproj vapp))

(defmacro vcase (v &body clauses)
  "Dispatch on the kind of value V.  Clause keys are kind constants (or
lists of them) and T."
  `(case (vkind ,v) ,@clauses))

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

(defstruct (env (:constructor nil) (:copier nil) (:predicate nil))
  (bits 0 :type fixnum))                ; id and OPEN

(defstruct (enode (:include env) (:constructor %enode (bits head tail base depth)) (:copier nil))
  (head nil :type val)
  (tail nil :type env)
  (base nil :type env)                  ; the frame below the run
  (depth 0 :type fixnum))               ; nodes in the run down to BASE

(defstruct (eframe (:include env) (:constructor %eframe (bits vals)) (:copier nil))
  (vals #() :type simple-vector))

(declaim (sb-ext:freeze-type env enode eframe))

(declaim (inline env-id env-open))
(defun env-id (e) (ash (env-bits e) -1))
(defun env-open (e) (logbitp 0 (env-bits e)))

(defglobal **empty-env** (%eframe 0 #()))

(declaim (inline env-size))
(defun env-size (e)
  (if (enode-p e)
      (fx+ (enode-depth e) (length (eframe-vals (truly-the eframe (enode-base e)))))
      (length (eframe-vals (truly-the eframe e)))))

(declaim (ftype (function (t) nil) unbound-bvar))
(defun unbound-bvar (i)
  (declare (ignore i))
  (kfail "unexpected bound variable"))

(declaim (inline env-get))
(defun env-get (env i)
  (declare (fixnum i))
  (loop
    (if (enode-p env)
        (let ((d (enode-depth env)))
          (if (< i d)
              (progn (loop repeat i do (setf env (enode-tail env)))
                     (return (enode-head env)))
              (setf i (- i d) env (enode-base env))))
        (let ((vals (eframe-vals (truly-the eframe env))))
          (return (if (< i (length vals)) (svref vals i) (unbound-bvar i)))))))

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

(defstruct (mtab (:constructor %make-mtab (vec mask stride)) (:copier nil) (:predicate nil))
  (vec #() :type simple-vector)
  (mask 0 :type fixnum)                 ; entries - 1
  (stride 0 :type fixnum)
  (count 0 :type fixnum)
  (hint -1 :type fixnum))               ; index in **SIZE-HINTS**, or -1

;;; The size each session table last grew to, so the next session starts
;;; there instead of regrowing.  On the heap: the tables themselves go with
;;; their worker arena.
(defglobal **size-hints** (make-array 32 :element-type 'fixnum :initial-element 0))
(declaim (type (simple-array fixnum (32)) **size-hints**))

(defun make-mtab (stride &optional (entries 1024))
  (%make-mtab (make-array (* stride entries) :initial-element 0) (1- entries) stride))

(defun mtab-grow (tab)
  (stat :grow)
  #+nbe-stats (format *error-output* "~&grow stride ~D to ~D count ~D~%" (mtab-stride tab) (* 2 (1+ (mtab-mask tab))) (mtab-count tab))
  (let* ((old (mtab-vec tab)) (stride (mtab-stride tab))
         (n (* (if (< (mtab-mask tab) (ash 1 21)) 8 2) (1+ (mtab-mask tab)))) (mask (1- n))
         (new (in-table-arena (make-array (* stride n) :initial-element 0))))
    (declare (simple-vector old new) (fixnum stride n mask))
    (when (>= (mtab-hint tab) 0) (setf (aref **size-hints** (mtab-hint tab)) n))
    (loop for b of-type fixnum from 0 below (length old) by stride
          for h = (svref old b)
          unless (eql h 0) do (let ((i (logand (the fixnum h) mask)))
                      (declare (fixnum i))
                      (stat :grow-slots)
                      (loop until (eql (svref new (* i stride)) 0) do (stat :grow-probe) (setf i (logand (1+ i) mask)))
                      (let ((d (* i stride)))
                        (declare (fixnum d))
                        (dotimes (k stride) (raw-set new (+ d k) (svref old (+ b k)))))))
    (setf (mtab-vec tab) new (mtab-mask tab) mask)))

(defun mtab-clear (tab)
  (when (plusp (mtab-count tab))
    (fill (mtab-vec tab) 0)
    (setf (mtab-count tab) 0)))

(defmacro define-mtab (spec &rest keys)
  "Define NAME-GET (TAB HASH KEY...) and NAME-PUT (TAB HASH KEY... VALUE).
SPEC is NAME, or (NAME :BARRIER T) for a table that may live on the heap
(stores into the others skip the card mark).  Each key is a variable or
(VARIABLE TEST); the default test is EQ."
  (let* ((name (if (consp spec) (first spec) spec))
         (barrier (and (consp spec) (getf (rest spec) :barrier)))
         (set (if barrier 'svref-set 'raw-set))
         (n (length keys)) (stride (+ n 2))
         (vars (mapcar (lambda (k) (if (consp k) (first k) k)) keys))
         (tests (mapcar (lambda (k) (if (consp k) (second k) 'eq)) keys))
         (get (symbolicate name "-GET")) (put (symbolicate name "-PUT"))
         (make (symbolicate "MAKE-" name)))
    `(progn
       (defun ,make (&optional (entries 1024)) (make-mtab ,stride entries))
       (declaim (inline ,get))
       (defun ,get (%tab %h ,@vars)
         (declare (type mtab %tab) (type (and fixnum unsigned-byte) %h))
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
         (declare (type mtab %tab) (type (and fixnum unsigned-byte) %h))
         (when (>= (mtab-count %tab) (ash (mtab-mask %tab) -1)) (mtab-grow %tab))
         (let* ((%h (tag-hash %h)) (%vec (mtab-vec %tab)) (%mask (mtab-mask %tab)) (%i (logand %h %mask)))
           (declare (fixnum %i %mask) (simple-vector %vec))
           (loop (let* ((%b (* %i ,stride)) (%eh (svref %vec %b)))
                   (declare (fixnum %b))
                   (cond ((eql %eh 0)
                          (setf (svref %vec %b) %h)
                          ,@(loop for v in vars for j from 1 collect `(,set %vec (+ %b ,j) ,v))
                          (,set %vec (+ %b ,(1+ n)) %value)
                          (incf (mtab-count %tab))
                          (return %value))
                         ((and (eq %eh %h)
                               ,@(loop for v in vars for tst in tests for j from 1
                                       collect `(,tst (svref %vec (+ %b ,j)) ,v)))
                          (,set %vec (+ %b ,(1+ n)) %value)
                          (return %value))))
                 (setf %i (logand (1+ %i) %mask))))))))

;;; A lossy table is direct-mapped: a colliding entry replaces the old one.
(defmacro define-lossy (name bits &rest vars)
  (let* ((n (length vars)) (stride (1+ n)) (size (ash 1 bits))
         (get (symbolicate name "-GET")) (put (symbolicate name "-PUT"))
         (make (symbolicate "MAKE-" name)))
    `(progn
       (defun ,make () (make-array ,(* stride size) :initial-element nil))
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
(define-mtab strs (s string=))
(define-mtab projs name idx struct)
(define-mtab lams dom env sub body typed)
(define-mtab subs (params levels=) (levels levels=))
(define-mtab lazies expr env sub)
(define-mtab eval-closed expr sub)
(define-mtab infer-closed expr sub mode)
(define-mtab infer-open expr sub env mode)
(define-mtab verdicts a b)
(define-mtab fails a b)
(define-mtab conv-locals depth dom)
(define-mtab arg-masks name count)
(define-mtab rec-rules name idx (levels levels=))
(define-mtab included (params levels=))
(define-mtab level-substs level sub)
(define-mtab rec-inducts name)
(define-lossy env-cache 16 val env)
(define-lossy eval-open 16 expr sub env)
(define-lossy inst-cache 16 pi arg)
(define-lossy prune-cache 12 env mask)

;; Applications and frames are keyed by their argument vectors; their
;; tables keep [hash value].
(defun make-vtab (&optional (entries 4096)) (make-mtab 2 entries))

;;; ------------------------------------------------------------------
;;; Checker state

(defglobal **sorts** nil)
(defglobal **consts** nil)
(defglobal **nats** nil)
(defglobal **strs** nil)
(defglobal **projs** nil)
(defglobal **lams** nil)
(defglobal **apps** nil)
(defglobal **frames** nil)
(defglobal **subs** nil)
(defglobal **lazies** nil)
(defglobal **eval-closed** nil)
(defglobal **eval-open** #() simple-vector)
(defglobal **infer-closed** nil)
(defglobal **infer-open** nil)
(defglobal **verdicts** nil)
(defglobal **fails** nil)
(defglobal **conv-locals** nil)
(defglobal **arg-masks** nil)
(defglobal **rec-rules** nil)
(defglobal **included** nil)
(defglobal **rec-inducts** nil)
(defglobal **env-cache** #() simple-vector)
(defglobal **inst-cache** #() simple-vector)
(defglobal **prune-cache** #() simple-vector)
;; Open applications by the environment they were last evaluated (inferred)
;; in: [expr sub env value] ([expr sub env entry mode]), direct-mapped.
(defglobal **eval-proj** #() simple-vector)
(defglobal **infer-proj** #() simple-vector)
(defconstant +proj-bits+ 14)
(defglobal **level-subst** nil)         ; (level, sub) -> level

(defglobal **uparams** nil list)        ; the universe parameters in scope
(defglobal **scoped** 0 fixnum)         ; bumped when a check depends on them
(defglobal **depth** 0 fixnum)          ; binders opened by conversion and inference
(defglobal **steps** most-positive-fixnum fixnum)
(defglobal **probing** nil)
(defglobal **ready** nil)

(defglobal **table-scale** 1 fixnum)
(defun scaled (n) (declare (fixnum n)) (* n **table-scale**))

(defmacro sized (hint make n)
  "A fresh table from MAKE with at least N entries, as large as the table
with the same HINT grew to in the last session."
  (let ((tab (gensym)))
    `(let ((,tab (,make (max ,n (aref **size-hints** ,hint)))))
       (setf (mtab-hint ,tab) ,hint)
       ,tab)))

(defun nbe-reset ()
  "Fresh tables: before the first declaration, in a new worker arena, and
after a rejection.  They must be in an arena (see RAW-SET); the table arena
is emptied first when it holds them."
  (unless (sb-vm::arena-p (sb-vm::thread-current-arena))
    (sb-sys:without-gcing (sb-vm:rewind-arena (table-arena))))
  (in-table-arena (reset-tables)))

(defun reset-tables ()
  (setf **sorts** (sized 10 make-sorts 256) **consts** (sized 0 make-consts (scaled 16384))
        **nats** (sized 17 make-nats 256) **strs** (sized 18 make-strs 64)
        **projs** (sized 1 make-projs (scaled 4096)) **lams** (sized 2 make-lams (scaled 16384))
        **apps** (sized 3 make-vtab (scaled 65536)) **frames** (sized 4 make-vtab (scaled 4096))
        **subs** (sized 11 make-subs 1024) **lazies** (sized 5 make-lazies (scaled 4096))
        **eval-closed** (sized 6 make-eval-closed (scaled 65536)) **eval-open** (make-eval-open)
        **infer-closed** (sized 7 make-infer-closed (scaled 16384))
        **infer-open** (sized 8 make-infer-open (scaled 16384))
        **verdicts** (sized 9 make-verdicts (scaled 16384)) **fails** (make-fails 1024)
        **conv-locals** (sized 12 make-conv-locals 1024) **arg-masks** (sized 13 make-arg-masks 1024)
        **rec-rules** (sized 14 make-rec-rules 1024) **included** (make-included 64)
        **rec-inducts** (sized 15 make-rec-inducts 1024)
        **env-cache** (make-env-cache) **inst-cache** (make-inst-cache)
        **prune-cache** (make-prune-cache)
        **eval-proj** (make-array (* 4 (ash 1 +proj-bits+)) :initial-element nil)
        **infer-proj** (make-array (* 5 (ash 1 +proj-bits+)) :initial-element nil)
        **level-subst** (sized 16 make-level-substs 1024)
        **dummy** (dummy-value)
        **scoped** 0 **depth** 0 **steps** most-positive-fixnum **probing** nil
        **ready** t)
  (stat :session))

(defun nbe-declaration-reset ()
  "Tables whose entries do not pay for keeping past a declaration."
  (mtab-clear **fails**)
  (mtab-clear **included**)
  (setf **depth** 0 **steps** most-positive-fixnum **probing** nil))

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
       (let ((saved **steps**))
         (setf **steps** ,budget **probing** t)
         (unwind-protect (catch '%exhausted ,@body)
           (setf **steps** saved **probing** nil)))))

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
  (declare (simple-string s))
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

;;; Applications: HEAD applied to the arguments of SP followed by
;;; ARGS[START, END).
(defun mk-app (head sp args start end)
  (declare (type vneu head) (simple-vector sp args) (fixnum start end))
  (stat :app)
  (let* ((m (length sp)) (n (fx+ m (- end start)))
         (acc (hfold (hfold 0 (vid head)) n)))
    (declare (fixnum m n) (type (unsigned-byte 64) acc))
    (when (= n 0) (return-from mk-app head))
    (stat-add :app-len n) (stat-add :app-old m)
    (dotimes (i m) (setf acc (hfold acc (vid (svref sp i)))))
    (loop for i of-type fixnum from start below end do (setf acc (hfold acc (vid (svref args i)))))
    (let ((h (tag-hash (hfin acc))))
    (declare (type (and fixnum unsigned-byte) h))
    (let* ((tab **apps**) (vec (mtab-vec tab)) (mask (mtab-mask tab)) (i (logand h mask)))
      (declare (fixnum i mask) (simple-vector vec))
      (loop (let* ((b (* i 2)) (eh (svref vec b)))
              (declare (fixnum b))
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
            (setf i (logand (1+ i) mask))))
    (stat :app-miss)
    (let ((va (make-array n)) (open (vopen head)))
      (dotimes (j m) (let ((a (svref sp j))) (raw-set va j a) (when (vopen a) (setf open t))))
      (loop for j of-type fixnum from m below n
            for k of-type fixnum from start
            do (let ((a (svref args k))) (raw-set va j a) (when (vopen a) (setf open t))))
      (let ((v (%vapp (value-bits +app+ open) head va)))
        (vtab-insert **apps** h v)
        v)))))

(defun vtab-insert (tab h v)
  (declare (type mtab tab) (type (and fixnum unsigned-byte) h))
  (when (>= (mtab-count tab) (ash (mtab-mask tab) -1)) (mtab-grow tab))
  (let* ((vec (mtab-vec tab)) (mask (mtab-mask tab)) (i (logand h mask)))
    (declare (fixnum i mask) (simple-vector vec))
    (loop (when (eql (svref vec (* i 2)) 0)
            (setf (svref vec (* i 2)) h)
            (raw-set vec (1+ (* i 2)) v)
            (incf (mtab-count tab))
            (return v))
          (setf i (logand (1+ i) mask)))))

(defun mk-frame (buf n open)
  "The frame holding BUF[0, N)."
  (declare (simple-vector buf) (fixnum n))
  (when (= n 0) (return-from mk-frame **empty-env**))
  (stat :frame) (stat-add :frame-len n)
  (let ((acc n))
    (declare (type (unsigned-byte 64) acc))
    (dotimes (i n) (setf acc (hfold acc (vid (svref buf i)))))
    (let ((h (tag-hash (hfin acc))))
    (declare (type (and fixnum unsigned-byte) h))
    (let* ((tab **frames**) (vec (mtab-vec tab)) (mask (mtab-mask tab)) (i (logand h mask)))
      (declare (fixnum i mask) (simple-vector vec))
      (loop (let* ((b (* i 2)) (eh (svref vec b)))
              (declare (fixnum b))
              (cond ((eql eh 0) (return))
                    ((eq eh h)
                     (let* ((f (truly-the eframe (svref vec (1+ b)))) (fv (eframe-vals f)))
                       (when (and (= (length fv) n)
                                  (loop for j of-type fixnum below n
                                        always (eq (svref fv j) (svref buf j))))
                         (return-from mk-frame f))))))
            (stat :frame-probe)
            (setf i (logand (1+ i) mask))))
    (stat :frame-miss)
    (let ((f (%eframe (logior (ash (new-id) 1) (if open 1 0)) (subseq buf 0 n))))
      (vtab-insert **frames** h f)
      f))))

(defun env-collapse (env v)
  "A frame for V pushed on ENV, whose run is full."
  (let* ((n (1+ (env-size env))) (buf (make-array n)) (open (vopen v)))
    (raw-set buf 0 v)
    (loop for i of-type fixnum from 1 below n
          do (let ((x (env-get env (1- i))))
               (raw-set buf i x)
               (when (vopen x) (setf open t))))
    (mk-frame buf n open)))

(defun env-push (env v)
  (declare (type env env) (type val v))
  (stat :push)
  (let ((h (hash2 (vid v) (env-id env))) (cache **env-cache**))
    (or (env-cache-get cache h v env)
        (env-cache-put
         cache h v env
         (let ((open (or (vopen v) (env-open env))))
           (stat :push-miss)
           (if (enode-p env)
               (if (>= (enode-depth env) +run+)
                   (env-collapse env v)
                   (%enode (logior (ash (new-id) 1) (if open 1 0)) v env
                           (enode-base env) (1+ (enode-depth env))))
               (%enode (logior (ash (new-id) 1) (if open 1 0)) v env env 1)))))))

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
