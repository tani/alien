(defpackage #:alien/src/nbe/value
  (:use #:common-lisp)
  (:import-from #:alien/src/shared/package #:fx+ #:kfail #:nat=)
  (:import-from #:alien/src/shared/name #:name #:name-hash)
  (:import-from #:alien/src/shared/level #:*level-zero* #:level #:level-a #:level-has-param #:level-hash
    #:level-instantiate #:level-param-p)
  (:import-from #:alien/src/shared/env #:find-const)
  (:shadowing-import-from #:alien/src/shared/expr #:pi)
  (:import-from #:alien/src/shared/expr #:+app-kind+ #:+bvar-kind+ #:+const-kind+ #:+fvar-kind+ #:+lam-kind+
    #:+let-kind+ #:+natlit-kind+ #:+pi-kind+ #:+proj-kind+ #:+sort-kind+ #:+strlit-kind+ #:app #:app-cache-slot
    #:expr #:expr-kind #:truly-the)
  (:export #:**app-memo** #:**arg-masks** #:**arg-top** #:**conv-locals** #:**depth** #:**derivations** #:**deriving**
    #:**dummy** #:**empty-env** #:**eval-closed** #:**eval-open** #:**fails** #:**id-sub**
    #:**infer-closed** #:**infer-open** #:**inst-cache** #:**probing**
    #:**prune-cache** #:**ready** #:**rec-inducts** #:**rec-rules** #:**scoped** #:**steps** #:**trim-buf**
    #:**uparams** #:**verdicts** #:+app+ #:+const+ #:+lam+ #:+local+ #:+nat+ #:+pi+ #:+proj+ #:+sort+ #:+str+
    #:app-memo-index #:arg-masks-get #:arg-masks-put #:args-of #:canonical-scope
    #:conv-locals-get #:conv-locals-put #:defglobal #:define-mtab #:eframe #:eframe-vals #:enode #:enode-base
    #:enode-head #:enode-p #:enode-tail #:env #:env-depth #:env-get #:env-open #:env-push
    #:env-run-node #:env-size
    #:eval-closed-get #:eval-closed-put #:eval-open-get #:eval-open-put #:expr-case #:fails-get #:fails-put
    #:**lambda-checks** #:fresh-local #:hash2 #:hash3 #:head-of #:hfin #:hfold #:hfold-k
    #:infer-closed-get #:infer-closed-put #:infer-open-get #:infer-open-put #:inst-cache-get
    #:inst-cache-put #:lambda-checks-get #:lambda-checks-put #:const-declaration #:konst #:lazy #:lazy-env
    #:lazy-expr #:lazy-sub #:lazy-val #:levels-hash #:levels= #:mk-app #:mk-const-app #:mk-frame #:vconst-rec-kind
    #:memo-address #:memo-pointer-pair
    #:mk-frame-hashed #:mk-lam #:mk-lazy #:mk-nat #:mk-pi #:mk-proj-head #:mk-sort #:mk-str #:mk-sub #:nargs
    #:nbe-declaration-reset #:nbe-release #:nbe-reset #:nbe-start #:neutral-p #:prune-cache-get #:prune-cache-put
    #:raw-set #:rec-inducts-get #:rec-inducts-put #:rec-rules-get #:rec-rules-put #:report-stats
    #:scope-names #:scope-within-p #:stat #:sub
    #:sub-id #:subst-level #:subst-levels #:tick #:unbound-bvar #:universe-names-hash #:val #:val-bits #:val-ty
    #:%exhausted #:vapp #:vapp-args #:vapp-head #:vconst #:vconst-body #:vconst-delta #:vconst-hot
    #:vconst-levels #:vconst-name #:vconst-nonproof-arity #:verdicts-get
    #:verdicts-put #:vid #:vkind #:vlam #:vlam-body #:vlam-dom #:vlam-env #:vlam-sub #:vlam-typed #:vlocal
    #:vlocal-type #:vlocal-value #:vnat #:vnat-n #:vneu #:vneu-uf #:vneu-wc #:vneu-wh #:vopen #:vpi #:vpi-body
    #:vpi-dom #:vpi-env #:vpi-inst-arg #:vpi-inst-result #:vpi-sub #:vpi-typed #:vproj #:vproj-idx #:vproj-sname
    #:vproj-struct #:vsort-level #:vstr #:vstr-s #:with-args #:with-budget #:with-hk))

(in-package #:alien/src/nbe/value)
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
  "Define a load-time global NAME with initial VALUE and optional TYPE."
  `(progn (sb-ext:define-load-time-global ,name ,value)
          ,@(when type `((declaim (type ,type ,name))))))

(eval-when (:compile-toplevel :load-toplevel :execute)
  (defun expr-case-tags (type)
    "Return the exact expression kind tags represented by TYPE."
    (if (eq type 'alien/src/shared/expr:binder)
        (list +lam-kind+ +pi-kind+)
        (ecase type
          (alien/src/shared/expr:bvar +bvar-kind+)
          (alien/src/shared/expr:sort +sort-kind+)
          (alien/src/shared/expr:const +const-kind+)
          (alien/src/shared/expr:app +app-kind+)
          (alien/src/shared/expr:lam +lam-kind+)
          (alien/src/shared/expr:pi +pi-kind+)
          (alien/src/shared/expr:let-e +let-kind+)
          (alien/src/shared/expr:natlit +natlit-kind+)
          (alien/src/shared/expr:strlit +strlit-kind+)
          (alien/src/shared/expr:proj +proj-kind+)
          (alien/src/shared/expr:fvar +fvar-kind+))))

  (defun expr-case-clause (e clause)
    "Expand one EXPR-CASE CLAUSE, rebinding E at its selected type."
    (destructuring-bind (type . body) clause
      (if (eq type t)
          `(t ,@body)
          `(,(expr-case-tags type)
            (let ((,e (truly-the ,type ,e)))
              (declare (ignorable ,e))
              ,@body))))))

(defmacro expr-case (e &body clauses)
  "Dispatch E by exact expression kind, exposing typed branches."
  (check-type e symbol)
  `(case (expr-kind ,e)
     ,@(loop for clause in clauses
         collect (expr-case-clause e clause))))

(defmacro symbolicate (&rest parts)
  "Intern the concatenation of PARTS in the macro caller's package."
  `(intern (format nil "~{~A~}" (list ,@parts)) *package*))

;;; Counters for profiling, compiled in when :NBE-STATS is on *FEATURES*.
(eval-when (:compile-toplevel :load-toplevel :execute)
  (defparameter *stat-names*
    '(:ev-closed :ev-closed-miss :ev-open :ev-open-miss :app :app-miss :push :push-miss
      :frame :frame-miss :grow :infer :infer-miss :deq :deq-slow :whnf :whnf-miss
      :whnf-core-miss :unfold :lam :lam-miss :trim :prune-miss :inst :inst-miss :type-miss
      :session :probe :probe-fail :eproj :eproj-hit :iproj :iproj-hit :app-probe :frame-probe
      :grow-slots :grow-probe :app-len :app-old :frame-len
      :derive :derive-fail :fire :fire-miss)))
(defglobal **stats** (make-array 64 :element-type 'fixnum :initial-element 0) (simple-array fixnum (*)))

(defmacro stat (name)
  "Increment NAME's counter if NbE statistics are compiled in."
  (when (member :nbe-stats *features*)
    `(incf (aref **stats** ,(position name (the list *stat-names*) :test #'eq)))))

(defmacro stat-add (name k)
  "Add K to NAME's counter if NbE statistics are compiled in."
  (when (member :nbe-stats *features*)
    `(incf (aref **stats** ,(position name (the list *stat-names*) :test #'eq)) ,k)))

(defun report-stats ()
  "Print the session's compiled-in NbE counters."
  (when (member :nbe-stats *features*)
    (loop for n in (the list *stat-names*) for i of-type fixnum from 0
      do (format *error-output* "~&stat ~(~A~) ~D~%" n (aref **stats** i)))))

;;; ------------------------------------------------------------------
;;; Identities.  Every value and substitution has an id, which keys the
;;; tables (addresses would move under the collector).
;;; Ids from different sessions may coincide; tables compare keys with EQ.

(defglobal **next-id** 1 (unsigned-byte 56))

(declaim (inline new-id))
(defun new-id ()
  "Return the next session-local identity."
  (let ((i **next-id**))
    (setf **next-id** (logand (1+ i) #xFFFFFFFFFFFFFF))
    i))

;; Table hashes fold words FxHash-style, an add and a multiply each, and
;; finish by folding the high half into the low bits the tables index by.
(defconstant +hk+ #xf1357aea2e62a9c5)
;; The multiplier is read from a constant vector: two loads, where an
;; immediate takes four instructions to build on arm64.
(defmacro hk ()
  "Load the shared 64-bit mantissa multiplier for table hashes."
  `(aref
    (the (simple-array (unsigned-byte 64) (1))
         (load-time-value (make-array 1 :element-type '(unsigned-byte 64) :initial-element +hk+) t))
    0))

(declaim (inline hfin))
(defun hfin (h)
  "Fold the upper hash bits into the range of nonnegative fixnums."
  (declare (type (unsigned-byte 64) h))
  (logand (logxor h (ash h -32)) most-positive-fixnum))
(defmacro hfold-k (h w k)
  "Fold word W into the 64-bit hash H using multiplier K."
  `(logand (* (logand (+ ,h (the (and fixnum unsigned-byte) ,w)) #xFFFFFFFFFFFFFFFF) ,k)
           #xFFFFFFFFFFFFFFFF))

(defmacro hfold (h w)
  "Fold word W into the 64-bit hash H with the standard multiplier."
  `(hfold-k (the (unsigned-byte 64) ,h) ,w (hk)))

(defmacro with-hk ((k) &body body)
  "Evaluate BODY with K bound to the table hash multiplier."
  `(let ((,k (hk))) (declare (type (unsigned-byte 64) ,k)) ,@body))

;; These hashes only select buckets; lossy memos still check the actual keys.
;; Moving a key during GC may lose a hit but cannot return an unrelated entry.
(defmacro memo-address (object &optional (extra-shift 0))
  "Extract low aligned address bits for indexing a lossy memo."
  (declare (type (integer 0 31) extra-shift))
  `(ldb (byte 32 ,(+ #.sb-vm:n-lowtag-bits extra-shift)) (sb-kernel:get-lisp-obj-address ,object)))

(defmacro memo-pointer-pair (a b)
  "Combine exact keys A and B using address windows one word shift apart."
  `(logxor (memo-address ,a) (memo-address ,b ,(integer-length (1- sb-vm:n-word-bytes)))))

(defmacro hash2 (a b)
  "Hash two nonnegative fixnum words."
  `(with-hk (%k) (hfin (hfold-k (hfold-k 0 ,a %k) ,b %k))))

(defmacro hash3 (a b c)
  "Hash three nonnegative fixnum words."
  `(with-hk (%k) (hfin (hfold-k (hfold-k (hfold-k 0 ,a %k) ,b %k) ,c %k))))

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
  "Pack a fresh identity, KIND and the OPEN flag for a new value."
  `(logior (ash (new-id) 5) (ash ,kind 1) (if ,open 1 0)))

(defstruct (val (:constructor nil) (:copier nil) (:predicate nil))
  (bits 0 :type fixnum)
  (ty nil))                             ; memoized type

(declaim (inline vkind vopen vid neutral-p))
(defun vkind (v)
  "Return V's value kind."
  (ldb (byte 4 1) (val-bits v)))

(defun vopen (v)
  "Whether V may mention a free local."
  (logbitp 0 (val-bits v)))

(defun vid (v)
  "Return the identity of V for hashing."
  (ash (val-bits v) -5))

(defun neutral-p (v)
  "Whether V is a neutral head or an application of one."
  (>= (vkind v) +const+))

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

(defstruct (vnat (:include val) (:constructor %vnat (bits literal)) (:copier nil) (:predicate nil))
  (literal 0 :read-only t))

(declaim (inline vnat-n))
(defun vnat-n (v)
  "Return V's nonnegative integer literal, which may be a bignum."
  (the unsigned-byte (vnat-literal v)))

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
  (nonproof-arity -1 :type fixnum)        ; most recent arity proven not to yield a proof
  (visible nil)                           ; declaration, cached once originally visible
  (rec-kind 0)                            ; declaration, :NONE for a nonrecursor, or 0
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

;; The full prefix hash lives unboxed; its hot accessor uses the raw slot inline.
(locally
  (declare (optimize (speed 1) (space 1)))
  (defstruct (vapp (:include vneu) (:constructor %vapp (bits head args hash))
              (:copier nil) (:predicate nil))
    (head nil :type vneu)
    (args #() :type simple-vector)
    (hash 0 :type (unsigned-byte 64) :read-only t)))

(declaim (sb-ext:freeze-type val vsort vpi vlam vnat vstr vneu vconst vlocal vproj vapp))

(declaim (inline head-of args-of nargs))
(defun head-of (v)
  "Return V's application head, or V if it has no spine."
  (if (= (vkind v) +app+) (vapp-head (truly-the vapp v)) v))

(defun args-of (v)
  "Return V's argument vector, empty for an unapplied value."
  (if (= (vkind v) +app+) (vapp-args (truly-the vapp v)) #()))

(defun nargs (v)
  "Return V's application argument count."
  (if (= (vkind v) +app+) (length (vapp-args (truly-the vapp v))) 0))

(defun dummy-value ()
  "Return a placeholder for a proven unused argument or capture."
  (%vsort (value-bits +sort+ nil) *level-zero*))
(defglobal **dummy** (dummy-value))

;;; Thunks for lambda domains, forced only when a type is needed.
(defstruct (lazy (:constructor %lazy (env sub expr)) (:copier nil) (:predicate nil))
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
  (bits 0 :type fixnum)                 ; 1 when OPEN
  (depth 0 :type fixnum))

(defstruct (enode (:include env) (:constructor %enode (bits depth head tail base)) (:copier nil)
            (:predicate nil))
  (head nil :type val)
  (tail nil :type env)
  (base nil :type env))                 ; the frame below the run

(defstruct (eframe (:include env) (:constructor %eframe (bits vals)) (:copier nil))
  (vals #() :type simple-vector))

(declaim (sb-ext:freeze-type env enode eframe))

(declaim (inline env-open enode-p))
(defun env-open (e)
  "Whether E contains a value mentioning a free local."
  (logbitp 0 (env-bits e)))

(defun enode-p (e)
  "Whether E is a linked environment node instead of a terminal frame."
  (/= 0 (env-depth (truly-the env e))))

(defglobal **empty-env** (%eframe 0 #()))

(declaim (inline env-size))
(defun env-size (e)
  "Count the linked and framed slots of E."
  (let ((d (env-depth e)))
    (if (/= d 0)
        (fx+ d (length (eframe-vals (truly-the eframe (enode-base (truly-the enode e))))))
        (length (eframe-vals (truly-the eframe e))))))

(declaim (ftype (function (t) nil) unbound-bvar))
(defun unbound-bvar (i)
  "Reject a bound variable index outside the available environment."
  (declare (ignore i))
  (kfail "unexpected bound variable"))

(declaim (inline env-get env-run-node))
(defun env-run-node (env index)
  "Return the linked node at INDEX, which must be within ENV's run."
  (declare (fixnum index))
  (loop while (> index 1)
    do (setf env (enode-tail (truly-the enode env))
             env (enode-tail (truly-the enode env))
             index (the fixnum (- index 2))))
  (if (= index 0)
      (truly-the enode env)
      (truly-the enode (enode-tail (truly-the enode env)))))

(defun env-get (env i)
  "Read de Bruijn slot I of ENV, or reject an unbound index."
  (declare (fixnum i))
  (let ((depth (env-depth (truly-the env env))))
    (if (< i depth)
        (enode-head (env-run-node env i))
        (let* ((frame (if (= depth 0) env (enode-base (truly-the enode env))))
               (values (eframe-vals (truly-the eframe frame)))
               (index (the fixnum (- i depth))))
          (if (< index (length values)) (svref values index) (unbound-bvar i))))))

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
(defun id-sub-p (s)
  "Whether S is the identity universe substitution."
  (eq s **id-sub**))

(declaim (inline levels=))
(defun levels= (a b)
  "Whether universe lists A and B have identical entries in order."
  (loop (cond ((null a) (return (null b)))
              ((null b) (return nil))
              ((not (eq (pop a) (pop b))) (return nil)))))

(defun levels-hash (ls)
  "Hash the ordered universe levels LS."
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
  "Write VAL to an arena, fresh, or stack vector slot without a card mark."
  `(setf (sb-kernel:%vector-raw-bits ,vec ,i) (sb-kernel:get-lisp-obj-address ,val)))
(defmacro svref-set (vec i val)
  "Write an ordinary vector slot with the collector's write barrier."
  `(setf (svref ,vec ,i) ,val))

;;; When no arena is current (a small input is checked without a worker
;;; arena), the tables go to the checker's own.
(defglobal **table-arena** nil)

(defun table-arena ()
  "Return the private arena for tables not allocated in a worker arena."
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
(defmacro tag-hash (h)
  "Mark H as occupied so that the hash cannot be the table's zero sentinel."
  `(logior ,h +hash-tag+))

;;; A table emptied after every declaration logs where its first +LOG+
;;; entries went: [count index...], a count above +LOG+ meaning that some
;;; went unlogged or moved (the table grew).  While the log holds every
;;; entry, emptying the table clears those entries alone.
(defconstant +log+ 16)
(deftype mtab-log () '(simple-array fixnum (#.(1+ +log+))))

(defmacro grow-limit (mask)
  "Return the growth threshold for a power-of-two table with MASK."
  `(ash ,mask -1))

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
  "Make an empty fixed-stride memo table with power-of-two capacity ENTRIES."
  (declare (type (unsigned-byte 4) stride) (type (unsigned-byte 48) entries))
  (%make-mtab (make-array (* stride entries) :initial-element 0) (1- entries) stride))

(declaim (inline free-mtab-index))
(defun free-mtab-index (vec hash mask stride &optional rehashing)
  "Find the first open slot at or after HASH's initial probe index."
  (declare (simple-vector vec) (fixnum hash mask stride))
  (let ((i (logand hash mask)))
    (declare (fixnum i))
    (loop
      (when (eql (svref vec (the fixnum (* i stride))) 0) (return i))
      (when rehashing (stat :grow-probe))
      (setf i (logand (1+ i) mask)))))

(defun rehash-mtab (old new mask stride)
  "Move every occupied bucket to a zero-filled replacement backing vector."
  (declare (simple-vector old new) (fixnum mask stride))
  (loop for base of-type fixnum from 0 below (length old) by stride
        for hash = (svref old base)
    unless (eql hash 0)
      do
      (stat :grow-slots)
      (let* ((index (free-mtab-index new (the fixnum hash) mask stride t))
             (slot (the fixnum (* index stride))))
        (cond
          ((= stride 2)
           (raw-set new slot (svref old base))
           (raw-set new (1+ slot) (svref old (1+ base))))
          (t
           (dotimes (k stride)
             (raw-set new (fx+ slot k) (svref old (fx+ base k)))))))))

(defun mtab-grow (tab &optional (rehash #'rehash-mtab))
  "Double TAB, relocating its live buckets with REHASH."
  (declare (function rehash))
  (stat :grow)
  (let* ((old (mtab-vec tab)) (stride (mtab-stride tab))
         (n (the fixnum (* 2 (1+ (mtab-mask tab))))) (mask (1- n)))
    #+nbe-stats (format *error-output* "~&grow stride ~D to ~D count ~D~%" stride n (mtab-count tab))
    (let ((new (in-table-arena (make-array (the fixnum (* stride n)) :initial-element 0))))
      (when (mtab-log tab) (setf (aref (the mtab-log (mtab-log tab)) 0) (1+ +log+)))
      (funcall rehash old new mask stride)
      (setf (mtab-vec tab) new (mtab-mask tab) mask (mtab-limit tab) (grow-limit mask)))))

(defun clear-logged-mtab (vec stride log count)
  "Clear exactly the COUNT buckets recorded in LOG."
  (declare (simple-vector vec) (type mtab-log log) (fixnum stride count))
  (loop for j of-type fixnum from 1 to count
    do (let ((base (aref log j)))
         (dotimes (k stride) (setf (svref vec (fx+ base k)) 0)))))

(defun mtab-clear (tab)
  "Clear TAB, touching only the occupied buckets when its insertion log is complete."
  (let ((log (mtab-log tab)) (n (mtab-count tab)))
    (declare (type (or null mtab-log) log) (fixnum n))
    (when (plusp n)
      (if (and log (<= n +log+) (= (aref log 0) n))
          (clear-logged-mtab (mtab-vec tab) (mtab-stride tab) log n)
          (fill (mtab-vec tab) 0))
      (setf (mtab-count tab) 0))
    (when log (setf (aref log 0) 0))))

(declaim (inline log-mtab-entry))
(defun log-mtab-entry (tab slot)
  "Record SLOT in TAB's bounded insertion log or mark the log incomplete."
  (declare (fixnum slot))
  (let* ((log (the mtab-log (mtab-log tab))) (count (aref log 0)))
    (cond ((< count +log+) (setf (aref log (1+ count)) slot (aref log 0) (1+ count)))
          ((= count +log+) (setf (aref log 0) (1+ +log+))))))

(defmacro with-mtab-probe ((vec slot entry tab hash stride) &body body)
  "Probe TAB linearly, binding its vector, bucket SLOT and stored hash ENTRY."
  (let ((mask (gensym "MASK")) (index (gensym "INDEX")))
    `(let* ((,vec (mtab-vec ,tab)) (,mask (mtab-mask ,tab)) (,index (logand ,hash ,mask)))
       (declare (fixnum ,mask ,index) (simple-vector ,vec))
       (loop
         (let* ((,slot (the fixnum (* ,index ,stride))) (,entry (svref ,vec ,slot)))
           ,@body)
         (setf ,index (logand (1+ ,index) ,mask))))))

(eval-when (:compile-toplevel :load-toplevel :execute)
  (defun memo-key-specs (keys)
    "Fill in the default comparator and type for each memo key."
    (loop for key in keys collect (if (consp key) key (list key 'eq))))

  (defun memo-key-declarations (keys)
    "Emit declarations for explicitly typed memo key parameters."
    (loop for (var nil type) in keys when type collect `(type ,type ,var)))

  (defun memo-key-tests (keys first)
    "Emit comparisons against the stored keys starting at offset FIRST."
    (declare (fixnum first))
    (loop for (var test type) in keys for offset of-type fixnum from first
      collect `(,test (the ,(or type t) (svref %vec (+ %b ,offset))) ,var)))

  (defun memo-key-stores (vars store first)
    "Emit STORE calls for VARS starting at bucket offset FIRST."
    (declare (fixnum first))
    (loop for var in vars for offset of-type fixnum from first
      collect `(,store %vec (+ %b ,offset) ,var)))

  (defun emit-mtab-maker (name stride logged)
    "Emit a constructor for an open-addressed memo table."
    `(defun ,name (&optional (entries 1024))
       "Make an empty memo table with power-of-two capacity ENTRIES."
       (let ((tab (make-mtab ,stride entries)))
         ,@(when logged
             `((setf (mtab-log tab) (make-array ,(1+ +log+) :element-type 'fixnum :initial-element 0))))
         tab)))

  (defun emit-mtab-get (name keys stride value-offset)
    "Emit the lookup for a typed fixed-stride memo table."
    `(defun ,name (%tab %hash ,@(mapcar #'first keys))
       "Return the memo value for the hash and keys, or NIL on a miss."
       (declare (type mtab %tab) (type (and fixnum unsigned-byte) %hash)
                ,@(memo-key-declarations keys))
       (let ((%h (tag-hash %hash)))
         (with-mtab-probe (%vec %b %eh %tab %h ,stride)
           (when (eql %eh 0) (return nil))
           (when (and (eq %eh %h) ,@(memo-key-tests keys 1))
             (return (svref %vec (+ %b ,value-offset))))))))

  (defun mtab-write-cases (keys store value-offset logged)
    "Emit the insert and overwrite cases for a probed bucket."
    (let* ((stores (memo-key-stores (mapcar #'first keys) store 1))
           (write-value `(,store %vec (+ %b ,value-offset) %value)))
      `(cond
         ((eql %eh 0)
          (setf (svref %vec %b) %h)
          ,@stores
          ,write-value
          (incf (mtab-count %tab))
          ,@(when logged '((log-mtab-entry %tab %b)))
          (return %value))
         ((and (eq %eh %h) ,@(memo-key-tests keys 1))
          ,write-value
          (return %value)))))

  (defun emit-mtab-put (name keys stride value-offset store logged)
    "Emit the insertion and update operations for a typed memo table."
    `(defun ,name (%tab %hash ,@(mapcar #'first keys) %value)
       "Store and return the value for the supplied hash and keys."
       (declare (type mtab %tab) (type (and fixnum unsigned-byte) %hash)
                ,@(memo-key-declarations keys))
       (when (>= (mtab-count %tab) (mtab-limit %tab)) (mtab-grow %tab))
       (let ((%h (tag-hash %hash)))
         (with-mtab-probe (%vec %b %eh %tab %h ,stride)
           ,(mtab-write-cases keys store value-offset logged))))))

(defmacro define-mtab (spec &rest keys)
  "Define a constructor, lookup and update for a fixed-stride memo table.
SPEC is NAME or (NAME :BARRIER flag :LOG flag). A key is its variable name
or (VARIABLE COMPARATOR TYPE); the default comparator is EQ."
  (declare (list keys))
  (let* ((name (if (consp spec) (first spec) spec))
         (options (when (consp spec) (rest spec)))
         (store (if (getf options :barrier) 'svref-set 'raw-set))
         (logged (getf options :log))
         (value-offset (fx+ 1 (length keys)))
         (stride (fx+ 1 value-offset))
         (keys (memo-key-specs keys))
         (get (symbolicate name "-GET")))
    `(progn
       ,(emit-mtab-maker (symbolicate "MAKE-" name) stride logged)
       (declaim (inline ,get))
       ,(emit-mtab-get get keys stride value-offset)
       ,(emit-mtab-put (symbolicate name "-PUT") keys stride value-offset store logged))))

(eval-when (:compile-toplevel :load-toplevel :execute)
  (defun emit-lossy-get (name vars stride mask n)
    "Emit a direct-mapped memo lookup that verifies every key."
    `(defun ,name (%vec %h ,@vars)
       "Return the value for matching keys, or NIL on a cache miss."
       (declare (simple-vector %vec) (type (and fixnum unsigned-byte) %h))
       (let ((%b (the fixnum (* (logand %h ,mask) ,stride))))
         (and ,@(memo-key-tests (memo-key-specs vars) 0)
              (svref %vec (+ %b ,n))))))

  (defun emit-lossy-put (name vars stride mask n)
    "Emit a direct-mapped memo insertion that replaces the selected bucket."
    `(defun ,name (%vec %h ,@vars %value)
       "Replace the chosen bucket and return the stored value."
       (declare (simple-vector %vec) (type (and fixnum unsigned-byte) %h))
       (let ((%b (the fixnum (* (logand %h ,mask) ,stride))))
         ,@(memo-key-stores vars 'raw-set 0)
         (raw-set %vec (+ %b ,n) %value)
         %value))))

(defmacro define-lossy (name bits &rest vars)
  "Define a direct-mapped table with 2^BITS slots and EQ keys VARS."
  (declare (list vars) (type (integer 0 #.(1- (integer-length most-positive-fixnum))) bits))
  (let* ((n (length vars)) (stride (fx+ 1 n)) (size (the fixnum (ash 1 bits)))
         (mask (1- size)) (get (symbolicate name "-GET")) (put (symbolicate name "-PUT"))
         (make (symbolicate "MAKE-" name)))
    `(progn
       (defun ,make ()
         "Make an empty direct-mapped memo table."
         (make-array ,(the fixnum (* stride size)) :initial-element 0))
       (declaim (inline ,get ,put))
       ,(emit-lossy-get get vars stride mask n)
       ,(emit-lossy-put put vars stride mask n))))

(define-lossy lambda-checks 16 expr domain sub)
(define-mtab sorts level)
(define-mtab consts name (levels levels=))
(define-mtab nats (n nat=))
(define-mtab strs (s string= (simple-array character (*))))
(define-mtab projs name idx struct)
(define-lossy lams 18 dom env sub body typed)
(define-mtab subs (params levels=) (levels levels=))
(define-lossy lazies 18 expr env sub)
(define-lossy eval-closed 20 expr sub)
(define-lossy infer-closed 19 expr sub mode)
(define-lossy infer-open 18 expr sub env mode)
(define-lossy verdicts 21 a b)
(define-mtab (fails :log t) a b)
(define-mtab conv-locals depth dom)
(define-mtab arg-masks name count)
(define-mtab rec-rules name idx (levels levels=))
(define-mtab scopes (params levels=))
(define-mtab level-substs level sub)
(define-mtab rec-inducts name)
(define-lossy env-cache 22 val env)
(define-lossy eval-open 20 expr sub env)
(define-lossy inst-cache 20 pi arg)
(define-lossy prune-cache 18 env mask)

;; Frames are keyed by their value vectors; their table keeps [hash value].
(defun make-vtab (&optional (entries 4096))
  "Make a memo table holding only the hash and interned value in each bucket."
  (make-mtab 2 entries))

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

(eval-when (:compile-toplevel :load-toplevel :execute)
  (defun session-root-initializer (make entries entries-p hint index)
    "Emit one root allocation with its explicit size or session history hint."
    (cond (hint `(sized ,index ,make ,entries))
          ((consp make) make)
          (entries-p `(,make ,entries))
          (t `(,make))))

  (defun session-root-forms (specs)
    "Collect root definitions and the assignment pairs for reset and release."
    (let ((definitions nil) (resets nil) (releases nil) (hint-count 0))
      (declare (fixnum hint-count))
      (dolist (spec specs)
        (destructuring-bind (name make &key (entries nil entries-p) hint (empty nil) type) spec
          (let ((root (symbolicate "**" name "**")))
            (push `(defglobal ,root ,empty ,@(when type (list type))) definitions)
            (push root resets)
            (push (session-root-initializer make entries entries-p hint hint-count) resets)
            (push root releases)
            (push empty releases)
            (when hint (incf hint-count)))))
      (values hint-count (nreverse definitions) (nreverse resets) (nreverse releases)))))

(defmacro define-session-roots (&rest specs)
  "Generate session globals and matching reset/release operations from SPECS.
Each is (NAME MAKE :ENTRIES n :HINT flag :EMPTY value :TYPE type). Hinted
constructors use their previous occupancy; EMPTY is also the initial value."
  (multiple-value-bind (hint-count definitions resets releases) (session-root-forms specs)
    `(progn
       (defglobal **last-counts** (make-array ,hint-count :element-type 'fixnum :initial-element 0))
       (declaim (type (simple-array fixnum (,hint-count)) **last-counts**))
       (defglobal **hinted** #() simple-vector)
       ,@definitions
       (defun reset-session-roots ()
         "Allocate the session roots, recording the tables with reusable size hints."
         (setf **hinted** (make-array ,hint-count :initial-element 0) ,@resets))
       (defun release-session-roots ()
         "Drop references to the session's tables before releasing their arena."
         (setf **hinted** #() ,@releases)))))

(defconstant +app-memo-initial-size+ (ash 1 18))
(defconstant +app-memo-row-size+ 8)

(defglobal **last-app-slots** 0 fixnum)

(defun make-app-memo ()
  "Size the next memo from the number of slots used by the previous session."
  (let ((used **last-app-slots**))
    (make-array
     (if (<= used +app-memo-initial-size+)
         +app-memo-initial-size+
         (the fixnum (ash 1 (integer-length (1- used)))))
     :initial-element 0)))

(defun make-app-vtab (entries)
  "Reserve one pointer per application bucket at half load."
  (declare (type (unsigned-byte 46) entries))
  (make-mtab 1 (ash entries 1)))

(define-session-roots
  (sorts make-sorts :entries +table-tiny+ :hint t)
  (consts make-consts :entries +table-large+ :hint t)
  (nats make-nats :entries +table-tiny+ :hint t)
  (strs make-strs :entries +table-rare+ :hint t)
  (projs make-projs :entries +table-medium+ :hint t)
  (lams make-lams :empty #() :type simple-vector)
  (apps make-app-vtab :entries +table-huge+ :hint t)
  (frames make-vtab :entries +table-medium+ :hint t)
  (subs make-subs :entries +table-small+ :hint t)
  (lazies make-lazies :empty #() :type simple-vector)
  (eval-closed make-eval-closed :empty #() :type simple-vector)
  (eval-open make-eval-open :empty #() :type simple-vector)
  (infer-closed make-infer-closed :empty #() :type simple-vector)
  (infer-open make-infer-open :empty #() :type simple-vector)
  (verdicts make-verdicts :empty #() :type simple-vector)
  (fails make-fails :entries +table-rare+)
  (conv-locals make-conv-locals :entries +table-small+ :hint t)
  (arg-masks make-arg-masks :entries +table-small+ :hint t)
  (lambda-checks make-lambda-checks :empty #() :type simple-vector)
  (rec-rules make-rec-rules :entries +table-small+ :hint t)
  (scopes make-scopes :entries +table-rare+)
  (rec-inducts make-rec-inducts :entries +table-small+ :hint t)
  (env-cache make-env-cache :empty #() :type simple-vector)
  (inst-cache make-inst-cache :empty #() :type simple-vector)
  (prune-cache make-prune-cache :empty #() :type simple-vector)
  ;; Open applications: [eval: sub env value] [infer: sub env type scope mode].
  (app-memo make-app-memo :empty #() :type simple-vector)
  (level-subst make-level-substs :entries +table-small+ :hint t)
  ;; TRIM-MASK scratch (at most +MASK-BITS+ slots) and the argument stack.
  (trim-buf (make-array 64 :initial-element 0) :empty #() :type simple-vector)
  (arg-stack (make-array 4096 :initial-element 0) :empty #() :type simple-vector))

(defglobal **app-row-base** +app-memo-row-size+ (integer 8 #.most-positive-fixnum))
(defglobal **app-row-next** +app-memo-row-size+ (integer 8 #.most-positive-fixnum))

(defun restart-app-memo ()
  "Advance the row base past every previously assigned application token."
  (setf **app-row-base** **app-row-next**))

(defmacro vector-data-address (vector)
  "The machine address of the first element of the simple vector VECTOR."
  `(the sb-ext:word
        (+ (- (sb-kernel:get-lisp-obj-address ,vector) sb-vm:other-pointer-lowtag)
           (* sb-vm:vector-data-offset sb-vm:n-word-bytes))))

(declaim (inline memory-copy))
(locally (declare (optimize (space 1)))
  (sb-alien:define-alien-routine ("memcpy" memory-copy) sb-alien:void
    (to sb-alien:unsigned-long) (from sb-alien:unsigned-long) (bytes sb-alien:unsigned-long)))

(defun copy-memo-vector (old new)
  "Copy OLD into the larger arena vector NEW. As with RAW-SET, no card mark is needed."
  (declare (simple-vector old new) (optimize (space 1)))
  (sb-sys:with-pinned-objects (old new)
    (let ((bytes (* sb-vm:n-word-bytes (length old))))
      (memory-copy (vector-data-address new) (vector-data-address old) bytes))))

(defun grow-app-memo (needed)
  "Relocate the rows with room through NEEDED, leaving the extension zero."
  (declare (type (and fixnum unsigned-byte) needed))
  (let* ((old **app-memo**)
         (size (max needed +app-memo-initial-size+ (* 2 (length old))))
         (new (in-table-arena (make-array size :initial-element 0))))
    (declare (simple-vector old new) (fixnum size))
    (copy-memo-vector old new)
    (setf **app-memo** new)))

(defun assign-app-memo-index (e)
  "Assign E the next fresh zero-filled row and return its vector index."
  (declare (type app e))
  (let ((token **app-row-next**))
    (when (> token (- most-positive-fixnum +app-memo-row-size+))
      (kfail "application row token space exhausted"))
    (let* ((index (- token **app-row-base**))
           (needed (+ index +app-memo-row-size+)))
      (when (> needed (length **app-memo**)) (grow-app-memo needed))
      (setf **app-row-next** (+ token +app-memo-row-size+)
            (app-cache-slot e) token)
      index)))

(declaim (ftype (function (app) (values fixnum &optional)) app-memo-index)
         (inline app-memo-index))
(defun app-memo-index (e)
  "Return E's current-session row index, assigning a fresh row on a miss."
  (declare (type app e))
  (let ((token (app-cache-slot e)) (base **app-row-base**))
    (if (>= token base)
        (- token base)
        (assign-app-memo-index e))))

;;; Application spines occupy **ARG-STACK**[base, base + n), above
;;; **ARG-TOP**.  A frame owns its slots until it restores the top; growing
;;; installs a fresh vector for outer frames while inner ones retain the old.
;;; Non-local exits restore the top in WITH-BUDGET or at declaration/reset.
(defglobal **arg-top** 0 fixnum)

(defstruct (scope (:constructor make-scope (names)) (:copier nil) (:predicate nil))
  "The universe parameter names of a declaration, interned within an NbE session."
  (names nil :type list :read-only t)
  (host nil)                           ; the last scope against which NAMES were tested
  (inside nil))                        ; whether HOST contained every name

(defglobal **uparams** nil (or null scope)) ; the declaration's universe scope
(defglobal **scoped** 0 fixnum)         ; bumped when a check depends on them
(defglobal **depth** 0 fixnum)          ; binders opened by conversion and inference
(defglobal **steps** most-positive-fixnum fixnum)
(defglobal **probing** nil)
(defglobal **ready** nil)
(defglobal **deriving** nil)            ; set while a rule is derived over fresh locals
(defglobal **derivations** 0 fixnum)    ; rules derived this session

(defun record-counts ()
  "Remember the current memo occupancy before discarding the session."
  (let ((used (- **app-row-next** **app-row-base**)))
    (when (plusp used) (setf **last-app-slots** used)))
  (let ((v **hinted**))
    (dotimes (i (length v))
      (let ((tab (svref v i)))
        (unless (eql tab 0)
          (setf (aref **last-counts** i) (mtab-count (sb-ext:truly-the mtab tab))))))))

(defun nbe-start ()
  "Start a logical run without sizing history from earlier runs."
  (fill **last-counts** 0)
  (setf **hinted** #() **last-app-slots** 0 **ready** nil))

(defun nbe-release ()
  "Record session sizes, drop every arena-bearing root, then destroy the
private table arena.  Safe before worker teardown and when called repeatedly."
  (record-counts)
  (release-session-roots)
  (restart-app-memo)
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
  "Allocate fresh tables and reset the logical session's counters and flags."
  (reset-session-roots)
  (restart-app-memo)
  (setf **arg-top** 0 **dummy** (dummy-value)
        **scoped** 0 **depth** 0 **steps** most-positive-fixnum **probing** nil
        **deriving** nil **derivations** 0 **ready** t)
  (stat :session))

(defun universe-names-hash (params seed)
  "Hash the ordered universe parameter names, starting from SEED."
  (declare (type (unsigned-byte 64) seed))
  (let ((hash seed))
    (declare (type (unsigned-byte 64) hash))
    (with-hk (k)
      (dolist (param params) (setf hash (hfold-k hash (name-hash param) k))))
    (hfin hash)))

(defun canonical-scope (params)
  "Intern the scope for PARAMS, using NIL for the empty scope."
  (when params
    (let ((h (universe-names-hash params 37)))
      (or (scopes-get **scopes** h params)
          (scopes-put **scopes** h params (make-scope params))))))

(defun scope-covered-p (host scope)
  "Whether the nonempty SCOPE is included in HOST, which may be NIL."
  (and host
       (loop with names = (scope-names host)
             for p in (scope-names scope) always (member p names :test #'eq))))

(defun scope-within-p (scope)
  "Check inclusion in the current scope, reusing the most recent comparison."
  (let ((current **uparams**))
    (if (eq (scope-host scope) current)
        (scope-inside scope)
        (setf (scope-host scope) current
              (scope-inside scope) (scope-covered-p current scope)))))

(defun nbe-declaration-reset ()
  "Clear declaration-local state without discarding session sizing history."
  (mtab-clear **fails**)
  (setf **depth** 0 **steps** most-positive-fixnum **probing** nil
        **arg-top** 0 **deriving** nil))

(declaim (ftype (function (fixnum) simple-vector) grow-arg-stack))
(defun grow-arg-stack (need)
  "A fresh argument stack with room for NEED slots, for the frames above
the current top (the frames below keep the vector they reserved in)."
  (declare (fixnum need))
  (let ((size (max (the fixnum (* 2 (length **arg-stack**))) (fx+ need 1024))))
    (setf **arg-stack** (in-table-arena (make-array size :initial-element 0)))))

(defmacro with-args ((stk base end n) &body body)
  "BODY's (single) value, run with STK[BASE, END), END = BASE + N, reserved
on the argument stack."
  (let ((v (gensym "V")))
    `(let* ((,base **arg-top**) (,end (+ ,base ,n))
            (,stk
              (let ((%s **arg-stack**))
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
(defun exhausted ()
  "Abort the active bounded probe when its fuel runs out."
  (throw '%exhausted :exhausted))

(defmacro tick ()
  "Consume one probe step and abort if no fuel remains."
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
;;; Constructors. Lambda closures and thunks use bounded memoization.

(defun mk-sort (l)
  "Return the interned sort at universe level L."
  (let ((h (level-hash l)))
    (or (sorts-get **sorts** h l)
        (sorts-put **sorts** h l (%vsort (value-bits +sort+ nil) l)))))

(declaim (inline const-declaration))
(defun const-declaration (head)
  "Return HEAD's visible declaration, caching successful lookups."
  (declare (type vconst head))
  (or (vconst-visible head)
      (let ((c (find-const (vconst-name head))))
        (when c (setf (vconst-visible head) c)))))

(defun konst (name levels)
  "The neutral constant NAME at LEVELS."
  (let ((h (hash2 (name-hash name) (levels-hash levels))))
    (or (consts-get **consts** h name levels)
        (consts-put **consts** h name levels (%vconst (value-bits +const+ nil) name levels)))))

(defun mk-nat (n)
  "Return the interned natural-number value N."
  (declare (type unsigned-byte n))
  (let ((h (if (typep n 'fixnum) (logand n most-positive-fixnum) (logand (sxhash n) most-positive-fixnum))))
    (or (nats-get **nats** h n)
        (nats-put **nats** h n (%vnat (value-bits +nat+ nil) n)))))

(defun mk-str (s)
  "Return the interned value of character string S."
  (declare (type (simple-array character (*)) s))
  (let ((h (logand (sxhash s) most-positive-fixnum)))
    (or (strs-get **strs** h s)
        (strs-put **strs** h s (%vstr (value-bits +str+ nil) s)))))

(defun mk-proj-head (sname idx struct)
  "Intern a neutral projection IDX from the STRUCT value of type SNAME."
  (declare (fixnum idx) (type val struct))
  (let ((h (hash3 (name-hash sname) idx (vid struct))))
    (or (projs-get **projs** h sname idx struct)
        (let ((value (%vproj (value-bits +proj+ (vopen struct)) sname idx struct)))
          (projs-put **projs** h sname idx struct value)))))

(defun mk-lam (dom env sub body typed)
  "Reuse the exact lambda closure over DOM, ENV, SUB, and BODY when cached."
  (declare (type lazy dom) (type env env) (type sub sub) (type expr body))
  (stat :lam)
  (let ((h (logxor (memo-pointer-pair dom env) (memo-pointer-pair sub body))))
    (or (lams-get **lams** h dom env sub body typed)
        (progn
          (stat :lam-miss)
          (lams-put **lams** h dom env sub body typed
            (%vlam (value-bits +lam+ (env-open env)) dom env sub body typed))))))

(declaim (inline mk-pi))
(defun mk-pi (dom env sub body typed)
  "Make a Pi closure with domain DOM and codomain BODY."
  (%vpi (value-bits +pi+ (or (vopen dom) (env-open env))) dom env sub body typed))

(defun fresh-local (type &optional value)
  "Make an identity-distinct local with TYPE and optional let-bound VALUE."
  (%vlocal (value-bits +local+ t) type value))

(defun mk-lazy (env sub e)
  "Reuse the exact thunk for E in ENV under SUB when cached."
  (declare (type env env) (type sub sub) (type expr e))
  (let ((h (logxor (memo-pointer-pair e env) (memo-address sub))))
    (or (lazies-get **lazies** h e env sub)
        (lazies-put **lazies** h e env sub (%lazy env sub e)))))

;;; Applications: F applied to ARGS[START, END).  If F is a VAPP, its head,
;;; arguments and raw hash accumulator are reused as the prefix.
(declaim (inline same-app-arguments-p store-vtab-value make-spined-app))
(defun same-app-arguments-p (v prefix args start size)
  "Compare a candidate's old prefix and new argument slice after its head matched."
  (declare (type vapp v) (simple-vector prefix args) (type (and fixnum unsigned-byte) start size))
  (let ((stored (vapp-args v)) (old (length prefix)))
    (and (= (length stored) size)
         (loop for i of-type (and fixnum unsigned-byte) below old always (eq (svref stored i) (svref prefix i)))
         (loop for i of-type (and fixnum unsigned-byte) from old below size
               for j of-type (and fixnum unsigned-byte) from start
               always (eq (svref stored i) (svref args j))))))

(defun vtab-insert (tab hash value)
  "Insert a new value into TAB, growing and finding a new slot first."
  (declare (type mtab tab) (type (and fixnum unsigned-byte) hash))
  (mtab-grow tab)
  (let* ((vec (mtab-vec tab)) (slot (* 2 (free-mtab-index vec hash (mtab-mask tab) 2))))
    (declare (fixnum slot))
    (setf (svref vec slot) hash)
    (raw-set vec (1+ slot) value)
    (incf (mtab-count tab))
    value))

(defun store-vtab-value (tab vec slot hash value)
  "Use the probed free SLOT unless growing TAB invalidates it."
  (declare (type mtab tab) (simple-vector vec) (fixnum slot))
  (if (< (mtab-count tab) (mtab-limit tab))
      (progn
        (setf (svref vec slot) hash)
        (raw-set vec (1+ slot) value)
        (incf (mtab-count tab))
        value)
      (vtab-insert tab hash value)))

(defun make-spined-app (head prefix args start size acc bits)
  "Allocate an application and determine openness while copying new arguments."
  (declare (simple-vector prefix args) (type (and fixnum unsigned-byte) start size) (type (unsigned-byte 64) acc)
           (type (and fixnum unsigned-byte) bits))
  (let ((values (make-array size)) (old (length prefix)))
    (dotimes (i old) (raw-set values i (svref prefix i)))
    (loop for i of-type (and fixnum unsigned-byte) from old below size
          for j of-type (and fixnum unsigned-byte) from start
          for arg = (svref args j)
          do (raw-set values i arg)
             (setf bits (logior bits (val-bits (truly-the val arg)))))
    (%vapp (value-bits +app+ (logbitp 0 bits)) head values acc)))

(declaim (inline app-vtab-hash store-app-vtab-value))
(defun app-vtab-hash (value)
  "Derive VALUE's bucket hash from its retained rolling hash."
  (declare (type vapp value))
  (hfin (vapp-hash value)))

(defun rehash-app-vtab (old new mask stride)
  "Reinsert every occupied application bucket in NEW without eviction."
  (declare (simple-vector old new) (fixnum mask) (ignore stride))
  (loop for value across old unless (eql value 0)
    do (stat :grow-slots)
       (let ((slot (free-mtab-index new (app-vtab-hash (truly-the vapp value)) mask 1 t)))
         (raw-set new slot value))))

(defun app-vtab-insert (tab value)
  "Insert VALUE after growing and reprobing its application table."
  (declare (type mtab tab) (type vapp value))
  (mtab-grow tab #'rehash-app-vtab)
  (let* ((vec (mtab-vec tab))
         (slot (free-mtab-index vec (app-vtab-hash value) (mtab-mask tab) 1)))
    (raw-set vec slot value)
    (incf (mtab-count tab))
    value))

(defun store-app-vtab-value (tab vec slot value)
  "Store VALUE at SLOT, or grow and reinsert at the half-load boundary."
  (declare (type mtab tab) (simple-vector vec) (fixnum slot) (type vapp value))
  (if (< (mtab-count tab) (mtab-limit tab))
      (progn (raw-set vec slot value) (incf (mtab-count tab)) value)
      (app-vtab-insert tab value)))

(declaim (inline intern-spined-app))
(defun intern-spined-app (head prefix args start end acc bits k)
  "Extend the prefix hash, probe the app table, and allocate only on a miss."
  (declare (simple-vector prefix args) (type (and fixnum unsigned-byte) start end)
           (type (unsigned-byte 64) acc k) (type (and fixnum unsigned-byte) bits))
  (let ((size (fx+ (length prefix) (- end start))))
    (stat-add :app-len size)
    (stat-add :app-old (length prefix))
    (loop for i of-type (and fixnum unsigned-byte) from start below end
      do (setf acc (hfold-k acc (val-bits (truly-the val (svref args i))) k)))
    (let ((hash (hfin acc)) (tab **apps**))
      (with-mtab-probe (vec slot entry tab hash 1)
        (cond
          ((eql entry 0)
           (stat :app-miss)
           (return (store-app-vtab-value tab vec slot (make-spined-app head prefix args start size acc bits))))
          ((and (eq (vapp-head (truly-the vapp entry)) head)
                (same-app-arguments-p (truly-the vapp entry) prefix args start size))
           (return entry)))
        (stat :app-probe)))))

(declaim (inline mk-const-app))
(defun mk-const-app (head args start end)
  "Intern a nonempty spine starting at a known constant."
  (declare (type vconst head) (simple-vector args) (type (and fixnum unsigned-byte) start end))
  (stat :app)
  (with-hk (k)
    (let ((bits (val-bits head)))
      (intern-spined-app head #() args start end (hfold-k 0 bits k) bits k))))

(defun mk-app (f args start end)
  "Intern F applied to ARGS[START, END), reusing an existing application prefix."
  (declare (type vneu f) (simple-vector args) (type (and fixnum unsigned-byte) start end))
  (stat :app)
  (when (= start end) (return-from mk-app f))
  (with-hk (k)
    (let ((bits (val-bits f)))
      (if (= (ldb (byte 4 1) bits) +app+)
          (let ((app (truly-the vapp f)))
            (intern-spined-app (vapp-head app) (vapp-args app) args start end (vapp-hash app) bits k))
          (intern-spined-app f #() args start end (hfold-k 0 bits k) bits k)))))

(declaim (ftype (function (simple-vector fixnum t (and fixnum unsigned-byte)) eframe) mk-frame-hashed))

(defun mk-frame (buf n open)
  "The frame holding BUF[0, N)."
  (declare (simple-vector buf) (fixnum n))
  (when (= n 0) (return-from mk-frame **empty-env**))
  (let ((acc n) (k (hk)))
    (declare (type (unsigned-byte 64) acc k))
    (dotimes (i n) (setf acc (hfold-k acc (val-bits (truly-the val (svref buf i))) k)))
    (mk-frame-hashed buf n open (hfin acc))))

(declaim (inline frame-matches-p probe-frame))
(defun frame-matches-p (frame buf count)
  "Whether FRAME holds the same COUNT values as BUF."
  (declare (type eframe frame) (simple-vector buf) (fixnum count))
  (let ((values (eframe-vals frame)))
    (and (= (length values) count)
         (loop for i of-type fixnum below count always (eq (svref values i) (svref buf i))))))

(defun probe-frame (vec mask hash buf count)
  "Return the interned frame or the first open slot along its probe."
  (declare (simple-vector vec buf) (fixnum mask hash count))
  (loop for i of-type fixnum = (logand hash mask) then (logand (1+ i) mask)
    do (let* ((slot (the fixnum (* i 2))) (entry (svref vec slot)))
         (when (eql entry 0) (return (values nil slot)))
         (when (eq entry hash)
           (let ((frame (truly-the eframe (svref vec (1+ slot)))))
             (when (frame-matches-p frame buf count) (return (values frame slot)))))
         (stat :frame-probe))))

(defun mk-frame-hashed (buf n open h)
  "Intern BUF[0, N) as a frame with its precomputed hash H."
  (declare (simple-vector buf) (fixnum n) (type (and fixnum unsigned-byte) h))
  (stat :frame)
  (stat-add :frame-len n)
  (let* ((hash (tag-hash h)) (tab **frames**) (vec (mtab-vec tab)))
    (multiple-value-bind (hit slot) (probe-frame vec (mtab-mask tab) hash buf n)
      (when hit (return-from mk-frame-hashed hit))
      (stat :frame-miss)
      (let* ((bits (if open 1 0))
             (values (make-array n)))
        (dotimes (i n) (raw-set values i (svref buf i)))
        (store-vtab-value tab vec slot hash (%eframe bits values))))))

(defun copy-env-slots (env buf start)
  "Copy ENV's linked run and terminal frame into BUF starting at START."
  (declare (type env env) (simple-vector buf) (fixnum start))
  (loop while (enode-p env)
    do (raw-set buf start (enode-head (truly-the enode env)))
       (setf env (enode-tail (truly-the enode env)))
       (incf start))
  (let ((vals (eframe-vals (truly-the eframe env))))
    (loop for value across vals for i of-type fixnum from start
      do (raw-set buf i value))))

(defun env-collapse (env v)
  "Make a frame for V pushed onto ENV when its linked run is full."
  (let* ((n (1+ (env-size env))) (buf (make-array n)))
    (raw-set buf 0 v)
    (copy-env-slots env buf 1)
    (mk-frame buf n (or (vopen v) (env-open env)))))

(declaim (inline env-push-miss))
(defun env-push-miss (env v h)
  "Build and memoize a pushed environment, collapsing a full run if needed."
  (declare (type env env) (type val v) (type (and fixnum unsigned-byte) h))
  (stat :push-miss)
  (let ((depth (env-depth env)))
    (env-cache-put **env-cache** h v env
      (if (>= depth +run+)
          (env-collapse env v)
          (let ((bits (logand 1 (logior (val-bits v) (env-bits env))))
                (base (if (= depth 0) env (enode-base (truly-the enode env)))))
            (%enode bits (1+ depth) v env base))))))

;;; Inline: the cache hits about half the time.
(declaim (inline env-push))
(defun env-push (env v)
  "Return the environment formed by pushing V onto ENV."
  (declare (type env env) (type val v))
  (stat :push)
  (let ((h (memo-pointer-pair v env)))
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
  (let ((h (hash2 (universe-names-hash params 31) (levels-hash levels))))
    (or (subs-get **subs** h params levels)
        (subs-put **subs** h params levels (%sub (new-id) params levels)))))

(defun subst-level (l sub)
  "Apply SUB to universe level L, reusing the session memo."
  (if (or (id-sub-p sub) (not (level-has-param l)))
      l
      (let ((h (hash2 (level-hash l) (sub-id sub))))
        (or (level-substs-get **level-subst** h l sub)
            (let ((value (level-instantiate l (sub-params sub) (sub-levels sub))))
              (level-substs-put **level-subst** h l sub value))))))

(defun subst-levels (ls sub)
  "Apply SUB to every level in LS, sharing the list if they are all unchanged."
  (if (or (id-sub-p sub) (notany #'level-has-param ls))
      ls
      (mapcar (lambda (l) (subst-level l sub)) ls)))
