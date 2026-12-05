(defpackage #:alien/src/nbe/derive
  (:use #:common-lisp)
  (:import-from #:alien/src/shared/package #:fx+ #:generic-arithmetic #:kernel-error)
  (:import-from #:alien/src/shared/name #:*n-nat-succ* #:*n-nat-zero* #:name #:name-to-string)
  (:import-from #:alien/src/shared/expr #:binder-body #:expr #:lam-p)
  (:import-from #:alien/src/shared/env #:cinfo-ctors #:cinfo-kind #:cinfo-lparams #:cinfo-nfields #:cinfo-nparams
    #:cinfo-value #:find-const)
  (:import-from #:alien/src/nbe/package #:def-eq #:derive #:derive-check #:fire)
  (:import-from #:alien/src/nbe/value #:**arg-top** #:**depth** #:**derivations** #:**deriving** #:**dummy**
    #:**probing** #:**steps** #:+const+ #:+lam+ #:+local+ #:+nat+ #:+pi+ #:+proj+ #:+str+ #:args-of #:env-size
    #:fresh-local #:head-of #:konst #:lazy-env #:levels= #:mk-nat #:nargs #:stat #:tick #:vconst #:vconst-levels
    #:vconst-name #:vkind #:vlam-dom #:vlam-env #:vlocal #:vlocal-value #:vnat #:vnat-n #:vopen #:vpi-dom
    #:%exhausted #:vpi-env #:vproj-struct)
  (:import-from #:alien/src/nbe/eval #:apply-args #:apply-vec)
  (:import-from #:alien/src/nbe/whnf #:*derive-checking* #:const-body #:rec-induct #:str-to-ctor #:unfold-plain #:whnf)
  (:import-from #:alien/src/nbe/conv #:rec-major-index)
  (:import-from #:alien/src/nbe/infer #:subst-locals))

(in-package #:alien/src/nbe/derive)
(declaim (optimize (speed 3) (safety 0) (debug 0) (space 0) (compilation-speed 0)))

;;; Rules derived for hot definitions (nano-lean's derive.rs).  Evaluating
;;; f x1 ... xn on fresh locals and splitting on the constructors of each
;;; local a recursor blocks on gives a tree of guards whose leaves are
;;; reducts of f applied to the locals (some replaced by constructor
;;; applications over further locals).  Reduction commutes with
;;; substitution, so a leaf with the locals replaced by matching arguments
;;; is a reduct of the call.
;;;
;;; This holds only for reductions that do not look at the locals beyond
;;; their syntax: their types are placeholders.  While **DERIVING** holds,
;;; the type-directed steps (structure eta of a major, K, structure
;;; expansion) leave open values alone, Nat primitives on open values stay
;;; folded, and no further rule is derived.  A step left out only makes a
;;; leaf less reduced; WHNF goes on from the instantiated leaf.

(defconstant +max-derivations+ 256)     ; per session; amortizes construction
(defconstant +derive-budget+ (ash 1 16))  ; reduction work per attempt
(defconstant +max-arity+ 16)            ; initial bindings per explored node
(defconstant +max-splits+ 3)            ; guards traversed by each FIRE
(defconstant +max-nodes+ 64)            ; explored rule-tree size
(defconstant +template-nodes+ 256)      ; substitution work at a leaf

;;; A rule binds its first ARITY arguments to LOCALS and walks ROOT.  A node
;;; is a value (a leaf: the reduct with the bound locals replaced), NIL (no
;;; usable leaf) or a DSPLIT.
(defstruct (drule (:constructor make-drule (arity locals root)) (:copier nil) (:predicate nil))
  (arity 0 :type fixnum)
  (locals #() :type simple-vector)
  (root nil))

;;; A split on the binding at SLOT (bindings are numbered in the order they
;;; are made: the arguments, then each matched constructor's arguments).
(defstruct (dsplit (:constructor make-dsplit (slot branches)) (:copier nil))
  (slot 0 :type fixnum)
  (branches #() :type simple-vector))

;;; The branch for the constructor CTOR at LEVELS applied to NARGS
;;; arguments (parameters and fields), which bind LOCALS.
(defstruct (dbranch (:constructor make-dbranch (ctor levels nargs locals node)) (:copier nil) (:predicate nil))
  (ctor nil :type name)
  (levels nil :type list)
  (nargs 0 :type fixnum)
  (locals #() :type simple-vector)
  (node nil))

;;; A slot during derivation: its local, or once split, the constructor
;;; HEAD applied to the N slots from K.
(defstruct (dslot (:constructor make-dslot (local)) (:copier nil) (:predicate nil))
  (local nil :type vlocal)
  (head nil)
  (k 0 :type fixnum)
  (n 0 :type fixnum))

(defvar *dslots*)                       ; backing vector of DSLOTs
(defvar *dslot-top* 0)
(defvar *dnodes* 0)
(declaim (simple-vector *dslots*) (fixnum *dslot-top* *dnodes*))

(defun derive-stop ()
  "Abandon the current rule exploration when it exceeds the node budget."
  (throw '%derive-stop nil))

(defun neutral-template-size (v n)
  "Count open nodes of the head and arguments of neutral V, starting at N."
  (declare (fixnum n))
  (let ((head (head-of v)))
    (when (= (vkind head) +proj+)
      (setf n (template-size (vproj-struct head) n)))
    (loop for arg across (args-of v) do (setf n (template-size arg n)))
    n))

(defun template-size (v n)
  "N plus the open nodes a substitution walks in V, counted up to the cap."
  (declare (fixnum n))
  (if (or (not (vopen v)) (> n +template-nodes+))
      n
      (let ((n (1+ n)) (k (vkind v)))
        (declare (fixnum n))
        (cond ((>= k +const+) (neutral-template-size v n))
              ((= k +pi+) (fx+ (template-size (vpi-dom v) n) (env-size (vpi-env v))))
              ((= k +lam+) (fx+ n (env-size (lazy-env (vlam-dom v))) (env-size (vlam-env v))))
              (t n)))))

(defun resolve-slot (i)
  "Resolve slot I to its local or its recursively instantiated constructor."
  (declare (fixnum i))
  (let ((s (svref *dslots* i)))
    (if (null (dslot-head s))
        (dslot-local s)
        (let ((vs (make-array (dslot-n s))))
          (dotimes (j (dslot-n s)) (setf (svref vs j) (resolve-slot (fx+ (dslot-k s) j))))
          (apply-vec (dslot-head s) vs)))))

(defun recursor-major (value head)
  "Return the reduced major premise of the recursor at HEAD, and its declaration."
  (let ((rec (find-const (vconst-name head))))
    (when (and rec (eq (cinfo-kind rec) :rec))
      (let ((index (rec-major-index rec)) (args (args-of value)))
        (when (< index (length args))
          (values (whnf (svref args index)) rec))))))

(defun unsplit-slot-index (local)
  "Find the index of LOCAL's unresolved slot, or NIL."
  (unless (vlocal-value local)
    (loop for i of-type fixnum below *dslot-top*
          for slot = (svref *dslots* i)
          when (and (eq (dslot-local slot) local) (not (dslot-head slot))) return i)))

(defun blocker (r)
  "Find the first unresolved recursor major in R; return its slot, recursor and levels."
  (loop
    (unless (>= (vkind r) +const+) (return nil))
    (let* ((head (head-of r)) (kind (vkind head)))
      (cond
        ((= kind +const+)
         (multiple-value-bind (major rec) (recursor-major r head)
           (unless major (return nil))
           (when (= (vkind major) +local+)
             (let ((slot (unsplit-slot-index major)))
               (return (and slot (values slot rec (vconst-levels head))))))
           (setf r major)))
        ((= kind +proj+) (setf r (whnf (vproj-struct head))))
        (t (return nil))))
    (tick)))

(defun push-derivation-slot (local)
  "Append an unresolved slot for LOCAL, growing the backing store if full."
  (when (= *dslot-top* (length *dslots*))
    (let ((larger (make-array (fx+ *dslot-top* *dslot-top*))))
      (replace larger *dslots*)
      (setf *dslots* larger)))
  (setf (svref *dslots* *dslot-top*) (make-dslot local))
  (incf *dslot-top*))

(defun new-derivation-locals (count)
  "Make COUNT fresh locals and register them in consecutive derivation slots."
  (declare (fixnum count))
  (let ((locals (make-array count)))
    (dotimes (i count locals)
      (let ((local (fresh-local **dummy**)))
        (setf (svref locals i) local)
        (push-derivation-slot local)))))

(defun explore-branch (f arity depth slot name levels ctor)
  "Bind SLOT to constructor CTOR, explore that branch, and restore the slot table."
  (declare (fixnum arity depth) (type dslot slot) (list levels))
  (let* ((count (fx+ (cinfo-nparams ctor) (cinfo-nfields ctor)))
         (start *dslot-top*)
         (locals (new-derivation-locals count)))
    (setf (dslot-head slot) (konst name levels) (dslot-k slot) start (dslot-n slot) count)
    (let ((node (explore f arity (1+ depth))))
      (setf (dslot-head slot) nil *dslot-top* start)
      (make-dbranch name levels count locals node))))

(defun constructor-level-count (ind levels)
  "Return whether LEVELS match the inductive arity, with or without a motive level."
  (declare (list levels))
  (let ((expected (length (cinfo-lparams ind))) (actual (length levels)))
    (cond ((= actual expected) :exact)
          ((= actual (1+ expected)) :motive))))

(defun explore-split (f arity depth index rec levels)
  "Explore the constructors of REC's inductive at slot INDEX, if the budget permits."
  (declare (fixnum arity depth index) (list levels))
  (let* ((name (rec-induct rec)) (ind (and name (find-const name))))
    (unless (and ind (eq (cinfo-kind ind) :induct)) (return-from explore-split nil))
    (let* ((arity-match (constructor-level-count ind levels))
           (ctors (cinfo-ctors ind))
           (count (length ctors)))
      ;; Each branch uses at least one remaining tree node.
      (unless (and arity-match (<= count (- +max-nodes+ *dnodes*)))
        (return-from explore-split nil))
      (let ((branches (make-array count)) (slot (svref *dslots* index))
            (levels (if (eq arity-match :motive) (cdr levels) levels)))
        (loop for name in ctors for i of-type fixnum from 0
          do (let ((ctor (find-const name)))
               (unless (and ctor (eq (cinfo-kind ctor) :ctor)) (return-from explore-split nil))
               (setf (svref branches i) (explore-branch f arity depth slot name levels ctor))))
        (make-dsplit index branches)))))

(defun explore (f arity depth)
  "Reduce F under the current slot assignments and refine any blocked recursor."
  (declare (fixnum arity depth))
  (when (>= *dnodes* +max-nodes+) (derive-stop))
  (let ((args (make-array arity)))
    (dotimes (i arity) (setf (svref args i) (resolve-slot i)))
    (let* ((result (whnf (apply-vec f args)))
           (leaf (and (<= (the fixnum (template-size result 0)) +template-nodes+) result)))
      (incf *dnodes*)
      (multiple-value-bind (slot rec levels) (and (< depth +max-splits+) (blocker result))
        (or (and slot (explore-split f arity depth slot rec levels)) leaf)))))

(defun definition-arity (body)
  "Count the leading lambda binders of BODY."
  (loop for expr = body then (binder-body expr)
    while (lam-p expr) count expr))

(defun explore-root (value arity)
  "Return the explored root, treating a probe failure as no derived rule."
  (let ((result
          (catch '%derive-stop
            (catch '%exhausted
              (handler-case (explore value arity 0)
                (kernel-error () :exhausted))))))
    (unless (eq result :exhausted) result)))

(defun explore-with-budget (value arity)
  "Explore VALUE within the derive budget, restoring the caller's counters and stacks."
  (declare (fixnum arity))
  (let* ((outer **steps**) (probing **probing**) (depth **depth**) (arg-top **arg-top**)
         (budget (min outer +derive-budget+)))
    (declare (fixnum outer budget))
    (setf **steps** budget **probing** t **deriving** t)
    (unwind-protect
         (explore-root value arity)
      (setf **deriving** nil **probing** probing **depth** depth **arg-top** arg-top
            **steps** (- outer (- budget (max **steps** 0)))))))

(defun derive (h c)
  "Return a derived rule for H, naming definition C, or NIL."
  (declare (type vconst h))
  (let ((arity (definition-arity (cinfo-value c))))
    (declare (type (integer 0 #.most-positive-fixnum) arity))
    (when (or (= arity 0) (> arity +max-arity+) (>= **derivations** +max-derivations+))
      (return-from derive nil))
    (incf **derivations**)
    (stat :derive)
    (let* ((value (const-body h c))
           (*dslots* (make-array (* 2 arity)))
           (*dslot-top* 0)
           (*dnodes* 0)
           (locals (new-derivation-locals arity))
           (root (explore-with-budget value arity)))
      (if root (make-drule arity locals root) (progn (stat :derive-fail) nil)))))

(defun extend-fire-bindings (locals arguments n binds vals)
  "Bind N corresponding LOCALS and ARGUMENTS, extending the firing environment."
  (declare (simple-vector locals arguments) (fixnum n))
  (dotimes (i n)
    (push (cons (svref locals i) (svref arguments i)) binds)
    (push (svref arguments i) vals))
  (values binds vals))

(defun match-nat-branch (v branches)
  "The branch matching literal V, and its predecessor argument for Nat.succ."
  (declare (type vnat v) (simple-vector branches))
  (let* ((n (vnat-n v))
         (name (if (eql n 0) *n-nat-zero* *n-nat-succ*))
         (b (find name branches :key #'dbranch-ctor :test #'eq)))
    (when b
      (if (eql n 0)
          b
          (when (= (dbranch-nargs b) 1)
            (values b (mk-nat (generic-arithmetic (1- n)))))))))

(defun match-constructor-branch (v branches)
  "The branch matching V's constructor, levels and full argument count."
  (declare (simple-vector branches))
  (when (>= (vkind v) +const+)
    (let ((h (head-of v)))
      (when (= (vkind h) +const+)
        (let ((b (find (vconst-name h) branches :key #'dbranch-ctor :test #'eq)))
          (and b
               (levels= (dbranch-levels b) (vconst-levels h))
               (= (length (args-of v)) (dbranch-nargs b))
               b))))))

(defun fire-nat-split (v branches binds vals nbound)
  "Match a Nat split and extend the firing bindings for a successor."
  (declare (fixnum nbound))
  (multiple-value-bind (branch predecessor) (match-nat-branch v branches)
    (when branch
      (when predecessor
        (push (cons (svref (dbranch-locals branch) 0) predecessor) binds)
        (push predecessor vals)
        (incf nbound))
      (values t (dbranch-node branch) binds vals nbound))))

(defun fire-constructor-split (v branches binds vals nbound)
  "Match a constructor split and extend the firing bindings with its arguments."
  (declare (fixnum nbound))
  (let ((branch (match-constructor-branch v branches)))
    (when branch
      (let ((count (dbranch-nargs branch)))
        (multiple-value-setq (binds vals)
          (extend-fire-bindings (dbranch-locals branch) (args-of v) count binds vals))
        (values t (dbranch-node branch) binds vals (fx+ nbound count))))))

(defun fire-split (node binds vals nbound)
  "Follow NODE's guard, returning success, next node and extended firing state."
  (declare (type dsplit node) (list vals) (fixnum nbound))
  (let ((v (whnf (nth (- nbound 1 (dsplit-slot node)) vals)))
        (branches (dsplit-branches node)))
    (when (= (vkind v) +str+)
      (setf v (whnf (str-to-ctor v))))
    (let ((kind (vkind v)))
      (cond ((= kind +nat+) (fire-nat-split v branches binds vals nbound))
            ((>= kind +const+) (fire-constructor-split v branches binds vals nbound))))))

(defun fire (rule args)
  "Apply derived RULE to ARGS, or return NIL if a guard has no matching branch."
  (declare (type drule rule) (simple-vector args))
  (let ((arity (drule-arity rule)) (nargs (length args)))
    (when (< nargs arity) (return-from fire nil))
    (multiple-value-bind (binds vals)
        (extend-fire-bindings (drule-locals rule) args arity nil nil)
      (let ((node (drule-root rule)) (nbound arity) (matched nil))
        (declare (fixnum nbound))
        (loop while (dsplit-p node)
          do (multiple-value-setq (matched node binds vals nbound)
               (fire-split node binds vals nbound))
             (unless matched (setf node nil) (loop-finish)))
        (unless node (stat :fire-miss) (return-from fire nil))
        (stat :fire)
        (apply-args (subst-locals binds node) args arity nargs)))))

#+nbe-derivecheck
(defun derive-check (v h c r)
  "R, after checking that it agrees with V unfolded by its definition."
  (when (and r (not **deriving**))
    (let* ((u (unfold-plain v h c))
           (saved **steps**) (probing **probing**)
           (depth **depth**) (arg-top **arg-top**))
      (unwind-protect
           (let ((*derive-checking* t))
             (setf **steps** most-positive-fixnum **probing** nil)
             (unless (def-eq r u)
               (error "derived rule for ~A disagrees" (name-to-string (vconst-name h)))))
        (setf **steps** saved **probing** probing
              **depth** depth **arg-top** arg-top))))
  r)
