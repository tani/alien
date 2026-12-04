(in-package #:clean-nbe)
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

(defconstant +max-derivations+ 256)     ; per session
(defconstant +derive-budget+ (ash 1 16))
(defconstant +max-arity+ 16)
(defconstant +max-splits+ 3)
(defconstant +max-ctors+ 8)
(defconstant +max-nodes+ 64)
(defconstant +template-nodes+ 256)
(defconstant +blocker-depth+ 8)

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

(defvar *dslots*)                       ; adjustable vector of DSLOTs
(defvar *dnodes* 0)
(declaim (fixnum *dnodes*))

(defun derive-stop () (throw '%derive-stop nil))

(defun template-size (v n)
  "N plus the open nodes a substitution walks in V, counted up to the cap."
  (declare (fixnum n))
  (if (or (not (vopen v)) (> n +template-nodes+))
      n
      (let ((n (1+ n)) (k (vkind v)))
        (declare (fixnum n))
        (cond ((>= k +const+)
               (let ((h (head-of v)))
                 (when (= (vkind h) +proj+) (setf n (template-size (vproj-struct h) n)))
                 (loop for a across (args-of v) do (setf n (template-size a n)))
                 n))
              ((= k +pi+) (fx+ (template-size (vpi-dom v) n) (env-size (vpi-env v))))
              ((= k +lam+) (fx+ n (env-size (lazy-env (vlam-dom v))) (env-size (vlam-env v))))
              (t n)))))

(defun resolve-slot (i)
  (declare (fixnum i))
  (let ((s (aref *dslots* i)))
    (if (null (dslot-head s))
        (dslot-local s)
        (let ((vs (make-array (dslot-n s))))
          (dotimes (j (dslot-n s)) (setf (svref vs j) (resolve-slot (fx+ (dslot-k s) j))))
          (apply-vec (dslot-head s) vs)))))

(defun rec-major-index (rec)
  (fx+ (cinfo-nparams rec) (cinfo-nmotives rec) (cinfo-nminors rec) (cinfo-nindices rec)))

(defun blocker (r)
  "The unsplit slot whose local is the major a recursor in R waits on, the
recursor and its levels."
  (dotimes (i +blocker-depth+ nil)
    (unless (>= (vkind r) +const+) (return nil))
    (let ((h (head-of r)))
      (cond ((= (vkind h) +const+)
             (let ((c (find-const (vconst-name h))))
               (unless (and c (eq (cinfo-kind c) :rec)) (return nil))
               (let ((mi (rec-major-index c)) (args (args-of r)))
                 (unless (< mi (length args)) (return nil))
                 (let ((m (whnf (svref args mi))))
                   (when (= (vkind m) +local+)
                     (unless (null (vlocal-value m)) (return nil))
                     (let ((s (position-if (lambda (s) (and (eq (dslot-local s) m) (null (dslot-head s))))
                                           *dslots*)))
                       (return (and s (values s c (vconst-levels h))))))
                   (setf r m)))))
            ((= (vkind h) +proj+) (setf r (whnf (vproj-struct h))))
            (t (return nil))))))

(defun explore (f arity depth)
  (declare (fixnum arity depth))
  (when (>= *dnodes* +max-nodes+) (derive-stop))
  (let ((args (make-array arity)))
    (dotimes (i arity) (setf (svref args i) (resolve-slot i)))
    (let* ((r (whnf (apply-vec f args)))
           (leaf (and (<= (the fixnum (template-size r 0)) +template-nodes+) r)))
      (incf *dnodes*)
      (multiple-value-bind (s rec ls) (and (< depth +max-splits+) (blocker r))
        (unless s (return-from explore leaf))
        (let* ((ind-name (rec-induct rec)) (ind (and ind-name (find-const ind-name))))
          (unless (and ind (eq (cinfo-kind ind) :induct)) (return-from explore leaf))
          (let* ((nl (length (cinfo-lparams ind)))
                 (cls (cond ((= (length ls) nl) ls)
                            ((= (length ls) (1+ nl)) (cdr ls))
                            (t (return-from explore leaf))))
                 (ctors (cinfo-ctors ind)))
            (when (> (length ctors) +max-ctors+) (return-from explore leaf))
            (let ((branches (make-array (length ctors))) (slot (aref *dslots* s)))
              (loop for cn in ctors for b of-type fixnum from 0
                    do (let ((ctor (find-const cn)))
                         (unless (and ctor (eq (cinfo-kind ctor) :ctor)) (return-from explore leaf))
                         (let* ((n (fx+ (cinfo-nparams ctor) (cinfo-nfields ctor)))
                                (k (fill-pointer *dslots*))
                                (locals (make-array n)))
                           (dotimes (j n)
                             (let ((l (fresh-local **dummy**)))
                               (setf (svref locals j) l)
                               (vector-push-extend (make-dslot l) *dslots*)))
                           (setf (dslot-head slot) (konst cn cls) (dslot-k slot) k (dslot-n slot) n)
                           (let ((node (explore f arity (1+ depth))))
                             (setf (dslot-head slot) nil)
                             (setf (fill-pointer *dslots*) k)
                             (setf (svref branches b) (make-dbranch cn cls n locals node))))))
              (make-dsplit s branches))))))))

(defun derive (h c)
  "A derived rule for the constant H (naming the definition C), or NIL."
  (declare (type vconst h))
  (let ((arity 0) (e (cinfo-value c)))
    (declare (fixnum arity))
    (loop while (lam-p e) do (incf arity) (setf e (binder-body e)))
    (when (or (= arity 0) (> arity +max-arity+) (>= **derivations** +max-derivations+))
      (return-from derive nil))
    (incf **derivations**)
    (stat :derive)
    (let* ((f (const-body h c))
           (outer **steps**) (probing **probing**)
           (depth **depth**) (arg-top **arg-top**)
           (budget (min outer +derive-budget+))
           (locals (make-array arity))
           (*dslots* (make-array (* 2 arity) :adjustable t :fill-pointer 0))
           (*dnodes* 0)
           (root nil))
      (declare (fixnum outer budget))
      (dotimes (i arity)
        (let ((l (fresh-local **dummy**)))
          (setf (svref locals i) l)
          (vector-push-extend (make-dslot l) *dslots*)))
      (setf **steps** budget **probing** t **deriving** t)
      (unwind-protect
           (setf root (catch '%derive-stop
                        (let ((r (catch '%exhausted
                                   (handler-case (explore f arity 0)
                                     (kernel-error () :exhausted)))))
                          (if (eq r :exhausted) nil r))))
        (setf **deriving** nil **probing** probing
              **depth** depth **arg-top** arg-top
              **steps** (- outer (- budget (max **steps** 0)))))
      (if root
          (make-drule arity locals root)
          (progn (stat :derive-fail) nil)))))

(defun fire (rule args)
  "The derived RULE applied to ARGS, or NIL when its guards do not match."
  (declare (type drule rule) (simple-vector args))
  (let ((arity (drule-arity rule)) (nargs (length args)))
    (declare (fixnum arity nargs))
    (when (< nargs arity) (return-from fire nil))
    (let ((binds '()) (vals '()) (nbound 0) (node (drule-root rule)))
      (declare (list binds vals) (fixnum nbound))
      (let ((locals (drule-locals rule)))
        (dotimes (i arity)
          (push (cons (svref locals i) (svref args i)) binds)
          (push (svref args i) vals))
        (setf nbound arity))
      (loop
        (cond ((null node) (stat :fire-miss) (return nil))
              ((dsplit-p node)
               (let ((v (whnf (nth (- nbound 1 (dsplit-slot node)) vals)))
                     (branches (dsplit-branches node)))
                 (when (= (vkind v) +str+) (setf v (whnf (str-to-ctor v))))
                 (let ((k (vkind v)))
                   (cond
                     ((= k +nat+)
                      (let* ((n (vnat-n v))
                             (b (find (if (eql n 0) *n-nat-zero* *n-nat-succ*) branches
                                      :key #'dbranch-ctor :test #'eq)))
                        (unless b (stat :fire-miss) (return nil))
                        (unless (eql n 0)
                          (unless (= (dbranch-nargs b) 1) (stat :fire-miss) (return nil))
                          (let ((p (mk-nat (generic-arithmetic (1- n)))))
                            (push (cons (svref (dbranch-locals b) 0) p) binds)
                            (push p vals)
                            (incf nbound)))
                        (setf node (dbranch-node b))))
                     ((>= k +const+)
                      (let* ((h (head-of v))
                             (b (and (= (vkind h) +const+)
                                     (find (vconst-name h) branches :key #'dbranch-ctor :test #'eq)))
                             (vargs (args-of v)))
                        (unless (and b (levels= (dbranch-levels b) (vconst-levels h))
                                     (= (length vargs) (dbranch-nargs b)))
                          (stat :fire-miss) (return nil))
                        (let ((locals (dbranch-locals b)))
                          (dotimes (j (length vargs))
                            (push (cons (svref locals j) (svref vargs j)) binds)
                            (push (svref vargs j) vals)))
                        (incf nbound (length vargs))
                        (setf node (dbranch-node b))))
                     (t (stat :fire-miss) (return nil))))))
              (t (stat :fire)
                 (return (apply-args (subst-locals binds node) args arity nargs))))))))

#+nbe-derivecheck
(defun derive-check (v h c r)
  "R, after checking that it agrees with V unfolded by its definition."
  (when (and r (not **deriving**))
    (let* ((b (const-body h c)) (u (if (= (vkind v) +app+) (apply-vec b (vapp-args v)) b))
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
