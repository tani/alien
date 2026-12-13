(defpackage #:alien/src/nbe/whnf
  (:use #:common-lisp)
  (:import-from #:alien/src/shared/package #:fx+ #:generic-arithmetic)
  (:import-from #:alien/src/shared/name #:*n-bool-false* #:*n-bool-true* #:*n-char* #:*n-char-ofnat*
    #:*n-list-cons* #:*n-list-nil* #:*n-nat-succ* #:*n-nat-zero* #:*n-quot-mk* #:*n-string-oflist* #:name
    #:name-hash #:name-nat-op #:name-prefix)
  (:import-from #:alien/src/shared/level #:*level-zero*)
  (:import-from #:alien/src/shared/expr #:truly-the)
  (:import-from #:alien/src/shared/env #:cinfo #:cinfo-ctors #:cinfo-hints #:cinfo-k #:cinfo-kind #:cinfo-lparams
    #:cinfo-name #:cinfo-native-nat-op #:cinfo-nfields #:cinfo-nindices #:cinfo-nminors #:cinfo-nmotives #:cinfo-nparams
    #:cinfo-quot-kind #:cinfo-rules #:cinfo-value #:find-const #:is-structure-like #:rec-rule-ctor
    #:rec-rule-nfields #:rec-rule-rhs)
  (:import-from #:alien/src/inductive/tc #:rec-major-induct)
  (:import-from #:alien/src/nbe/package #:def-eq #:derive #:derive-check #:fire #:is-prop #:vtype)
  (:import-from #:alien/src/nbe/value #:**deriving** #:**empty-env** #:**rec-inducts** #:**rec-rules** #:+app+
    #:+const+ #:+local+ #:+nat+ #:+proj+ #:+str+ #:args-of #:hash3 #:head-of #:konst #:levels-hash #:mk-nat
    #:mk-proj-head #:mk-sub #:nargs #:neutral-p #:rec-inducts-get #:rec-inducts-put #:rec-rules-get
    #:rec-rules-put #:stat #:tick #:val #:vapp #:vapp-args #:vapp-head #:vconst #:vconst-body #:vconst-delta
    #:vconst-hot #:vconst-rec-kind #:const-declaration #:vconst-levels #:vconst-name #:vkind #:vlocal
    #:vlocal-value #:vnat #:vnat-n #:vneu #:vneu-uf #:vneu-wc #:vneu-wh #:vopen #:vproj #:vproj-idx
    #:vproj-struct #:vstr #:vstr-s)
  (:import-from #:alien/src/nbe/eval #:apply-args #:apply-vec #:apply1 #:do-proj #:ev)
  (:export #:*derive-checking* #:const-body #:ctor-info #:delta-hint #:rec-induct #:reduce-nat #:str-to-ctor
    #:structure-ctor #:unfold #:unfold-plain #:whnf #:whnf-core))

(in-package #:alien/src/nbe/whnf)
(declaim (optimize (speed 3) (safety 0) (debug 0) (space 0) (compilation-speed 0)))

;;; Weak head normal forms of values.

(declaim (ftype (function (val) val) whnf-core whnf vtype)
         (ftype (function (val val) t) def-eq)
         (ftype (function (val) t) is-prop)
         (ftype (function (vconst cinfo) t) derive)
         (ftype (function (t simple-vector) t) fire))

(declaim (inline stuck-local-p))
(defun stuck-local-p (h)
  "Whether H is a neutral local without a let-bound value."
  (and (= (vkind h) +local+) (null (vlocal-value (truly-the vlocal h)))))

(declaim (inline core-stuck-p))
(defun core-stuck-p (h)
  "Whether H needs no recursor or let-variable core probe."
  (let ((kind (vkind h)))
    (or (and (= kind +const+) (eq (vconst-rec-kind (truly-the vconst h)) :none))
        (and (= kind +local+) (null (vlocal-value (truly-the vlocal h)))))))

(defun whnf-core (v)
  "V after beta (done by evaluation), iota, projection and let-variable steps."
  (if (< (vkind v) +const+)
      v
      (or (vneu-wc (truly-the vneu v))
          (let ((h (head-of v)))
            (if (core-stuck-p h) v (whnf-core-miss v h))))))

(declaim (inline whnf-core-step))
(defun whnf-core-step (v head)
  "Perform a recursor, projection or let-variable step at the neutral head."
  (declare (type vneu v head))
  (let ((kind (vkind head)))
    (cond
      ((= kind +const+)
       (let ((result (reduce-rec (truly-the vconst head) (args-of v))))
         (if result (whnf-core result) v)))
      ((= kind +proj+)
       (let ((field (reduce-proj (vproj-idx head) (vproj-struct head))))
         (if field (whnf-core (apply-vec field (args-of v))) v)))
      (t (whnf-core (apply-vec (vlocal-value (truly-the vlocal head)) (args-of v)))))))

(defun whnf-core-miss (v h)
  "Compute and memoize the non-delta weak-head normal form of V."
  (declare (type vneu v h))
  (tick)
  (stat :whnf-core-miss)
  (setf (vneu-wc v) (whnf-core-step v h)))

(declaim (inline cache-whnf-path finish-whnf whnf-uncached))
(defun cache-whnf-path (path result)
  "Store RESULT as the weak-head normal form of every neutral value in PATH."
  (dolist (v path result)
    (when (neutral-p v) (setf (vneu-wh (truly-the vneu v)) result))))

(defun finish-whnf (v path result)
  "Cache the final value and the earlier unfoldings without consing a final path cell."
  (when (neutral-p v) (setf (vneu-wh (truly-the vneu v)) result))
  (cache-whnf-path path result))

(defun whnf-uncached (v)
  "Reduce V until it is stuck, memoizing traversed values except during a blocked derivation."
  (stat :whnf-miss)
  (let ((path nil))
    (loop
      (tick)
      (when (and path (neutral-p v))
        (let ((memo (vneu-wh (truly-the vneu v))))
          (when memo (return (cache-whnf-path path memo)))))
      (let* ((core (whnf-core v)) (literal (reduce-nat core)))
        (when literal (return (finish-whnf v path literal)))
        ;; A rule leaves Nat operations on open locals for literal arithmetic.
        (when (and **deriving** (opaque-nat-p core)) (return core))
        (let ((unfolded (unfold-whnf core)))
          (unless unfolded (return (finish-whnf v path core)))
          (push v path)
          (setf v unfolded))))))

(defun whnf (v)
  "Reduce V by core steps, literal arithmetic and unfolding to weak-head normal form."
  (if (< (vkind v) +const+)
      v
      (or (vneu-wh (truly-the vneu v))
          (if (stuck-local-p (head-of v)) v (whnf-uncached v)))))

;;; ------------------------------------------------------------------
;;; Delta

;;; Whether a constant unfolds is recorded in it once its name is visible:
;;; a visible constant stays visible for the rest of the session, which
;;; checks declarations in order, and its kind and parameters never change.

(defun unfoldable-miss (h)
  "Look up H's unfoldable declaration and memoize it once H is visible."
  (declare (type vconst h))
  (let ((c (const-declaration h)))
    (when c
      (setf (vconst-delta h)
        (and (member (cinfo-kind c) '(:def :thm))
             (= (length (cinfo-lparams c)) (length (vconst-levels h)))
             c)))))

(declaim (inline unfoldable delta-hint))
(defun unfoldable (h)
  "The definition or theorem the head H names, when it unfolds at H's levels."
  (and (= (vkind h) +const+)
       (let ((d (vconst-delta (truly-the vconst h))))
         (if (eql d 0) (unfoldable-miss h) d))))

(defun delta-hint (v)
  "Return the unfolding hint for the head of V, when it is unfoldable."
  (let ((c (unfoldable (head-of v)))) (and c (cinfo-hints c))))

(defun const-body (h c)
  "Evaluate and memoize constant H's body at H's universe arguments."
  (declare (type vconst h))
  (let ((b (vconst-body h)))
    (if (eql b 0)
        (setf (vconst-body h) (ev **empty-env** (mk-sub (cinfo-lparams c) (vconst-levels h)) (cinfo-value c)))
        b)))

(defconstant +hot+ 32)

(declaim (inline count-unfolding))
(defun count-unfolding (h)
  "Count an unfolding of H outside rule exploration."
  (declare (type vconst h))
  (let ((n (vconst-hot h)))
    (when (and (typep n 'fixnum) (not **deriving**))
      (setf (vconst-hot h) (1+ n)))))

(declaim (inline unfold-plain))
(defun unfold-plain (v h c)
  "V with known head C unfolded, without updating V's memo or H's hot counter."
  (declare (type vconst h))
  (let ((b (const-body h c)))
    (if (= (vkind v) +app+) (apply-vec b (vapp-args v)) b)))

(declaim (inline unfold-miss))
(defun unfold-miss (v)
  "Unfold an uncached neutral value by its definition only."
  (let* ((head (head-of v)) (definition (unfoldable head)))
    (when definition
      (count-unfolding head)
      (unfold-plain v head definition))))

(defun unfold (v)
  "V with its head definition unfolded, or NIL."
  (if (< (vkind v) +const+)
      nil
      (let ((memo (vneu-uf (truly-the vneu v))))
        (if (eql memo 0)
            (setf (vneu-uf v) (unfold-miss v))
            memo))))

;;; Derived rules (derive.lisp).  A definition unfolded +HOT+ times gets a
;;; rule that may jump several steps at once.  Only WHNF fires rules: lazy
;;; delta compares the states plain unfolding goes through.  A fired result
;;; is not kept as V's unfolding for the same reason.

(defun opaque-nat-p (v)
  "Whether V is an open Nat operation that rule exploration must leave folded."
  (and (vopen v) (>= (vkind v) +const+)
       (let ((h (head-of v)))
         (and (= (vkind h) +const+) (name-nat-op (vconst-name (truly-the vconst h)))))))

(defun nat-backed-p (n)
  "Whether N is a Nat primitive or one of its auxiliaries, which a rule would
evaluate structurally where literal arithmetic declined."
  (or (name-nat-op n)
      (let ((p (name-prefix n))) (and (typep p 'name) (name-nat-op p)))))

;; DERIVE-CHECK binds this while comparing against plain unfolding, so its
;; reference cannot recursively fire the rule being checked (or another one).
(defvar *derive-checking* nil)

(defun hot-rule (h c)
  "The derived rule of the constant H (naming C), deriving it when H turns hot."
  (declare (type vconst h))
  (let ((n (vconst-hot h)))
    (cond (*derive-checking* nil)
          ((not (typep n 'fixnum)) (if (eq n :never) nil n))
          ((or **deriving** (< (the fixnum n) +hot+)) nil)
          ((nat-backed-p (vconst-name h)) (setf (vconst-hot h) :never) nil)
          (t (let ((r (derive h c)))
               (setf (vconst-hot h) (or r :never))
               r)))))

(declaim (inline try-hot-rule unfold-whnf-miss))
(defun try-hot-rule (v h c)
  "Try the derived unfolding of V's head H, leaving the plain unfolding memo alone."
  (let ((rule (hot-rule h c)))
    (when rule
      #-nbe-derivecheck (fire rule (args-of v))
      #+nbe-derivecheck (derive-check v h c (fire rule (args-of v))))))

(defun unfold-whnf-miss (v)
  "Unfold V, caching only the plain fallback when no derived rule fires."
  (let* ((head (head-of v)) (definition (unfoldable head)))
    (if definition
        (progn
          (count-unfolding head)
          (or (try-hot-rule v head definition)
              (setf (vneu-uf v) (unfold-plain v head definition))))
        (setf (vneu-uf v) nil))))

(defun unfold-whnf (v)
  "Unfold neutral V by its memo, derived rule, or head definition."
  (when (>= (vkind v) +const+)
    (let ((memo (vneu-uf (truly-the vneu v))))
      (if (eql memo 0) (unfold-whnf-miss v) memo))))

;;; ------------------------------------------------------------------
;;; Projections, recursors and quotients

(defun ctor-info (h)
  "The constructor H names, when H is a constant."
  (and (= (vkind h) +const+)
       (let ((c (const-declaration (truly-the vconst h))))
         (and c (eq (cinfo-kind c) :ctor) c))))

(defun reduce-proj (idx s)
  "Reduce projection IDX of subject S once its constructor is visible."
  (declare (fixnum idx))
  (let ((c (whnf s)))
    (when (= (vkind c) +str+) (setf c (whnf (str-to-ctor c))))
    (let ((ci (ctor-info (head-of c))))
      (when ci
        (let ((i (fx+ (cinfo-nparams ci) idx)) (args (args-of c)))
          (when (< i (length args)) (svref args i)))))))

(defun reduce-rec (h args)
  "Reduce H's recursor, learning visible nonrecursors to skip later."
  (declare (type vconst h) (simple-vector args))
  (let ((state (vconst-rec-kind h)))
    (when (eq state :none) (return-from reduce-rec nil))
    (let ((c (if (eql state 0) (const-declaration h) state)))
      (when c
        (case (cinfo-kind c)
          (:rec (setf (vconst-rec-kind h) c) (reduce-ind-rec c h args))
          (:quot (setf (vconst-rec-kind h) c) (reduce-quot c args))
          (t (setf (vconst-rec-kind h) :none) nil))))))

(defun reduce-quot (c args)
  "Reduce a quotient recursor around a visible Quot.mk application."
  (declare (simple-vector args))
  (let ((mk-pos (case (cinfo-quot-kind c) (:lift 5) (:ind 4) (t (return-from reduce-quot nil)))))
    (declare (fixnum mk-pos))
    (when (> (length args) mk-pos)
      (let* ((mk (whnf (svref args mk-pos))) (mh (head-of mk)))
        (when (and (= (vkind mh) +const+) (eq (vconst-name mh) *n-quot-mk*) (= (nargs mk) 3))
          (let ((r (apply1 (svref args 3) (svref (args-of mk) 2))))
            (apply-args r args (1+ mk-pos) (length args))))))))

(defun rec-induct (rec)
  "The inductive type whose values the recursor REC eliminates."
  (let* ((n (cinfo-name rec)) (h (name-hash n)) (tab **rec-inducts**))
    (let ((r (rec-inducts-get tab h n)))
      (if r
          (if (eq r :none) nil r)
          (let ((i (rec-major-induct rec)))
            (rec-inducts-put tab h n (or i :none))
            i)))))

(defun structure-ctor (ind)
  "The constructor of IND when IND is structure-like."
  (and (is-structure-like ind)
       (find-const (first (cinfo-ctors (find-const ind))))))

(defun rule-rhs (rec idx rule levels)
  "Evaluate or retrieve recursor rule IDX's right-hand side at LEVELS."
  (declare (fixnum idx))
  (let* ((n (cinfo-name rec)) (h (hash3 (name-hash n) idx (levels-hash levels))))
    (or (rec-rules-get **rec-rules** h n idx levels)
        (let ((rhs (ev **empty-env** (mk-sub (cinfo-lparams rec) levels) (rec-rule-rhs rule))))
          (rec-rules-put **rec-rules** h n idx levels rhs)))))

(declaim (inline reduce-ind-major apply-rec-rule reduce-ind-rec-rule))
(defun reduce-ind-major (rec levels args major)
  "Expose the recursor's major as a constructor application, where possible."
  (when (cinfo-k rec)
    (setf major (expose-ctor-when-k rec major)))
  (let ((eta (eta-major rec levels args major)))
    (when eta (return-from reduce-ind-major eta)))
  (let* ((v (whnf major)) (kind (vkind v)))
    (cond ((= kind +nat+) (nat-to-ctor (vnat-n (truly-the vnat v))))
          ((= kind +str+) (whnf (str-to-ctor v)))
          (t (let ((ind (rec-induct rec))) (if ind (expose-ctor-when-structure ind v) v))))))

(defun apply-rec-rule (rhs args pmm mi fields nf)
  "Apply RHS to parameters, motives, minors, constructor fields and trailing arguments."
  (declare (simple-vector args fields) (fixnum pmm mi nf))
  (let* ((tail (fx+ mi 1))
         (remaining (the fixnum (- (length args) tail)))
         (n (fx+ pmm nf remaining))
         (all (make-array n)))
    (declare (dynamic-extent all))
    (replace all args :end2 pmm)
    (replace all fields :start1 pmm :start2 (- (length fields) nf))
    (replace all args :start1 (fx+ pmm nf) :start2 tail)
    (apply-args rhs all 0 n)))

(declaim (inline apply-matching-rec-rule))
(defun apply-matching-rec-rule (rec rule index levels major args pmm mi)
  "Instantiate a matched rule if its constructor fields and universe arity are available."
  (declare (list levels) (simple-vector args) (fixnum index pmm mi))
  (let ((fields (args-of major)) (count (rec-rule-nfields rule)))
    (when (and (<= count (length fields)) (= (length levels) (length (cinfo-lparams rec))))
      (apply-rec-rule (rule-rhs rec index rule levels) args pmm mi fields count))))

(defun reduce-ind-rec-rule (rec levels major args pmm mi)
  "Find the constructor rule for MAJOR and instantiate its right-hand side."
  (declare (list levels) (simple-vector args) (fixnum pmm mi))
  (let ((head (head-of major)))
    (unless (= (vkind head) +const+) (return-from reduce-ind-rec-rule nil))
    (let ((name (vconst-name head)))
      (loop for rule in (cinfo-rules rec) for i of-type fixnum from 0
        when (eq name (rec-rule-ctor rule))
          return (apply-matching-rec-rule rec rule i levels major args pmm mi)))))

(defun reduce-ind-rec (rec h args)
  "Reduce an inductive recursor once its major argument and rule are known."
  (declare (type vconst h) (simple-vector args))
  (let* ((pmm (fx+ (cinfo-nparams rec) (cinfo-nmotives rec) (cinfo-nminors rec)))
         (mi (fx+ pmm (cinfo-nindices rec))))
    (when (< mi (length args))
      (let* ((levels (vconst-levels h))
             (major (reduce-ind-major rec levels args (svref args mi))))
        (reduce-ind-rec-rule rec levels major args pmm mi)))))

(defmacro with-constructor-args ((all params np nf) &body body)
  "Copy NP parameters from PARAMS into stack storage with NF more field slots."
  `(let ((,all (make-array (fx+ ,np ,nf))))
     (declare (dynamic-extent ,all))
     (replace ,all ,params :end2 ,np)
     ,@body))

(defun eta-major (rec levels args major)
  "Expand a neutral structure major into its constructor and projected fields."
  (declare (list levels) (simple-vector args))
  (let ((kind (vkind major)))
    (when (or (= kind +nat+) (= kind +str+) (ctor-info (head-of major))
              (and **deriving** (vopen major)))
      (return-from eta-major nil)))
  (let* ((ind (rec-induct rec)) (ctor (and ind (structure-ctor ind))))
    (unless ctor (return-from eta-major nil))
    (let ((ic (find-const ind)))
      (when (= (length levels) (1+ (length (cinfo-lparams ic))))
        (let ((np (cinfo-nparams ic)) (nf (cinfo-nfields ctor)))
          (with-constructor-args (all args np nf)
            (dotimes (f nf) (setf (svref all (fx+ np f)) (do-proj ind f major)))
            (apply-vec (konst (cinfo-name ctor) (cdr levels)) all)))))))

(defun expose-ctor-when-k (rec e)
  "Use the K computation rule when E has the candidate constructor's exact type."
  ;; CONV is loaded later; keep this intentional early call out of line.
  (declare (notinline def-eq))
  (let ((ind (rec-induct rec)) (rules (cinfo-rules rec)))
    (when (or (null ind) (null rules) (and **deriving** (vopen e)))
      (return-from expose-ctor-when-k e))
    (let* ((ty (whnf (vtype e))) (head (head-of ty)) (np (cinfo-nparams rec)))
      (unless (and (= (vkind head) +const+) (eq (vconst-name head) ind) (>= (nargs ty) np))
        (return-from expose-ctor-when-k e))
      (let* ((ctor (konst (rec-rule-ctor (first rules)) (vconst-levels head)))
             (value (apply-args ctor (args-of ty) 0 np)))
        (if (def-eq ty (vtype value)) value e)))))

(defun expose-ctor-when-structure (ind e)
  "Expand E by structure eta unless its type is in Prop or is unsuitable for expansion."
  (let ((ctor (structure-ctor ind)))
    (when (or (null ctor) (ctor-info (head-of e)) (and **deriving** (vopen e)))
      (return-from expose-ctor-when-structure e))
    (let* ((ty (whnf (vtype e))) (head (head-of ty)))
      (unless (and (= (vkind head) +const+) (eq (vconst-name head) ind) (not (is-prop ty)))
        (return-from expose-ctor-when-structure e))
      (let ((np (min (cinfo-nparams (find-const ind)) (nargs ty))) (nf (cinfo-nfields ctor)))
        (with-constructor-args (all (args-of ty) np nf)
          (dotimes (f nf) (setf (svref all (fx+ np f)) (mk-proj-head ind f e)))
          (apply-vec (konst (cinfo-name ctor) (vconst-levels head)) all))))))

;;; ------------------------------------------------------------------
;;; Literals

(defun nat-to-ctor (n)
  "Expand N to Nat.zero or a single visible Nat.succ over a literal predecessor."
  (declare (type unsigned-byte n))
  (if (eql n 0)
      (konst *n-nat-zero* '())
      (apply1 (konst *n-nat-succ* '()) (mk-nat (generic-arithmetic (1- n))))))

(defun prepend-char-literal (char chars cons char-type of-nat)
  "Apply List.cons to CHAR and CHARS at the Char element type."
  (let ((head (apply1 of-nat (mk-nat (char-code char))))
        (args (make-array 3)))
    (declare (dynamic-extent args))
    (setf (svref args 0) char-type (svref args 1) head (svref args 2) chars)
    (apply-args cons args 0 3)))

(defun str-to-ctor (v)
  "Expand a string literal to String.ofList applied to its character list."
  (declare (type vstr v))
  (let* ((l0 (list *level-zero*))
         (char-type (konst *n-char* '()))
         (of-nat (konst *n-char-ofnat* '()))
         (cons (konst *n-list-cons* l0))
         (out (apply1 (konst *n-list-nil* l0) char-type))
         (s (vstr-s v)))
    (loop for i from (1- (length s)) downto 0
      do (setf out (prepend-char-literal (char s i) out cons char-type of-nat)))
    (apply1 (konst *n-string-oflist* '()) out)))

;; Literal folding re-enters WHNF for operands; keep this adapter off that recursive stack.
(declaim (inline nat-val))
(defun nat-val (v)
  "Return a Nat literal's numeric value, including a visible Nat.zero."
  (let ((w (whnf v)))
    (cond ((= (vkind w) +nat+) (vnat-n (truly-the vnat w)))
          ((and (= (vkind w) +const+) (eq (vconst-name (truly-the vconst w)) *n-nat-zero*)) 0)
          (t nil))))

(defun nat-bool (b)
  "Return Lean's Bool.true or Bool.false for the Lisp truth value B."
  (konst (if b *n-bool-true* *n-bool-false*) '()))

(defconstant +max-nat-shift+ (ash 1 24))
(defconstant +max-nat-power-bits+ (ash 1 26))

(defun reduce-nat-bits (op x y)
  "Fold a Nat bit operation or power, limiting the largest allocated integer."
  (generic-arithmetic
    (case op
      (:land (mk-nat (logand x y)))
      (:lor (mk-nat (logior x y)))
      (:xor (mk-nat (logxor x y)))
      (:shl
       (cond ((= x 0) (mk-nat 0))
             ((<= y +max-nat-shift+) (mk-nat (ash x y)))))
      (:shr (mk-nat (if (> y (integer-length x)) 0 (ash x (- y)))))
      (:pow (when (and (<= y +max-nat-shift+) (<= (* (integer-length x) y) +max-nat-power-bits+))
              (mk-nat (expt x y)))))))

(defun reduce-nat-binary (op x y)
  "Fold a binary primitive on two Nat literals."
  (generic-arithmetic
    (case op
      (:add (mk-nat (+ x y)))
      (:sub (mk-nat (max 0 (- x y))))
      (:mul (mk-nat (* x y)))
      (:div (mk-nat (if (= y 0) 0 (floor x y))))
      (:mod (mk-nat (if (= y 0) x (mod x y))))
      (:gcd (mk-nat (gcd x y)))
      (:beq (nat-bool (= x y)))
      (:ble (nat-bool (<= x y)))
      (otherwise (reduce-nat-bits op x y)))))

(declaim (inline fold-nat-application))
(defun fold-nat-application (op args)
  "Read the operation's literal arguments and return the folded value if available."
  (declare (simple-vector args))
  (if (= (length args) 1)
      (when (eq op :succ)
        (let ((x (nat-val (svref args 0))))
          (when x (mk-nat (generic-arithmetic (1+ x))))))
      (unless (eq op :succ)
        (let* ((x (nat-val (svref args 0))) (y (and x (nat-val (svref args 1)))))
          (when y (reduce-nat-binary op x y))))))

(defun native-nat-operation (head)
  "Return HEAD's verified binary Nat operation, or the constructor operation for Nat.succ."
  (declare (type vconst head))
  (let ((op (name-nat-op (vconst-name head))))
    (when (and op (null (vconst-levels head)))
      (if (eq op :succ)
          op
          (let ((c (const-declaration head)))
            (when c (cinfo-native-nat-op c)))))))

(defun reduce-nat (v)
  "Fold a fully applied supported Nat operation with literal arguments."
  (when (= (vkind v) +app+)
    (let ((args (vapp-args (truly-the vapp v))) (head (vapp-head (truly-the vapp v))))
      (when (and (<= (length args) 2) (= (vkind head) +const+))
        (let ((op (native-nat-operation (truly-the vconst head))))
          (when op (fold-nat-application op args)))))))
