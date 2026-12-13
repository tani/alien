(defpackage #:alien/src/nbe/conv
  (:use #:common-lisp)
  (:import-from #:alien/src/shared/package #:fx+ #:generic-arithmetic #:kfail #:nat=)
  (:import-from #:alien/src/shared/name #:*n-bool-true* #:*n-nat-succ* #:*n-nat-zero* #:*n-string-oflist* #:name
    #:name-hash)
  (:import-from #:alien/src/shared/level #:level-a #:level-b #:level-equiv #:level-kind)
  (:import-from #:alien/src/shared/expr #:app-fn #:app-p #:binder-body #:binder-dom #:bvar-idx #:bvar-p
    #:const-name #:const-p #:lam-p #:pi-p #:sort-level #:sort-p)
  (:import-from #:alien/src/shared/env #:cinfo-induct #:cinfo-k #:cinfo-kind #:cinfo-nfields #:cinfo-nindices
    #:cinfo-nminors #:cinfo-nmotives #:cinfo-nparams #:cinfo-type #:cinfo-value #:find-const #:is-structure-like)
  (:import-from #:alien/src/nbe/package #:def-eq #:is-prop #:vtype)
  (:import-from #:alien/src/nbe/value #:**arg-masks** #:**conv-locals** #:**depth** #:**dummy** #:**fails**
    #:**probing** #:**verdicts** #:+app+ #:+const+ #:+lam+ #:+local+ #:+nat+ #:+pi+ #:+proj+ #:+sort+ #:+str+
    #:arg-masks-get #:arg-masks-put #:args-of #:const-declaration #:conv-locals-get #:conv-locals-put
    #:defglobal #:enode-head
    #:enode-p #:enode-tail #:env-get #:env-size #:fails-get #:fails-put #:fresh-local #:hash2 #:head-of
    #:lazy-env #:lazy-expr #:lazy-sub #:levels= #:memo-pointer-pair #:mk-nat #:nargs #:stat #:tick #:val #:vapp-args
    #:vapp-head #:vconst-levels #:vconst-name #:vconst-nonproof-arity #:verdicts-get #:verdicts-put #:vid
    #:vkind #:vlam-body #:vlam-dom
    #:vlam-env #:vlam-sub #:vlam-typed #:vlocal-type #:vnat-n #:vneu-wh #:vopen #:vpi-body #:vpi-dom #:vpi-env #:vpi-sub
    #:vpi-typed #:vproj-idx #:vproj-sname #:vproj-struct #:vsort-level #:vstr-s #:with-budget)
  (:import-from #:alien/src/nbe/eval #:apply1 #:do-proj #:force #:inst #:support #:support-list #:uses-arg)
  (:import-from #:alien/src/nbe/whnf #:ctor-info #:delta-hint #:rec-induct #:reduce-nat #:str-to-ctor
    #:structure-ctor #:unfold #:whnf #:whnf-core)
  (:export #:binder-local #:rec-major-index #:restoring-depth))

(in-package #:alien/src/nbe/conv)
(declaim (optimize (speed 3) (safety 0) (debug 0) (space 0) (compilation-speed 0)))

;;; Definitional equality of values.

(defconstant +probe-budget+ 16384)
(defconstant +cheap-probe-budget+ 1024)
(defconstant +past+ 4)
(defconstant +same-fuel+ 512)

(declaim (ftype (function (val val) t) def-eq-core def-eq-reduce args-eq def-eq-binding)
         (ftype (function (val) t) unit-valued))

;;; ------------------------------------------------------------------
;;; Verdicts: pairs decided equal, or established unequal.

(declaim (inline verdict-order verdict-hash verdict))
(defun verdict-order (a b)
  "Order A and B by identity so both argument orders share one verdict."
  (if (< (vid a) (vid b)) (values a b) (values b a)))

(defun verdict-hash (a b)
  "Select a bucket for the ordered identity pair A, B."
  (memo-pointer-pair a b))

(defun verdict (a b)
  "Look up any established definitional equality verdict for A and B."
  (multiple-value-bind (x y) (verdict-order a b)
    (verdicts-get **verdicts** (verdict-hash x y) x y)))

(declaim (inline quick-kinds))
(defun quick-kinds (a b)
  "(VALUES DECIDED RESULT) for the cases that the kinds of A and B decide."
  (let ((k (vkind a)))
    (if (/= k (vkind b))
        (values nil nil)
        (cond ((or (= k +lam+) (= k +pi+)) (values t (def-eq-binding a b)))
              ((= k +sort+) (values t (level-equiv (vsort-level a) (vsort-level b))))
              ((= k +nat+) (values t (nat= (vnat-n a) (vnat-n b))))
              ((= k +str+) (values t (string= (vstr-s a) (vstr-s b))))
              (t (values nil nil))))))

(declaim (inline def-eq-verdict))
(defun def-eq-verdict (a b)
  "Compare A and B using an existing verdict or compute a new one."
  (multiple-value-bind (x y) (verdict-order a b)
    (let* ((h (verdict-hash x y)) (k (verdicts-get **verdicts** h x y)))
      (cond ((eq k :yes) t)
            ((eq k :no) nil)
            (t (def-eq-slow a b h x y))))))

(declaim (inline def-eq))
(defun def-eq (a b)
  "Whether A and B are definitionally equal."
  (stat :deq)
  (or (eq a b) (def-eq-verdict a b)))

(defglobal **fuel** 0 fixnum)

(declaim (inline prove-same))
(defun prove-same (a b)
  "Try a structural proof with fresh fuel."
  (setf **fuel** +same-fuel+)
  (same a b))

(defun prove-by-conversion (a b)
  "Try the direct kind checks and then reduction."
  (multiple-value-bind (decided result) (quick-kinds a b)
    (if decided result (def-eq-reduce a b))))

(defun def-eq-slow (a b h x y)
  "Whether A and B, which are not EQ and have no verdict, are equal.  H
hashes their ordered pair X, Y."
  (declare (type (and fixnum unsigned-byte) h))
  (tick)
  (stat :deq-slow)
  ;; Keep the structural shortcut first inside a bounded probe, where
  ;; reducing first could spend its fuel before that proof is tried.
  (let ((r (if **probing**
               (or (prove-same a b) (prove-by-conversion a b))
               (or (prove-by-conversion a b) (prove-same a b)))))
    (when (or r (and (/= (vkind a) +lam+) (/= (vkind b) +lam+)))
      (verdicts-put **verdicts** h x y (if r :yes :no)))
    r))

;;; ------------------------------------------------------------------
;;; Bounded structural equality.  False means unknown.

(declaim (ftype (function (t t) t) same same-env))

(declaim (inline same-neutral-application same-pi same-lambda))
(defun same-neutral-application (a b)
  "Compare applications structurally, including head and every argument."
  (let ((xs (vapp-args a)) (ys (vapp-args b)))
    (and (= (length xs) (length ys))
         (let ((x (vapp-head a)) (y (vapp-head b))) (or (eq x y) (same x y)))
         (loop for i of-type fixnum below (length xs) for x = (svref xs i) for y = (svref ys i)
               always (or (eq x y) (same x y))))))

(defun same-pi (a b)
  "Compare Pi values structurally, without applying their closures."
  (and (eq (vpi-body a) (vpi-body b)) (eq (vpi-typed a) (vpi-typed b)) (eq (vpi-sub a) (vpi-sub b))
       (let ((x (vpi-dom a)) (y (vpi-dom b))) (or (eq x y) (same x y)))
       (same-env (vpi-env a) (vpi-env b))))

(declaim (inline same-lazy-domain))
(defun same-lazy-domain (a b)
  "Compare suspended domains without forcing them."
  (and (eq (lazy-expr a) (lazy-expr b)) (eq (lazy-sub a) (lazy-sub b))
       (same-env (lazy-env a) (lazy-env b))))

(defun same-lambda (a b)
  "Compare lazy domains and lambda closures structurally."
  (and (eq (vlam-body a) (vlam-body b)) (eq (vlam-typed a) (vlam-typed b)) (eq (vlam-sub a) (vlam-sub b))
       (let ((d (vlam-dom a)) (e (vlam-dom b))) (or (eq d e) (same-lazy-domain d e)))
       (same-env (vlam-env a) (vlam-env b))))

(defun same (a b)
  "Prove structural equality within the remaining fuel; NIL is inconclusive."
  (when (eq a b) (return-from same t))
  (unless (> **fuel** 0) (return-from same nil))
  (decf **fuel**)
  (let ((k (vkind a)))
    (when (= k (vkind b))
      (cond
        ((= k +sort+) (eq (vsort-level a) (vsort-level b)))
        ((= k +nat+) (nat= (vnat-n a) (vnat-n b)))
        ((= k +str+) (string= (vstr-s a) (vstr-s b)))
        ((= k +const+)
         (and (eq (vconst-name a) (vconst-name b)) (levels= (vconst-levels a) (vconst-levels b))))
        ((= k +proj+)
         (and (eq (vproj-sname a) (vproj-sname b)) (= (vproj-idx a) (vproj-idx b))
              (same (vproj-struct a) (vproj-struct b))))
        ((= k +app+) (same-neutral-application a b))
        ((= k +pi+) (same-pi a b))
        ((= k +lam+) (same-lambda a b))))))

(declaim (inline same-env-slots))
(defun same-env-slots (a b)
  "Compare the corresponding de Bruijn slots of equal-length environments."
  (let ((count (env-size a)))
    (and (= count (env-size b))
         (dotimes (i count t)
           (unless (same (env-get a i) (env-get b i)) (return nil))))))

(defun same-env (a b)
  "Compare captured environments structurally using the same fuel."
  (loop
    (cond ((eq a b) (return t))
          ((and (enode-p a) (enode-p b))
           (let ((x (enode-head a)) (y (enode-head b)))
             (unless (or (eq x y) (same x y)) (return nil)))
           (setf a (enode-tail a) b (enode-tail b)))
          (t (return (same-env-slots a b))))))

;;; ------------------------------------------------------------------
;;; Binders

(defun conv-local (d)
  "The local for a binder of domain D at the current depth.  Sibling
scopes share one; nested scopes never do."
  (let* ((depth **depth**) (h (hash2 depth (vid d))))
    (or (conv-locals-get **conv-locals** h depth d)
        (conv-locals-put **conv-locals** h depth d (fresh-local d)))))

(defun binder-local (d)
  "Return a canonical local for type D and enter its binder depth."
  (prog1 (conv-local d) (incf **depth**)))

(defmacro restoring-depth (&body body)
  "BODY's value, with **DEPTH** restored after it.  A non-local exit leaves
the depth to its catcher: PROBE-ARGS restores it after an exhausted probe,
and a rejection ends the declaration (NBE-DECLARATION-RESET zeroes it)."
  (let ((saved (gensym)))
    `(let ((,saved **depth**))
       (prog1 (progn ,@body) (setf **depth** ,saved)))))

(defun quick (a b)
  "(VALUES DECIDED RESULT) for the cheap cases."
  (if (or (eq a b) (eq (verdict a b) :yes))
      (values t t)
      (quick-kinds a b)))

(declaim (inline identical-clo-p))
(defun identical-clo-p (body1 typed1 sub1 env1 body2 typed2 sub2 env2)
  "Whether two closures share all their fields by identity."
  (and (eq body1 body2) (eq typed1 typed2) (eq sub1 sub2) (eq env1 env2)))

(declaim (inline binding-closure equal-binding-step))
(defun binding-closure (value lambda-p)
  "Return a Pi or lambda closure's executable fields."
  (if lambda-p
      (values (vlam-body value) (vlam-typed value) (vlam-sub value) (vlam-env value))
      (values (vpi-body value) (vpi-typed value) (vpi-sub value) (vpi-env value))))

(defun equal-binding-step (a b lambda-p)
  "Decide one binder comparison or return its instantiated bodies."
  (multiple-value-bind (body-a typed-a sub-a env-a) (binding-closure a lambda-p)
    (multiple-value-bind (body-b typed-b sub-b env-b) (binding-closure b lambda-p)
      (let ((same (identical-clo-p body-a typed-a sub-a env-a body-b typed-b sub-b env-b)))
        (when (and lambda-p same (eq (vlam-dom a) (vlam-dom b)))
          (return-from equal-binding-step (values :yes nil nil)))
        (let ((dom-a (if lambda-p (force (vlam-dom a)) (vpi-dom a)))
              (dom-b (if lambda-p (force (vlam-dom b)) (vpi-dom b))))
          (unless (or (eq dom-a dom-b) (def-eq dom-a dom-b))
            (return-from equal-binding-step (values :no nil nil)))
          (when same (return-from equal-binding-step (values :yes nil nil)))
          (let ((x (if (or (uses-arg body-a) (uses-arg body-b)) (conv-local dom-b) **dummy**)))
            (incf **depth**)
            (values nil (inst env-a sub-a body-a typed-a x) (inst env-b sub-b body-b typed-b x))))))))

(defun def-eq-binding (a b)
  "Compare aligned binders iteratively, sharing the same canonical local."
  (restoring-depth
    (loop
      (let ((kind (vkind a)))
        (unless (and (= kind (vkind b)) (or (= kind +pi+) (= kind +lam+)))
          (return (def-eq a b)))
        (multiple-value-bind (verdict lhs rhs) (equal-binding-step a b (= kind +lam+))
          (when verdict (return (eq verdict :yes)))
          (setf a lhs b rhs))))))

;;; ------------------------------------------------------------------
;;; Proof irrelevance

(defun strip-pis (ty n)
  "Drop N Pi binders from TY, or return NIL when TY has fewer binders."
  (declare (fixnum n))
  (dotimes (i n ty)
    (unless (pi-p ty) (return nil))
    (setf ty (binder-body ty))))

(defun positive-level-p (l)
  "Whether the syntax of universe L guarantees it is positive."
  (case (level-kind l)
    (1 t)
    (2 (or (positive-level-p (level-a l)) (positive-level-p (level-b l))))
    (3 (positive-level-p (level-b l)))
    (t nil)))

(defun zero-level-p (l)
  "Whether the syntax of universe L guarantees it is zero."
  (case (level-kind l)
    (0 t)
    (2 (and (zero-level-p (level-a l)) (zero-level-p (level-b l))))
    (3 (zero-level-p (level-b l)))
    (t nil)))

(defun expr-head-args (e)
  "Return the head of expression E and its application argument count."
  (let ((n 0))
    (declare (fixnum n))
    (loop while (app-p e) do (incf n) (setf e (app-fn e)))
    (values e n)))

(defun const-decl-type (h)
  "Return constant head H's declared type syntax, if available."
  (let ((c (const-declaration h))) (and c (cinfo-type c))))

(defun return-sort (name nargs)
  "Read the result of a constant type after dropping NARGS binders."
  (let* ((c (find-const name)) (result (and c (strip-pis (cinfo-type c) nargs))))
    (and (sort-p result) result)))

(defun uncached-nonproof-constant-p (head arity)
  "Whether HEAD applied to ARITY arguments has a syntactically nonproof type."
  (let* ((dty (const-decl-type head)) (ty (and dty (strip-pis dty arity))))
    (unless ty (return-from uncached-nonproof-constant-p nil))
    (or (sort-p ty)
        (multiple-value-bind (result-head count) (expr-head-args ty)
          (when (const-p result-head)
            (let ((result (return-sort (const-name result-head) count)))
              (and result (positive-level-p (sort-level result)))))))))

(defun nonproof-constant-p (v head)
  "Reuse a proven nonproof classification at HEAD's most recent known arity."
  (let ((arity (nargs v)))
    (or (= arity (vconst-nonproof-arity head))
        (when (uncached-nonproof-constant-p head arity)
          (setf (vconst-nonproof-arity head) arity)
          t))))

(defun nonproof-local-p (local)
  "Whether LOCAL has a type whose syntax rules out a proof."
  (let* ((ty (vlocal-type local)) (head (head-of ty)))
    (cond ((= (vkind ty) +sort+) t)
          ((= (vkind head) +const+)
           (let ((result (return-sort (vconst-name head) (nargs ty))))
             (and result (positive-level-p (sort-level result))))))))

(defun statically-not-proof (v)
  "Prove from type syntax that V is not a proof, without reduction."
  (let ((kind (vkind v)))
    (cond
      ((or (= kind +sort+) (= kind +pi+) (= kind +nat+) (= kind +str+)) t)
      ((>= kind +const+)
       (let ((head (head-of v)))
         (cond ((= (vkind head) +const+) (nonproof-constant-p v head))
               ((= kind +local+) (nonproof-local-p head))))))))

(defun proof-irrel (a b)
  "(VALUES DECIDED RESULT)"
  (let ((ta (vtype a)))
    (if (is-prop ta)
        (values t (def-eq ta (vtype b)))
        (values nil nil))))

;;; ------------------------------------------------------------------
;;; Argument probes

(defun relevant-args (v count)
  "A simple-vector of COUNT booleans: whether argument I of V's head can
matter.  An argument the definition's body never reads, or whose type is
a proposition, cannot."
  (declare (fixnum count))
  (let ((h (head-of v)))
    (if (/= (vkind h) +const+)
        nil
        (let* ((n (vconst-name h)) (key (hash2 (name-hash n) count)))
          (or (arg-masks-get **arg-masks** key n count)
              (arg-masks-put **arg-masks** key n count (compute-relevant n count)))))))

(defun prop-type-p (e doms)
  "Whether E is syntactically a proposition relative to binder domains DOMS."
  (loop while (pi-p e)
    do (push (binder-dom e) doms) (setf e (binder-body e)))
  (multiple-value-bind (head count) (expr-head-args e)
    (let ((result
            (cond
              ((const-p head) (return-sort (const-name head) count))
              ((bvar-p head) (strip-pis (nth (bvar-idx head) doms) count)))))
      (and (sort-p result) (zero-level-p (sort-level result))))))

(defun mark-unused-arguments (mask body count)
  "Clear MASK entries not read by BODY after peeling at most COUNT lambdas."
  (declare (fixnum count) (simple-vector mask))
  (let ((consumed 0))
    (declare (fixnum consumed))
    (loop while (and (< consumed count) (lam-p body))
      do (setf body (binder-body body)) (incf consumed))
    (let ((support (support body)))
      (unless (eq support :wide)
        (fill mask nil :end consumed)
        (dolist (j (support-list support))
          (let ((i (the fixnum (- consumed (the fixnum j) 1))))
            (when (>= i 0) (setf (svref mask i) t))))))))

(defun mark-proof-arguments (mask type count)
  "Clear MASK entries whose corresponding TYPE binders have propositional domains."
  (declare (fixnum count) (simple-vector mask))
  (let ((doms nil))
    (dotimes (i count)
      (unless (pi-p type) (return))
      (let ((domain (binder-dom type)))
        (when (and (svref mask i) (prop-type-p domain doms))
          (setf (svref mask i) nil))
        (push domain doms))
      (setf type (binder-body type)))))

(defun compute-relevant (n count)
  "Construct a relevance mask for COUNT arguments of constant N."
  (declare (fixnum count))
  (let ((mask (make-array count :initial-element t)) (c (find-const n)))
    (when c
      (when (member (cinfo-kind c) '(:def :thm))
        (mark-unused-arguments mask (cinfo-value c) count))
      (mark-proof-arguments mask (cinfo-type c) count))
    mask))

(defun args-eq (a b)
  "Compare the relevant arguments of two applications with the same head."
  (let ((xs (args-of a)) (ys (args-of b)))
    (unless (= (length xs) (length ys)) (return-from args-eq nil))
    (let ((rel (relevant-args a (length xs))))
      (dotimes (i (length xs) t)
        (when (and (or (null rel) (svref rel i)) (not (def-eq (svref xs i) (svref ys i))))
          (return nil))))))

(defun fail-key (a b)
  "Hash the ordered pair of application identities for probe failures."
  (hash2 (vid a) (vid b)))

(defun probe-args (a b &optional (budget +probe-budget+))
  "Whether the arguments of A and B, same-head applications, are equal,
within BUDGET steps."
  (when (fails-get **fails** (fail-key a b) a b) (return-from probe-args nil))
  (when **probing** (return-from probe-args (args-eq a b)))
  (stat :probe)
  (let* ((depth **depth**) (r (with-budget (budget) (args-eq a b))))
    (setf **depth** depth)
    (if (and r (not (eq r :exhausted)))
        t
        (progn
          (stat :probe-fail)
          (fails-put **fails** (fail-key a b) a b t)
          (fails-put **fails** (fail-key b a) b a t)
          nil))))

(defun probe-budget (hint)
  "Choose the probe budget indicated by a definition's unfolding hint."
  (if (typep hint 'fixnum) +probe-budget+ +cheap-probe-budget+))

;;; ------------------------------------------------------------------
;;; Lazy delta

(declaim (inline unfold-order nat-zero-value-p nat-pred offset))
(defun unfold-order (ht hs)
  "<0: unfold the first, >0: the second, 0: both."
  (cond ((and (typep ht 'fixnum) (typep hs 'fixnum))
         (cond ((= ht hs) 0) ((> ht hs) -1) (t 1)))
        ((eq ht hs) 0)
        ((or (eq ht :opaque) (eq hs :abbrev)) 1)
        (t -1)))

(defun nat-zero-value-p (v)
  "Recognize the literal zero and the Nat.zero constructor."
  (let ((k (vkind v)))
    (or (and (= k +nat+) (eql (vnat-n v) 0))
        (and (= k +const+) (eq (vconst-name v) *n-nat-zero*)))))

(defun nat-pred (v)
  "Return the predecessor of a visible successor or positive Nat literal."
  (let ((k (vkind v)))
    (cond ((and (= k +nat+) (not (eql (vnat-n v) 0))) (mk-nat (generic-arithmetic (1- (vnat-n v)))))
          ((and (= k +app+) (= (length (vapp-args v)) 1)
                (let ((h (vapp-head v))) (and (= (vkind h) +const+) (eq (vconst-name h) *n-nat-succ*))))
           (svref (vapp-args v) 0))
          (t nil))))

(defun offset (a b)
  "Decide equality for visible Nat offsets, or report that this pair is unknown."
  (if (and (nat-zero-value-p a) (nat-zero-value-p b))
      (values t t)
      (let ((x (nat-pred a)))
        (if x
            (let ((y (nat-pred b)))
              (if y (values t (def-eq x y)) (values nil nil)))
            (values nil nil)))))

(defun unfold-core (v)
  "Unfold a definition once and reduce its result to core weak-head normal form."
  (let ((u (unfold v)))
    (unless u (kfail "internal: delta hint without unfolding"))
    (whnf-core u)))

(defun same-const-app-p (a b)
  "A and B apply the same constant at equivalent levels to equally many
arguments (at least one)."
  (and (= (vkind a) +app+) (= (vkind b) +app+)
       (let ((ha (vapp-head a)) (hb (vapp-head b)))
         (and (= (vkind ha) +const+) (= (vkind hb) +const+)
              (eq (vconst-name ha) (vconst-name hb))
              (= (length (vapp-args a)) (length (vapp-args b)))
              (levels-equiv* (vconst-levels ha) (vconst-levels hb))))))

(defun levels-equiv* (a b)
  "Whether the ordered universe argument lists pairwise denote the same levels."
  (loop (cond ((null a) (return (null b)))
              ((null b) (return nil))
              ((not (let ((x (pop a)) (y (pop b))) (or (eq x y) (level-equiv x y)))) (return nil)))))

(defun met-past (a b past)
  "Whether a current side matches an earlier unfolding candidate on that side."
  (loop for (right . p) in past
        for cur = (if right a b)
        thereis (and (same-const-app-p cur p) (probe-args cur p))))

(declaim (inline remember-unfolding delta-expansion closed-nat-comparison))
(defun remember-unfolding (value right hint past count)
  "Record a reducible constant application for the unfolding-cycle probe."
  (declare (fixnum count))
  (if (and (< count +past+) (typep hint 'fixnum) (= (vkind value) +app+)
           (= (vkind (vapp-head value)) +const+))
      (values (acons right value past) (fx+ count 1))
      (values past count)))

(defun delta-expansion (a b ha hb past count)
  "Expand the preferred side, or report equality or lack of an available unfolding."
  (declare (fixnum count))
  (cond ((and (null ha) (null hb)) (values :stuck a b past count))
        ((null hb) (values nil (unfold-core a) b past count))
        ((null ha) (values nil a (unfold-core b) past count))
        (t
         (let ((order (unfold-order ha hb)))
           (declare (fixnum order))
           (cond
             ((< order 0)
              (multiple-value-setq (past count) (remember-unfolding a nil ha past count))
              (values nil (unfold-core a) b past count))
             ((> order 0)
              (multiple-value-setq (past count) (remember-unfolding b t hb past count))
              (values nil a (unfold-core b) past count))
             ((and (typep ha 'fixnum) (same-const-app-p a b) (probe-args a b))
              (values :equal a b past count))
             (t (values nil (unfold-core a) (unfold-core b) past count)))))))

(defun closed-nat-comparison (a b)
  "Decide equality by reducing a closed Nat operation on either side."
  (unless (or (vopen a) (vopen b))
    (let ((av (reduce-nat a)))
      (when av (return-from closed-nat-comparison (values t (def-eq-core av b)))))
    (let ((bv (reduce-nat b)))
      (when bv (values t (def-eq-core a bv))))))

(defun lazy-delta (a b)
  "Decide equality by unfolding; otherwise return the two core-normal forms."
  (let ((past nil) (count 0) (status nil))
    (declare (fixnum count))
    (loop
      (multiple-value-bind (decided result) (offset a b)
        (when decided (return (values t result))))
      (multiple-value-bind (decided result) (closed-nat-comparison a b)
        (when decided (return (values t result))))
      (let ((ha (delta-hint a)) (hb (delta-hint b)))
        (when (and past (met-past a b past)) (return (values t t)))
        (multiple-value-setq (status a b past count) (delta-expansion a b ha hb past count))
        (case status
          (:equal (return (values t t)))
          (:stuck (return (values nil nil a b)))))
      (multiple-value-bind (decided result) (quick a b)
        (when decided (return (values t result)))))))

;;; ------------------------------------------------------------------
;;; The core

(defun heads-eq (a b)
  "Compare neutral heads, using conversion for the subjects of matching projections."
  (let ((k (vkind a)))
    (when (= k (vkind b))
      (cond
        ((= k +local+) (eq a b))
        ((= k +const+)
         (and (eq (vconst-name a) (vconst-name b))
              (levels-equiv* (vconst-levels a) (vconst-levels b))))
        ((= k +proj+)
         (and (eq (vproj-sname a) (vproj-sname b)) (= (vproj-idx a) (vproj-idx b))
              (def-eq (vproj-struct a) (vproj-struct b))))))))

(defun def-eq-app (a b)
  "Compare neutral applications, ignoring irrelevant arguments of constants."
  (and (= (vkind a) +app+) (= (vkind b) +app+)
       (= (length (vapp-args a)) (length (vapp-args b)))
       (heads-eq (vapp-head a) (vapp-head b))
       (if (= (vkind (vapp-head a)) +const+)
           (args-eq a b)
           (every #'def-eq (vapp-args a) (vapp-args b)))))

(defun eta (a b)
  "Compare lambda A with the eta expansion of non-lambda B."
  (unless (and (= (vkind a) +lam+) (/= (vkind b) +lam+))
    (return-from eta nil))
  (let ((type (whnf (vtype b))))
    (unless (= (vkind type) +pi+) (return-from eta nil))
    (let ((domain (vpi-dom type)) (lambda-domain (force (vlam-dom a))))
      (when (or (eq lambda-domain domain) (def-eq lambda-domain domain))
        (restoring-depth
          (let ((x (binder-local domain)))
            (def-eq
             (inst (vlam-env a) (vlam-sub a) (vlam-body a) (vlam-typed a) x)
             (apply1 b x))))))))

(defun eta-struct (a b)
  "Compare A against the structure constructor application B field by field."
  (let ((ci (ctor-info (head-of b))))
    (and ci
         (= (nargs b) (fx+ (cinfo-nparams ci) (cinfo-nfields ci)))
         (is-structure-like (cinfo-induct ci))
         (def-eq (vtype a) (vtype b))
         (let ((args (args-of b)) (np (cinfo-nparams ci)))
           (dotimes (i (cinfo-nfields ci) t)
             (unless (def-eq (do-proj (cinfo-induct ci) i a) (svref args (fx+ np i)))
               (return nil)))))))

(defun string-ctor-headed-p (v)
  "Whether V is headed by String.ofList."
  (let ((head (head-of v)))
    (and (= (vkind head) +const+) (eq (vconst-name head) *n-string-oflist*))))

(defun string-expand (a b)
  "Compare a string literal and String.ofList by expanding the literal."
  (cond ((and (= (vkind a) +str+) (string-ctor-headed-p b)) (values t (def-eq-core (str-to-ctor a) b)))
        ((and (= (vkind b) +str+) (string-ctor-headed-p a)) (values t (def-eq-core a (str-to-ctor b))))
        (t (values nil nil))))

(declaim (inline rec-major-index))
(defun rec-major-index (rec)
  "Index of the major argument in the recursor REC's spine."
  (fx+ (cinfo-nparams rec) (cinfo-nmotives rec) (cinfo-nminors rec) (cinfo-nindices rec)))

(defun partial-p (v)
  "Whether V is a partially applied constructor or recursor admitting eta or K."
  (let* ((head (head-of v))
         (c (and (= (vkind head) +const+) (const-declaration head))))
    (when c
      (case (cinfo-kind c)
        (:ctor
         (and (< (nargs v) (fx+ (cinfo-nparams c) (cinfo-nfields c)))
              (is-structure-like (cinfo-induct c))))
        (:rec
         (and (<= (nargs v) (rec-major-index c))
              (or (cinfo-k c) (let ((ind (rec-induct c))) (and ind (is-structure-like ind))))))))))

(defun eta-partial (a b)
  "Compare underapplied eta- or K-enabled functions on a fresh common local."
  (unless (or (partial-p a) (partial-p b)) (return-from eta-partial nil))
  (let ((ta (whnf (vtype a))))
    (unless (= (vkind ta) +pi+) (return-from eta-partial nil))
    (let ((tb (whnf (vtype b))))
      (unless (= (vkind tb) +pi+) (return-from eta-partial nil))
      (let ((d (vpi-dom ta)) (e (vpi-dom tb)))
        (when (or (eq d e) (def-eq d e))
          (restoring-depth
            (let ((x (binder-local d)))
              (def-eq (apply1 a x) (apply1 b x)))))))))

(defun unit-structure-value-p (v type)
  "Whether every field of structure value V is a proof or recursively unit-valued."
  (let ((head (head-of type)))
    (when (= (vkind head) +const+)
      (let* ((name (vconst-name head)) (ctor (structure-ctor name)))
        (when ctor
          (dotimes (i (cinfo-nfields ctor) t)
            (let ((field (do-proj name i v)))
              (unless (or (is-prop (vtype field)) (unit-valued field))
                (return nil)))))))))

(defun unit-valued (v)
  "Whether all values of V's type are equal, including functions with unit-like results."
  (let ((ty (whnf (vtype v))))
    (cond ((= (vkind ty) +pi+)
           (restoring-depth
             (let ((x (binder-local (vpi-dom ty)))) (unit-valued (apply1 v x)))))
          ((>= (vkind ty) +const+) (unit-structure-value-p v ty)))))

(defun unit-like (a b)
  "Whether A and B have the same unit-like type."
  (and (unit-valued a)
       (def-eq-core (vtype a) (vtype b))))

(defun def-eq-core (a b)
  "Compare A and B after the outer identity and memo handling."
  (multiple-value-bind (d r) (quick a b)
    (if d r (def-eq-reduce a b))))

(declaim (inline evaluates-to-true-p equal-app-probe-p def-eq-normal-forms))
(defun evaluates-to-true-p (a b)
  "Whether B is Bool.true and reducing closed A yields Bool.true."
  (and (not (vopen a))
       (= (vkind b) +const+) (eq (vconst-name b) *n-bool-true*)
       (let ((w (whnf a))) (and (= (vkind w) +const+) (eq (vconst-name w) *n-bool-true*)))))

(defun equal-app-probe-p (a b)
  "Whether the bounded argument probe proves equal unfoldable applications."
  (and (same-const-app-p a b)
       (let ((hint (delta-hint a))) (and hint (probe-args a b (probe-budget hint))))))

(defun def-eq-normal-forms (a b)
  "Compare core-normal values using congruence, eta and unit-like conversion."
  (let ((ka (vkind a)) (kb (vkind b)))
    (when (and (= ka kb) (or (= ka +const+) (= ka +proj+)) (heads-eq a b))
      (return-from def-eq-normal-forms t)))
  (or (def-eq-app a b) (eta a b) (eta b a) (eta-struct a b) (eta-struct b a) (eta-partial a b)
      (multiple-value-bind (decided result) (string-expand a b)
        (if decided result (unit-like a b)))))

(declaim (inline cached-reduction-p))
(defun cached-reduction-p (a b)
  "Prove equality from previously computed weak-head forms. A miss says nothing."
  (and (= (vkind a) +app+) (= (vkind b) +app+)
       (let ((x (vneu-wh a)) (y (vneu-wh b)))
         (or (eq x b) (eq y a) (and x (eq x y))))))

(defun def-eq-reduce (a b)
  "Compare A and B when the cheap cases have not decided their equality."
  (when (or (cached-reduction-p a b) (evaluates-to-true-p a b) (equal-app-probe-p a b))
    (return-from def-eq-reduce t))
  (unless (statically-not-proof a)
    (multiple-value-bind (decided result) (proof-irrel a b)
      (when decided (return-from def-eq-reduce result))))
  (let ((an (whnf-core a)) (bn (whnf-core b)))
    (when (or (not (eq an a)) (not (eq bn b)))
      (multiple-value-bind (decided result) (quick an bn)
        (when decided (return-from def-eq-reduce result))))
    (multiple-value-bind (decided result an bn) (lazy-delta an bn)
      (if decided result (def-eq-normal-forms an bn)))))
