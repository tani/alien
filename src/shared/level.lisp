(defpackage #:clean/src/shared/level
  (:use #:common-lisp)
  (:import-from #:clean/src/shared/package #:kfail #:mix)
  (:import-from #:clean/src/shared/name #:name-hash #:name-id #:name-to-string)
  (:export #:*input-levels* #:*leq-cache* #:*level-table* #:*level-zero* #:*normalize-cache* #:level #:level-a
    #:level-b #:level-equiv #:level-geq #:level-has-param #:level-hash #:level-instantiate #:level-kind
    #:level-normalize #:level-not-zero-p #:level-param-p #:level-params-ok-p #:level-to-string #:level-zero-p
    #:levels-equiv #:mk-imax #:mk-imax-core #:mk-max-core #:mk-param #:mk-succ))

(in-package #:clean/src/shared/level)
(declaim (optimize (speed 3) (safety 0) (debug 0) (space 0) (compilation-speed 0))) ; see package.lisp

;;; Universe levels, hash-consed (structural equality = EQ).
;;; kind: 0 zero, 1 succ, 2 max, 3 imax, 4 param

(defstruct (level (:constructor %make-level (kind a b hash has-param depth)) (:copier nil))
  (kind 0 :type (unsigned-byte 8))
  (a nil)                               ; succ: level; max/imax: lhs; param: name
  (b nil)                               ; max/imax: rhs
  (hash 0 :type (and fixnum unsigned-byte))
  (has-param nil :type boolean)
  (depth 0 :type fixnum))

(defvar *input-levels* nil)
(defvar *level-table* (make-hash-table :test 'eql)
  "Levels by hash: each value lists the levels with that hash.")
(defvar *level-zero* (%make-level 0 nil nil 11 nil 0))

(declaim (inline level-zero-p level-succ-p level-max-p level-imax-p level-param-p))
(defun level-zero-p (l)
  "Whether L is the zero universe."
  (= (level-kind l) 0))

(defun level-succ-p (l)
  "Whether L is a successor universe."
  (= (level-kind l) 1))

(defun level-max-p (l)
  "Whether L is a max of two universes."
  (= (level-kind l) 2))

(defun level-imax-p (l)
  "Whether L is the impredicative max of two universes."
  (= (level-kind l) 3))

(defun level-param-p (l)
  "Whether L is a universe parameter."
  (= (level-kind l) 4))

(declaim (inline level-node-hash make-level-node))
(defun level-node-hash (kind a b)
  "Hash the operands of a nonzero universe node of KIND."
  (declare (type (integer 1 4) kind))
  (case kind
    (1 (mix 13 (level-hash a)))
    (2 (mix (mix 17 (level-hash a)) (level-hash b)))
    (3 (mix (mix 19 (level-hash a)) (level-hash b)))
    (4 (mix 23 (name-hash a)))))

(defun make-level-node (kind a b hash)
  "Build a nonzero level with its parameter flag and syntactic depth."
  (declare (type (integer 1 4) kind))
  (case kind
    (1 (%make-level kind a b hash (level-has-param a) (1+ (level-depth a))))
    ((2 3)
     (let ((param (or (level-has-param a) (level-has-param b)))
           (depth (1+ (max (level-depth a) (level-depth b)))))
       (%make-level kind a b hash param depth)))
    (4 (%make-level kind a b hash t 0))))

(defun intern-level (kind a b)
  "Return the canonical nonzero level for KIND and operands A and B."
  (declare (type (integer 1 4) kind))
  (let* ((hash (level-node-hash kind a b))
         (bucket
           (or (gethash hash *level-table*)
               (and *input-levels* (gethash hash *input-levels*)))))
    (or (loop for level in bucket
              when (and (= (level-kind level) kind) (eq (level-a level) a) (eq (level-b level) b))
                return level)
        (let ((level (make-level-node kind a b hash)))
          (setf (gethash hash *level-table*) (cons level bucket))
          level))))

(defun mk-succ (l)
  "Return the interned successor of L."
  (intern-level 1 l nil))

(defun mk-max-core (a b)
  "Intern max(A, B) without simplifying its operands."
  (intern-level 2 a b))

(defun mk-imax-core (a b)
  "Intern imax(A, B) without simplifying its operands."
  (intern-level 3 a b))

(defun mk-param (n)
  "Return the interned universe parameter named N."
  (intern-level 4 n nil))

(defun mk-succ-n (l n)
  "Add N successors to L."
  (declare (fixnum n))
  (dotimes (i n l) (setf l (mk-succ l))))

(declaim (ftype (function (level) (values level fixnum &optional)) level-to-offset))

(defun level-to-offset (l)
  "Return (values base k) where l = succ^k base."
  (let ((k 0)) (declare (fixnum k))
    (loop while (level-succ-p l) do (setf l (level-a l)) (incf k))
    (values l k)))

(defun level-explicit-p (l)
  "Whether L consists solely of successors of zero."
  (loop while (level-succ-p l) do (setf l (level-a l)))
  (level-zero-p l))

(defun level-not-zero-p (l)
  "True if l is never zero for any parameter assignment."
  (case (level-kind l)
    (0 nil) (1 t) (4 nil)
    (2 (or (level-not-zero-p (level-a l)) (level-not-zero-p (level-b l))))
    (3 (level-not-zero-p (level-b l)))))

(declaim (inline max-of-offsets))
(defun max-of-offsets (l1 l2)
  "Build max(L1, L2), retaining only the larger offset when their bases agree."
  (multiple-value-bind (b1 k1) (level-to-offset l1)
    (multiple-value-bind (b2 k2) (level-to-offset l2)
      (cond ((not (eq b1 b2)) (mk-max-core l1 l2))
            ((> k1 k2) l1)
            (t l2)))))

(defun mk-max (l1 l2)
  "Return the simplified, interned maximum of L1 and L2."
  (cond ((and (level-explicit-p l1) (level-explicit-p l2))
         (if (>= (level-depth l1) (level-depth l2)) l1 l2))
        ((eq l1 l2) l1)
        ((level-zero-p l1) l2)
        ((level-zero-p l2) l1)
        ((and (level-max-p l2) (or (eq (level-a l2) l1) (eq (level-b l2) l1))) l2)
        (t (max-of-offsets l1 l2))))

(defun mk-imax (l1 l2)
  "Return zero when L2 is zero and max(L1, L2) otherwise, simplifying when known."
  (cond ((level-not-zero-p l2) (mk-max l1 l2))
        ((level-zero-p l2) l2)
        ((level-zero-p l1) l2)
        ((eq l1 l2) l1)
        (t (mk-imax-core l1 l2))))

;;; Normalization (follows Lean 4 kernel level.cpp)

(defun push-max-args (l acc)
  "Prepend the leaves of L's max tree to ACC, in reverse operand order."
  (if (level-max-p l)
      (push-max-args (level-b l) (push-max-args (level-a l) acc))
      (cons l acc)))

(declaim (inline level-base-lt))
(defun level-base-lt (a b)
  "Order distinct level bases by kind, parameter identity and operands."
  (let ((kind (level-kind a)))
    (if (/= kind (level-kind b))
        (< kind (level-kind b))
        (case kind
          (4 (< (name-id (level-a a)) (name-id (level-a b))))
          ((2 3)
           (if (eq (level-a a) (level-a b))
               (level-norm-lt (level-b a) (level-b b))
               (level-norm-lt (level-a a) (level-a b))))))))

(defun level-norm-lt (a b)
  "Order level terms first by base and then by successor offset."
  (unless (eq a b)
    (multiple-value-bind (l1 k1) (level-to-offset a)
      (multiple-value-bind (l2 k2) (level-to-offset b)
        (if (eq l1 l2) (< k1 k2) (level-base-lt l1 l2))))))

(defvar *normalize-cache* (make-hash-table :test 'eq))

(defun level-normalize (l)
  "Return the canonical normalized form of L, memoizing open levels."
  (if (not (level-has-param l))
      l
      (or (gethash l *normalize-cache*)
          (setf (gethash l *normalize-cache*) (level-normalize-core l)))))

(defun collect-normalized-max-args (level)
  "Flatten LEVEL's normalized max leaves and sort them for deduplication."
  (let ((args nil))
    (dolist (arg (nreverse (push-max-args level nil)))
      (setf args (push-max-args (level-normalize arg) args)))
    (coerce (the list (cl:sort (nreverse args) #'level-norm-lt)) 'simple-vector)))

(defun first-relevant-max-arg (args)
  "Skip explicit levels dominated by a higher explicit or parameter offset."
  (declare (simple-vector args))
  (let ((i 0) (n (length args)))
    (declare (fixnum i))
    (when (level-explicit-p (svref args i))
      (loop while (and (< (1+ i) n) (level-explicit-p (svref args (1+ i)))) do (incf i))
      (let ((offset (nth-value 1 (level-to-offset (svref args i)))))
        (loop for j of-type fixnum from (1+ i) below n
          when (>= (nth-value 1 (level-to-offset (svref args j))) offset)
            return (incf i))))
    i))

(defun normalized-max-args (args first)
  "Collect the largest offset for each base in sorted ARGS, largest base first."
  (declare (simple-vector args) (fixnum first))
  (let ((unique (list (svref args first))))
    (multiple-value-bind (base offset) (level-to-offset (car unique))
      (loop for i of-type fixnum from (1+ first) below (length args)
            for arg = (svref args i)
        do (multiple-value-bind (next-base next-offset) (level-to-offset arg)
             (cond
               ((not (eq base next-base))
                (push arg unique)
                (setf base next-base offset next-offset))
               ((< offset next-offset)
                (setf (car unique) arg offset next-offset))))))
    unique))

(defun normalize-max (level offset)
  "Rebuild a normalized max from the greatest offset for each distinct base."
  (declare (fixnum offset))
  (let* ((args (collect-normalized-max-args level))
         (unique (normalized-max-args args (first-relevant-max-arg args)))
         (result (mk-succ-n (pop unique) offset)))
    (dolist (arg unique result)
      (setf result (mk-max (mk-succ-n arg offset) result)))))

(defun level-normalize-core (l)
  "Normalize an uncached universe level, preserving its outer successors."
  (multiple-value-bind (base offset) (level-to-offset l)
    (case (level-kind base)
      ((0 4) l)
      (3 (let ((left (level-normalize (level-a base)))
               (right (level-normalize (level-b base))))
           (mk-succ-n (mk-imax left right) offset)))
      (2 (normalize-max base offset)))))

(defun level-equiv (l1 l2)
  "Whether L1 and L2 agree for every universe parameter assignment."
  (or (eq l1 l2)
      (eq (level-normalize l1) (level-normalize l2))
      (and (level-leq l1 l2) (level-leq l2 l1))))

;;; Complete comparison. A level without "possibly zero" imax nodes is a
;;; polynomial max(c, u1+k1, ..., un+kn), represented as (c . alist).
;;; Otherwise we split on a parameter p: p := 0 and p := p+1.

(defun poly-join (a b)
  "Join the affine terms of universe polynomials A and B by maximum offset."
  (let ((alist (copy-list (cdr a))))
    (loop for (u . k) in (cdr b)
      do (let ((e (assoc u alist :test #'eq)))
           (if e
               (setf (cdr e) (max (the fixnum (cdr e)) (the fixnum k)))
               (push (cons u k) alist))))
    (cons (max (the fixnum (car a)) (the fixnum (car b))) alist)))

(declaim (ftype (function (cons) (values fixnum &optional)) poly-min))
(defun poly-min (p)
  "Evaluate universe polynomial P at the all-zero parameter assignment."
  (let ((m (car p)))
    (declare (fixnum m))
    (loop for e in (cdr p) do (setf m (max m (the fixnum (cdr e)))))
    m))

(defun poly-succ (p)
  "Add one to each term of polynomial P."
  (when p
    (cons (1+ (the fixnum (car p)))
          (mapcar (lambda (e) (cons (car e) (1+ (the fixnum (cdr e))))) (cdr p)))))

(defun poly-imax (left right)
  "Compute the imax polynomial, or NIL when positivity needs a parameter split."
  (let ((b (level-poly right)))
    (cond ((null b) nil)
          ((> (poly-min b) 0)
           (let ((a (level-poly left))) (and a (poly-join a b))))
          ((null (cdr b)) (cons 0 nil)))))

(defun level-poly (l)
  "Convert L to an affine max polynomial, if no conditional imax remains."
  (case (level-kind l)
    (0 (cons 0 nil))
    (4 (cons 0 (list (cons (level-a l) 0))))
    (1 (poly-succ (level-poly (level-a l))))
    (2 (let ((a (level-poly (level-a l))) (b (level-poly (level-b l))))
         (and a b (poly-join a b))))
    (3 (poly-imax (level-a l) (level-b l)))))

(defun poly-leq (a b)
  "Whether polynomial A is bounded by polynomial B under every assignment."
  (and (<= (the fixnum (car a)) (poly-min b))
       (loop for (u . k) in (cdr a)
         always (let ((e (assoc u (cdr b) :test #'eq)))
                (and e (>= (the fixnum (cdr e)) (the fixnum k)))))))

(defun level-split-param (l)
  "Choose a parameter on which an unresolved imax in L depends."
  (case (level-kind l)
    (1 (level-split-param (level-a l)))
    (2 (or (level-split-param (level-a l)) (level-split-param (level-b l))))
    (3 (or (level-split-param (level-b l))
           (level-split-param (level-a l))
           (let ((b (level-poly (level-b l))))
             (and b (= (poly-min b) 0) (car (first (cdr b)))))))
    (t nil)))

(defvar *leq-cache* (make-hash-table :test 'eql)
  "Results of LEVEL-LEQ: a list of (A B . RESULT) under the mixed hash of A and B.")

(defun level-leq (a b)
  "Complete check that a <= b for all parameter assignments."
  (or (eq a b)
      (let* ((key (mix (level-hash a) (level-hash b)))
             (hit
               (loop for e in (gethash key *leq-cache*)
                when (and (eq (car e) a) (eq (cadr e) b)) return e)))
        (if hit
            (cddr hit)
            (let ((v (level-leq-core a b)))
              (push (list* a b v) (gethash key *leq-cache*))
              v)))))

(defun level-leq-under (a b params values)
  "Compare A and B after assigning VALUES to PARAMS."
  (level-leq (level-instantiate a params values) (level-instantiate b params values)))

(defun level-leq-by-split (a b)
  "Compare A and B in the zero and successor cases of an unresolved parameter."
  (let ((p (or (level-split-param a) (level-split-param b))))
    (unless p (kfail "universe comparison reached an unexpected form"))
    (let ((params (list p)))
      (and (level-leq-under a b params (list *level-zero*))
           (level-leq-under a b params (list (mk-succ (mk-param p))))))))

(defun level-leq-core (a b)
  "Compare A and B via polynomials, splitting an imax parameter when needed."
  (let ((pa (level-poly a)) (pb (level-poly b)))
    (if (and pa pb) (poly-leq pa pb) (level-leq-by-split a b))))

(defun level-geq-offsets (l1 l2)
  "Prove L1 ≥ L2 from their successor offsets or return NIL."
  (multiple-value-bind (b1 k1) (level-to-offset l1)
    (multiple-value-bind (b2 k2) (level-to-offset l2)
      (cond ((or (eq b1 b2) (level-zero-p b1)) (>= k1 k2))
            ((and (= k1 k2) (> k1 0)) (level-geq b1 b2))))))

(defun level-geq-core (l1 l2)
  "Attempt a direct lower-bound proof before using complete comparison."
  (cond ((or (eq l1 l2) (level-zero-p l2)) t)
        ((level-max-p l2) (and (level-geq l1 (level-a l2)) (level-geq l1 (level-b l2))))
        ((and (level-max-p l1) (or (level-geq (level-a l1) l2) (level-geq (level-b l1) l2))) t)
        ((level-imax-p l2) (and (level-geq l1 (level-a l2)) (level-geq l1 (level-b l2))))
        ((level-imax-p l1) (level-geq (level-b l1) l2))
        (t (level-geq-offsets l1 l2))))

(defun level-geq (l1 l2)
  "Whether L1 is at least L2 under every universe parameter assignment."
  (or (level-geq-core (level-normalize l1) (level-normalize l2))
      (level-leq l2 l1)))

(defun levels-equiv (ls1 ls2)
  "Whether corresponding levels in LS1 and LS2 are universally equal."
  (loop (cond ((null ls1) (return (null ls2)))
              ((null ls2) (return nil))
              ((not (level-equiv (pop ls1) (pop ls2))) (return nil)))))

(defun instantiate-level-param (l params vals)
  "Replace parameter L with its paired value or keep the original node."
  (loop for p in params for v in vals
    when (eq p (level-a l)) return v
    finally (return l)))

(defun level-instantiate (l params vals)
  "Substitute the levels VALS for the universe parameter names PARAMS in L."
  (if (not (level-has-param l))
      l
      (case (level-kind l)
        (1 (mk-succ (level-instantiate (level-a l) params vals)))
        (2 (mk-max
            (level-instantiate (level-a l) params vals)
            (level-instantiate (level-b l) params vals)))
        (3 (mk-imax
            (level-instantiate (level-a l) params vals)
            (level-instantiate (level-b l) params vals)))
        (4 (instantiate-level-param l params vals))
        (t l))))

(defun level-params-ok-p (l params)
  "All params occurring in l are members of PARAMS."
  (or (not (level-has-param l))
      (case (level-kind l)
        (1 (level-params-ok-p (level-a l) params))
        ((2 3) (and (level-params-ok-p (level-a l) params) (level-params-ok-p (level-b l) params)))
        (4 (member (level-a l) params :test #'eq))
        (t t))))

(defun level-base-to-string (base)
  "Render a nonzero base of a universe level."
  (case (level-kind base)
    (4 (name-to-string (level-a base)))
    (2 (format nil "(max ~A ~A)" (level-to-string (level-a base)) (level-to-string (level-b base))))
    (3 (format nil "(imax ~A ~A)" (level-to-string (level-a base)) (level-to-string (level-b base))))))

(defun level-to-string (l)
  "Render L in the kernel's universe diagnostic notation."
  (multiple-value-bind (base offset) (level-to-offset l)
    (if (level-zero-p base)
        (format nil "~D" offset)
        (let ((text (level-base-to-string base)))
          (if (zerop offset) text (format nil "~A+~D" text offset))))))

(defmethod print-object ((l level) s)
  "Write L using the kernel's universe diagnostic notation."
  (write-string (level-to-string l) s))
