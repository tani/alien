(in-package #:clean)
(declaim (optimize (speed 3)
                   (safety 0)
                   (debug 0)
                   (space 0)
                   (compilation-speed 0))) ; see package.lisp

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
(defun level-zero-p (l) (= (level-kind l) 0))
(defun level-succ-p (l) (= (level-kind l) 1))
(defun level-max-p (l) (= (level-kind l) 2))
(defun level-imax-p (l) (= (level-kind l) 3))
(defun level-param-p (l) (= (level-kind l) 4))

(defun intern-level (kind a b)
  (declare (type (integer 1 4) kind))
  (let* ((hash (case kind
                 (1 (mix 13 (level-hash a)))
                 (2 (mix (mix 17 (level-hash a)) (level-hash b)))
                 (3 (mix (mix 19 (level-hash a)) (level-hash b)))
                 (t (mix 23 (name-hash a)))))
         (bucket (or (gethash hash *level-table*)
                     (and *input-levels* (gethash hash *input-levels*)))))
    (or (loop for l in bucket
              when (and (= (level-kind l) kind) (eq (level-a l) a) (eq (level-b l) b))
                return l)
        (let ((l (%make-level kind a b hash
                                (case kind
                                  (1 (level-has-param a))
                                  ((2 3) (or (level-has-param a) (level-has-param b)))
                                  (4 t))
                                (case kind
                                  (1 (1+ (level-depth a)))
                                  ((2 3) (1+ (max (level-depth a) (level-depth b))))
                                  (4 0)))))
          (setf (gethash hash *level-table*) (cons l bucket))
          l))))

(defun mk-succ (l) (intern-level 1 l nil))
(defun mk-max-core (a b) (intern-level 2 a b))
(defun mk-imax-core (a b) (intern-level 3 a b))
(defun mk-param (n) (intern-level 4 n nil))

(defun mk-succ-n (l n)
  (declare (fixnum n))
  (dotimes (i n l) (setf l (mk-succ l))))

(declaim (ftype (function (level) (values level fixnum &optional)) level-to-offset))

(defun level-to-offset (l)
  "Return (values base k) where l = succ^k base."
  (let ((k 0)) (declare (fixnum k))
    (loop while (level-succ-p l) do (setf l (level-a l)) (incf k))
    (values l k)))

(defun level-explicit-p (l)
  (loop while (level-succ-p l) do (setf l (level-a l)))
  (level-zero-p l))

(defun level-not-zero-p (l)
  "True if l is never zero for any parameter assignment."
  (case (level-kind l)
    (0 nil) (1 t) (4 nil)
    (2 (or (level-not-zero-p (level-a l)) (level-not-zero-p (level-b l))))
    (3 (level-not-zero-p (level-b l)))))

(defun mk-max (l1 l2)
  (cond ((and (level-explicit-p l1) (level-explicit-p l2))
         (if (>= (level-depth l1) (level-depth l2)) l1 l2))
        ((eq l1 l2) l1)
        ((level-zero-p l1) l2)
        ((level-zero-p l2) l1)
        ((and (level-max-p l2) (or (eq (level-a l2) l1) (eq (level-b l2) l1))) l2)
        (t (multiple-value-bind (b1 k1) (level-to-offset l1)
             (multiple-value-bind (b2 k2) (level-to-offset l2)
               (if (eq b1 b2)
                   (if (> k1 k2) l1 l2)
                   (mk-max-core l1 l2)))))))

(defun mk-imax (l1 l2)
  (cond ((level-not-zero-p l2) (mk-max l1 l2))
        ((level-zero-p l2) l2)
        ((level-zero-p l1) l2)
        ((eq l1 l2) l1)
        (t (mk-imax-core l1 l2))))

;;; Normalization (follows Lean 4 kernel level.cpp)

(defun push-max-args (l acc)
  (if (level-max-p l)
      (push-max-args (level-b l) (push-max-args (level-a l) acc))
      (cons l acc)))

(defun level-norm-lt (a b)
  (when (eq a b) (return-from level-norm-lt nil))
  (multiple-value-bind (l1 k1) (level-to-offset a)
    (multiple-value-bind (l2 k2) (level-to-offset b)
      (if (not (eq l1 l2))
          (if (/= (level-kind l1) (level-kind l2))
              (< (level-kind l1) (level-kind l2))
              (case (level-kind l1)
                (4 (< (name-id (level-a l1)) (name-id (level-a l2))))
                ((2 3) (if (not (eq (level-a l1) (level-a l2)))
                           (level-norm-lt (level-a l1) (level-a l2))
                           (level-norm-lt (level-b l1) (level-b l2))))
                (t nil)))
          (< k1 k2)))))

(defvar *normalize-cache* (make-hash-table :test 'eq))

(defun level-normalize (l)
  (if (not (level-has-param l))
      l
      (or (gethash l *normalize-cache*)
          (setf (gethash l *normalize-cache*) (level-normalize-core l)))))

(defun mk-big-max (args)
  (let ((r (car (last args))))
    (loop for a in (cdr (reverse args)) do (setf r (mk-max a r)))
    r))

(defun level-normalize-core (l)
  (multiple-value-bind (r k) (level-to-offset l)
    (case (level-kind r)
      ((0 4) l)
      (3 (let ((l1 (level-normalize (level-a r)))
               (l2 (level-normalize (level-b r))))
           (mk-succ-n (mk-imax l1 l2) k)))
      (2 (let* ((todo (nreverse (push-max-args r '())))
                (args '()))
           (dolist (a todo) (setf args (push-max-args (level-normalize a) args)))
           (let* ((args (coerce (the list (cl:sort (nreverse args) #'level-norm-lt)) 'simple-vector))
                  (n (length args)) (i 0) (rargs '()))
             (when (level-explicit-p (svref args i))
               (loop while (and (< (1+ i) n) (level-explicit-p (svref args (1+ i))))
                     do (incf i))
               (let ((kk (nth-value 1 (level-to-offset (svref args i))))
                     (j (1+ i)))
                 (loop while (and (< j n)
                                  (< (nth-value 1 (level-to-offset (svref args j))) kk))
                       do (incf j))
                 (when (< j n) (incf i))))
             (push (svref args i) rargs)
             (multiple-value-bind (pb pk) (level-to-offset (svref args i))
               (incf i)
               (loop while (< i n)
                     do (multiple-value-bind (cb ck) (level-to-offset (svref args i))
                          (if (eq pb cb)
                              (when (< pk ck)
                                (setf pk ck)
                                (pop rargs) (push (svref args i) rargs))
                              (progn (setf pb cb pk ck) (push (svref args i) rargs))))
                        (incf i)))
             (mk-big-max (mapcar (lambda (a) (mk-succ-n a k)) (nreverse rargs)))))))))

(defun level-equiv (l1 l2)
  (or (eq l1 l2)
      (eq (level-normalize l1) (level-normalize l2))
      (and (level-leq l1 l2) (level-leq l2 l1))))

;;; Complete comparison. A level without "possibly zero" imax nodes is a
;;; polynomial max(c, u1+k1, ..., un+kn), represented as (c . alist).
;;; Otherwise we split on a parameter p: p := 0 and p := p+1.

(defun poly-join (a b)
  (let ((alist (copy-list (cdr a))))
    (loop for (u . k) in (cdr b)
          do (let ((e (assoc u alist :test #'eq)))
               (if e
                   (setf (cdr e) (max (the fixnum (cdr e)) (the fixnum k)))
                   (push (cons u k) alist))))
    (cons (max (the fixnum (car a)) (the fixnum (car b))) alist)))

(declaim (ftype (function (cons) (values fixnum &optional)) poly-min))
(defun poly-min (p)
  (let ((m (car p)))
    (declare (fixnum m))
    (loop for e in (cdr p) do (setf m (max m (the fixnum (cdr e)))))
    m))

(defun level-poly (l)
  (case (level-kind l)
    (0 (cons 0 nil))
    (4 (cons 0 (list (cons (level-a l) 0))))
    (1 (let ((p (level-poly (level-a l))))
         (and p (cons (1+ (the fixnum (car p)))
                      (mapcar (lambda (e) (cons (car e) (1+ (the fixnum (cdr e))))) (cdr p))))))
    (2 (let ((a (level-poly (level-a l))) (b (level-poly (level-b l))))
         (and a b (poly-join a b))))
    (3 (let ((b (level-poly (level-b l))))
         (cond ((null b) nil)
               ((> (poly-min b) 0) (let ((a (level-poly (level-a l)))) (and a (poly-join a b))))
               ((null (cdr b)) (cons 0 nil))
               (t nil))))))

(defun poly-leq (a b)
  (and (<= (the fixnum (car a)) (poly-min b))
       (loop for (u . k) in (cdr a)
             always (let ((e (assoc u (cdr b) :test #'eq)))
                      (and e (>= (the fixnum (cdr e)) (the fixnum k)))))))

(defun level-split-param (l)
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
             (hit (loop for e in (gethash key *leq-cache*)
                        when (and (eq (car e) a) (eq (cadr e) b)) return e)))
        (if hit
            (cddr hit)
            (let ((v (level-leq-core a b)))
              (push (list* a b v) (gethash key *leq-cache*))
              v)))))

(defun level-leq-core (a b)
  (let ((pa (level-poly a)) (pb (level-poly b)))
    (if (and pa pb)
        (poly-leq pa pb)
        (let ((p (or (level-split-param a) (level-split-param b))))
          (unless p (kfail "universe comparison reached an unexpected form"))
          (let ((ps (list p)))
            (and (level-leq (level-instantiate a ps (list *level-zero*))
                            (level-instantiate b ps (list *level-zero*)))
                 (let ((sp (list (mk-succ (mk-param p)))))
                   (level-leq (level-instantiate a ps sp) (level-instantiate b ps sp)))))))))

(defun level-geq-core (l1 l2)
  (cond ((or (eq l1 l2) (level-zero-p l2)) t)
        ((level-max-p l2) (and (level-geq l1 (level-a l2)) (level-geq l1 (level-b l2))))
        ((and (level-max-p l1) (or (level-geq (level-a l1) l2) (level-geq (level-b l1) l2))) t)
        ((level-imax-p l2) (and (level-geq l1 (level-a l2)) (level-geq l1 (level-b l2))))
        ((level-imax-p l1) (level-geq (level-b l1) l2))
        (t (multiple-value-bind (b1 k1) (level-to-offset l1)
             (multiple-value-bind (b2 k2) (level-to-offset l2)
               (cond ((or (eq b1 b2) (level-zero-p b1)) (>= k1 k2))
                     ((and (= k1 k2) (> k1 0)) (level-geq b1 b2))
                     (t nil)))))))

(defun level-geq (l1 l2)
  (or (level-geq-core (level-normalize l1) (level-normalize l2))
      (level-leq l2 l1)))

(defun levels-equiv (ls1 ls2)
  (loop (cond ((null ls1) (return (null ls2)))
              ((null ls2) (return nil))
              ((not (level-equiv (pop ls1) (pop ls2))) (return nil)))))

(defun level-instantiate (l params vals)
  "Substitute param names PARAMS (list of names) by VALS (list of levels)."
  (if (not (level-has-param l))
      l
      (case (level-kind l)
        (1 (mk-succ (level-instantiate (level-a l) params vals)))
        (2 (mk-max (level-instantiate (level-a l) params vals)
                   (level-instantiate (level-b l) params vals)))
        (3 (mk-imax (level-instantiate (level-a l) params vals)
                    (level-instantiate (level-b l) params vals)))
        (4 (loop for p in params for v in vals
                 when (eq p (level-a l)) return v
                 finally (return l)))
        (t l))))

(defun level-params-ok-p (l params)
  "All params occurring in l are members of PARAMS."
  (or (not (level-has-param l))
      (case (level-kind l)
        (1 (level-params-ok-p (level-a l) params))
        ((2 3) (and (level-params-ok-p (level-a l) params) (level-params-ok-p (level-b l) params)))
        (4 (member (level-a l) params :test #'eq))
        (t t))))

(defun level-to-string (l)
  (multiple-value-bind (b k) (level-to-offset l)
    (let ((base (case (level-kind b)
                  (0 (return-from level-to-string (format nil "~D" k)))
                  (4 (name-to-string (level-a b)))
                  (2 (format nil "(max ~A ~A)" (level-to-string (level-a b)) (level-to-string (level-b b))))
                  (3 (format nil "(imax ~A ~A)" (level-to-string (level-a b)) (level-to-string (level-b b)))))))
      (if (zerop k) base (format nil "~A+~D" base k)))))

(defmethod print-object ((l level) s) (write-string (level-to-string l) s))
