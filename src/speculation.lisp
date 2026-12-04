(in-package #:clean)
(declaim (optimize (speed 3)
                   (safety 0)
                   (debug 0)
                   (space 0)
                   (compilation-speed 0))) ; see package.lisp

;;; Speculation statistics (experiment).
;;;
;;; A trial runs a cheap but incomplete test before the complete path:
;;; comparing arguments before unfolding, inferring a type for proof
;;; irrelevance, and so on.  When CLEAN_SPECLOG names a file, CHECK-FILE
;;; records, for every trial point, head constant and nesting (outermost or
;;; inside another trial), the trials, the successes, the exhausted budgets,
;;; and the time and IS-DEF-EQ-CORE calls spent in successful and in failed
;;; trials, and writes them to that file as NDJSON.  The table is a
;;; preallocated fixnum array, so recording allocates nothing, even inside a
;;; worker arena.  Checking runs on one thread while recording.

(defconstant +spec-fields+ 8) ; key tries wins exhausted win-ns loss-ns win-calls loss-calls
(defconstant +spec-slots+ (ash 1 21))

(defvar *spec-table* nil)
(defvar *spec-calls* 0 "IS-DEF-EQ-CORE calls so far, while recording.")
(defvar *spec-depth* 0 "Number of enclosing trials.")
(defvar *spec-exhausted* nil "Set when the current trial ran out of fuel.")
(defvar *spec-dropped* 0 "Trials not recorded because the table was full.")
(defvar *spec-retries* 0 "Declarations checked again on the heap; their first attempt is counted too.")
(declaim (type (or null (simple-array fixnum (*))) *spec-table*)
         (fixnum *spec-calls* *spec-depth* *spec-dropped* *spec-retries*)
         (sb-ext:always-bound *spec-table* *spec-calls* *spec-depth* *spec-exhausted* *spec-dropped*
                              *spec-retries*))

(eval-when (:compile-toplevel :load-toplevel :execute)
  (defparameter *spec-points*
    #(:same-delta :past-head :equal-height :stuck :nat-op :domain :irrelevance :bool-true)))

(declaim (inline clock-ns))
(defun clock-ns ()
  ;; Under (space 0), SBCL 2.6.4 compiles the WITH-ALIEN in CLOCK-GETTIME to
  ;; full calls of SLOT and ALIEN-FUNCALL, which allocate about 4 kB a call.
  (declare (optimize (space 1)))
  (multiple-value-bind (s ns) (sb-unix:clock-gettime sb-unix:clock-monotonic)
    (the fixnum (+ (* (the fixnum s) 1000000000) (the fixnum ns)))))

(defun make-spec-table ()
  (make-array (* +spec-slots+ +spec-fields+) :element-type 'fixnum :initial-element -1))

(defun spec-record (point id outcome ns calls)
  "Count a trial.  OUTCOME is 0 (success), 1 (failure) or 2 (out of fuel)."
  (declare (fixnum point id outcome ns calls))
  (let* ((tab *spec-table*)
         (key (logior (ash id 5) (if (> *spec-depth* 0) 16 0) point))
         (mask (1- +spec-slots+))
         (i (logand (mix key 7) mask)))
    (declare (type (simple-array fixnum (*)) tab) (fixnum key mask i))
    (dotimes (probe 64 (progn (incf *spec-dropped*) (return-from spec-record nil)))
      (let* ((base (* i +spec-fields+)) (k (aref tab base)))
        (declare (fixnum base k))
        (cond ((= k key) (return))
              ((= k -1) (setf (aref tab base) key)
               (loop for j from 1 below +spec-fields+ do (setf (aref tab (+ base j)) 0))
               (return))))
      (setf i (logand (1+ i) mask)))
    (let ((base (* i +spec-fields+)))
      (declare (fixnum base))
      (incf (aref tab (+ base 1)))
      (if (= outcome 0)
          (progn (incf (aref tab (+ base 2)))
                 (incf (aref tab (+ base 4)) ns)
                 (incf (aref tab (+ base 6)) calls))
          (progn (when (= outcome 2) (incf (aref tab (+ base 3))))
                 (incf (aref tab (+ base 5)) ns)
                 (incf (aref tab (+ base 7)) calls))))))

(defun call-with-trial (point name fn)
  (declare (fixnum point) (function fn))
  (let ((t0 (clock-ns)) (c0 *spec-calls*) (outcome 2))
    (declare (fixnum t0 c0 outcome))
    (unwind-protect
         (let ((r (let ((*spec-depth* (1+ *spec-depth*)) (*spec-exhausted* nil))
                    (let ((r (funcall fn)))
                      (setf outcome (cond (*spec-exhausted* 2) (r 0) (t 1)))
                      r))))
           r)
      ;; A throw out of FN (another trial's budget ran out) leaves OUTCOME 2.
      (spec-record point (if name (name-id name) 0) outcome
                   (- (clock-ns) t0) (- *spec-calls* c0)))))

(defmacro with-trial ((point name) &body body)
  "Evaluate BODY, a trial whose true value means success; record it when
statistics are on."
  (let ((p (position point *spec-points*)))
    (assert p () "unknown trial point ~S" point)
    `(if *spec-table*
         (flet ((trial () ,@body))
           (declare (dynamic-extent #'trial))
           (call-with-trial ,p ,name #'trial))
         (progn ,@body))))

(defmacro note-exhausted-trial ()
  "Inside a trial's own fuel binding: note that the fuel ran out."
  `(when (and *spec-table* *argument-probe-fuel* (minusp (the fixnum *argument-probe-fuel*)))
     (setf *spec-exhausted* t)))

(defun head-name (e)
  "The name of the constant at the head of E, or NIL."
  (let ((f (get-app-fn e))) (and (const-p f) (const-name f))))

;;; Output

(defun json-string (s out)
  (write-char #\" out)
  (loop for c across (the string s)
        do (case c
             (#\" (write-string "\\\"" out))
             (#\\ (write-string "\\\\" out))
             (t (if (< (char-code c) 32)
                    (format out "\\u~4,'0X" (char-code c))
                    (write-char c out)))))
  (write-char #\" out))

(defun pi-arity (ty)
  (let ((n 0))
    (declare (fixnum n))
    (loop while (pi-p ty) do (setf ty (binder-body ty)) (incf n))
    n))

(defun write-spec-log (path check-ns declarations)
  "Write the trial table to PATH: one summary line, then one line per
trial point, head constant and nesting."
  (generic-arithmetic
   (let ((names (make-array (1+ *name-counter*) :initial-element nil))
         (tab *spec-table*))
     (loop for n across *name-table* when n do (setf (svref names (name-id n)) n))
     (with-open-file (out path :direction :output :if-exists :supersede :external-format :utf-8)
       (format out "{\"summary\":true,\"check_ns\":~D,\"calls\":~D,\"declarations\":~D,\"dropped\":~D,\"retries\":~D}~%"
               check-ns *spec-calls* declarations *spec-dropped* *spec-retries*)
       (dotimes (i +spec-slots+)
         (let* ((base (* i +spec-fields+)) (key (aref tab base)))
           (unless (= key -1)
             (let* ((id (ash key -5)) (n (and (> id 0) (< id (length names)) (svref names id)))
                    (c (and n (name-decl n))))
               (format out "{\"point\":\"~(~A~)\",\"nested\":~:[false~;true~],\"head\":"
                       (svref *spec-points* (logand key 15)) (logbitp 4 key))
               (if n (json-string (name-to-string n) out) (write-string "null" out))
               (format out ",\"kind\":~:[null~;\"~:*~(~A~)\"~],\"hints\":~A,\"arity\":~:[null~;~:*~D~]"
                       (and c (cinfo-kind c))
                       (let ((h (and c (cinfo-hints c))))
                         (cond ((integerp h) h) (h (format nil "\"~(~A~)\"" h)) (t "null")))
                       (and c (pi-arity (cinfo-type c))))
               (format out ",\"tries\":~D,\"wins\":~D,\"exhausted\":~D,\"win_ns\":~D,\"loss_ns\":~D,\"win_calls\":~D,\"loss_calls\":~D}~%"
                       (aref tab (+ base 1)) (aref tab (+ base 2)) (aref tab (+ base 3))
                       (aref tab (+ base 4)) (aref tab (+ base 5))
                       (aref tab (+ base 6)) (aref tab (+ base 7)))))))))))
