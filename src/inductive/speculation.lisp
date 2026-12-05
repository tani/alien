(defpackage #:clean/src/inductive/speculation
  (:use #:common-lisp)
  (:import-from #:clean/src/shared/package #:fx+ #:mix)
  (:import-from #:clean/src/shared/name #:*name-counter* #:*name-table* #:name #:name-decl #:name-id
    #:name-to-string)
  (:import-from #:clean/src/shared/expr #:binder-body #:const-name #:const-p #:get-app-fn #:pi-p)
  (:import-from #:clean/src/shared/env #:cinfo-hints #:cinfo-kind #:cinfo-type)
  (:export #:*argument-probe-fuel* #:*spec-calls* #:*spec-dropped* #:*spec-table* #:head-name #:make-spec-table
    #:note-exhausted-trial #:with-trial #:write-spec-log))

(in-package #:clean/src/inductive/speculation)
(declaim (optimize (speed 3) (safety 0) (debug 0)
          (space 0) (compilation-speed 0)))

;;; Speculation statistics (experiment).
;;;
;;; A trial runs a cheap but incomplete test before the complete path:
;;; comparing arguments before unfolding, inferring a type for proof
;;; irrelevance, and so on.  When CLEAN_SPECLOG names a file, CHECK-FILE
;;; records, for every trial point, head constant and nesting (outermost or
;;; inside another trial), the trials, the successes, the exhausted budgets,
;;; and the time and IS-DEF-EQ-CORE calls spent in successful and in failed
;;; trials, and writes them to that file as NDJSON.  The table is a
;;; preallocated fixnum array, so recording allocates nothing.  Checking runs
;;; on one thread while recording.

(defconstant +spec-fields+ 8) ; key tries wins exhausted win-ns loss-ns win-calls loss-calls
(defconstant +spec-slots+ (ash 1 21))

(defvar *argument-probe-fuel* nil)
(declaim (type (or null fixnum) *argument-probe-fuel*) (sb-ext:always-bound *argument-probe-fuel*))

(defvar *spec-table* nil)
(defvar *spec-calls* 0 "IS-DEF-EQ-CORE calls so far, while recording.")
(defvar *spec-depth* 0 "Number of enclosing trials.")
(defvar *spec-exhausted* nil "Set when the current trial ran out of fuel.")
(defvar *spec-dropped* 0 "Trials not recorded because the table was full.")
(declaim (type (or null (simple-array fixnum (*))) *spec-table*)
         (fixnum *spec-calls* *spec-depth* *spec-dropped*)
         (sb-ext:always-bound *spec-table* *spec-calls* *spec-depth* *spec-exhausted* *spec-dropped*))

(eval-when (:compile-toplevel :load-toplevel :execute)
  (defparameter *spec-points*
    #(:same-delta :past-head :equal-height :stuck :nat-op :domain :irrelevance :bool-true)))
(declaim (type (simple-vector 8) *spec-points*))

(defun clock-ns ()
  "Read the monotonic clock in nanoseconds."
  ;; Under (space 0), SBCL 2.6.4 compiles the WITH-ALIEN in CLOCK-GETTIME to
  ;; full calls of SLOT and ALIEN-FUNCALL, which allocate about 4 kB a call.
  (declare (optimize (space 1)))
  (multiple-value-bind (seconds nanoseconds)
      (sb-unix:clock-gettime sb-unix:clock-monotonic)
    (let ((seconds (the (integer 0 #.(floor most-positive-fixnum 1000000000)) seconds))
          (nanoseconds (the (integer 0 999999999) nanoseconds)))
      (fx+ (the fixnum (* seconds 1000000000)) nanoseconds))))

(defun make-spec-table ()
  "Allocate the empty trial-count table."
  (make-array (* +spec-slots+ +spec-fields+) :element-type 'fixnum :initial-element -1))

(defun spec-counter-base (tab key)
  "Return KEY's row offset, inserting a zeroed row on a miss, or NIL when the probe is exhausted."
  (declare (type (simple-array fixnum (*)) tab) (type (and fixnum unsigned-byte) key))
  (let* ((mask (1- +spec-slots+))
         (i (logand (mix key 7) mask)))
    (declare (fixnum i))
    (dotimes (probe 64 nil)
      (let* ((base (the fixnum (* i +spec-fields+))) (k (aref tab base)))
        (cond
          ((= k key) (return base))
          ((= k -1)
           (setf (aref tab base) key)
           (loop for j of-type fixnum from 1 below +spec-fields+
             do (setf (aref tab (fx+ base j)) 0))
           (return base))))
      (setf i (logand (fx+ 1 i) mask)))))

(defun spec-record-outcome (tab base outcome ns calls)
  "Update the timing and call counters for a successful or failed trial."
  (declare (type (simple-array fixnum (*)) tab) (fixnum base outcome ns calls))
  (cond
    ((= outcome 0)
     (incf (aref tab (fx+ base 2)))
     (incf (aref tab (fx+ base 4)) ns)
     (incf (aref tab (fx+ base 6)) calls))
    (t
     (when (= outcome 2) (incf (aref tab (fx+ base 3))))
     (incf (aref tab (fx+ base 5)) ns)
     (incf (aref tab (fx+ base 7)) calls))))

(defun spec-record (point id outcome ns calls)
  "Count a trial. OUTCOME is 0 (success), 1 (failure) or 2 (out of fuel)."
  (declare (type (integer 0 15) point)
    (type (integer 0 #.(ash most-positive-fixnum -5)) id)
    (fixnum outcome ns calls))
  (let* ((tab (the (simple-array fixnum (*)) *spec-table*))
         (key (logior (the fixnum (ash id 5)) (if (> *spec-depth* 0) 16 0) point))
         (base (spec-counter-base tab key)))
    (unless base
      (incf *spec-dropped*)
      (return-from spec-record nil))
    (incf (aref tab (fx+ base 1)))
    (spec-record-outcome tab base outcome ns calls)))

(defun call-with-trial (point name fn)
  "Run FN and record its outcome, elapsed time, and comparison calls at POINT and NAME."
  (declare (fixnum point) (function fn))
  (let ((t0 (clock-ns)) (c0 *spec-calls*) (outcome 2))
    (declare (fixnum t0 c0 outcome))
    (unwind-protect
        (let ((*spec-depth* (1+ *spec-depth*)) (*spec-exhausted* nil))
          (let ((result (funcall fn)))
            (setf outcome (cond (*spec-exhausted* 2) (result 0) (t 1)))
            result))
      ;; A throw out of FN (another trial's budget ran out) leaves OUTCOME 2.
      (spec-record point (if name (name-id name) 0) outcome
        (the fixnum (- (clock-ns) t0)) (the fixnum (- *spec-calls* c0))))))

(defmacro with-trial ((point name) &body body)
  "Evaluate BODY, a trial whose true value means success; record it when
statistics are on."
  (let ((p (position point (the simple-vector *spec-points*) :test #'eq)))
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
  "Write the simple string S to OUT as one JSON string literal."
  (declare (simple-string s))
  (write-char #\" out)
  (loop for c across (the simple-array s)
    do (case c
         (#\" (write-string "\\\"" out))
         (#\\ (write-string "\\\\" out))
         (t (if (< (char-code c) 32)
                (format out "\\u~4,'0X" (char-code c))
                (write-char c out)))))
  (write-char #\" out))

(defun pi-arity (ty)
  "Count the leading Pi binders of TY."
  (let ((n 0))
    (declare (fixnum n))
    (loop while (pi-p ty) do (setf ty (binder-body ty)) (incf n))
    n))

(defun spec-name-index ()
  "Build the id-to-name index used by the trial report."
  (let ((names (make-array (fx+ 1 *name-counter*) :initial-element nil)))
    (loop for n across *name-table* when n do (setf (svref names (name-id n)) n))
    names))

(defun spec-hint-json (constant)
  "Return a JSON number, string, or null for CONSTANT's definition hint."
  (let ((hint (and constant (cinfo-hints constant))))
    (cond ((integerp hint) hint)
          (hint (format nil "\"~(~A~)\"" hint))
          (t "null"))))

(defun write-spec-header (out key names)
  "Write the trial point and optional declaration metadata for KEY."
  (declare (fixnum key) (simple-vector names))
  (let* ((id (ash key -5))
         (name (and (> id 0) (< id (length names)) (svref names id)))
         (constant (and name (name-decl name))))
    (format out "{\"point\":\"~(~A~)\",\"nested\":~:[false~;true~],\"head\":"
      (svref (the simple-vector *spec-points*) (logand key 15)) (logbitp 4 key))
    (if name (json-string (name-to-string name) out) (write-string "null" out))
    (format out ",\"kind\":~:[null~;\"~:*~(~A~)\"~],\"hints\":~A,\"arity\":~:[null~;~:*~D~]"
      (and constant (cinfo-kind constant)) (spec-hint-json constant)
      (and constant (pi-arity (cinfo-type constant))))))

(defun write-spec-counts (out tab base)
  "Write the seven trial counters in TAB at BASE and finish the JSON row."
  (declare (type (simple-array fixnum (*)) tab) (fixnum base))
  (format out ",\"tries\":~D,\"wins\":~D,\"exhausted\":~D,\"win_ns\":~D,"
    (aref tab (fx+ base 1)) (aref tab (fx+ base 2))
    (aref tab (fx+ base 3)) (aref tab (fx+ base 4)))
  (format out "\"loss_ns\":~D,\"win_calls\":~D,\"loss_calls\":~D}~%"
    (aref tab (fx+ base 5)) (aref tab (fx+ base 6)) (aref tab (fx+ base 7))))

(defun write-spec-log (path check-ns declarations)
  "Write a summary and one row per recorded trial point, head, and nesting status."
  (let ((names (spec-name-index)) (tab (the (simple-array fixnum (*)) *spec-table*)))
    (with-open-file (out path :direction :output :if-exists :supersede :external-format :utf-8)
      (format out "{\"summary\":true,\"check_ns\":~D,\"calls\":~D,\"declarations\":~D,\"dropped\":~D}~%"
        check-ns *spec-calls* declarations *spec-dropped*)
      (loop for base of-type fixnum from 0 below (length tab) by +spec-fields+
            for key of-type fixnum = (aref tab base)
        unless (= key -1)
          do (write-spec-header out key names)
             (write-spec-counts out tab base)))))
