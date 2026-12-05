(defpackage #:clean/src/io/profile
  (:use #:common-lisp)
  (:import-from #:clean/src/shared/package #:generic-arithmetic)
  (:import-from #:sb-sprof)
  (:export #:call-with-profiling #:write-perf-map))

(in-package #:clean/src/io/profile)
(declaim (optimize (speed 3) (safety 0) (debug 0)
          (space 0) (compilation-speed 0)))

;;; sb-sprof integration (statistical profiler).

(defun call-with-profiling (thunk out mode)
  "Profile THUNK in MODE and write flat and call-graph reports to OUT."
  (declare (function thunk))
  (sb-sprof:with-profiling (:max-samples 400000 :mode mode :sample-interval 0.002 :report nil)
    (funcall thunk))
  (with-open-file (s out :direction :output :if-exists :supersede)
    (let ((*standard-output* s))
      (sb-sprof:report :type :flat :max 80)
      (terpri)
      (sb-sprof:report :type :graph :max 40)))
  (format *error-output* "~&profile written to ~A~%" out))

;;; A perf map (/tmp/perf-PID.map) of compiled code, so that `perf record`
;;; and `perf annotate` can name Lisp functions.  Written when CLEAN_PERFMAP
;;; is set; code in the saved core does not move.

(declaim (ftype (function (t fixnum) (values (and fixnum unsigned-byte) &optional)) code-entry-address))
(defun code-entry-address (obj index)
  "The entry address of compiled function INDEX in OBJ."
  (the (and fixnum unsigned-byte)
    (sb-sys:sap-int (sb-vm:simple-fun-entry-sap (sb-kernel:%code-entry-point obj index)))))

(defun code-end-address (obj)
  "The exclusive end address of the instruction area in OBJ."
  (the (and fixnum unsigned-byte)
    (+ (the (and fixnum unsigned-byte) (sb-sys:sap-int (sb-kernel:code-instructions obj)))
       (the fixnum (sb-kernel:%code-text-size obj)))))

(defun perf-entry-name (obj index)
  "Print a function name in the whitespace-free format used by perf maps."
  (let* ((entry (sb-kernel:%code-entry-point obj index))
         (*package* (find-package :keyword)))
    (substitute #\_ #\Space (prin1-to-string (sb-kernel:%simple-fun-name entry)))))

(defun code-entry-end (obj index count)
  "The next entry address after INDEX, or the end of the code object."
  (declare (fixnum index count))
  (if (< (1+ index) count)
      (code-entry-address obj (1+ index))
      (code-end-address obj)))

(defun write-code-entries (obj stream)
  "Write one perf map row per function entry in OBJ."
  (let ((count (the fixnum (sb-kernel:code-n-entries obj))))
    (loop for i of-type fixnum below count
          for start = (code-entry-address obj i)
          for end = (code-entry-end obj i count)
      do (generic-arithmetic
          (format stream "~X ~X ~A~%" start
            (max 1 (logand sb-ext:most-positive-word (- end start)))
            (perf-entry-name obj i))))))

(defun write-perf-map ()
  "Write the current process's compiled function address map for Linux perf."
  (let ((path (format nil "/tmp/perf-~D.map" (sb-unix:unix-getpid))))
    (with-open-file (s path :direction :output :if-exists :supersede)
      (sb-vm:map-allocated-objects
       (lambda (obj type size)
         (declare (ignore size) (fixnum type))
         (when (= type sb-vm:code-header-widetag)
           (write-code-entries obj s)))
       :all))))
