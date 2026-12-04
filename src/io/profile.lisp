(defpackage #:clean/src/io/profile
  (:use #:common-lisp)
  (:import-from #:clean
                #:generic-arithmetic)
  (:import-from #:sb-sprof)
  (:export #:call-with-profiling #:write-perf-map))

(in-package #:clean/src/io/profile)
(declaim (optimize (speed 3)
                   (safety 0)
                   (debug 0)
                   (space 0)
                   (compilation-speed 0))) ; see package.lisp

;;; sb-sprof integration (statistical profiler).

(defun call-with-profiling (thunk out mode)
  (declare (function thunk))
  (sb-sprof:with-profiling (:max-samples 400000
                            :mode mode
                            :sample-interval 0.002
                            :report nil)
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

(defun write-perf-map ()
  (with-open-file (s (format nil "/tmp/perf-~D.map" (sb-unix:unix-getpid))
                     :direction :output :if-exists :supersede)
    (sb-vm:map-allocated-objects
     (lambda (obj type size)
       (declare (ignore size) (fixnum type))
       (when (= type sb-vm:code-header-widetag)
         (loop for i of-type fixnum below (the fixnum (sb-kernel:code-n-entries obj))
               for f = (sb-kernel:%code-entry-point obj i)
               for next = (if (< (1+ i) (the fixnum (sb-kernel:code-n-entries obj)))
                              (sb-kernel:%code-entry-point obj (1+ i))
                              nil)
               for start = (sb-vm:simple-fun-entry-sap f)
               for end of-type sb-ext:word
                 = (if next
                             (sb-sys:sap-int (sb-vm:simple-fun-entry-sap next))
                             (logand sb-ext:most-positive-word
                                     (+ (sb-sys:sap-int (sb-kernel:code-instructions obj))
                                        (the fixnum (sb-kernel:%code-text-size obj)))))
               do (generic-arithmetic   ; printing boxes the addresses
                    (format s "~X ~X ~A~%" (sb-sys:sap-int start)
                            (max 1 (logand sb-ext:most-positive-word (- end (sb-sys:sap-int start))))
                            (substitute #\_ #\Space (let ((*package* (find-package :keyword))) (prin1-to-string (sb-kernel:%simple-fun-name f)))))))))
     :all)))
