(in-package #:klean)

;;; sb-sprof integration (statistical profiler).

(defun call-with-profiling (thunk out mode)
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
