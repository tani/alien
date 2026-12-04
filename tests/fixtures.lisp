;;;; Golden-verdict tests: run build/clean on nano-lean's top-level fixtures and
;;;; compare the exit status with the "reference:" line of each .verdict file.
;;;; Run with (asdf:test-system :clean) after (asdf:make :clean).

(defpackage #:clean/tests
  (:use #:common-lisp)
  (:export #:run-fixtures))

(in-package #:clean/tests)

(defun fixture-dir ()
  (asdf:system-relative-pathname "clean" "reference/nano-lean/tests/fixtures/"))

(defun executable ()
  "build/clean, or the executable that CLEAN_BIN names (such as build/clean-nbe)."
  (let ((bin (uiop:getenv "CLEAN_BIN")))
    (if (and bin (plusp (length bin)))
        (uiop:parse-native-namestring bin)
        (asdf:system-relative-pathname "clean" "build/clean"))))

(defun expected-verdict (verdict-file)
  "The reference checker's verdict, from a line such as \"reference: rejected: ...\"."
  (with-open-file (s verdict-file)
    (loop for line = (read-line s nil) while line
          do (cond ((uiop:string-prefix-p "reference: accepted" line) (return :accepted))
                   ((uiop:string-prefix-p "reference: rejected" line) (return :rejected))
                   ((uiop:string-prefix-p "reference: " line) (return :unsupported))))))

(defun actual-verdict (input)
  "Exit status 0 = accepted, 1 = a declaration was rejected, 3 = the input was rejected at import."
  (multiple-value-bind (out err code)
      (uiop:run-program (list (uiop:native-namestring (executable)) (uiop:native-namestring input))
                        :ignore-error-status t :output nil :error-output :string)
    (declare (ignore out))
    (values (case code (0 :accepted) ((1 3) :rejected) (t :error)) err)))

(defun run-fixtures (&key (dir (fixture-dir) supplied-dir-p) (verbose t))
  "Return T when every fixture under DIR gets the reference verdict."
  (unless (probe-file (executable))
    (error "~A not found; build it first with (asdf:make :clean)" (executable)))
  (let ((pass 0) (fail 0))
    (dolist (verdict (append (directory (merge-pathnames "*.verdict" dir))
                             (unless supplied-dir-p
                               (directory (merge-pathnames "*.verdict"
                                                           (asdf:system-relative-pathname "clean" "tests/fixtures/"))))))
      (let ((input (make-pathname :type "ndjson" :defaults verdict)))
        (when (probe-file input)
          (let ((expected (expected-verdict verdict)))
            (multiple-value-bind (actual err) (actual-verdict input)
              (let ((ok (eq expected actual)))
                (if ok (incf pass) (incf fail))
                (when (or verbose (not ok))
                  (format t "~:[FAIL~;PASS~] ~A: expected ~(~A~), got ~(~A~)~%"
                          ok (pathname-name input) expected actual))
                (unless ok (format t "~&~A~%" err))))))))
    (format t "~D/~D fixtures matched~%" pass (+ pass fail))
    (zerop fail)))
