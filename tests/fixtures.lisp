;;;; Golden-verdict tests: run build/clean on nano-lean's top-level fixtures and
;;;; compare the exit status with the "reference:" line of each .verdict file.
;;;; Run with (asdf:test-system :clean) after (asdf:make :clean).

(defpackage #:clean/tests/fixtures
  (:use #:common-lisp)
  (:export #:run-fixtures))

(in-package #:clean/tests/fixtures)

(defun fixture-dir ()
  "The directory containing nano-lean's reference fixtures."
  (asdf:system-relative-pathname "clean" "reference/nano-lean/tests/fixtures/"))

(defun executable ()
  "build/clean, or the executable that CLEAN_BIN names."
  (let ((bin (uiop:getenv "CLEAN_BIN")))
    (if (and bin (plusp (length bin)))
        (uiop:parse-native-namestring bin)
        (asdf:system-relative-pathname "clean" "build/clean"))))

(defun expected-verdict (verdict-file)
  "The reference checker's verdict, from a line such as \"reference: rejected: ...\"."
  (with-open-file (s verdict-file)
    (loop for line = (read-line s nil) while line
      do (cond
           ((uiop:string-prefix-p "reference: accepted" line) (return :accepted))
           ((uiop:string-prefix-p "reference: rejected" line) (return :rejected))
           ((uiop:string-prefix-p "reference: " line) (return :unsupported))))))

(defun actual-verdict (input)
  "Exit status 0 = accepted, 1 = rejected, 3 = rejected at import."
  (let ((args (list (uiop:native-namestring (executable)) (uiop:native-namestring input))))
    (multiple-value-bind (out err code)
        (uiop:run-program args :ignore-error-status t :output nil :error-output :string)
      (declare (ignore out))
      (values (case code (0 :accepted) ((1 3) :rejected) (t :error)) err))))

(defun verdict-files (dir supplied-dir-p)
  "Find reference verdicts and, for the default runs, the local fixtures."
  (let ((primary (directory (merge-pathnames "*.verdict" dir))))
    (if supplied-dir-p
        primary
        (let ((own-dir (asdf:system-relative-pathname "clean" "tests/fixtures/")))
          (append primary (directory (merge-pathnames "*.verdict" own-dir)))))))

(defun check-fixture (input verdict verbose)
  "Report any discrepancy between INPUT's actual and expected verdicts."
  (let ((expected (expected-verdict verdict)))
    (multiple-value-bind (actual err) (actual-verdict input)
      (let ((ok (eq expected actual)))
        (when (or verbose (not ok))
          (format t "~:[FAIL~;PASS~] ~A: expected ~(~A~), got ~(~A~)~%"
            ok (pathname-name input) expected actual))
        (unless ok (format t "~&~A~%" err))
        ok))))

(defun run-fixtures (&key (dir (fixture-dir) supplied-dir-p) (verbose t))
  "Return T when every fixture under DIR gets the reference verdict."
  (unless (probe-file (executable))
    (error "~A not found; build it first with (asdf:make :clean)" (executable)))
  (let ((pass 0) (fail 0))
    (dolist (verdict (verdict-files dir supplied-dir-p))
      (let ((input (make-pathname :type "ndjson" :defaults verdict)))
        (when (probe-file input)
          (if (check-fixture input verdict verbose) (incf pass) (incf fail)))))
    (format t "~D/~D fixtures matched~%" pass (+ pass fail))
    (zerop fail)))
