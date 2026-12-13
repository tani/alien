(defpackage #:alien/src/cli/build
  (:use #:common-lisp)
  (:import-from #:sb-posix #:mkdtemp #:rmdir)
  (:export #:build-project))

(in-package #:alien/src/cli/build)

;; Read at system load so ASDF's saved executable is self-contained.
(defparameter *driver*
  (uiop:read-file-string (asdf:system-relative-pathname :alien "src/cli/Build.lean")))

(defun run-tool (argv)
  "Run an argument vector in the caller's workspace and return the child exit status."
  (nth-value 2 (uiop:run-program argv :input :interactive :output :interactive
                :error-output :interactive :ignore-error-status t)))

(defun build-help ()
  "Explain the extra check and use the installed Lake's target syntax."
  (format t "usage: alien build [LAKE OPTIONS] [TARGET ...]~%~
    Build with Lean 4.36.0 and check the exported declarations with Alien.~%~%")
  (finish-output)
  (run-tool '("lake" "help" "build")))

(defun lake-library ()
  "Locate Lake in the toolchain selected for this working directory."
  (let* ((path (uiop:run-program '("lean" "--print-libdir") :output '(:string :stripped t)
                :error-output :interactive))
         (dir (uiop:ensure-directory-pathname (uiop:parse-native-namestring path)))
         (lib (merge-pathnames #+darwin "libLake_shared.dylib" #-darwin "libLake_shared.so" dir)))
    (unless (probe-file lib)
      (error "alien build requires Lean 4.36.0 with the Lake shared library at ~A" lib))
    (uiop:native-namestring lib)))

(defun check-exports (dir check)
  "Check each independent environment, including on cache hits. Require a completed export."
  (let ((files (uiop:directory-files dir "*.ndjson")))
    (unless files (error "Lean produced no exports"))
    (dolist (file files 0)
      (with-open-file (in file :element-type '(unsigned-byte 8))
        (when (zerop (file-length in)) (error "Lean produced an empty export")))
      (unless (funcall check file) (return 1)))))

(defun build-and-check (args dir check)
  "Run the Lake driver before handing its exports to the existing kernel."
  (let ((driver (merge-pathnames "AlienBuild.lean" dir)))
    (with-open-file (out driver :direction :output :external-format :utf-8)
      (write-string *driver* out))
    (let* ((cmd (list "lean" (concatenate 'string "--load-dynlib=" (lake-library)) "--run"
                (uiop:native-namestring driver) (uiop:native-namestring dir)))
           (status (run-tool (append cmd args))))
      (if (zerop status) (check-exports dir check) status))))

(defun build-project (args check)
  "Build selected Lake targets, keeping the driver and exports private to this invocation."
  (when (or (member "-h" args :test #'equal) (member "--help" args :test #'equal))
    (return-from build-project (build-help)))
  (let* ((template (merge-pathnames "alien-build-XXXXXX" (uiop:temporary-directory)))
         (path (mkdtemp (uiop:native-namestring template)))
         (dir (uiop:ensure-directory-pathname (uiop:parse-native-namestring path))))
    (unwind-protect (build-and-check args dir check)
      (mapc #'delete-file (uiop:directory-files dir))
      (rmdir path))))
