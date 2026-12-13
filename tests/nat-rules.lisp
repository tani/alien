;;; From the repository root, run sbcl --script tests/nat-rules.lisp EXPORT...
;;; Print the verdict and the enabled shortcuts separately. Failed exports are diagnostic only.
(require :asdf)
(asdf:load-asd (truename "alien.asd"))
(asdf:load-system :alien)

(defpackage #:alien/tests/nat-rules
  (:use #:common-lisp)
  (:import-from #:alien/src/shared/name #:*n-nat* #:mk-name)
  (:import-from #:alien/src/shared/env #:find-const #:cinfo-native-nat-op)
  (:import-from #:alien/src/nbe/value #:nbe-release))
(in-package #:alien/tests/nat-rules)

(defun enabled-rules ()
  "List the six target operations for which the checker installed literal reduction."
  (loop for suffix in '("div" "mod" "gcd" "land" "lor" "xor")
    for c = (find-const (mk-name *n-nat* suffix))
    when (and c (cinfo-native-nat-op c)) collect suffix))

(defun inspect-export (path)
  "Typecheck all declarations and report the result before releasing the environment."
  (alien/src/cli/main::reset-state)
  (unwind-protect
      (multiple-value-bind (bad ok) (alien/src/cli/main::check-file path :progress nil)
        (let ((rules (enabled-rules)))
          (format t "~&RESULT ~A ~D ~D ~D ~{~A~^,~}~%" (file-namestring path) ok bad (length rules) rules)
          (finish-output)
          (and (zerop bad) (= 6 (length rules)))))
    (nbe-release)))

(unless (every #'identity (mapcar #'inspect-export (uiop:command-line-arguments)))
  (sb-ext:exit :code 1))
