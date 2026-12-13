;;; Inspect a trusted Init export offline. This script does not check declarations.
(require :asdf)
(asdf:load-asd (truename "alien.asd"))
(asdf:load-system :alien)

(defpackage #:alien/tools/primitive-digests
  (:use #:common-lisp)
  (:import-from #:alien/src/shared/env #:cinfo-name)
  (:import-from #:alien/src/shared/name #:name-nat-op #:name-to-string)
  (:import-from #:alien/src/io/ndjson #:load-ndjson)
  (:import-from #:alien/src/inductive/check #:mark-added)
  (:import-from #:alien/src/inductive/primitive #:primitive-digest))

(in-package #:alien/tools/primitive-digests)

(alien/src/cli/main::reset-state)
(dolist (c (load-ndjson (first (uiop:command-line-arguments)) :discard-importer t))
  (let ((name (cinfo-name c)))
    (when (member (name-nat-op name) '(:div :mod :gcd :land :lor :xor))
      (format t "~A ~A~%" (name-to-string name) (primitive-digest c))))
  (mark-added c))
