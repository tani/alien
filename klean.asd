;;;; klean — a Lean 4 kernel checker for olean-export NDJSON.
;;;;
;;;; Build the standalone executable (build/klean) with:
;;;;   sbcl --dynamic-space-size 64GB --control-stack-size 1GB \
;;;;        --non-interactive --eval '(require :asdf)' \
;;;;        --eval '(asdf:load-asd (truename "klean.asd"))' \
;;;;        --eval '(asdf:make :klean)'
;;;; The runtime options of the building SBCL are saved into the executable.
;;;; Then (asdf:test-system :klean) runs the golden-verdict fixtures.

(defsystem "klean"
  :description "Lean 4 kernel type checker for olean-export NDJSON"
  :version "0.1.0"
  :depends-on ("sb-sprof")
  :pathname "src"
  :serial t
  :components ((:file "package")
               (:file "name")
               (:file "level")
               (:file "expr")
               (:file "env")
               (:file "ndjson")
               (:file "tc")
               (:file "inductive")
               (:file "check")
               (:file "profile")
               (:file "main"))
  :build-operation "program-op"
  :build-pathname "../build/klean"
  :entry-point "klean:toplevel"
  :in-order-to ((test-op (test-op "klean/tests"))))

(defsystem "klean/tests"
  :description "Golden-verdict tests for the klean executable"
  :pathname "tests"
  :components ((:file "fixtures"))
  :perform (test-op (o c)
             (unless (uiop:symbol-call '#:klean/tests '#:run-fixtures)
               (error "klean fixture tests failed"))))
