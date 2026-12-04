;;;; clean (CL-Lean) — a Lean 4 kernel checker for olean-export NDJSON.
;;;;
;;;; In a REPL: (asdf:load-system :clean), then (lean:check "file.ndjson").
;;;;
;;;; Build the standalone executable (build/clean) with `make build`, which
;;;; compiles the system in one SBCL process and then runs
;;;;   sbcl --dynamic-space-size 16GB --control-stack-size 64MB \
;;;;        --non-interactive --eval '(require :asdf)' \
;;;;        --eval '(asdf:load-asd (truename "clean.asd"))' \
;;;;        --eval '(asdf:make :clean)'
;;;; in a fresh one.  The runtime options of the building SBCL are saved into
;;;; the executable.
;;;; Then (asdf:test-system :clean) runs the golden-verdict fixtures.

(defsystem "clean"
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
               (:file "speculation")
               (:file "tc")
               (:file "inductive")
               (:file "check")
               (:file "profile")
               (:file "main"))
  :build-operation "program-op"
  :build-pathname "../build/clean"
  :entry-point "clean::toplevel"
  :in-order-to ((test-op (test-op "clean/tests"))))

(defsystem "clean/tests"
  :description "Golden-verdict tests for the clean executable"
  :pathname "tests"
  :components ((:file "fixtures"))
  :perform (test-op (o c)
             (unless (uiop:symbol-call '#:clean/tests '#:run-fixtures)
               (error "clean fixture tests failed"))))
