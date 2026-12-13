;;;; alien (ILEAN) — a Lean 4 kernel checker for olean-export NDJSON.
;;;;
;;;; In a REPL: (asdf:load-system :alien), then (alien:check "file.ndjson").
;;;;
;;;; Build the standalone executable (build/alien) with `make build`, which
;;;; compiles the system in one SBCL process and then runs
;;;;   sbcl --dynamic-space-size 16GB --control-stack-size 64MB \
;;;;        --non-interactive --eval '(require :asdf)' \
;;;;        --eval '(asdf:load-asd (truename "alien.asd"))' \
;;;;        --eval '(asdf:make :alien)'
;;;; in a fresh one.  The runtime options of the building SBCL are saved into
;;;; the executable.
;;;; Then (asdf:test-system :alien) runs the golden-verdict fixtures.

(register-system-packages "alien/src/cli/main" '(:lean))
(register-system-packages "sb-sprof" '(:sb-sprof))
(register-system-packages "sb-posix" '(:sb-posix))

(defsystem "alien"
  :class :package-inferred-system
  :description "Lean 4 kernel type checker for olean-export NDJSON"
  :version "0.1.0"
  :depends-on ("alien/src/cli/main")
  :build-operation "program-op"
  :build-pathname "build/alien"
  :entry-point "alien/src/cli/main:toplevel"
  :in-order-to ((test-op (load-op "alien/tests/fixtures")))
  :perform (test-op (o c)
             (unless (uiop:symbol-call :alien/tests/fixtures :run-fixtures)
               (error "alien fixture tests failed"))))
