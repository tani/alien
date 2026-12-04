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

(defsystem "clean/shared/kernel"
  :description "Shared kernel utilities and inductive/quotient checking"
  :pathname "src"
  :serial t
  :components ((:module "shared"
                :serial t
                :components ((:file "package")
                             (:file "name")
                             (:file "level")
                             (:file "expr")
                             (:file "env")))
               (:module "inductive"
                :serial t
                :components ((:file "speculation")
                             (:file "tc")
                             (:file "inductive")
                             (:file "check")))))

(register-system-packages "clean/shared/kernel" '(:clean :lean))

;; The kernel packages each contain mutually recursive implementation files.
(defsystem "clean/nbe/kernel"
  :description "Normalization by evaluation for ordinary Lean declarations"
  :pathname "src/nbe"
  :depends-on ("clean/shared/kernel")
  :serial t
  :components ((:file "package")
               (:file "value")
               (:file "eval")
               (:file "whnf")
               (:file "conv")
               (:file "infer")
               (:file "derive")
               (:file "decl")))

(register-system-packages "clean/nbe/kernel" '(:clean-nbe))
(register-system-packages "sb-sprof" '(:sb-sprof))

(defsystem "clean"
  :class :package-inferred-system
  :description "Lean 4 kernel type checker for olean-export NDJSON"
  :version "0.1.0"
  :depends-on ("clean/src/cli/main")
  :build-operation "program-op"
  :build-pathname "build/clean"
  :entry-point "clean/src/cli/main:toplevel"
  :in-order-to ((test-op (load-op "clean/tests/fixtures")))
  :perform (test-op (o c)
             (unless (uiop:symbol-call :clean/tests/fixtures :run-fixtures)
               (error "clean fixture tests failed"))))
