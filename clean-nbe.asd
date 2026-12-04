;;;; clean-nbe — the value-based (NbE) kernel for clean.
;;;;
;;;; Build build/clean-nbe with `make build-nbe`.  It takes the same
;;;; arguments as build/clean and always checks on one thread.

(defsystem "clean-nbe"
  :description "Value-based (normalization by evaluation) Lean 4 kernel for clean"
  :version "0.1.0"
  :depends-on ("clean")
  :pathname "src/nbe"
  :serial t
  :components ((:file "package")
               (:file "value")
               (:file "eval")
               (:file "whnf")
               (:file "conv")
               (:file "infer")
               (:file "derive")
               (:file "decl"))
  :build-operation "program-op"
  :build-pathname "../../build/clean-nbe"
  :entry-point "clean-nbe:toplevel")
