;;; Entry points shared by the mutually recursive NbE passes.
;;; Each function is defined in the pass that implements it.

(defpackage #:alien/src/nbe/package
  (:use #:common-lisp)
  (:export #:def-eq #:derive #:derive-check #:fire #:infer #:is-prop #:vtype))

(in-package #:alien/src/nbe/package)
