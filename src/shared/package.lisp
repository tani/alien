;;;; clean (CL-Lean) — a Lean 4 kernel checker for olean-export NDJSON, in Common Lisp.
;;;;
;;;; The entry point is (lean:check "file.ndjson") in a REPL; the executable
;;;; build/clean runs the same checker from the command line (src/cli/main.lisp).

(defpackage #:clean/src/shared/package
  (:use #:common-lisp)
  (:export #:*import-arena* #:fx+ #:generic-arithmetic #:invalid-declaration #:kernel-error #:kernel-error-message
    #:kfail #:mix #:nat= #:reject-declaration #:unsupported-export))

(in-package #:clean/src/shared/package)

(defvar *import-arena* nil)

;;; Compilation policy.  COMPILE-FILE and LOAD bind the policy for each file,
;;; so a DECLAIM here would not reach the other files: each file starts with
;;; its own (speed 3) (safety 0) (debug 0).  Inputs are validated explicitly
;;; (KFAIL); safety 0 drops the implicit type and bounds checks, which cut the
;;; instructions of a Std check by 8.5% and its cycles by 4%.
(declaim (optimize (speed 3) (safety 0) (debug 0)
          (space 0) (compilation-speed 0)))

(define-condition kernel-error (error)
  ((message :initarg :message :reader kernel-error-message))
  (:report (lambda (c s) (write-string (kernel-error-message c) s))))

(define-condition unsupported-export (kernel-error) ()
  (:documentation "An export whose well-formed format this checker declines to support."))

(define-condition invalid-declaration (kernel-error) ())

(defun reject-declaration (fmt &rest args)
  "Reject a declaration with a message formatted from FMT and ARGS."
  (error 'invalid-declaration :message (apply #'format nil fmt args)))

(declaim (ftype (function (t &rest t) nil) kfail)) ; never returns
(defun kfail (fmt &rest args)
  "Signal a kernel error with a message formatted from FMT and ARGS."
  (error 'kernel-error :message (apply #'format nil fmt args)))

(declaim (inline mix))
(defun mix (a b)
  "Mix two non-negative fixnums into a hash: a multiply-add and two
xorshift-multiply rounds."
  (declare (type (and fixnum unsigned-byte) a b) (optimize (speed 3) (safety 0)))
  (let* ((h (logand (+ (* a #x9E3779B97F4A7C15) b) #xFFFFFFFFFFFFFFFF))
         (h (logxor h (ash h -32)))
         (h (logand (* h #xD6E8FEB86659FD93) #xFFFFFFFFFFFFFFFF))
         (h (logxor h (ash h -29))))
    (declare (type (unsigned-byte 64) h))
    (logand h most-positive-fixnum)))

(defmacro generic-arithmetic (&body body)
  "BODY on purpose does generic arithmetic (natural number literals, which may
be bignums, or cold diagnostic code), so the compiler's efficiency notes
about it are muffled."
  `(locally (declare (sb-ext:muffle-conditions sb-ext:compiler-note)) ,@body))

(declaim (inline nat=))
(defun nat= (a b)
  "= on integers, open-coded for fixnums."
  (declare (integer a b))
  (if (and (typep a 'fixnum) (typep b 'fixnum))
      (= a b)
      (generic-arithmetic (= a b))))

(defmacro fx+ (&rest args)
  "+ on fixnums whose sum is known to be a fixnum (counts and indices)."
  (if (null args)
      0
      (let ((r `(the fixnum ,(first args))))
        (dolist (a (rest args) r)
          (setf r `(the fixnum (+ ,r (the fixnum ,a))))))))

(defmacro while (test &body body)
  "Evaluate BODY repeatedly while TEST is true."
  `(loop (unless ,test (return)) ,@body))
