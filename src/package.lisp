;;;; klean — a Lean 4 kernel checker for olean-export NDJSON, in Common Lisp.

(defpackage #:klean
  (:use #:common-lisp)
  (:shadow #:sort #:pi)
  (:export #:main #:toplevel #:check-file #:load-ndjson #:*env*))

(in-package #:klean)

(declaim (optimize (speed 2) (safety 1) (debug 1)))

(define-condition kernel-error (error)
  ((message :initarg :message :reader kernel-error-message))
  (:report (lambda (c s) (write-string (kernel-error-message c) s))))

(defun kfail (fmt &rest args)
  (error 'kernel-error :message (apply #'format nil fmt args)))

(declaim (inline mix))
(defun mix (a b)
  "64-bit avalanche mix of two non-negative fixnums (splitmix64 finaliser)."
  (declare (type (and fixnum unsigned-byte) a b) (optimize (speed 3) (safety 0)))
  (let* ((h (logand (+ (logand (* a #x9E3779B97F4A7C15) #xFFFFFFFFFFFFFFFF) b) #xFFFFFFFFFFFFFFFF))
         (h (logxor h (ash h -30)))
         (h (logand (* h #xBF58476D1CE4E5B9) #xFFFFFFFFFFFFFFFF))
         (h (logxor h (ash h -27)))
         (h (logand (* h #x94D049BB133111EB) #xFFFFFFFFFFFFFFFF))
         (h (logxor h (ash h -31))))
    (declare (type (unsigned-byte 64) h))
    (logand h most-positive-fixnum)))

(defmacro while (test &body body) `(loop (unless ,test (return)) ,@body))
