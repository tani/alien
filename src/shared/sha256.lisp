(defpackage #:alien/src/shared/sha256
  (:use #:common-lisp)
  (:export #:sha256))

(in-package #:alien/src/shared/sha256)

;; FIPS 180-4, sections 4.2.2, 5.3.3 and 6.2. Hash only the small, shared
;; declaration graphs of primitives with well-founded or fuel-based recursion.
(defparameter *round-constants*
  #(#x428a2f98 #x71374491 #xb5c0fbcf #xe9b5dba5 #x3956c25b #x59f111f1 #x923f82a4 #xab1c5ed5
    #xd807aa98 #x12835b01 #x243185be #x550c7dc3 #x72be5d74 #x80deb1fe #x9bdc06a7 #xc19bf174
    #xe49b69c1 #xefbe4786 #x0fc19dc6 #x240ca1cc #x2de92c6f #x4a7484aa #x5cb0a9dc #x76f988da
    #x983e5152 #xa831c66d #xb00327c8 #xbf597fc7 #xc6e00bf3 #xd5a79147 #x06ca6351 #x14292967
    #x27b70a85 #x2e1b2138 #x4d2c6dfc #x53380d13 #x650a7354 #x766a0abb #x81c2c92e #x92722c85
    #xa2bfe8a1 #xa81a664b #xc24b8b70 #xc76c51a3 #xd192e819 #xd6990624 #xf40e3585 #x106aa070
    #x19a4c116 #x1e376c08 #x2748774c #x34b0bcb5 #x391c0cb3 #x4ed8aa4a #x5b9cca4f #x682e6ff3
    #x748f82ee #x78a5636f #x84c87814 #x8cc70208 #x90befffa #xa4506ceb #xbef9a3f7 #xc67178f2))

(declaim (inline word ror))
(defun word (x)
  "Truncate X to an unsigned 32-bit word."
  (logand x #xffffffff))

(defun ror (x n)
  "Rotate a 32-bit word X right by N bits."
  (word (logior (ash x (- n)) (ash x (- 32 n)))))

(defun padded-message (bytes)
  "Pad the byte string with a one bit, zeros and its big-endian bit length."
  (let* ((n (length bytes)) (size (* 64 (ceiling (+ n 9) 64)))
         (msg (make-array size :element-type '(unsigned-byte 8) :initial-element 0)))
    (replace msg bytes)
    (setf (aref msg n) 128)
    (dotimes (i 8 msg)
      (setf (aref msg (- size i 1)) (ldb (byte 8 (* 8 i)) (* n 8))))))

(defun schedule (msg start w)
  "Expand one big-endian 512-bit block into the 64 message words W."
  (dotimes (i 16)
    (let ((k (+ start (* 4 i))))
      (setf (svref w i)
        (logior (ash (aref msg k) 24) (ash (aref msg (+ k 1)) 16)
                (ash (aref msg (+ k 2)) 8) (aref msg (+ k 3))))))
  (loop for i from 16 below 64
    for x = (svref w (- i 15)) for y = (svref w (- i 2))
    do (setf (svref w i)
         (word (+ (svref w (- i 16)) (logxor (ror x 7) (ror x 18) (ash x -3))
                (svref w (- i 7)) (logxor (ror y 17) (ror y 19) (ash y -10)))))))

(defun compress-block (state w)
  "Update the eight chaining words of STATE using the message schedule W."
  (destructuring-bind (a b c d e f g h) (coerce state 'list)
    (dotimes (i 64)
      (let ((u (+ h (logxor (ror e 6) (ror e 11) (ror e 25))
                (logxor (logand e f) (logandc1 e g)) (svref *round-constants* i) (svref w i)))
            (v (+ (logxor (ror a 2) (ror a 13) (ror a 22))
                (logxor (logand a b) (logand a c) (logand b c)))))
        (psetf h g g f f e e (word (+ d u)) d c c b b a a (word (+ u v)))))
    (loop for x in (list a b c d e f g h) for i from 0
      do (setf (svref state i) (word (+ (svref state i) x))))))

(defun sha256 (bytes)
  "Compute the lowercase SHA-256 digest of BYTES."
  (let ((state (vector #x6a09e667 #xbb67ae85 #x3c6ef372 #xa54ff53a #x510e527f #x9b05688c #x1f83d9ab #x5be0cd19))
        (msg (padded-message bytes)) (w (make-array 64)))
    (loop for start from 0 below (length msg) by 64
      do (schedule msg start w) (compress-block state w))
    (string-downcase (format nil "~{~8,'0X~}" (coerce state 'list)))))
