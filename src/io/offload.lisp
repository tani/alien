(defpackage #:alien/src/io/offload
  (:use #:common-lisp)
  (:export #:new-import-arena #:release-import-pages))

(in-package #:alien/src/io/offload)

;;; Linux x86-64 and AArch64 use different values for O_DIRECTORY.
#+(and linux (or x86-64 arm64))
(progn
  (defconstant +temporary-file+ (logior #o20000000 #o2000000 #+arm64 #o40000 #+x86-64 #o200000 2))
  (defconstant +alignment+ 65536)
  (sb-alien:define-alien-routine ("open" open-temporary) sb-alien:int
    (directory sb-alien:c-string) (flags sb-alien:int) (mode sb-alien:unsigned-int))
  (sb-alien:define-alien-routine ("fstatfs" filesystem-stat) sb-alien:int
    (fd sb-alien:int) (buffer sb-alien:system-area-pointer))
  (sb-alien:define-alien-routine ("posix_fallocate" reserve-file) sb-alien:int
    (fd sb-alien:int) (offset sb-alien:long) (size sb-alien:long))
  (sb-alien:define-alien-routine ("mmap" map-file) sb-alien:unsigned-long
    (address sb-alien:unsigned-long) (size sb-alien:unsigned-long) (prot sb-alien:int)
    (flags sb-alien:int) (fd sb-alien:int) (offset sb-alien:long))
  (sb-alien:define-alien-routine ("madvise" advise-pages) sb-alien:int
    (address sb-alien:unsigned-long) (size sb-alien:unsigned-long) (advice sb-alien:int)))

#+(and linux (or x86-64 arm64))
(defun disk-backed-p (fd)
  "Exclude tmpfs and ramfs before reserving storage on FD."
  ;; f_type is the first long in Linux struct statfs on both targets.
  (sb-alien:with-alien ((stat (array sb-alien:long 32)))
    (and (zerop (filesystem-stat fd (sb-alien:alien-sap stat)))
         (not (member (sb-alien:deref stat 0) '(#x1021994 #x858458f6))))))

#+(and linux (or x86-64 arm64))
(defun backing-size (path)
  "Bound the reservation by the input size and 6 GiB, skipping small files."
  (let ((size (nth-value 8 (sb-unix:unix-stat (uiop:native-namestring path)))))
    (when (and size (>= size (ash 1 26)))
      (logandc2 (min size (ash 6 30)) (1- +alignment+)))))

#+(and linux (or x86-64 arm64))
(defun backing-start (arena)
  "Leave the allocator, SBCL arena, mutex and first block header in their original pages."
  (let ((block (slot-value arena 'sb-vm::first-block)))
    (logandc2 (+ block (1- (* 2 +alignment+))) (1- +alignment+))))

#+(and linux (or x86-64 arm64))
(defun map-import-arena (fd size)
  "Replace only whole unused pages strictly inside a fresh, exclusively owned first block."
  (let* ((span (+ size (* 3 +alignment+)))
         (arena (sb-vm:new-arena span (ash 1 24) (ash 1 24) :hidable t))
         (base (- (sb-kernel:get-lisp-obj-address arena) sb-vm:instance-pointer-lowtag))
         (start (backing-start arena)))
    ;; MAP_FIXED must never reach an adjacent allocation or a live Lisp object.
    (if (and (= span (slot-value arena 'sb-vm::original-size))
             (zerop (sb-vm:arena-bytes-used arena))
             (< base start (+ start size) (+ base span))
             ;; PROT_READ | PROT_WRITE, MAP_FIXED | MAP_SHARED
             (= start (map-file start size 3 #x11 fd 0)))
        (progn (setf (sb-vm:arena-userdata arena) size) arena)
        (progn (sb-sys:without-gcing (sb-vm:destroy-arena arena)) nil))))

#+(and linux (or x86-64 arm64))
(defun file-arena (directory size)
  "Reserve an unnamed inode up front so a full disk can be handled before import."
  (let ((fd (open-temporary directory +temporary-file+ #o600)))
    (unless (minusp fd)
      (unwind-protect
          (and (disk-backed-p fd) (zerop (reserve-file fd 0 size)) (map-import-arena fd size))
        ;; The mapping keeps the unlinked file alive until arena destruction.
        (sb-unix:unix-close fd)))))

(defun new-import-arena (path)
  "Prefer demand-paged storage for large exports and keep ordinary arena growth available."
  (declare (ignorable path))
  (or #+(and linux (or x86-64 arm64))
      (let ((size (backing-size path)))
        (when size
          (file-arena (uiop:native-namestring (uiop:temporary-directory)) size)))
      (sb-vm:new-arena (ash 1 23) (ash 1 24) (ash 1 24) :hidable t)))

(defun release-import-pages (arena)
  "Drop resident mappings between batches. MAP_SHARED preserves writes on refault."
  (declare (ignorable arena))
  #+(and linux (or x86-64 arm64))
  (let ((size (and (sb-vm:arena-p arena) (sb-vm:arena-userdata arena))))
    (when size
      (zerop (advise-pages (backing-start arena) size 4))))) ; MADV_DONTNEED
