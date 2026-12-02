(in-package #:klean)

;;; Command line driver.

(defvar *stats* (list :checked 0 :failed 0))

(defun now () (/ (get-internal-real-time) (float internal-time-units-per-second 1d0)))

(defun init-globals ()
  (let ((*intern-perm* t))
    (init-builtin-names)
    (setf *prop* (mk-sort *level-zero*)
          *type0* (mk-sort (mk-succ *level-zero*)))))

(defun check-one (c &key (verbose nil))
  (when verbose (format *error-output* "~&checking ~A~%" (name-to-string (cinfo-name c))) (finish-output *error-output*))
  (let ((*intern-perm* nil))
    (unwind-protect
         (handler-case
             (progn (check-decl c) (mark-added c) t)
           (kernel-error (e)
             (mark-added c)
             (format *error-output* "~&error: ~A: ~A~%" (name-to-string (cinfo-name c)) (kernel-error-message e))
             nil)
           (storage-condition (e)
             (mark-added c)
             (format *error-output* "~&error: ~A: resource exhausted (~A)~%" (name-to-string (cinfo-name c))
                     (type-of e))
             nil))
      (reset-tc-caches)
      (reset-temp-tab))))

(defun decl-count (c)
  (if (eq (cinfo-kind c) :induct)
      (let ((b (cinfo-block c)))
        (+ (length (ind-block-types b)) (length (ind-block-ctors b)) (length (ind-block-recs b))))
      1))

(defun check-file (path &key only limit verbose (progress t) (skip 0))
  (init-globals)
  (let* ((t0 (now))
         (decls (load-ndjson path))
         (t1 (now))
         (ok 0) (bad 0) (constants 0)
         (only-names only))
    (format *error-output* "~&imported ~D declarations (~D exprs in table) in ~,2Fs~%"
            (length decls) (htab-count *perm-tab*) (- t1 t0))
    (sb-ext:gc :full t)
    (let ((t2 (now)) (i 0))
      (dolist (c decls)
        (when (and limit (>= i limit)) (return))
        (incf i)
        (if (or (<= i skip) (and only-names (not (member (name-to-string (cinfo-name c)) only-names :test #'string=))))
            (mark-added c)
            (progn
              (incf constants (decl-count c))
              (if (check-one c :verbose verbose) (incf ok) (incf bad))
              (when (and progress (zerop (mod (+ ok bad) 10000)))
                (format *error-output* "~&  ~D declarations checked (~,1Fs)~%" (+ ok bad) (- (now) t2))))))
      (let ((t3 (now)))
        (format *error-output* "~&checked ~D declarations (~D constants), ~D failed; import ~,2Fs, check ~,2Fs~%"
                ok constants bad (- t1 t0) (- t3 t2))
        (values bad ok)))))

(defun usage ()
  (format *error-output* "usage: klean [--only NAME]... [--limit N] [--verbose] [--profile OUT] [--profile-mode cpu|alloc] FILE.ndjson~%")
  (sb-ext:exit :code 2))

(defun main (&optional (args (uiop:command-line-arguments)))
  (let ((only '()) (limit nil) (skip 0) (verbose nil) (file nil) (profile nil) (mode :cpu))
    (loop while args
          do (let ((a (pop args)))
               (cond ((string= a "--only") (push (or (pop args) (usage)) only))
                     ((string= a "--limit") (setf limit (parse-integer (or (pop args) (usage)))))
                     ((string= a "--verbose") (setf verbose t))
                     ((string= a "--skip") (setf skip (parse-integer (or (pop args) (usage)))))
                     ((string= a "--profile") (setf profile (or (pop args) (usage))))
                     ((string= a "--profile-mode")
                      (setf mode (intern (string-upcase (or (pop args) (usage))) :keyword)))
                     ((and (> (length a) 0) (char= (char a 0) #\-)) (usage))
                     (t (setf file a)))))
    (unless file (usage))
    (setf (sb-ext:bytes-consed-between-gcs) (* 2048 1024 1024))
    (let ((bad
            (if profile
                (let ((result nil))
                  (call-with-profiling
                   (lambda () (setf result (check-file file :only only :limit limit :verbose verbose :skip skip)))
                   profile mode)
                  result)
                (check-file file :only only :limit limit :verbose verbose :skip skip))))
      (sb-ext:exit :code (if (and bad (zerop bad)) 0 1) :abort nil))))

(defun toplevel ()
  (handler-case (main)
    (kernel-error (e)
      (format *error-output* "~&fatal: ~A~%" (kernel-error-message e))
      (sb-ext:exit :code 3 :abort t))
    (sb-sys:interactive-interrupt ()
      (sb-ext:exit :code 130 :abort t))))
