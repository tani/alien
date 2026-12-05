(defpackage #:clean/src/cli/main
  (:use #:common-lisp)
  (:import-from #:clean
                #:*anonymous* #:*check-cache* #:*check-token*
                #:*const-tab* #:*const-type-cache* #:*const-value-cache* #:*eqv-cache*
                #:*fail-cache* #:*fvar-counter* #:*fvar-depth* #:*g-check-cache*
                #:*g-eqv-cache* #:*g-infer-only-cache* #:*g-whnf-cache*
                #:*global-const-type-cache* #:*global-const-value-cache* #:*import-arena*
                #:*infer-cache* #:*infer-only-cache* #:*input-levels*
                #:*intern-perm* #:*leq-cache* #:*level-table* #:*level-zero*
                #:*lparams* #:*materialize-cache* #:*memo-pool* #:*name-count*
                #:*name-counter* #:*name-table* #:*normalize-cache* #:*occurs-cache*
                #:*perm-tab* #:*prefix-cache* #:*prop* #:*rec-rhs-cache*
                #:*recent-applications* #:*scope-tokens* #:*spec-calls* #:*spec-dropped*
                #:*spec-table* #:*subst-cache* #:*subst-tags* #:*temp-tab*
                #:*universe-keys* #:*universe-substitutions* #:*visible-limit*
                #:*whnf-cache* #:*whnf-core-cache* #:check #:check-special-decl
                #:cinfo #:cinfo-block #:cinfo-kind #:cinfo-name #:cinfo-pos #:fx+
                #:generic-arithmetic #:htab-count #:htab-hashes #:htab-vec
                #:ind-block-ctors #:ind-block-recs #:ind-block-types #:init-builtin-names
                #:invalid-declaration #:kernel-error #:kernel-error-message #:make-htab
                #:make-materialize-cache #:make-spec-table #:make-stab #:make-subst-cache
                #:make-subst-tags #:mark-added #:mk-sort #:name-decl #:name-to-string
                #:reset-tc-caches #:reset-temp-tab #:to-character-string #:write-spec-log)
  (:import-from #:clean-nbe
                #:check-ordinary #:nbe-start #:nbe-reset #:nbe-release #:report-stats)
  (:import-from #:clean/src/io/ndjson
                #:load-ndjson #:reset-keys)
  (:import-from #:clean/src/io/profile
                #:call-with-profiling #:write-perf-map)
  (:export #:toplevel))

(in-package #:clean/src/cli/main)
(declaim (optimize (speed 3)
                   (safety 0)
                   (debug 0)
                   (space 0)
                   (compilation-speed 0))) ; see package.lisp

;;; Command line driver.

(defmacro clock-ticks ()
  `(the fixnum (get-internal-real-time)))

(defmacro seconds-between (start end)
  `(/ (float (the fixnum (- ,end ,start)) 1d0)
      (float internal-time-units-per-second 1d0)))

(defun init-globals ()
  (let ((*intern-perm* t))
    (init-builtin-names)
    (setf *prop* (mk-sort *level-zero*))))

(declaim (inline special-declaration-p))
(defun special-declaration-p (c)
  (member (cinfo-kind c) '(:induct :quot)))

(defun check-decl-result (c)
  "Check C; return NIL when it is accepted, else the error message."
  (let ((special (special-declaration-p c)))
    (handler-case
        (progn
          (if special
              (let ((*intern-perm* nil) (*fvar-depth* 0))
                (reset-tc-caches)
                (reset-temp-tab)
                (check-special-decl c))
              (check-ordinary c))
          nil)
      (kernel-error (e)
        (when special (setf *scope-tokens* (make-hash-table :test 'equal)))
        (kernel-error-message e))
      (storage-condition (e)
        (when special (setf *scope-tokens* (make-hash-table :test 'equal)))
        (format nil "resource exhausted (~A)" (type-of e))))))

(defun report-error (c msg)
  (format *error-output* "~&error: ~A: ~A~%" (name-to-string (cinfo-name c)) msg))

(defvar *slow-threshold* nil
  "When set (CLEAN_SLOW, in milliseconds), report sequentially checked
declarations that take longer than this many seconds.")
(declaim (type (or null double-float) *slow-threshold*))

(defun progress-stats ()
  "Allocation and GC totals for the progress line, when CLEAN_STATS is set."
  (when (uiop:getenv "CLEAN_STATS")
    (generic-arithmetic                 ; boxes the float for FORMAT
     (format nil "consed ~DM gc ~,2Fs heap ~DM"
            (floor (sb-ext:get-bytes-consed) 1048576)
            (/ sb-ext:*gc-run-time* (float internal-time-units-per-second))
            (floor (sb-kernel:dynamic-usage) 1048576)))))

(defun check-with-timing (c)
  (if *slow-threshold*
      (let* ((t0 (clock-ticks)) (msg (check-decl-result c))
             (dt (seconds-between t0 (clock-ticks))))
        (when (> dt (the double-float *slow-threshold*))
          (generic-arithmetic
           (format *error-output* "~&slow ~,6F ~A~%" dt (name-to-string (cinfo-name c)))))
        msg)
      (check-decl-result c)))

(defun check-one (c &key (verbose nil))
  (when verbose (format *error-output* "~&checking ~A~%" (name-to-string (cinfo-name c))) (finish-output *error-output*))
  (let ((msg (check-with-timing c)))
    (mark-added c)
    (when msg (report-error c msg))
    (null msg)))

(defun report-progress (n start)
  (declare (fixnum n start))
  (when (zerop (mod n 10000))
    (generic-arithmetic
     (format *error-output* "~&  ~D declarations checked (~,1Fs)~@[ ~A~]~%"
             n (seconds-between start (clock-ticks)) (progress-stats)))))

(declaim (ftype (function (cinfo) (values fixnum &optional)) decl-count))
(defun decl-count (c)
  (if (eq (cinfo-kind c) :induct)
      (let ((b (cinfo-block c)))
        (fx+ (length (ind-block-types b)) (length (ind-block-ctors b)) (length (ind-block-recs b))))
      1))

(defun set-decl-pos (c pos)
  (if (eq (cinfo-kind c) :induct)
      (let ((b (cinfo-block c)))
        (dolist (x (append (ind-block-types b) (ind-block-ctors b) (ind-block-recs b)))
          (setf (cinfo-pos x) pos)))
      (setf (cinfo-pos c) pos)))

;;; ------------------------------------------------------------------
;;; NbE sessions
;;;
;;; Large inputs check the special declarations first, then check the ordinary
;;; ones in order. The visibility limit still hides forward references.
;;; Each batch has private level tables and NbE caches. Release their arena
;;; references before the worker arena is rewound or destroyed.

(defmacro with-worker-state (&body body)
  `(let ((*input-levels* *level-table*)
         (*level-table* (make-hash-table :test 'eql))
         (*normalize-cache* (make-hash-table :test 'eq))
         (*leq-cache* (make-hash-table :test 'eql)))
     (unwind-protect (progn (nbe-reset) ,@body)
       (nbe-release))))

;;; Release the shared kernel's references to the previous import arena.
(defun reset-state ()
  (setf *name-table* (make-array 4096 :initial-element nil) *name-count* 0 *name-counter* 1
        (name-decl *anonymous*) nil
        *level-table* (make-hash-table :test 'eql) *input-levels* nil
        *normalize-cache* (make-hash-table :test 'eq) *leq-cache* (make-hash-table :test 'eql)
        *perm-tab* (make-htab (expt 2 16)) *temp-tab* (make-htab 4096 t)
        *const-tab* (make-htab 1024)
        *recent-applications* nil *fvar-counter* 0
        *memo-pool* (make-array 8 :adjustable t :fill-pointer 0)
        *subst-cache* (make-subst-cache) *subst-tags* (make-subst-tags)
        *universe-substitutions* nil *universe-keys* nil
        *visible-limit* most-positive-fixnum *lparams* '()
        *rec-rhs-cache* (make-stab) *check-cache* (make-stab) *g-check-cache* (make-stab 4096)
        *infer-cache* (make-stab) *infer-only-cache* (make-stab)
        *whnf-core-cache* (make-stab) *whnf-cache* (make-stab)
        *eqv-cache* (make-stab) *fail-cache* (make-stab)
        *const-type-cache* (make-stab) *const-value-cache* (make-stab)
        *global-const-type-cache* (make-stab 65536) *global-const-value-cache* (make-stab 65536)
        *g-infer-only-cache* (make-stab 65536)
        *g-whnf-cache* (make-stab 65536) *g-eqv-cache* (make-stab 65536)
        *check-token* nil *scope-tokens* (make-hash-table :test 'equal)
        *prefix-cache* (make-array (* 4 8192) :initial-element nil)
        *occurs-cache* (make-array (* 2 8192) :initial-element nil)
        *materialize-cache* (make-materialize-cache))
  (reset-keys)
  (init-globals))

;;; A large input conses little on the heap while it is checked (about 1 GB
;;; over all of Mathlib: the inductive types, checked in the main loop, and
;;; what the NbE sessions keep outside their arenas), yet each collection then
;;; costs about 2 s.  Allow far more consing before the next collection while
;;; checking it.  Raising the setting does not move the pending trigger, so
;;; move that too.
(defun call-with-gc-headroom (bytes fn)
  (declare (function fn) (type (unsigned-byte 40) bytes))
  (let ((old (sb-ext:bytes-consed-between-gcs)))
    (if (<= bytes old)
        (funcall fn)
        (unwind-protect
             (progn
               (sb-sys:without-gcing
                 (incf (sb-alien:extern-alien "auto_gc_trigger" sb-alien:unsigned-long) (- bytes old))
                 (setf (sb-ext:bytes-consed-between-gcs) bytes))
               (funcall fn))
          (setf (sb-ext:bytes-consed-between-gcs) old)))))

;;; Bound the retained checking arena; begin a fresh session at the boundary.
(defconstant +worker-arena-budget+ (ash 4 30))

(defun check-worker-item (item results next)
  (declare (simple-vector results) (fixnum next))
  (destructuring-bind (pos . c) item
    (let* ((*visible-limit* pos) (msg (check-with-timing c)))
      (when msg
        (setf (svref results next)
              (sb-vm:in-same-arena (results "worker diagnostic")
                (copy-seq (the string msg))))))))

(defun check-worker-batch (work results next arena progress completed start)
  "Check a batch starting at NEXT, stopping at the arena budget or end of WORK."
  (declare (simple-vector work results) (fixnum next completed start))
  (with-worker-state
    (loop for step of-type fixnum from 0
          while (< next (length work))
          do (check-worker-item (svref work next) results next)
             (incf next)
             (when progress (report-progress (fx+ completed next) start))
          when (and arena (zerop (logand step 7))
                    (> (the (unsigned-byte 64) (sb-vm:arena-bytes-used arena)) +worker-arena-budget+))
            do (return))
    next))

(defun check-worker-in-arena (arena work results progress completed start)
  (declare (type sb-vm:arena arena) (simple-vector work results)
           (fixnum completed start))
  (advise-huge-pages (slot-value arena 'sb-vm::first-block)
                     (slot-value arena 'sb-vm::original-size))
  (unwind-protect
      (loop with next of-type fixnum = 0
        do (sb-vm:with-arena (arena)
             (setf next (check-worker-batch work results next arena progress completed start)))
            until (= next (length work))
            do (sb-sys:without-gcing (sb-vm:rewind-arena arena)))
    (sb-sys:without-gcing (sb-vm:destroy-arena arena))))

(defun check-in-worker (work progress completed start)
  "Check WORK in one thread, returning errors (NIL for successes) in order."
  (declare (simple-vector work) (fixnum completed start))
  (let* ((n (length work)) (results (make-array n :initial-element nil)))
    (if (> n 8192)
        (let ((arena (sb-vm:new-arena (+ +worker-arena-budget+ (ash 1 25)) (ash 1 26) 256 :hidable t)))
          (check-worker-in-arena arena work results progress completed start))
        (check-worker-batch work results 0 nil progress completed start))
    results))

;;; The imported terms, names and declarations live as long as the run, so
;;; they go to an arena of their own, which the collector does not trace.
;;; MAIN keeps it until the process exits; CHECK frees it after the run.
(defun new-import-arena ()
  (sb-vm:new-arena (ash 1 23) (ash 1 24) (ash 1 24) :hidable t))

(defun load-check-input (path)
  (let ((arena *import-arena*))
    (if (typep arena 'sb-vm:arena)
        ;; SB-VM:WITH-ARENA, except that a condition leaves the arena before a
        ;; handler or the debugger runs, so that nothing they keep is in
        ;; memory that CHECK frees afterwards.  (Leaving it twice is an error;
        ;; UNUSE-ARENA does nothing outside an arena.)
        (progn
          (sb-vm:switch-to-arena arena)
          (unwind-protect
               (handler-bind ((serious-condition
                                (lambda (c) (declare (ignore c)) (sb-vm:unuse-arena))))
                 (load-ndjson path))
            (sb-vm:unuse-arena)))
        (load-ndjson path))))

(declaim (inline skipped-declaration-p))
(defun skipped-declaration-p (c pos skip only-names)
  (declare (fixnum pos skip))
  (or (<= pos skip)
      (and only-names (not (gethash (name-to-string (cinfo-name c)) only-names)))))

(defun scan-declarations (decls only-names limit skip verbose progress start)
  "Check declarations in order, deferring the ordinary ones on large inputs."
  (declare (list decls) (type (or null fixnum) limit) (fixnum skip start))
  (let ((batch-ordinary (and (> (length decls) 8192) (not verbose)))
        (ok 0) (bad 0) (constants 0) (work '()))
    (declare (fixnum ok bad constants))
    (loop for c in decls for pos of-type fixnum from 1
          while (or (null limit) (<= pos limit))
      do (set-decl-pos c pos)
         (cond
           ((skipped-declaration-p c pos skip only-names) (mark-added c))
           ((and batch-ordinary (not (special-declaration-p c)))
            (incf constants (decl-count c))
            (mark-added c)
            (push (cons pos c) work))
           (t
            (incf constants (decl-count c))
            (if (check-one c :verbose verbose) (incf ok) (incf bad))
            (when progress (report-progress (fx+ ok bad) start)))))
    (values work constants ok bad)))

(defun check-batched-declarations (work progress ok bad start)
  (declare (list work) (fixnum ok bad start))
  (let* ((work (coerce (nreverse work) 'simple-vector))
         (results (check-in-worker work progress (fx+ ok bad) start)))
    (loop for (nil . c) across work for msg across results
      do (if msg (progn (incf bad) (report-error c msg)) (incf ok))))
  (values ok bad))

(defun report-check-summary (ok constants bad start import-ticks log)
  (declare (fixnum start import-ticks))
  (let ((end (clock-ticks)))
    (generic-arithmetic
     (format *error-output* "~&checked ~D declarations (~D constants), ~D failed; import ~,2Fs, check ~,2Fs~%"
             ok constants bad (seconds-between 0 import-ticks) (seconds-between start end))
     (when log (write-spec-log log (round (* (seconds-between start end) 1d9)) (+ ok bad))))))

(defun check-declarations (decls only-names limit skip verbose progress log import-ticks)
  (let ((start (clock-ticks)))
    (multiple-value-bind (work constants ok bad)
        (scan-declarations decls only-names limit skip verbose progress start)
      (when work
        (multiple-value-setq (ok bad) (check-batched-declarations work progress ok bad start)))
      (report-check-summary ok constants bad start import-ticks log)
      (values bad ok))))

(defmacro with-check-state (log &body body)
  `(let ((*spec-table* (and ,log (make-spec-table)))
         (*spec-calls* 0) (*spec-dropped* 0)
         (*scope-tokens* (make-hash-table :test 'equal))
         (*prefix-cache* (make-array (* 4 8192) :initial-element nil))
         (*subst-cache* (make-subst-cache)) (*subst-tags* (make-subst-tags))
         (*universe-substitutions* (make-array (* 4 8192) :initial-element nil))
         (*universe-keys* (make-array 1024 :initial-element nil))
         (*recent-applications* (make-array 4096 :initial-element nil))
         (*materialize-cache* (make-materialize-cache))
         (*rec-rhs-cache* (make-stab)))
     ,@body))

(defun prepare-check-input (path)
  (prog1 (load-check-input path)
    ;; Move the frequently probed indexes from the import arena to the heap.
    (dolist (tab (list *perm-tab* *const-tab*))
      (setf (htab-vec tab) (copy-seq (htab-vec tab))
            (htab-hashes tab) (copy-seq (htab-hashes tab))))))

(defun requested-names (only)
  (when only
    (let ((names (make-hash-table :test 'equal)))
      (dolist (name only names) (setf (gethash name names) t)))))

(defun check-file (path &key only limit verbose (progress t) (skip 0))
  (declare (type (or null fixnum) limit) (fixnum skip))
  (init-globals)
  (nbe-start)
  (let* ((spec-path (uiop:getenv "CLEAN_SPECLOG"))
         (log (and spec-path (plusp (length (the string spec-path))) spec-path)))
    (with-check-state log
      (let* ((t0 (clock-ticks))
             (decls (prepare-check-input path))
             (t1 (clock-ticks))
             (n (length decls))
             (import-ticks (the fixnum (- t1 t0))))
        (generic-arithmetic
         (format *error-output* "~&imported ~D declarations (~D exprs in table) in ~,2Fs~%"
                 n (htab-count *perm-tab*) (seconds-between t0 t1)))
        (call-with-gc-headroom (if (> n 8192) (ash 1 32) 0)
          (lambda ()
            (check-declarations decls (requested-names only) limit skip verbose progress log import-ticks)))))))

;;; Garbage collector settings.  The run allocates about 10 GB, nearly all
;;; of it short-lived, so the nursery is large.  SBCL gives free pages back to
;;; the OS (MADV_DONTNEED) after every collection of generation 1 or older;
;;; touching them again costs a page fault each, and page faults get much
;;; slower when several threads take them at once.  Raising the runtime's
;;; small_generation_limit keeps the pages.

;;; Survivors of the nursery (the imported terms, the permanent table and
;;; caches) sit in generation 1; collecting it traces 600-800 MB, and with the
;;; default trigger every other collection did.  A large trigger for
;;; generation 1 leaves it alone (GC wall time 0.91 s -> 0.68 s for Std).

(defun tune-gc ()
  (setf (sb-ext:bytes-consed-between-gcs) (* 512 1024 1024)
        (sb-ext:generation-bytes-consed-between-gcs 1) (* 8 1024 1024 1024))
  (ignore-errors
   (setf (sb-alien:extern-alien "small_generation_limit" sb-alien:char) 7)))

(defun call-with-tuned-gc (fn)
  "Call FN with the settings of TUNE-GC, then restore the previous ones."
  (declare (function fn))
  (let ((nursery (sb-ext:bytes-consed-between-gcs))
        (gen1 (sb-ext:generation-bytes-consed-between-gcs 1))
        (limit (ignore-errors (sb-alien:extern-alien "small_generation_limit" sb-alien:char))))
    (unwind-protect (progn (tune-gc) (funcall fn))
      (setf (sb-ext:bytes-consed-between-gcs) nursery
            (sb-ext:generation-bytes-consed-between-gcs 1) gen1)
      (when limit
        (setf (sb-alien:extern-alien "small_generation_limit" sb-alien:char) limit)))))

;;; The heap and the worker arenas are touched at random over many gigabytes;
;;; with 4 KiB pages about a tenth of the cycles go to page walks and faults.
;;; Transparent huge pages are only given to advised ranges by default.
#+linux
(sb-alien:define-alien-routine ("madvise" sys-madvise) sb-alien:int
  (start sb-alien:unsigned-long) (length sb-alien:unsigned-long) (advice sb-alien:int))

(defun advise-huge-pages (start length)
  (declare (ignorable start length) (sb-ext:word start length))
  #+linux
  (let* ((huge (ash 1 21))
         (a (logandc2 (+ start huge -1) (1- huge)))
         (b (logandc2 (+ start length) (1- huge))))
    (declare (sb-ext:word a b))
    (when (< a b)
      (sys-madvise a (the sb-ext:word (- b a)) 14)))) ; MADV_HUGEPAGE

;;; ------------------------------------------------------------------
;;; Entry points: CHECK in a REPL, TOPLEVEL in the executable.

(defun check (path &key only limit (skip 0) verbose (progress t))
  "Check the Lean export at PATH (NDJSON format 3.1.0 or 3.2.0, as written by
leanexport).  Return T when every declaration is accepted, else NIL.
Rejections, progress and a summary are printed to *ERROR-OUTPUT*.

  ONLY      a list of declaration names (strings) to check; the rest are
            added unchecked
  LIMIT     stop after this many declarations
  SKIP      add the first SKIP declarations unchecked
  VERBOSE   print each name before checking it
  PROGRESS  report every 10,000 declarations"
  (check-type limit (or null (and fixnum unsigned-byte)))
  (check-type skip (and fixnum unsigned-byte))
  (check-type only list)
  (advise-huge-pages sb-vm:dynamic-space-start (sb-ext:dynamic-space-size)) ; as MAIN does
  (let ((file (truename path))          ; a missing file is an ordinary FILE-ERROR
        (arena (new-import-arena))
        (bad nil))
    (unwind-protect
         (handler-case
             (call-with-tuned-gc
              (lambda ()
                (reset-state)
                (let ((*import-arena* arena))
                  (setf bad (check-file file :only only :limit limit :skip skip
                                             :verbose verbose :progress progress)))))
           (kernel-error (e)              ; the input itself is rejected
             (format *error-output* "~&~:[fatal~;error~]: ~A~%"
                     (typep e 'invalid-declaration) (kernel-error-message e))))
      (nbe-release)
      (reset-state)
      (when (typep arena 'sb-vm:arena)
        (sb-sys:without-gcing (sb-vm:destroy-arena arena)))
      (sb-ext:gc :full t))
    (eql bad 0)))

(declaim (ftype (function () nil) usage)) ; exits
(defun usage ()
  (format *error-output* "usage: clean [--only NAME]... [--limit N] [--skip N] [--verbose] [--profile OUT] [--profile-mode cpu|alloc] FILE.ndjson~%")
  (sb-ext:exit :code 2))

(defun parse-count (s)
  "S, a command line argument, as a non-negative fixnum; else exit with usage."
  (let ((n (and s (ignore-errors (parse-integer s)))))
    (if (typep n '(and fixnum unsigned-byte)) n (usage))))

(defun main (&optional (args (uiop:command-line-arguments)))
  (let ((only '()) (limit nil) (skip 0) (verbose nil) (file nil) (profile nil) (mode :cpu))
    (loop while args
          do (let ((a (to-character-string (pop args))))
               (cond ((string= a "--only") (push (or (pop args) (usage)) only))
                     ((string= a "--limit") (setf limit (parse-count (pop args))))
                     ((string= a "--verbose") (setf verbose t))
                     ((string= a "--skip") (setf skip (parse-count (pop args))))
                     ((string= a "--profile") (setf profile (or (pop args) (usage))))
                     ((string= a "--profile-mode")
                      (setf mode (intern (string-upcase (or (pop args) (usage))) :keyword)))
                     ((and (> (length a) 0) (char= (char a 0) #\-)) (usage))
                     (t (setf file a)))))
    (unless file (usage))
    (when (uiop:getenv "CLEAN_PERFMAP") (write-perf-map))
    (let ((s (uiop:getenv "CLEAN_SLOW")))
      (when (and s (> (length (the string s)) 0))
        (generic-arithmetic             ; boxes the threshold
         (setf *slow-threshold* (/ (float (the fixnum (parse-count s)) 1d0) 1000d0)))))
    (let ((f (uiop:getenv "CLEAN_GCFILE")))
      (when (and f (> (length (the string f)) 0)) (setf (sb-ext:gc-logfile) f)))
    (tune-gc)
    (advise-huge-pages sb-vm:dynamic-space-start (sb-ext:dynamic-space-size))
    (let* ((*import-arena* (new-import-arena))
           (bad
            (if profile
                (let ((result nil))
                  (call-with-profiling
                   (lambda () (setf result (check-file file :only only :limit limit :verbose verbose
                                                       :skip skip)))
                   profile mode)
                  result)
                (check-file file :only only :limit limit :verbose verbose :skip skip))))
      (sb-ext:exit :code (if (eql bad 0) 0 1) :abort nil))))

(defun toplevel ()
  (handler-case (unwind-protect (main)
                  (nbe-release)
                  (report-stats))
    (invalid-declaration (e)
      (format *error-output* "~&error: ~A~%" e)
      (sb-ext:exit :code 1 :abort t))
    (kernel-error (e)
      (format *error-output* "~&fatal: ~A~%" (kernel-error-message e))
      (sb-ext:exit :code 3 :abort t))
    (sb-sys:interactive-interrupt ()
      (sb-ext:exit :code 130 :abort t))))
