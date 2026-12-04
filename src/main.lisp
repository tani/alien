(in-package #:clean)
(declaim (optimize (speed 3)
                   (safety 0)
                   (debug 0)
                   (space 0)
                   (compilation-speed 0))) ; see package.lisp

;;; Command line driver.

(declaim (inline now))
(defun now ()
  "Seconds since an arbitrary origin, as a double-float."
  ;; Inlined where it is used; only the out-of-line copy boxes its result.
  (declare (sb-ext:muffle-conditions sb-ext:compiler-note))
  (/ (float (the fixnum (get-internal-real-time)) 1d0)
     (float internal-time-units-per-second 1d0)))

(defun init-globals ()
  (let ((*intern-perm* t))
    (init-builtin-names)
    (setf *prop* (mk-sort *level-zero*)
          *type0* (mk-sort (mk-succ *level-zero*)))))

(defvar *previous-decl* nil)

(defun check-decl-result (c)
  "Check C; return NIL when it is accepted, else the error message."
  (let ((*intern-perm* nil) (*fvar-depth* 0)
        (ordinary (member (cinfo-kind c) '(:thm :def :axiom :opaque))))
    ;; A worker sees an increasing prefix of the environment. Retain its
    ;; scratch tables until they get large or an inductive block intervenes.
    (if (and *previous-decl* ordinary
             (< (cinfo-pos *previous-decl*) (cinfo-pos c))
             (< (htab-count *temp-tab*) 16384))
        (unless (equal (cinfo-lparams c) (cinfo-lparams *previous-decl*))
          (stab-clear *check-cache*))
        (progn (reset-tc-caches) (reset-temp-tab)))
    (setf *previous-decl* nil)
    (handler-case
        (progn (let ((*negative-eq-scope* (and ordinary c))) (check-decl c))
               (when ordinary (setf *previous-decl* c))
               nil)
      (kernel-error (e)
        (setf *scope-tokens* (make-hash-table :test 'equal))
        (kernel-error-message e))
      (storage-condition (e)
        (setf *scope-tokens* (make-hash-table :test 'equal))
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
      (let* ((t0 (now)) (msg (check-decl-result c)) (dt (- (now) t0)))
        (when (> dt (the double-float *slow-threshold*))
          (generic-arithmetic
           (format *error-output* "~&slow ~,3F ~A~%" dt (name-to-string (cinfo-name c)))))
        msg)
      (check-decl-result c)))

(defun check-one (c &key (verbose nil))
  (when verbose (format *error-output* "~&checking ~A~%" (name-to-string (cinfo-name c))) (finish-output *error-output*))
  (let ((msg (check-with-timing c)))
    (mark-added c)
    (when msg (report-error c msg))
    (null msg)))

(defun report-progress (n start)
  (declare (fixnum n) (double-float start))
  (when (zerop (mod n 10000))
    (generic-arithmetic
     (format *error-output* "~&  ~D declarations checked (~,1Fs)~@[ ~A~]~%"
             n (- (now) start) (progress-stats)))))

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
;;; Parallel checking
;;;
;;; Inductive blocks and the quotient extend the environment while they are
;;; checked, so they are checked in order on the main thread; every other
;;; declaration is only added there, and checked afterwards by a worker
;;; thread, which sees just the declarations before it (*VISIBLE-LIMIT*).
;;; Each worker has its own scratch and permanent hash-consing tables,
;;; caches and level tables; the shared state (imported terms, names, the
;;; environment) is only read.

(defun cpu-count ()
  (let ((n (or (ignore-errors
                (sb-alien:alien-funcall
                 (sb-alien:extern-alien "sysconf" (function sb-alien:long sb-alien:int))
                 84))                   ; _SC_NPROCESSORS_ONLN
               1)))
    (declare (type (signed-byte 64) n))
    (if (< 0 n 65536) n 1)))

(defvar *session-hook* nil
  "When set, a function called at the start of each worker session, in the
worker's arena (clean-nbe resets its tables).")
(defvar *force-shared-input* nil
  "When true, the inductive checker keeps its inferred types in tables, not
in the terms' CHECKED-TYPE slots (which clean-nbe uses).")
(defvar *worker-arena-bytes* nil
  "When set, how much a worker allocates in its arena before rewinding it.")

(defun call-with-worker-state (fn)
  (declare (function fn))
  (let ((*shared-input-p* (or *force-shared-input* (not *log-checked-nodes*))) (*checked-nodes* nil)
        (*negative-eq-cache* (make-array (* 3 16384) :initial-element nil))
        (*scope-tokens* (make-hash-table :test 'equal))
        (*prefix-cache* (make-array (* 4 8192) :initial-element nil))
        (*occurs-cache* (make-array (* 2 8192) :initial-element nil))
        (*subst-cache* (make-subst-cache)) (*subst-tags* (make-subst-tags))
        (*universe-substitutions* (make-array (* 4 8192) :initial-element nil))
        (*universe-keys* (make-array 1024 :initial-element nil))
        (*recent-applications* (make-array 4096 :initial-element nil))
        (*materialize-cache* (make-materialize-cache))
        (*previous-decl* nil)
        (*rec-rhs-cache* (make-stab))
        (*input-tab* *perm-tab*)
        (*perm-tab* (make-htab 32768))
        (*const-input-tab* *const-tab*)
        (*const-tab* (make-htab 4096))
        (*temp-tab* (make-htab 4096 t))
        (*intern-perm* nil)
        (*memo-pool* (make-array 8 :adjustable t :fill-pointer 0))
        (*memo-depth* 0)
        (*fvar-counter* *fvar-counter*)
        (*fvar-depth* 0)
        (*lparams* '())
        (*check-cache* (make-stab)) (*g-check-cache* (make-stab 4096))
        (*infer-cache* (make-stab)) (*infer-only-cache* (make-stab))
        (*whnf-core-cache* (make-stab)) (*whnf-cache* (make-stab))
        (*eqv-cache* (make-stab)) (*fail-cache* (make-stab))
        (*const-type-cache* (make-stab)) (*const-value-cache* (make-stab))
        (*global-const-type-cache* (make-stab 65536))
        (*global-const-value-cache* (make-stab 65536))
        (*g-infer-only-cache* (make-stab 65536))
        (*g-whnf-cache* (make-stab 65536)) (*g-eqv-cache* (make-stab 65536))
        (*input-levels* *level-table*)
        (*level-table* (make-hash-table :test 'eql))
        (*normalize-cache* (make-hash-table :test 'eq))
        (*leq-cache* (make-hash-table :test 'eql)))
    (unwind-protect (progn (when *session-hook* (funcall (the function *session-hook*)))
                           (funcall fn))
      (dolist (e *checked-nodes*) (setf (expr-checked-type e) nil)))))

;;; The global tables and caches as they are before the first run.  The main
;;; thread fills them while it imports the input and checks the inductive
;;; types, and the workers read them, so CHECK resets them with SETF (a
;;; binding would not reach the workers): before a run, and after it, before
;;; it frees the import arena they point into.
(defun reset-state ()
  (setf *name-table* (make-array 4096 :initial-element nil) *name-count* 0 *name-counter* 1
        (name-decl *anonymous*) nil
        *level-table* (make-hash-table :test 'eql) *input-levels* nil
        *normalize-cache* (make-hash-table :test 'eq) *leq-cache* (make-hash-table :test 'eql)
        *perm-tab* (make-htab (expt 2 16)) *temp-tab* (make-htab 4096 t) *input-tab* nil
        *const-tab* (make-htab 1024) *const-input-tab* nil
        *recent-applications* nil *fvar-counter* 0
        *memo-pool* (make-array 8 :adjustable t :fill-pointer 0)
        *subst-cache* (make-subst-cache) *subst-tags* (make-subst-tags)
        *universe-substitutions* nil *universe-keys* nil
        *visible-limit* most-positive-fixnum *lparams* '() *previous-decl* nil
        *rec-rhs-cache* (make-stab) *check-cache* (make-stab) *g-check-cache* (make-stab 4096)
        *infer-cache* (make-stab) *infer-only-cache* (make-stab)
        *whnf-core-cache* (make-stab) *whnf-cache* (make-stab)
        *eqv-cache* (make-stab) *fail-cache* (make-stab)
        *const-type-cache* (make-stab) *const-value-cache* (make-stab)
        *global-const-type-cache* (make-stab 65536) *global-const-value-cache* (make-stab 65536)
        *g-infer-only-cache* (make-stab 65536)
        *g-whnf-cache* (make-stab 65536) *g-eqv-cache* (make-stab 65536)
        *check-token* nil *scope-tokens* (make-hash-table :test 'equal) *checked-nodes* nil
        *prefix-cache* (make-array (* 4 8192) :initial-element nil)
        *occurs-cache* (make-array (* 2 8192) :initial-element nil)
        *materialize-cache* (make-materialize-cache)
        *negative-eq-cache* (make-array (* 3 16384) :initial-element nil))
  (fill *key-slot-bytes* nil)
  (init-globals))

;;; A large input conses little on the heap while it is checked (about 1 GB
;;; over all of Mathlib: the inductive types, checked in the main loop, and
;;; what the workers keep outside their arenas), yet each collection then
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

(defun check-in-parallel (work jobs progress completed start)
  "WORK is a vector of (position . cinfo).  Return a vector of results
(NIL or an error message) in the same order."
  (declare (simple-vector work) (fixnum jobs completed) (double-float start))
  (let* ((n (length work))
         (results (make-array n :initial-element nil))
         (next (list 0)))
    ;; Rebuild every worker-owned table before rewinding its arena. The
    ;; results vector lives on the heap, so copy diagnostic strings there.
    ;; Small inputs avoid arena setup. SBCL builds without system TLABs
    ;; return a placeholder from NEW-ARENA and use the normal heap path.
    (labels ((check-at (k)
               (destructuring-bind (pos . c) (svref work k)
                 (let* ((*visible-limit* pos) (msg (check-with-timing c)))
                   (when progress (report-progress (fx+ completed (fx+ k 1)) start))
                   (when msg
                     (setf (svref results k)
                           (sb-vm:in-same-arena (results "worker diagnostic")
                             (copy-seq (the string msg))))))))
             (batch (arena)
               (call-with-worker-state
                (lambda ()
                  (let ((*worker-arena* arena) (*arena-poll* 0))
                    (loop for step of-type fixnum from 0
                          for k of-type fixnum = (sb-ext:atomic-incf (car next))
                          do (when (>= k n) (return :done))
                             (when (catch 'retry-on-heap (check-at k) nil)
                               (when *spec-table* (incf *spec-retries*))
                               (return k))
                             (when (and arena (zerop (logand step 7))
                                        (> (the (unsigned-byte 64) (sb-vm:arena-bytes-used arena)) *worker-arena-limit*))
                               (return nil)))))))
             (worker ()
               ;; With a single worker the scratch budget is shared by all work.
               ;; Rewind less often so adjacent declarations can reuse results.
               (let* ((*worker-arena-limit* (or *worker-arena-bytes* (if (= jobs 1) (ash 1 28) (ash 1 27))))
                      (arena (and (> n 8192) (sb-vm:new-arena (+ *worker-arena-limit* (ash 1 25)) (ash 1 26) 256 :hidable t))))
                 (when (typep arena 'sb-vm:arena)
                   (advise-huge-pages (slot-value arena 'sb-vm::first-block)
                                      (slot-value arena 'sb-vm::original-size)))
                 (if (typep arena 'sb-vm:arena)
                     (unwind-protect
                          (loop for result = (sb-vm:with-arena (arena) (batch arena))
                                until (eq result :done)
                                do (sb-sys:without-gcing (sb-vm:rewind-arena arena))
                                   (when result
                                     (call-with-worker-state (lambda () (check-at result)))))
                       (sb-sys:without-gcing (sb-vm:destroy-arena arena)))
                     (batch nil)))))
      (if (= jobs 1)
          (let ((*log-checked-nodes* t)) (worker))
          (let ((threads (loop repeat (min jobs n)
                               collect (sb-thread:make-thread #'worker :name "clean worker")))
                (joined nil))
            ;; On a non-local exit (an interrupt in the REPL), stop handing
            ;; out work and wait: the workers read the imported terms, which
            ;; the caller frees next.
            (unwind-protect
                 (progn (mapc #'sb-thread:join-thread threads) (setf joined t))
              (unless joined
                (setf (car next) n)
                (dolist (th threads) (sb-thread:join-thread th :default nil)))))))
    results))

;;; The imported terms, names and declarations live as long as the run, so
;;; they go to an arena of their own, which the collector does not trace.
;;; MAIN keeps it until the process exits; CHECK frees it after the run.
(defvar *import-arena* nil)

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

(defun check-file (path &key only limit verbose (progress t) (skip 0) (jobs 1))
  (declare (type (or null fixnum) limit) (fixnum skip jobs))
  (init-globals)
  (let* ((log (let ((s (uiop:getenv "CLEAN_SPECLOG"))) (and s (plusp (length s)) s)))
         (jobs (if log 1 jobs))     ; the trial table is not shared between threads
         (*spec-table* (and log (make-spec-table)))
         (*spec-calls* 0) (*spec-dropped* 0) (*spec-retries* 0)
         (*scope-tokens* (make-hash-table :test 'equal))
         (*prefix-cache* (make-array (* 4 8192) :initial-element nil))
         (*subst-cache* (make-subst-cache)) (*subst-tags* (make-subst-tags))
         (*universe-substitutions* (make-array (* 4 8192) :initial-element nil))
         (*universe-keys* (make-array 1024 :initial-element nil))
         (*recent-applications* (make-array 4096 :initial-element nil))
         (*materialize-cache* (make-materialize-cache))
         (*previous-decl* nil)
         (*rec-rhs-cache* (make-stab))
         (t0 (now))
         (decls (prog1 (load-check-input path)
                  ;; The index was built in the import arena (small pages);
                  ;; checking probes it at random, so move it to the heap.
                  (dolist (tab (list *perm-tab* *const-tab*))
                    (setf (htab-vec tab) (copy-seq (htab-vec tab))
                          (htab-hashes tab) (copy-seq (htab-hashes tab))))))
         (t1 (now))
         (ok 0) (bad 0) (constants 0)
         (only-names (when only
                       (let ((h (make-hash-table :test 'equal)))
                         (dolist (n only h) (setf (gethash n h) t)))))
         (parallel (and (or (> jobs 1) (> (length decls) 8192)) (not verbose)))
         (work '()))
    (declare (list decls) (fixnum ok bad constants))
    (generic-arithmetic                 ; boxes the time for FORMAT
     (format *error-output* "~&imported ~D declarations (~D exprs in table) in ~,2Fs~%"
             (length decls) (htab-count *perm-tab*) (- t1 t0)))
    (call-with-gc-headroom
     (if (> (length decls) 8192) (ash 1 32) 0)
     (lambda ()
       (let ((t2 (now)) (i 0))
         (declare (fixnum i))
         (dolist (c decls)
           (when (and limit (>= i limit)) (return))
           (incf i)
           (set-decl-pos c i)
           (cond ((or (<= i skip)
                      (and only-names (not (gethash (name-to-string (cinfo-name c)) only-names))))
                  (mark-added c))
                 ((and parallel (not (member (cinfo-kind c) '(:induct :quot))))
                  (incf constants (decl-count c))
                  (mark-added c)
                  (push (cons i c) work))
                 (t
                  (incf constants (decl-count c))
                  (if (check-one c :verbose verbose) (incf ok) (incf bad))
                  (when (and progress (or (not parallel) (= jobs 1)))
                    (report-progress (fx+ ok bad) t2)))))
         (when work
           (let* ((work (coerce (nreverse work) 'simple-vector))
                  (results (check-in-parallel work jobs (and progress (= jobs 1)) (fx+ ok bad) t2)))
             (loop for (nil . c) across work
                   for msg across results
                   do (if msg (progn (incf bad) (report-error c msg)) (incf ok)))))
         (let ((t3 (now)))
           (generic-arithmetic             ; boxes the times for FORMAT
            (format *error-output* "~&checked ~D declarations (~D constants), ~D failed; import ~,2Fs, check ~,2Fs~%"
                    ok constants bad (- t1 t0) (- t3 t2))
            (when log (write-spec-log log (round (* (- t3 t2) 1d9)) (+ ok bad))))
           (values bad ok)))))))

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

;;; SBCL maps the whole dynamic space read-write-execute, because code
;;; objects live there.  On aarch64 Linux the first touch of an executable
;;; page also synchronises the instruction cache, which makes a page fault
;;; about four times as expensive (0.93 s against 0.22 s per GB here); the
;;; run touches about 1.9 GB of fresh pages.  No code is allocated while
;;; checking (the saved core's code is pseudo-static and never moves), so
;;; the pages not yet in use are made read-write only.  Every code allocation
;;; goes through SB-C:ALLOCATE-CODE-OBJECT; it is wrapped to restore execute
;;; permission on the whole space first, should anything ever compile.

(defvar *heap-noexec* nil "Start and end of the range made non-executable.")

(defun heap-mprotect (start end prot)
  (declare (sb-ext:word start end) (fixnum prot))
  (sb-alien:alien-funcall
   (sb-alien:extern-alien "mprotect" (function sb-alien:int sb-alien:unsigned-long
                                               sb-alien:unsigned-long sb-alien:int))
   start (the sb-ext:word (- end start)) prot))

;;; The heap and the worker arenas are touched at random over many gigabytes;
;;; with 4 KiB pages about a tenth of the cycles go to page walks and faults.
;;; Transparent huge pages are only given to advised ranges by default.
(defun advise-huge-pages (start length)
  (declare (sb-ext:word start length))
  (unless (uiop:getenv "CLEAN_NO_THP")
    (let* ((huge (ash 1 21))
           (a (logandc2 (+ start huge -1) (1- huge)))
           (b (logandc2 (+ start length) (1- huge))))
      (declare (sb-ext:word a b))
      (when (< a b)
        (sb-alien:alien-funcall
         (sb-alien:extern-alien "madvise" (function sb-alien:int sb-alien:unsigned-long
                                                    sb-alien:unsigned-long sb-alien:int))
         a (- b a) 14)))))                ; MADV_HUGEPAGE

(defun heap-noexec ()
  (declare (sb-ext:muffle-conditions sb-ext:compiler-note)) ; *HEAP-NOEXEC* boxes the addresses
  (let* ((pb sb-vm:gencgc-page-bytes)
         (next-free (the (unsigned-byte 32) (sb-alien:extern-alien "next_free_page" sb-alien:long)))
         (start (+ sb-vm:dynamic-space-start (* pb (+ next-free 64))))
         (end (+ sb-vm:dynamic-space-start (the (unsigned-byte 40) (sb-ext:dynamic-space-size)))))
    (declare (sb-ext:word start end))
    (when (and (< start end)
               (= 0 (heap-mprotect start end 3))) ; PROT_READ | PROT_WRITE
      (setf *heap-noexec* (cons start end))
      (sb-int:encapsulate 'sb-c:allocate-code-object 'heap-exec
                          (lambda (f &rest args)
                            (declare (function f))
                            (let ((r *heap-noexec*))
                              (when r
                                (setf *heap-noexec* nil)
                                (heap-mprotect (car r) (cdr r) 7))) ; PROT_ALL
                            (apply f args))))))

;;; ------------------------------------------------------------------
;;; Entry points: CHECK in a REPL, TOPLEVEL in the executable.

(defun check (path &key (jobs (min 8 (cpu-count))) only limit (skip 0) verbose (progress t))
  "Check the Lean export at PATH (NDJSON format 3.1.0 or 3.2.0, as written by
leanexport).  Return T when every declaration is accepted, else NIL.
Rejections, progress and a summary are printed to *ERROR-OUTPUT*.

  JOBS      worker threads (default: the number of CPUs, at most 8)
  ONLY      a list of declaration names (strings) to check; the rest are
            added unchecked
  LIMIT     stop after this many declarations
  SKIP      add the first SKIP declarations unchecked
  VERBOSE   print each name before checking it (checks on one thread)
  PROGRESS  report every 10,000 declarations when checking on one thread"
  (check-type jobs (integer 1 1024))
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
                  (setf bad (check-file file :jobs jobs :only only :limit limit :skip skip
                                             :verbose verbose :progress progress)))))
           (kernel-error (e)              ; the input itself is rejected
             (format *error-output* "~&~:[fatal~;error~]: ~A~%"
                     (typep e 'invalid-declaration) (kernel-error-message e))))
      (reset-state)
      (when (typep arena 'sb-vm:arena)
        (sb-sys:without-gcing (sb-vm:destroy-arena arena)))
      (sb-ext:gc :full t))
    (eql bad 0)))

(declaim (ftype (function () nil) usage)) ; exits
(defun usage ()
  (format *error-output* "usage: clean [-j N] [--only NAME]... [--limit N] [--skip N] [--verbose] [--profile OUT] [--profile-mode cpu|alloc] FILE.ndjson~%")
  (sb-ext:exit :code 2))

(defun parse-count (s)
  "S, a command line argument, as a non-negative fixnum; else exit with usage."
  (let ((n (and s (ignore-errors (parse-integer s)))))
    (if (typep n '(and fixnum unsigned-byte)) n (usage))))

(defun main (&optional (args (uiop:command-line-arguments)))
  (let ((only '()) (limit nil) (skip 0) (verbose nil) (file nil) (profile nil) (mode :cpu)
        (jobs (min 8 (cpu-count))))
    (loop while args
          do (let ((a (to-character-string (pop args))))
               (cond ((or (string= a "-j") (string= a "--jobs"))
                      (setf jobs (max 1 (parse-count (pop args)))))
                     ((string= a "--only") (push (or (pop args) (usage)) only))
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
    (unless (uiop:getenv "CLEAN_HEAP_EXEC") (heap-noexec))
    (advise-huge-pages sb-vm:dynamic-space-start (sb-ext:dynamic-space-size))
    (let* ((*import-arena* (new-import-arena))
           (bad
            (if profile
                (let ((result nil))
                  (call-with-profiling
                   (lambda () (setf result (check-file file :only only :limit limit :verbose verbose
                                                       :skip skip :jobs 1)))
                   profile mode)
                  result)
                (check-file file :only only :limit limit :verbose verbose :skip skip :jobs jobs))))
      (sb-ext:exit :code (if (eql bad 0) 0 1) :abort nil))))

(defun toplevel ()
  (handler-case (main)
    (invalid-declaration (e)
      (format *error-output* "~&error: ~A~%" e)
      (sb-ext:exit :code 1 :abort t))
    (kernel-error (e)
      (format *error-output* "~&fatal: ~A~%" (kernel-error-message e))
      (sb-ext:exit :code 3 :abort t))
    (sb-sys:interactive-interrupt ()
      (sb-ext:exit :code 130 :abort t))))
