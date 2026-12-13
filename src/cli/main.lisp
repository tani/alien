(defpackage #:alien/src/cli/main
  (:use #:common-lisp)
  (:nicknames #:alien)
  (:import-from #:alien/src/cli/build #:build-project)
  (:import-from #:alien/src/shared/package #:*import-arena* #:fx+ #:generic-arithmetic #:invalid-declaration
    #:kernel-error #:kernel-error-message #:unsupported-export)
  (:import-from #:alien/src/shared/name #:*anonymous* #:*name-count* #:*name-counter* #:*name-table*
    #:init-builtin-names #:name-decl #:name-nat-op #:name-to-string)
  (:import-from #:alien/src/shared/level #:*input-levels* #:*leq-cache* #:*level-table* #:*level-zero*
    #:*normalize-cache*)
  (:import-from #:alien/src/shared/expr #:*const-tab* #:*fvar-counter* #:*fvar-depth* #:*intern-perm*
    #:*memo-pool* #:*perm-tab* #:*prop* #:*recent-applications* #:*subst-cache* #:*subst-tags* #:*temp-tab*
    #:*universe-keys* #:*universe-substitutions* #:htab-count #:htab-hashes #:htab-vec #:make-htab #:make-stab
    #:make-subst-cache #:make-subst-tags #:mk-sort #:reset-temp-tab #:to-character-string)
  (:import-from #:alien/src/shared/env #:*visible-limit* #:cinfo #:cinfo-block #:cinfo-kind #:cinfo-name
    #:cinfo-pos #:ind-block-ctors #:ind-block-recs #:ind-block-types)
  (:import-from #:alien/src/inductive/speculation #:*spec-calls* #:*spec-dropped* #:*spec-table* #:make-spec-table
    #:write-spec-log)
  (:import-from #:alien/src/inductive/tc #:*check-cache* #:*check-token* #:*const-type-cache*
    #:*const-value-cache* #:*eqv-cache* #:*fail-cache* #:*g-check-cache* #:*g-eqv-cache* #:*g-infer-only-cache*
    #:*g-whnf-cache* #:*global-const-type-cache* #:*global-const-value-cache* #:*infer-cache* #:*infer-only-cache*
    #:*lparams* #:*materialize-cache* #:*occurs-cache* #:*prefix-cache* #:*rec-rhs-cache* #:*scope-tokens*
    #:*whnf-cache* #:*whnf-core-cache* #:make-materialize-cache #:reset-tc-caches)
  (:import-from #:alien/src/inductive/nat #:*checked-prefix-p* #:certify-nat-operation)
  (:import-from #:alien/src/inductive/check #:check-special-decl #:mark-added)
  (:import-from #:alien/src/io/ndjson #:load-ndjson #:reset-keys)
  (:import-from #:alien/src/io/profile #:call-with-profiling #:write-perf-map)
  (:import-from #:alien/src/nbe/eval #:with-wide-support-batch)
  (:import-from #:alien/src/nbe/value #:nbe-release #:nbe-reset #:nbe-start #:report-stats)
  (:import-from #:alien/src/nbe/decl #:check-ordinary)
  (:export #:check #:toplevel))

(in-package #:alien/src/cli/main)
(declaim (optimize (speed 3) (safety 0) (debug 0)
          (space 0) (compilation-speed 0)))

;;; Command line driver.

(defmacro clock-ticks ()
  "Read the real-time clock in the implementation's internal units."
  `(the fixnum (get-internal-real-time)))

(defmacro seconds-between (start end)
  "Convert the elapsed time from START to END from ticks to seconds."
  `(/ (float (the fixnum (- ,end ,start)) 1d0)
      (float internal-time-units-per-second 1d0)))

(defun init-globals ()
  "Initialize the builtin names and the kernel's Prop expression."
  (let ((*intern-perm* t))
    (init-builtin-names)
    (setf *prop* (mk-sort *level-zero*))))

(defun special-declaration-p (c)
  "Whether C needs the inductive or quotient checker rather than NbE."
  (member (cinfo-kind c) '(:induct :quot)))

(defun binary-nat-candidate-p (c)
  "Identify reserved arithmetic names without granting any reduction rules."
  (let ((op (name-nat-op (cinfo-name c))))
    (and op (not (eq op :succ)))))

(defun check-and-certify (c)
  "Check C in the preceding environment, then verify any native equations before publication."
  (let ((special (special-declaration-p c)) (native (binary-nat-candidate-p c)))
    (unless special (check-ordinary c))
    (when (or special native)
      (let ((*intern-perm* nil) (*fvar-depth* 0))
        (reset-tc-caches)
        (reset-temp-tab)
        (when special (check-special-decl c))
        (when native (certify-nat-operation c))))))

(defun check-decl-result (c)
  "Check C; return NIL when it is accepted, else the error message."
  (handler-case (progn (check-and-certify c) nil)
    (kernel-error (e)
      (setf *scope-tokens* (make-hash-table :test 'equal))
      (kernel-error-message e))))

(defun report-error (c msg)
  "Print the rejection message MSG with C's declaration name."
  (format *error-output* "~&error: ~A: ~A~%" (name-to-string (cinfo-name c)) msg))

(defvar *slow-threshold* nil
  "When set (ALIEN_SLOW, in milliseconds), report sequentially checked
declarations that take longer than this many seconds.")
(declaim (type (or null double-float) *slow-threshold*))

(defun progress-stats ()
  "Allocation and GC totals for the progress line, when ALIEN_STATS is set."
  (when (uiop:getenv "ALIEN_STATS")
    (generic-arithmetic                 ; boxes the float for FORMAT
     (format nil "consed ~DM gc ~,2Fs heap ~DM"
            (floor (sb-ext:get-bytes-consed) 1048576)
            (/ sb-ext:*gc-run-time* (float internal-time-units-per-second))
            (floor (sb-kernel:dynamic-usage) 1048576)))))

(defun check-with-timing (c)
  "Check C, optionally reporting checks that exceed the timing threshold."
  (if *slow-threshold*
      (let* ((t0 (clock-ticks)) (msg (check-decl-result c))
             (dt (seconds-between t0 (clock-ticks))))
        (when (> dt (the double-float *slow-threshold*))
          (generic-arithmetic
           (format *error-output* "~&slow ~,6F ~A~%" dt (name-to-string (cinfo-name c)))))
        msg)
      (check-decl-result c)))

(defun check-one (c &key (verbose nil))
  "Check C in the sequential loop and mark it visible to later declarations."
  (when verbose
    (format *error-output* "~&checking ~A~%" (name-to-string (cinfo-name c)))
    (finish-output *error-output*))
  (let ((msg (check-with-timing c)))
    (mark-added c)
    (when msg
      (setf *checked-prefix-p* nil)
      (report-error c msg))
    (null msg)))

(defun report-progress (n start)
  "Report completed declarations and elapsed time at a progress boundary."
  (declare (fixnum n start))
  (when (zerop (mod n 10000))
    (generic-arithmetic
     (format *error-output* "~&  ~D declarations checked (~,1Fs)~@[ ~A~]~%"
             n (seconds-between start (clock-ticks)) (progress-stats)))))

(declaim (ftype (function (cinfo) (values fixnum &optional)) decl-count))
(defun decl-count (c)
  "Count the constants declared by C, including generated inductive declarations."
  (if (eq (cinfo-kind c) :induct)
      (let ((b (cinfo-block c)))
        (fx+ (length (ind-block-types b)) (length (ind-block-ctors b)) (length (ind-block-recs b))))
      1))

(defun set-decl-pos (c pos)
  "Give C and its generated declarations the same input position POS."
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
  "Run BODY with private level tables and a fresh NbE session."
  `(let ((*input-levels* *level-table*)
         (*level-table* (make-hash-table :test 'eql))
         (*normalize-cache* (make-hash-table :test 'eq))
         (*leq-cache* (make-hash-table :test 'eql)))
     (unwind-protect (progn (nbe-reset) ,@body)
       (nbe-release))))

;;; Release the shared kernel's references to the previous import arena.
(defun reset-import-tables ()
  "Release imported names, universes, and terms from the previous run."
  (setf *name-table* (make-array 4096 :initial-element nil) *name-count* 0 *name-counter* 1
        (name-decl *anonymous*) nil
        *level-table* (make-hash-table :test 'eql) *input-levels* nil
        *normalize-cache* (make-hash-table :test 'eq) *leq-cache* (make-hash-table :test 'eql)
        *perm-tab* (make-htab (expt 2 16)) *temp-tab* (make-htab 4096 t)
        *const-tab* (make-htab 1024)
        *recent-applications* nil *fvar-counter* 0
        *memo-pool* (make-array 8 :adjustable t :fill-pointer 0)
        *subst-cache* (make-subst-cache) *subst-tags* (make-subst-tags)
        *universe-substitutions* nil *universe-keys* nil))

(defun reset-inductive-tables ()
  "Reset visibility, local checking state, and inductive checker caches."
  (setf *visible-limit* most-positive-fixnum *lparams* '()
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
        *materialize-cache* (make-materialize-cache)))

(defun reset-state ()
  "Reinitialize the kernel before importing a new file."
  (reset-import-tables)
  (reset-inductive-tables)
  (reset-keys)
  (init-globals))

;;; A large input conses little on the heap while it is checked (about 1 GB
;;; over all of Mathlib: the inductive types, checked in the main loop, and
;;; what the NbE sessions keep outside their arenas), yet each collection then
;;; costs about 2 s.  Allow far more consing before the next collection while
;;; checking it.  Raising the setting does not move the pending trigger, so
;;; move that too.
(defun set-nursery-size (bytes)
  "Set the GC nursery size and keep the pending trigger consistent with it."
  (declare (type (and fixnum unsigned-byte) bytes) (optimize (space 1)))
  (sb-sys:without-gcing
    (let ((old (the (and fixnum unsigned-byte) (sb-ext:bytes-consed-between-gcs))))
      (unless (= bytes old)
        (symbol-macrolet ((trigger (sb-alien:extern-alien "auto_gc_trigger" sb-alien:unsigned-long)))
          (if (< bytes old)
              ;; SBCL's setter subtracts the reduction from the pending trigger.
              (when (< trigger old) (setf trigger old))
              (let ((extra (the (and fixnum unsigned-byte) (- bytes old))))
                (setf trigger (the sb-ext:word (+ trigger extra))))))
        (setf (sb-ext:bytes-consed-between-gcs) bytes)))))

(defun call-with-gc-headroom (bytes fn)
  "Call FN with at least BYTES of GC headroom and restore the nursery setting."
  (declare (function fn) (type (unsigned-byte 40) bytes))
  (let ((old (the (and fixnum unsigned-byte) (sb-ext:bytes-consed-between-gcs))))
    (if (<= bytes old)
        (funcall fn)
        (unwind-protect
            (progn (set-nursery-size bytes) (funcall fn))
          (set-nursery-size old)))))

;;; The worker retains values and memo tables until a batch boundary.
;;; Keep smaller inputs at the old 2 GiB budget. Long queues benefit from
;;; fewer cold starts, but beyond 5 GiB the extra page faults are expensive.
(defun worker-arena-budget (count)
  "Allow 8 KiB per deferred declaration, bounded between 2 and 5 GiB."
  (declare (type (and fixnum unsigned-byte) count))
  (ash (max (ash 2 17) (min count (ash 5 17))) 13))

(defun check-worker-item (item results next)
  "Check one positioned declaration and save any error in RESULTS outside the worker arena."
  (declare (simple-vector results) (fixnum next))
  (destructuring-bind (pos . c) item
    (let* ((*visible-limit* pos) (msg (check-with-timing c)))
      (when msg
        (setf (svref results next)
              (sb-vm:in-same-arena (results "worker diagnostic")
                (copy-seq (the string msg))))))))

(defun check-worker-batch (work results next arena budget progress completed start)
  "Check a batch starting at NEXT, stopping at the arena budget or end of WORK."
  (declare (simple-vector work results) (fixnum next budget completed start))
  (with-worker-state
    (loop for step of-type fixnum from 0
          while (< next (length work))
      do (check-worker-item (svref work next) results next)
         (incf next)
         (when progress (report-progress (fx+ completed next) start))
      when (and arena (zerop (logand step 7))
                (> (the sb-ext:word (sb-vm:arena-bytes-used arena)) budget))
        do (return))
    next))

(defun check-worker-in-arena (arena budget work results progress completed start)
  "Check WORK in ARENA, rewinding it between completed NbE sessions."
  (declare (type sb-vm:arena arena) (simple-vector work results)
           (fixnum budget completed start))
  (let ((start-address (the (and fixnum unsigned-byte) (slot-value arena 'sb-vm::first-block)))
        (length (the (and fixnum unsigned-byte) (slot-value arena 'sb-vm::original-size))))
    (advise-huge-pages start-address length))
  (unwind-protect
      (loop with next of-type fixnum = 0
        do (with-wide-support-batch
             (sb-vm:with-arena (arena)
               (setf next (check-worker-batch work results next arena budget progress completed start))))
           until (= next (length work))
            do (sb-sys:without-gcing (sb-vm:rewind-arena arena)))
    (sb-sys:without-gcing (sb-vm:destroy-arena arena))))

(defun check-in-worker (work progress completed start)
  "Check WORK in one thread, returning errors (NIL for successes) in order."
  (declare (simple-vector work) (fixnum completed start))
  (let* ((n (length work)) (results (make-array n :initial-element nil)))
    (if (> n 8192)
        (let* ((budget (worker-arena-budget n))
               (arena (sb-vm:new-arena (+ budget (ash 1 25)) (ash 1 26) 256 :hidable t)))
          (check-worker-in-arena arena budget work results progress completed start))
        (check-worker-batch work results 0 nil 0 progress completed start))
    results))

;;; The imported terms, names and declarations live as long as the run, so
;;; they go to an arena of their own, which the collector does not trace.
;;; MAIN keeps it until the process exits; CHECK frees it after the run.
(defun new-import-arena ()
  "Reserve a shared arena for the names and expressions of an imported file."
  (sb-vm:new-arena (ash 1 23) (ash 1 24) (ash 1 24) :hidable t))

(defun leave-arena-on-error (condition)
  "Leave the import arena before an error handler can retain objects."
  (declare (ignore condition))
  ;; A handler can retain objects; it must not allocate them in the import arena.
  (sb-vm:unuse-arena))

(defun load-check-input (path)
  "Load the input into the current import arena, if one is active."
  (let ((arena *import-arena*))
    (if (typep arena 'sb-vm:arena)
        (progn
          (sb-vm:switch-to-arena arena)
          (unwind-protect
              (handler-bind ((serious-condition #'leave-arena-on-error))
                (load-ndjson path :discard-importer t))
            ;; This is also safe when LEAVE-ARENA-ON-ERROR has already run.
            (sb-vm:unuse-arena)))
        (load-ndjson path :discard-importer t))))

(defun skipped-declaration-p (c pos skip only-names)
  "Whether C is excluded by SKIP or by the requested name set."
  (declare (fixnum pos skip))
  (or (<= pos skip)
      (and only-names (not (gethash (name-to-string (cinfo-name c)) only-names)))))

(defun sequential-prefix (decls verbose)
  "Check every dependency of a native candidate in order before batching ordinary declarations."
  (declare (list decls))
  (if (or verbose (<= (length decls) 8192))
      most-positive-fixnum
      (loop with last of-type fixnum = 0
        for c in decls for pos of-type fixnum from 1
        when (binary-nat-candidate-p c) do (setf last pos)
        finally (return last))))

(defun defer-declaration (c pos work)
  "Make C visible and retain its position so the worker can hide later declarations."
  (mark-added c)
  (acons pos c work))

(defun skip-declaration (c)
  "Make C visible without trusting this prefix for symbolic recursion checks."
  (setf *checked-prefix-p* nil)
  (mark-added c))

(defun scan-declarations (decls only-names limit skip verbose progress start)
  "Check declarations in order, deferring the ordinary ones on large inputs."
  (declare (list decls) (type (or null fixnum) limit) (fixnum skip start))
  (let ((*checked-prefix-p* t) (prefix (sequential-prefix decls verbose))
        (ok 0) (bad 0) (constants 0) (work '()))
    (declare (fixnum prefix ok bad constants))
    (loop for c in decls for pos of-type fixnum from 1
          while (or (null limit) (<= pos limit))
      do (set-decl-pos c pos)
         (cond
           ((skipped-declaration-p c pos skip only-names) (skip-declaration c))
           ((and (> pos prefix) (not (special-declaration-p c)))
            (incf constants (decl-count c))
            (setf work (defer-declaration c pos work)))
           (t
            (incf constants (decl-count c))
            (if (check-one c :verbose verbose) (incf ok) (incf bad))
            (when progress (report-progress (fx+ ok bad) start))))
         (when (= pos prefix) (nbe-release)))
    (values work constants ok bad)))

(defun check-batched-declarations (work progress ok bad start)
  "Check the deferred declarations and add their outcomes to OK and BAD."
  (declare (list work) (fixnum ok bad start))
  (let* ((work (coerce (nreverse work) 'simple-vector))
         (results (check-in-worker work progress (fx+ ok bad) start)))
    (loop for (nil . c) across work for msg across results
      do (if msg (progn (incf bad) (report-error c msg)) (incf ok))))
  (values ok bad))

(defun report-check-summary (ok constants bad start import-ticks log)
  "Print run totals and, when LOG is set, write the speculation timing report."
  (declare (fixnum start import-ticks))
  (let ((end (clock-ticks)))
    (generic-arithmetic
     (format *error-output* "~&checked ~D declarations (~D constants), ~D failed; import ~,2Fs, check ~,2Fs~%"
             ok constants bad (seconds-between 0 import-ticks) (seconds-between start end))
     (when log (write-spec-log log (round (* (seconds-between start end) 1d9)) (+ ok bad))))))

(defun check-declarations (decls only-names limit skip verbose progress log import-ticks)
  "Check the selected declarations and return the rejection and acceptance counts."
  (let ((start (clock-ticks)))
    (multiple-value-bind (work constants ok bad)
        (scan-declarations decls only-names limit skip verbose progress start)
      (when work
        (multiple-value-setq (ok bad) (check-batched-declarations work progress ok bad start)))
      (report-check-summary ok constants bad start import-ticks log)
      (values bad ok))))

(defmacro with-check-state (log &body body)
  "Run BODY with fresh checker caches and optional speculation diagnostics."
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

(declaim (ftype (function (t) (values list &optional)) prepare-check-input))
(defun prepare-check-input (path)
  "Import PATH and move the frequently probed indexes to the heap."
  (prog1 (load-check-input path)
    ;; Move the frequently probed indexes from the import arena to the heap.
    (dolist (tab (list *perm-tab* *const-tab*))
      (setf (htab-vec tab) (copy-seq (htab-vec tab))
            (htab-hashes tab) (copy-seq (htab-hashes tab))))))

(defun requested-names (only)
  "Build a name set for ONLY, or return NIL when all names are selected."
  (when only
    (let ((names (make-hash-table :test 'equal)))
      (dolist (name only names) (setf (gethash name names) t)))))

(defun check-file (path &key only limit verbose (progress t) (skip 0))
  "Import PATH, check the selected declarations, and report their outcomes."
  (declare (type (or null fixnum) limit) (fixnum skip))
  (init-globals)
  (nbe-start)
  (let* ((spec-path (uiop:getenv "ALIEN_SPECLOG"))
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
  "Set the nursery and generation thresholds used during checking."
  (set-nursery-size (* 512 1024 1024))
  (setf (sb-ext:generation-bytes-consed-between-gcs 1) (* 8 1024 1024 1024))
  (ignore-errors
   (setf (sb-alien:extern-alien "small_generation_limit" sb-alien:char) 7)))

(defun call-with-tuned-gc (fn)
  "Call FN with the settings of TUNE-GC, then restore the previous ones."
  (declare (function fn))
  (let ((nursery (sb-ext:bytes-consed-between-gcs))
        (gen1 (sb-ext:generation-bytes-consed-between-gcs 1))
        (limit (ignore-errors (sb-alien:extern-alien "small_generation_limit" sb-alien:char))))
    (unwind-protect (progn (tune-gc) (funcall fn))
      (set-nursery-size nursery)
      (setf (sb-ext:generation-bytes-consed-between-gcs 1) gen1)
      (when limit
        (setf (sb-alien:extern-alien "small_generation_limit" sb-alien:char) limit)))))

;;; The heap and the worker arenas are touched at random over many gigabytes;
;;; with 4 KiB pages about a tenth of the cycles go to page walks and faults.
;;; Transparent huge pages are only given to advised ranges by default.
(defun advise-huge-pages (start length)
  "Request transparent huge pages for the aligned part of the given mapping."
  ;; User-space mapping addresses and lengths fit a fixnum on supported targets.
  (declare (ignorable start length) (type (and fixnum unsigned-byte) start length)
           (optimize (space 1)))
  #+linux
  (let* ((mask (1- (ash 1 21)))
         (lo (logandc2 (the fixnum (+ start mask)) mask))
         (hi (logandc2 (the fixnum (+ start length)) mask)))
    (when (< lo hi)
      (sb-alien:alien-funcall
       (sb-alien:extern-alien "madvise"
         (function sb-alien:int sb-alien:unsigned-long sb-alien:unsigned-long sb-alien:int))
       lo (the (and fixnum unsigned-byte) (- hi lo)) 14)))) ; MADV_HUGEPAGE

(defun advise-dynamic-space ()
  "Request huge pages for SBCL's dynamic space on supported hosts."
  (advise-huge-pages
   (the (and fixnum unsigned-byte) sb-vm:dynamic-space-start)
   (the (and fixnum unsigned-byte) (sb-ext:dynamic-space-size))))

;;; ------------------------------------------------------------------
;;; Entry points: CHECK in a REPL, TOPLEVEL in the executable.

(defun check-from-repl (path arena only limit skip verbose progress)
  "Run a check in the REPL's import arena and report rejections without exiting."
  (handler-case
      (call-with-tuned-gc
       (lambda ()
         (reset-state)
         (let ((*import-arena* arena))
           (check-file path :only only :limit limit :skip skip :verbose verbose :progress progress))))
    (unsupported-export (e)
      (format *error-output* "~&declined: ~A~%" e)
      nil)
    (storage-condition (e)
      (format *error-output* "~&declined: resource exhausted (~A)~%" (type-of e))
      nil)
    (kernel-error (e)
      (format *error-output* "~&~:[fatal~;error~]: ~A~%"
        (typep e 'invalid-declaration) (kernel-error-message e))
      nil)))

(defun release-repl-state (arena)
  "Drop checker references before freeing the REPL's input arena."
  (nbe-release)
  (reset-state)
  (when (typep arena 'sb-vm:arena)
    (sb-sys:without-gcing (sb-vm:destroy-arena arena)))
  (sb-ext:gc :full t))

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
  (advise-dynamic-space)
  (let ((file (truename path)) (arena (new-import-arena)))
    (unwind-protect
        (eql 0 (check-from-repl file arena only limit skip verbose progress))
      (release-repl-state arena))))

(declaim (ftype (function () nil) usage)) ; exits
(defun usage ()
  "Print accepted arguments and exit with the usage status."
  (format *error-output* "usage: alien ~A ~A FILE.ndjson~%"
    "[--only NAME]... [--limit N] [--skip N] [--verbose]"
    "[--profile OUT] [--profile-mode cpu|alloc]")
  (format *error-output* "       alien build [LAKE OPTIONS] [TARGET ...]~%")
  (sb-ext:exit :code 64))

(defun parse-count (s)
  "S, a command line argument, as a non-negative fixnum; else exit with usage."
  (let ((n (and s (ignore-errors (parse-integer s)))))
    (if (typep n '(and fixnum unsigned-byte)) n (usage))))

(defun profile-mode (value)
  "Parse a profiling mode or report a usage error."
  (cond ((string-equal value "cpu") :cpu)
        ((string-equal value "alloc") :alloc)
        (t (usage))))

(defun parse-options (args)
  "Parse ARGS into the input path, selection, verbosity, and profiling options."
  (let ((only '()) (limit nil) (skip 0) (verbose nil) (file nil) (profile nil) (mode :cpu))
    (loop while args
      do (let ((a (to-character-string (pop args))))
           (cond
             ((string= a "--only") (push (or (pop args) (usage)) only))
             ((string= a "--limit") (setf limit (parse-count (pop args))))
             ((string= a "--verbose") (setf verbose t))
             ((string= a "--skip") (setf skip (parse-count (pop args))))
             ((string= a "--profile") (setf profile (or (pop args) (usage))))
             ((string= a "--profile-mode")
              (setf mode (profile-mode (or (pop args) (usage)))))
             ((or file (and (> (length a) 0) (char= (char a 0) #\-))) (usage))
             (t (setf file a)))))
    (if file (values file only limit skip verbose profile mode) (usage))))

(defun init-cli-diagnostics ()
  "Enable the requested timing, perf-map, and garbage-collection diagnostics."
  (when (uiop:getenv "ALIEN_PERFMAP") (write-perf-map))
  (let ((s (uiop:getenv "ALIEN_SLOW")))
    (when (and s (> (length (the string s)) 0))
      (generic-arithmetic
       (setf *slow-threshold* (/ (float (the fixnum (parse-count s)) 1d0) 1000d0)))))
  (let ((f (uiop:getenv "ALIEN_GCFILE")))
    (when (and f (> (length (the string f)) 0)) (setf (sb-ext:gc-logfile) f))))

(defun check-cli-file (file only limit skip verbose profile mode)
  "Check a CLI input, collecting a profile when PROFILE names an output file."
  (flet ((run () (check-file file :only only :limit limit :skip skip :verbose verbose)))
    (if profile
        (let ((result nil))
          (call-with-profiling (lambda () (setf result (run))) profile mode)
          result)
        (run))))

(defun main (&optional (args (uiop:command-line-arguments)))
  "Configure and run a CLI check, then exit with its verdict."
  (when (equal (first args) "build")
    (sb-ext:exit :code (build-project (rest args) #'check) :abort t))
  (multiple-value-bind (file only limit skip verbose profile mode) (parse-options args)
    (init-cli-diagnostics)
    (tune-gc)
    (advise-dynamic-space)
    (let* ((*import-arena* (new-import-arena))
           (bad (check-cli-file file only limit skip verbose profile mode)))
      (sb-ext:exit :code (if (eql bad 0) 0 1) :abort nil))))

(defun exit-with-diagnostic (code prefix condition)
  "Print CONDITION under diagnostic PREFIX and exit immediately with CODE."
  (format *error-output* "~&~A: ~A~%" prefix condition)
  (sb-ext:exit :code code :abort t))

;;; Arena process contract: 0 accepts, 1 rejects an invalid declaration, 2
;;; declines unsupported input or insufficient resources, 3 reports fatal
;;; input/checker errors, 64 reports usage, and 130 reports interruption.
;;; Their diagnostic lines begin error:, declined:, fatal:, and usage:.
(defun toplevel ()
  "Run the executable entry point and implement the Arena process contract."
  (handler-case
      (unwind-protect (main)
        (nbe-release)
        (report-stats))
    (invalid-declaration (e)
      (exit-with-diagnostic 1 "error" e))
    (unsupported-export (e)
      (exit-with-diagnostic 2 "declined" e))
    (storage-condition (e)
      (exit-with-diagnostic 2 "declined" (format nil "resource exhausted (~A)" (type-of e))))
    (error (e)
      (exit-with-diagnostic 3 "fatal" e))
    (sb-sys:interactive-interrupt ()
      (sb-ext:exit :code 130 :abort t))))
