;;;; Golden-verdict tests: run build/alien on nano-lean's top-level fixtures and
;;;; compare the exit status with the "reference:" line of each .verdict file.
;;;; Run with (asdf:test-system :alien) after (asdf:make :alien).

(defpackage #:alien/tests/fixtures
  (:use #:common-lisp)
  (:import-from #:alien/src/io/offload #:release-import-pages)
  (:import-from #:alien/src/shared/package #:kernel-error)
  (:import-from #:alien/src/shared/level #:*level-zero* #:mk-succ)
  (:import-from #:alien/src/shared/name #:*anonymous* #:mk-name #:name-decl)
  (:import-from #:alien/src/shared/expr #:*prop* #:app-cache-slot #:expr-hash #:expr-info #:get-app-num-args
    #:mk-bvar #:mk-const #:mk-lam #:mk-pi #:raw-app #:shared-spine-p)
  (:import-from #:alien/src/shared/env #:cinfo-value #:make-cinfo)
  (:import-from #:alien/src/shared/sha256 #:sha256)
  (:import-from #:alien/src/inductive/primitive #:primitive-digest)
  (:import-from #:alien/src/nbe/eval #:ev)
  (:import-from #:alien/src/nbe/package #:infer #:vtype)
  (:import-from #:alien/src/nbe/value #:**app-memo** #:**empty-env** #:**id-sub** #:app-memo-index
    #:env-push #:fresh-local #:mk-app #:mk-sort #:nbe-release #:nbe-reset #:vneu-wh #:with-budget)
  (:export #:run-fixtures))

(in-package #:alien/tests/fixtures)

(defun fixture-dir ()
  "The directory containing nano-lean's reference fixtures."
  (asdf:system-relative-pathname "alien" "reference/nano-lean/tests/fixtures/"))

(defun executable ()
  "build/alien, or the executable that ALIEN_BIN names."
  (let ((bin (uiop:getenv "ALIEN_BIN")))
    (if (and bin (plusp (length bin)))
        (uiop:parse-native-namestring bin)
        (asdf:system-relative-pathname "alien" "build/alien"))))

(defun expected-verdict (verdict-file)
  "The reference checker's verdict, from a line such as \"reference: rejected: ...\"."
  (with-open-file (s verdict-file)
    (loop for line = (read-line s nil) while line
      do (cond
           ((uiop:string-prefix-p "reference: accepted" line) (return :accepted))
           ((uiop:string-prefix-p "reference: rejected" line) (return :rejected))
           ((uiop:string-prefix-p "reference: " line) (return :unsupported))))))

(defun actual-verdict (input)
  "Exit status 0 = accepted, 1 = rejected, 3 = rejected at import."
  (let ((args (list (uiop:native-namestring (executable)) (uiop:native-namestring input))))
    (multiple-value-bind (out err code)
        (uiop:run-program args :ignore-error-status t :output nil :error-output :string)
      (declare (ignore out))
      (values (case code (0 :accepted) ((1 3) :rejected) (t :error)) err))))

(defun verdict-files (dir supplied-dir-p)
  "Find reference verdicts and, for the default runs, the local fixtures."
  (let ((primary (directory (merge-pathnames "*.verdict" dir))))
    (if supplied-dir-p
        primary
        (let ((own-dir (asdf:system-relative-pathname "alien" "tests/fixtures/")))
          (append primary (directory (merge-pathnames "*.verdict" own-dir)))))))

(defun check-fixture (input verdict verbose)
  "Report any discrepancy between INPUT's actual and expected verdicts."
  (let ((expected (expected-verdict verdict)))
    (multiple-value-bind (actual err) (actual-verdict input)
      (let ((ok (eq expected actual)))
        (when (or verbose (not ok))
          (format t "~:[FAIL~;PASS~] ~A: expected ~(~A~), got ~(~A~)~%"
            ok (pathname-name input) expected actual))
        (unless ok (format t "~&~A~%" err))
        ok))))

(defun budget-test-application ()
  "Construct a well-typed neutral application whose result needs twelve Pi instantiations."
  (let* ((domain (alien/src/shared/expr:mk-sort (mk-succ *level-zero*)))
         (body (mk-bvar 0))
         (count 12))
    (dotimes (i count) (setf body (mk-pi domain body)))
    (let* ((type (ev **empty-env** **id-sub** body))
           (head (fresh-local type))
           (argument (mk-sort *level-zero*))
           (args (make-array count :initial-element argument)))
      (vtype head)
      (values (mk-app head args 0 count) argument))))

(defun check-spine-budget ()
  "A bounded probe exhausts its fuel before crossing a fresh dependent Pi spine."
  (nbe-reset)
  (unwind-protect
      (multiple-value-bind (value expected) (budget-test-application)
        (assert (eq (with-budget (1) (vtype value)) :exhausted))
        (assert (eq (vtype value) expected)))
    (nbe-release)))

(defun check-infer-app-memo-growth ()
  "Infer an open application at the first row beyond the current memo vector."
  (nbe-reset)
  (unwind-protect
      (let* ((row-size alien/src/nbe/value::+app-memo-row-size+)
             (domain (alien/src/shared/expr:mk-sort (mk-succ *level-zero*)))
             (type (ev **empty-env** **id-sub** (mk-pi domain (mk-bvar 0))))
             (argument (mk-sort *level-zero*))
             (env (env-push (env-push **empty-env** argument) (fresh-local type)))
             (f (mk-bvar 0))
             (a (mk-bvar 1))
             (first (alien/src/shared/expr:mk-app a f))
             (application (alien/src/shared/expr:mk-app f a)))
        (setf **app-memo** (make-array row-size :initial-element 0))
        (assert (zerop (app-memo-index first)))
        (let ((old **app-memo**))
          (assert (eq (infer env **id-sub** application :check) argument))
          (assert (not (eq old **app-memo**)))
          (assert (eq (infer env **id-sub** application :check) argument))))
    (nbe-release)))

(defun check-application-metadata ()
  "Exercise both field boundaries and a token update on an already wide application."
  (let* ((prop (alien/src/shared/expr:mk-sort *level-zero*))
         (wide-arity (ash 1 alien/src/shared/expr::+arity-bits+))
         (wide-token (ash 1 alien/src/shared/expr::+token-bits+)))
    (dolist (arity (list 1 (1- wide-arity) wide-arity most-positive-fixnum))
      (let ((app (alien/src/shared/expr::%mk-app 0 prop prop arity)))
        (dolist (token (list 0 (1- wide-token) wide-token most-positive-fixnum 8))
          (setf (app-cache-slot app) token)
          (assert (= arity (get-app-num-args app)))
          (assert (= token (app-cache-slot app))))))))

(defun imported-application (f a)
  "Construct one edge of an imported application DAG with the ordinary reuse hints."
  (raw-app f (expr-info f) a (expr-info a)))

(defun check-constant-spine ()
  "Evaluation and incremental application must intern the same spine, in argument order."
  (declare (notinline ev))
  (alien/src/cli/main::reset-state)
  (nbe-reset)
  (unwind-protect
      (let* ((f (mk-const (mk-name *anonymous* "f") nil))
             (head (ev **empty-env** **id-sub** f))
             (x (mk-sort *level-zero*))
             (y (fresh-local x))
             (env (env-push (env-push **empty-env** x) y))
             (term (imported-application (imported-application f (mk-bvar 1)) (mk-bvar 0)))
             (value (ev env **id-sub** term))
             (prefix (mk-app head (vector x) 0 1)))
        (assert (eq value (mk-app head (vector x y) 0 2)))
        (assert (eq value (mk-app prefix (vector y) 0 1)))
        (assert (not (eq value (mk-app head (vector y x) 0 2))))
        (assert (alien/src/nbe/value:vopen value)))
    (nbe-release)
    (alien/src/cli/main::reset-state)))

(defun check-worker-budget ()
  "Check both clamps and an interior point of the worker size policy."
  (flet ((budget (n) (alien/src/cli/main::worker-arena-budget n)))
    (assert (= (budget 8193) (ash 2 30)))
    (assert (= (budget (ash 3 17)) (ash 3 30)))
    (assert (= (budget most-positive-fixnum) (ash 5 30)))))

(defun shared-applications (middle)
  "Return two extensions of a shared prefix with MIDDLE as its second argument."
  (let* ((x (mk-bvar 1))
         (prefix (imported-application (imported-application (mk-bvar 0) x) middle))
         (hash (expr-hash prefix))
         (first (imported-application prefix x)))
    (assert (not (shared-spine-p prefix)))
    (let ((second (imported-application prefix (alien/src/shared/expr:mk-sort *level-zero*))))
      (assert (shared-spine-p prefix))
      (assert (= hash (expr-hash prefix)))
      (values first second prefix))))

(defun shared-prefix-env (x)
  "Bind a local of type (A B C : Type) -> A at index zero and X at index one."
  (let* ((u (alien/src/shared/expr:mk-sort (mk-succ *level-zero*)))
         (type (mk-pi u (mk-pi u (mk-pi u (mk-bvar 2)))))
         (f (fresh-local (ev **empty-env** **id-sub** type))))
    (env-push (env-push **empty-env** x) f)))

(defun check-shared-prefix ()
  "Recheck prefixes on changed captures and never promote an unchecked argument."
  (nbe-reset)
  (unwind-protect
      (let* ((x (mk-sort *level-zero*))
             (y (fresh-local (mk-sort (mk-succ *level-zero*))))
             (env (shared-prefix-env x)))
        (multiple-value-bind (one two prefix) (shared-applications (mk-bvar 1))
          (assert (eq x (infer env **id-sub** one :check)))
          (assert (plusp (app-cache-slot prefix)))
          (assert (eq x (infer env **id-sub** two :check)))
          (assert (eq y (infer (shared-prefix-env y) **id-sub** two :check))))
        (multiple-value-bind (one two) (shared-applications (mk-bvar 0))
          (assert (eq x (infer env **id-sub** one :only)))
          (assert
           (handler-case (progn (infer env **id-sub** two :check) nil)
             (kernel-error () t)))))
    (nbe-release)))

(defun check-cached-reductions ()
  "Missing or different cached forms are inconclusive. Coincident forms prove equality."
  (nbe-reset)
  (unwind-protect
      (let* ((x (mk-sort *level-zero*)) (y (mk-sort (mk-succ *level-zero*)))
             (f (fresh-local x)) (a (mk-app f (vector x) 0 1)) (b (mk-app f (vector y) 0 1)))
        (assert (not (alien/src/nbe/conv::cached-reduction-p a b)))
        (setf (vneu-wh a) x (vneu-wh b) y)
        (assert (not (alien/src/nbe/conv::cached-reduction-p a b)))
        (setf (vneu-wh b) x)
        (assert (alien/src/nbe/conv::cached-reduction-p a b))
        (setf (vneu-wh b) a)
        (assert (alien/src/nbe/conv::cached-reduction-p a b))
        (assert (alien/src/nbe/conv::cached-reduction-p b a)))
    (nbe-release)))

(defun check-digest-vectors ()
  "Check SHA-256 padding and compression against independent standard test vectors."
  (flet ((check (text expected)
           (assert (equal (sha256 (sb-ext:string-to-octets text :external-format :utf-8)) expected))))
    (check "" "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855")
    (check "abc" "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad")
    (check "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"
      "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1")))

(defun check-primitive-dependencies ()
  "Changing a referenced helper must invalidate a rule even if the root body stays identical."
  (alien/src/cli/main::reset-state)
  (unwind-protect
      (let* ((helper (mk-name *anonymous* "helper"))
             (type (mk-pi *prop* *prop*))
             (dependency (make-cinfo :kind :def :added t :name helper :type type
                :value (mk-lam *prop* (mk-bvar 0))))
             (root (make-cinfo :kind :def :name (mk-name *anonymous* "root")
                :type type :value (mk-const helper nil))))
        (setf (name-decl helper) dependency)
        (let ((original (primitive-digest root)))
          (assert (stringp original))
          (assert (equal original (primitive-digest root)))
          (setf (cinfo-value dependency) (mk-lam *prop* (mk-pi (mk-bvar 0) (mk-bvar 1))))
          (assert (not (equal original (primitive-digest root))))))
    (alien/src/cli/main::reset-state)))

#+(and linux (or x86-64 arm64))
(defun allocate-test-page ()
  "Allocate past the initial guard pages using objects below the separate allocation threshold."
  (loop repeat 128 for page = (make-array 4096 :element-type '(unsigned-byte 8))
        finally (return page)))

#+(and linux (or x86-64 arm64))
(defun check-file-arena ()
  "Verify that repeated page releases preserve both imported and subsequently modified data."
  (let* ((directory (uiop:native-namestring (uiop:temporary-directory)))
         (arena (alien/src/io/offload::file-arena directory (ash 1 23))))
    (assert (null (alien/src/io/offload::file-arena "/dev/null" (ash 1 23))))
    (unless arena (return-from check-file-arena :unavailable))
    (unwind-protect
        (let ((last (sb-vm:with-arena (arena) (allocate-test-page)))
              (start (alien/src/io/offload::backing-start arena)))
          (assert (< start (sb-kernel:get-lisp-obj-address last) (+ start (ash 1 23))))
          (dolist (value '(42 153))
            (fill last value)
            (assert (release-import-pages arena))
            (assert (every (lambda (x) (= value x)) last))))
      (sb-sys:without-gcing (sb-vm:destroy-arena arena)))))

(defun check-kernel-invariants ()
  "Run the in-process regression checks before the CLI fixtures."
  #+(and linux (or x86-64 arm64)) (check-file-arena)
  (check-worker-budget)
  (check-constant-spine)
  (check-application-metadata)
  (check-shared-prefix)
  (check-cached-reductions)
  (check-digest-vectors)
  (check-primitive-dependencies)
  (check-spine-budget)
  (check-infer-app-memo-growth))

(defun run-fixtures (&key (dir (fixture-dir) supplied-dir-p) (verbose t))
  "Return T when every fixture under DIR gets the reference verdict."
  (unless (probe-file (executable))
    (error "~A not found; build it first with (asdf:make :alien)" (executable)))
  (unless supplied-dir-p (check-kernel-invariants))
  (let ((pass 0) (fail 0))
    (dolist (verdict (verdict-files dir supplied-dir-p))
      (let ((input (make-pathname :type "ndjson" :defaults verdict)))
        (when (probe-file input)
          (if (check-fixture input verdict verbose) (incf pass) (incf fail)))))
    (format t "~D/~D fixtures matched~%" pass (+ pass fail))
    (zerop fail)))
