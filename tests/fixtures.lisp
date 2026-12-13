;;;; Golden-verdict tests: run build/alien on nano-lean's top-level fixtures and
;;;; compare the exit status with the "reference:" line of each .verdict file.
;;;; Run with (asdf:test-system :alien) after (asdf:make :alien).

(defpackage #:alien/tests/fixtures
  (:use #:common-lisp)
  (:import-from #:alien/src/shared/level #:*level-zero* #:mk-succ)
  (:import-from #:alien/src/shared/name #:*anonymous* #:mk-name #:name-decl)
  (:import-from #:alien/src/shared/expr #:*prop* #:mk-bvar #:mk-const #:mk-lam #:mk-pi)
  (:import-from #:alien/src/shared/env #:cinfo-value #:make-cinfo)
  (:import-from #:alien/src/shared/sha256 #:sha256)
  (:import-from #:alien/src/inductive/primitive #:primitive-digest)
  (:import-from #:alien/src/nbe/eval #:ev)
  (:import-from #:alien/src/nbe/package #:infer #:vtype)
  (:import-from #:alien/src/nbe/value #:**app-memo** #:**empty-env** #:**id-sub** #:app-memo-index
    #:env-push #:fresh-local #:mk-app #:mk-sort #:nbe-release #:nbe-reset #:with-budget)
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

(defun run-fixtures (&key (dir (fixture-dir) supplied-dir-p) (verbose t))
  "Return T when every fixture under DIR gets the reference verdict."
  (unless (probe-file (executable))
    (error "~A not found; build it first with (asdf:make :alien)" (executable)))
  (unless supplied-dir-p
    (check-digest-vectors)
    (check-primitive-dependencies)
    (check-spine-budget)
    (check-infer-app-memo-growth))
  (let ((pass 0) (fail 0))
    (dolist (verdict (verdict-files dir supplied-dir-p))
      (let ((input (make-pathname :type "ndjson" :defaults verdict)))
        (when (probe-file input)
          (if (check-fixture input verdict verbose) (incf pass) (incf fail)))))
    (format t "~D/~D fixtures matched~%" pass (+ pass fail))
    (zerop fail)))
