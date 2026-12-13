(defpackage #:alien/src/inductive/nat
  (:use #:common-lisp)
  (:import-from #:alien/src/shared/package #:kfail)
  (:import-from #:alien/src/shared/name #:*n-bool* #:*n-bool-false* #:*n-bool-true* #:*n-nat* #:*n-nat-succ*
    #:*n-nat-zero* #:mk-name #:name-nat-op)
  (:import-from #:alien/src/shared/level #:*level-zero* #:mk-succ)
  (:import-from #:alien/src/shared/expr #:expr-equal #:mk-app #:mk-const #:mk-fvar #:mk-pi #:mk-sort)
  (:import-from #:alien/src/shared/env #:cinfo-all #:cinfo-ctors #:cinfo-kind #:cinfo-lparams #:cinfo-name
    #:cinfo-native-nat-op #:cinfo-type #:cinfo-value #:find-const #:get-const)
  (:import-from #:alien/src/inductive/tc #:is-def-eq #:with-lparams)
  (:import-from #:alien/src/inductive/primitive #:known-primitive-p)
  (:export #:certify-nat-operation))

(in-package #:alien/src/inductive/nat)

(defun constant-term (name)
  "Build a monomorphic constant application with no arguments."
  (mk-const name nil))

(defun binary (f x y)
  "Apply F to X and Y."
  (mk-app (mk-app f x) y))

(defun successor (x)
  "Build Nat.succ X."
  (mk-app (constant-term *n-nat-succ*) x))

(defun check-literal-family (name first second second-type)
  "Require a checked two-constructor family with the literal representation used by the reducer."
  (let ((c (get-const name)))
    (unless (and (eq (cinfo-kind c) :induct) (null (cinfo-lparams c))
                (equal (cinfo-all c) (list name)) (equal (cinfo-ctors c) (list first second))
                (expr-equal (cinfo-type c) (mk-sort (mk-succ *level-zero*)))
                (expr-equal (cinfo-type (get-const first)) (constant-term name))
                (expr-equal (cinfo-type (get-const second)) second-type))
      (kfail "invalid literal family ~A" name))))

(defun check-nat-signature (c op nat)
  "Validate the operand and result types before comparing any open terms."
  (check-literal-family *n-nat* *n-nat-zero* *n-nat-succ* (mk-pi nat nat))
  (let ((result nat))
    (when (member op '(:ble :beq))
      (setf result (constant-term *n-bool*))
      (check-literal-family *n-bool* *n-bool-false* *n-bool-true* result))
    (unless (and (eq (cinfo-kind c) :def) (null (cinfo-lparams c))
                (expr-equal (cinfo-type c) (mk-pi nat (mk-pi nat result))))
      (kfail "invalid native Nat signature"))))

(defun certified-operation (suffix op)
  "Refer only to an earlier operation whose equations have already been checked."
  (let ((name (mk-name *n-nat* suffix)))
    (unless (eq (cinfo-native-nat-op (get-const name)) op)
      (kfail "unverified Nat dependency ~A" name))
    (constant-term name)))

(defun check-subtraction (f x y zero)
  "Verify predecessor as well as both subtraction equations."
  (let* ((name (mk-name *n-nat* "pred")) (c (get-const name))
         (pred (constant-term name)) (nat (constant-term *n-nat*)))
    (and (null (cinfo-lparams c)) (expr-equal (cinfo-type c) (mk-pi nat nat))
         (is-def-eq (mk-app pred zero) zero)
         (is-def-eq (mk-app pred (successor x)) x)
         (is-def-eq (binary f x zero) x)
         (is-def-eq (binary f x (successor y)) (mk-app pred (binary f x y))))))

(defun check-comparison (op f x y zero)
  "Verify the exhaustive constructor equations for Boolean equality or order."
  (let ((yes (constant-term *n-bool-true*)) (no (constant-term *n-bool-false*))
        (sx (successor x)) (sy (successor y)))
    (and (if (eq op :ble)
             (is-def-eq (binary f zero y) yes)
             (and (is-def-eq (binary f zero zero) yes)
                (is-def-eq (binary f zero sy) no)))
         (is-def-eq (binary f sx zero) no)
         (is-def-eq (binary f sx sy) (binary f x y)))))

(defun nat-equations-p (op f x y)
  "Check the base and successor cases on rigid variables, with F still folded only by its body."
  (let* ((zero (constant-term *n-nat-zero*)) (one (successor zero)) (two (successor one))
         (base (binary f x zero)) (step (binary f x (successor y))) (previous (binary f x y)))
    (case op
      (:add (and (is-def-eq base x) (is-def-eq step (successor previous))))
      (:mul (and (is-def-eq base zero)
                (is-def-eq step (binary (certified-operation "add" :add) previous x))))
      (:pow (and (is-def-eq base one)
                (is-def-eq step (binary (certified-operation "mul" :mul) previous x))))
      (:sub (check-subtraction f x y zero))
      ((:ble :beq) (check-comparison op f x y zero))
      (:shl (and (is-def-eq base x)
                (is-def-eq step (binary f (binary (certified-operation "mul" :mul) two x) y))))
      (:shr (and (is-def-eq base x)
                (is-def-eq step (binary (certified-operation "div" :div) previous two)))))))

(defun certified-div-p ()
  "A shift-right step is justified only if the division rule has also been verified."
  (let ((c (find-const (mk-name *n-nat* "div"))))
    (and c (eq (cinfo-native-nat-op c) :div))))

(defun certify-nat-operation (c)
  "Grant a binary folding rule only after checking C's body with no access to its own shortcut."
  (let ((op (name-nat-op (cinfo-name c))) (nat (constant-term *n-nat*)))
    (with-lparams (nil)
      (check-nat-signature c op nat)
      (cond
        ((member op '(:div :mod :gcd :land :lor :xor))
         (when (known-primitive-p op c) (setf (cinfo-native-nat-op c) op)))
        ((and (eq op :shr) (not (certified-div-p))) nil)
        ((nat-equations-p op (cinfo-value c) (mk-fvar nat) (mk-fvar nat))
         (setf (cinfo-native-nat-op c) op))
        (t (kfail "invalid defining equations for native Nat operation"))))))
