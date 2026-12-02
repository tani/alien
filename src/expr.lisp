(in-package #:klean)

;;; Expressions. All non-fvar nodes are hash-consed into one of two tables:
;;; the permanent table (imported terms) and a per-declaration scratch table
;;; that is reset after each declaration is checked. Within one declaration,
;;; structurally equal terms are EQ. Binder names / binder info are carried
;;; for printing only and are ignored by hashing and equality.

(defconstant +has-fvar+ 1)
(defconstant +has-lparam+ 2)
(defconstant +has-free-fvar+ 4)
(defconstant +temp+ 8)           ; node (or a descendant) lives in the scratch table / is an fvar  ; an fvar that is not a let with a closed value

(defstruct (expr (:constructor nil) (:copier nil))
  (hash 0 :type (and fixnum unsigned-byte))
  (bvr 0 :type (unsigned-byte 32))      ; loose bound variable range
  (flags 0 :type (unsigned-byte 8)))

(defstruct (bvar (:include expr) (:constructor %mk-bvar (hash bvr flags idx)) (:copier nil))
  (idx 0 :type fixnum))
(defstruct (sort (:include expr) (:constructor %mk-sort (hash bvr flags level)) (:copier nil))
  (level nil :type level))
(defstruct (const (:include expr) (:constructor %mk-const (hash bvr flags name levels)) (:copier nil))
  (name nil :type name)
  (levels nil :type list))
(defstruct (app (:include expr) (:constructor %mk-app (hash bvr flags fn arg)) (:copier nil))
  (fn nil :type expr)
  (arg nil :type expr))
(defstruct (binder (:include expr) (:constructor nil) (:copier nil))
  (dom nil :type expr)
  (body nil :type expr)
  (bname nil)
  (bi :default :type symbol))
(defstruct (lam (:include binder) (:constructor %mk-lam (hash bvr flags dom body bname bi)) (:copier nil)))
(defstruct (pi (:include binder) (:constructor %mk-pi (hash bvr flags dom body bname bi)) (:copier nil)))
(defstruct (let-e (:include expr) (:constructor %mk-let (hash bvr flags type val body bname)) (:copier nil))
  (type nil :type expr)
  (val nil :type expr)
  (body nil :type expr)
  (bname nil))
(defstruct (natlit (:include expr) (:constructor %mk-natlit (hash bvr flags val)) (:copier nil))
  (val 0 :type unsigned-byte))
(defstruct (strlit (:include expr) (:constructor %mk-strlit (hash bvr flags val)) (:copier nil))
  (val "" :type simple-string))
(defstruct (proj (:include expr) (:constructor %mk-proj (hash bvr flags sname idx struct)) (:copier nil))
  (sname nil :type name)
  (idx 0 :type fixnum)
  (struct nil :type expr))
(defstruct (fvar (:include expr) (:constructor %mk-fvar (hash bvr flags id type value bname)) (:copier nil))
  (id 0 :type fixnum)
  (type nil)
  (value nil)
  (bname nil))

(declaim (inline has-fvar-p has-lparam-p has-loose-bvars-p has-free-fvar-p))
(defun has-free-fvar-p (e) (logtest (expr-flags e) +has-free-fvar+))
(defun has-fvar-p (e) (logtest (expr-flags e) +has-fvar+))
(defun has-lparam-p (e) (logtest (expr-flags e) +has-lparam+))
(defun has-loose-bvars-p (e) (/= 0 (expr-bvr e)))

;;; ------------------------------------------------------------------
;;; Hash-consing tables (open addressing, linear probing)

(deftype hvec () '(simple-array fixnum (*)))

(defstruct (htab (:constructor %make-htab (vec hashes)))
  (vec nil :type simple-vector)
  (hashes nil :type hvec)               ; parallel hash array, -1 = empty
  (count 0 :type fixnum))

(defun make-htab (&optional (size 1024))
  (%make-htab (make-array size :initial-element nil)
              (make-array size :element-type 'fixnum :initial-element -1)))

(defvar *perm-tab* (make-htab (expt 2 24)))
(defvar *temp-tab* (make-htab 4096))
(defvar *intern-perm* t "When true, new nodes go into the permanent table.")

(defun htab-grow (tab)
  (let* ((old (htab-vec tab))
         (oldh (htab-hashes tab))
         (n (* 2 (length old)))
         (new (make-array n :initial-element nil))
         (newh (make-array n :element-type 'fixnum :initial-element -1))
         (mask (1- n)))
    (declare (simple-vector old new) (hvec oldh newh) (fixnum n mask))
    (loop for i fixnum below (length old)
          for x = (svref old i)
          when x do (let* ((h (aref oldh i)) (j (logand h mask)))
                      (declare (fixnum j h))
                      (loop while (svref new j) do (setf j (logand (1+ j) mask)))
                      (setf (svref new j) x (aref newh j) h)))
    (setf (htab-vec tab) new (htab-hashes tab) newh)))

(defun htab-reserve (tab n)
  "Grow TAB so that it holds N entries without further growth."
  (loop while (> (* 2 n) (length (htab-vec tab))) do (htab-grow tab)))

(defun htab-insert (tab x)
  (declare (optimize (speed 3) (safety 0)))
  (when (> (* 2 (htab-count tab)) (length (htab-vec tab))) (htab-grow tab))
  (let* ((vec (htab-vec tab)) (hs (htab-hashes tab)) (mask (1- (length vec)))
         (h (expr-hash x))
         (i (logand h mask)))
    (declare (fixnum i mask h) (hvec hs))
    (loop while (svref vec i) do (setf i (logand (1+ i) mask)))
    (setf (svref vec i) x (aref hs i) h)
    (incf (htab-count tab))
    x))

(defun reset-temp-tab ()
  (let ((n (htab-count *temp-tab*)))
    (when (> n 0)
      (let ((size (max 4096 (ash 1 (integer-length (* 3 n))))))
        (if (= size (length (htab-vec *temp-tab*)))
            (progn (fill (htab-vec *temp-tab*) nil)
                   (fill (htab-hashes *temp-tab*) -1)
                   (setf (htab-count *temp-tab*) 0))
            (setf *temp-tab* (make-htab size)))))))

(defmacro probe-tab (tab h (x) test)
  "Search TAB for an entry with hash H satisfying TEST (with X bound)."
  (let ((vec (gensym)) (hs (gensym)) (mask (gensym)) (i (gensym)) (eh (gensym)))
    `(let* ((,vec (htab-vec ,tab)) (,hs (htab-hashes ,tab))
            (,mask (1- (length ,vec))) (,i (logand ,h ,mask)))
       (declare (fixnum ,i ,mask) (simple-vector ,vec) (hvec ,hs))
       (loop (let ((,eh (aref ,hs ,i)))
               (declare (fixnum ,eh))
               (cond ((= ,eh -1) (return nil))
                     ((= ,eh ,h)
                      (let ((,x (svref ,vec ,i)))
                        (when ,test (return ,x))))))
             (setf ,i (logand (1+ ,i) ,mask))))))

(defmacro truly-the (type x) `(sb-ext:truly-the ,type ,x))

(defmacro hashcons (hashform type (x) test make &optional (child-flags 0))
  "MAKE is evaluated with X bound to the hash and FL bound to the node flags
(child flags, plus +temp+ when the node goes to the scratch table)."
  (let ((h (gensym)) (cf (gensym)))
    `(let ((,h ,hashform) (,cf ,child-flags))
       (declare (type (and fixnum unsigned-byte) ,h) (type fixnum ,cf))
       (or (and (not *intern-perm*)
                (probe-tab *temp-tab* ,h (,x) (and (typep ,x ',type) (let ((,x (truly-the ,type ,x))) ,test))))
           (and (not (logtest ,cf +temp+))
                (probe-tab *perm-tab* ,h (,x) (and (typep ,x ',type) (let ((,x (truly-the ,type ,x))) ,test))))
           (htab-insert (if *intern-perm* *perm-tab* *temp-tab*)
                        (let ((,x ,h) (fl (if *intern-perm* ,cf (logior ,cf +temp+))))
                          (declare (ignorable ,x) (type fixnum fl))
                          ,make))))))

(declaim (inline bvr-of))
(defun lower-bvr (n) (if (> n 0) (1- n) 0))

;;; ------------------------------------------------------------------
;;; Constructors

(defvar *bvar-cache* (make-array 64 :initial-element nil :adjustable t :fill-pointer 0))

(defun mk-bvar (i)
  (declare (fixnum i))
  (hashcons (mix 3 i) bvar (x) (= (bvar-idx x) i)
            (%mk-bvar x (1+ i) fl i)))

(defun levels-hash (ls)
  (let ((h 29))
    (dolist (l ls h) (setf h (mix h (level-hash l))))))

(defun mk-sort (l)
  (hashcons (mix 5 (level-hash l)) sort (x) (eq (sort-level x) l)
            (%mk-sort x 0 fl l)
            (if (level-has-param l) +has-lparam+ 0)))

(defun mk-const (n ls)
  (hashcons (mix (mix 7 (name-hash n)) (levels-hash ls)) const (x)
            (and (eq (const-name x) n) (let ((a (const-levels x)) (b ls))
                                         (loop (cond ((null a) (return (null b)))
                                                     ((null b) (return nil))
                                                     ((not (eq (pop a) (pop b))) (return nil))))))
            (%mk-const x 0 fl n ls)
            (if (some #'level-has-param ls) +has-lparam+ 0)))

(defun mk-app (f a)
  (declare (type expr f a))
  (hashcons (mix (mix 9 (expr-hash f)) (expr-hash a)) app (x)
            (and (eq (app-fn x) f) (eq (app-arg x) a))
            (%mk-app x (max (expr-bvr f) (expr-bvr a)) fl f a)
            (logior (expr-flags f) (expr-flags a))))

(defun mk-lam (dom body &optional bname (bi :default))
  (declare (type expr dom body))
  (hashcons (mix (mix 15 (expr-hash dom)) (expr-hash body)) lam (x)
            (and (eq (binder-dom x) dom) (eq (binder-body x) body))
            (%mk-lam x (max (expr-bvr dom) (lower-bvr (expr-bvr body))) fl dom body bname bi)
            (logior (expr-flags dom) (expr-flags body))))

(defun mk-pi (dom body &optional bname (bi :default))
  (declare (type expr dom body))
  (hashcons (mix (mix 17 (expr-hash dom)) (expr-hash body)) pi (x)
            (and (eq (binder-dom x) dom) (eq (binder-body x) body))
            (%mk-pi x (max (expr-bvr dom) (lower-bvr (expr-bvr body))) fl dom body bname bi)
            (logior (expr-flags dom) (expr-flags body))))

(defun mk-binder (lamp dom body &optional bname (bi :default))
  (if lamp (mk-lam dom body bname bi) (mk-pi dom body bname bi)))

(defun mk-let (type val body &optional bname)
  (declare (type expr type val body))
  (hashcons (mix (mix (mix 19 (expr-hash type)) (expr-hash val)) (expr-hash body)) let-e (x)
            (and (eq (let-e-type x) type) (eq (let-e-val x) val) (eq (let-e-body x) body))
            (%mk-let x (max (expr-bvr type) (expr-bvr val) (lower-bvr (expr-bvr body))) fl
                     type val body bname)
            (logior (expr-flags type) (expr-flags val) (expr-flags body))))

(defun mk-natlit (n)
  (declare (type unsigned-byte n))
  (hashcons (mix 21 (logand (sxhash n) most-positive-fixnum)) natlit (x) (= (natlit-val x) n)
            (%mk-natlit x 0 fl n)))

(defun mk-strlit (s)
  (let ((s (coerce s 'simple-string)))
    (hashcons (mix 23 (logand (sxhash s) most-positive-fixnum)) strlit (x) (string= (strlit-val x) s)
              (%mk-strlit x 0 fl s))))

(defun mk-proj (sname idx struct)
  (declare (type expr struct) (fixnum idx))
  (hashcons (mix (mix (mix 25 (name-hash sname)) idx) (expr-hash struct)) proj (x)
            (and (eq (proj-sname x) sname) (= (proj-idx x) idx) (eq (proj-struct x) struct))
            (%mk-proj x (expr-bvr struct) fl sname idx struct)
            (expr-flags struct)))

(defvar *fvar-counter* 0)
(declaim (type fixnum *fvar-counter*))

(defun mk-fvar (type &optional value bname)
  (let ((id (incf *fvar-counter*)))
    (%mk-fvar (mix 27 id) 0
              (if (and value (not (logtest (expr-flags value) +has-free-fvar+)))
                  (logior +has-fvar+ +temp+)
                  (logior +has-fvar+ +has-free-fvar+ +temp+))
              id type value bname)))

(defvar *prop* nil)
(defvar *type0* nil)

;;; ------------------------------------------------------------------
;;; Application helpers

(defun mk-app-list (f args)
  (dolist (a args f) (setf f (mk-app f a))))

(defun mk-app-vec (f args &optional (start 0) (end (length args)))
  (declare (simple-vector args) (fixnum start end))
  (loop for i from start below end do (setf f (mk-app f (svref args i))))
  f)

(declaim (inline get-app-fn))
(defun get-app-fn (e)
  (loop while (app-p e) do (setf e (app-fn e)))
  e)

(defun get-app-num-args (e)
  (let ((n 0)) (declare (fixnum n))
    (loop while (app-p e) do (setf e (app-fn e)) (incf n))
    n))

(defun get-app-args (e)
  "Return (values head args-simple-vector)."
  (let* ((n (get-app-num-args e))
         (v (make-array n)))
    (loop for i downfrom (1- n) to 0
          do (setf (svref v i) (app-arg e) e (app-fn e)))
    (values e v)))

(defun get-app-args-list (e)
  (let ((args '()))
    (loop while (app-p e) do (push (app-arg e) args) (setf e (app-fn e)))
    (values e args)))

(defun is-const-of (e n) (and (const-p e) (eq (const-name e) n)))

(defun is-app-of (e n nargs)
  (and (= (get-app-num-args e) nargs) (is-const-of (get-app-fn e) n)))

;;; ------------------------------------------------------------------
;;; Substitution. A tiny per-call memo is only allocated when the
;;; traversal gets large, so small instantiations stay allocation-light.

(defmacro with-memo ((lookup store) &body body)
  "Provide (LOOKUP node off) and (STORE node off result) local macros backed
by a lazily created EQ hash table."
  (let ((tab (gensym)) (cnt (gensym)))
    `(let ((,tab nil) (,cnt 0))
       (declare (fixnum ,cnt))
       (flet ((,lookup (node off)
                (if ,tab
                    (cdr (assoc off (gethash node ,tab) :test #'eql))
                    (progn (when (> (incf ,cnt) 64)
                             (setf ,tab (make-hash-table :test 'eq :size 256)))
                           nil)))
              (,store (node off r)
                (when ,tab (push (cons off r) (gethash node ,tab)))
                r))
         (declare (inline ,lookup ,store) (ignorable #',lookup #',store))
         ,@body))))

(defun lift-loose (e s &optional (d 0))
  "Increase loose bvars >= d by s."
  (declare (fixnum s d))
  (if (or (= s 0) (<= (expr-bvr e) d))
      e
      (with-memo (lookup store)
        (labels ((go1 (e d)
                   (declare (fixnum d))
                   (if (<= (expr-bvr e) d)
                       e
                       (or (lookup e d)
                           (store e d
                                  (etypecase e
                                    (bvar (mk-bvar (+ (bvar-idx e) s)))
                                    (app (mk-app (go1 (app-fn e) d) (go1 (app-arg e) d)))
                                    (lam (mk-lam (go1 (binder-dom e) d) (go1 (binder-body e) (1+ d))
                                                 (binder-bname e) (binder-bi e)))
                                    (pi (mk-pi (go1 (binder-dom e) d) (go1 (binder-body e) (1+ d))
                                               (binder-bname e) (binder-bi e)))
                                    (let-e (mk-let (go1 (let-e-type e) d) (go1 (let-e-val e) d)
                                                   (go1 (let-e-body e) (1+ d)) (let-e-bname e)))
                                    (proj (mk-proj (proj-sname e) (proj-idx e) (go1 (proj-struct e) d)))))))))
          (go1 e d)))))

(defun instantiate-rev (e subst &optional (n (length subst)))
  "Replace loose bvar j (relative) by subst[n-1-j] for j<n; lower others by n."
  (declare (simple-vector subst) (fixnum n))
  (if (or (= n 0) (not (has-loose-bvars-p e)))
      e
      (with-memo (lookup store)
        (labels ((go1 (e d)
                   (declare (fixnum d))
                   (if (<= (expr-bvr e) d)
                       e
                       (or (lookup e d)
                           (store e d
                                  (etypecase e
                                    (bvar (let ((j (- (bvar-idx e) d)))
                                            (if (< j n)
                                                (lift-loose (svref subst (- n 1 j)) d)
                                                (mk-bvar (- (bvar-idx e) n)))))
                                    (app (mk-app (go1 (app-fn e) d) (go1 (app-arg e) d)))
                                    (lam (mk-lam (go1 (binder-dom e) d) (go1 (binder-body e) (1+ d))
                                                 (binder-bname e) (binder-bi e)))
                                    (pi (mk-pi (go1 (binder-dom e) d) (go1 (binder-body e) (1+ d))
                                               (binder-bname e) (binder-bi e)))
                                    (let-e (mk-let (go1 (let-e-type e) d) (go1 (let-e-val e) d)
                                                   (go1 (let-e-body e) (1+ d)) (let-e-bname e)))
                                    (proj (mk-proj (proj-sname e) (proj-idx e) (go1 (proj-struct e) d)))))))))
          (go1 e 0)))))

(defun instantiate1 (e v)
  (let ((s (make-array 1))) (setf (svref s 0) v) (instantiate-rev e s 1)))

(defun instantiate-list (e args)
  "Instantiate with ARGS in application order (first arg = outermost binder)."
  (instantiate-rev e (coerce args 'simple-vector)))

(defun abstract-fvars (e fvars &optional (n (length fvars)))
  "Replace fvars[k] by bvar (d + n-1-k)."
  (declare (simple-vector fvars) (fixnum n))
  (if (or (= n 0) (not (has-fvar-p e)))
      e
      (with-memo (lookup store)
        (labels ((go1 (e d)
                   (declare (fixnum d))
                   (if (not (has-fvar-p e))
                       e
                       (or (lookup e d)
                           (store e d
                                  (etypecase e
                                    (fvar (let ((k (position e fvars :end n :test #'eq)))
                                            (if k (mk-bvar (+ d (- n 1 k))) e)))
                                    (app (mk-app (go1 (app-fn e) d) (go1 (app-arg e) d)))
                                    (lam (mk-lam (go1 (binder-dom e) d) (go1 (binder-body e) (1+ d))
                                                 (binder-bname e) (binder-bi e)))
                                    (pi (mk-pi (go1 (binder-dom e) d) (go1 (binder-body e) (1+ d))
                                               (binder-bname e) (binder-bi e)))
                                    (let-e (mk-let (go1 (let-e-type e) d) (go1 (let-e-val e) d)
                                                   (go1 (let-e-body e) (1+ d)) (let-e-bname e)))
                                    (proj (mk-proj (proj-sname e) (proj-idx e) (go1 (proj-struct e) d)))))))))
          (go1 e 0)))))

(defun replace-fvars (e fvars vals)
  "Substitute closed-ish values for fvars."
  (instantiate-rev (abstract-fvars e fvars) vals))

(defun mk-binding-fvars (lamp fvars body)
  "Close BODY over FVARS (vector, outermost first) as lambdas or pis."
  (declare (simple-vector fvars))
  (let* ((n (length fvars))
         (r (abstract-fvars body fvars n)))
    (loop for i downfrom (1- n) to 0
          do (let* ((fv (svref fvars i))
                    (ty (abstract-fvars (fvar-type fv) fvars i)))
               (setf r (if (fvar-value fv)
                           (mk-let ty (abstract-fvars (fvar-value fv) fvars i) r (fvar-bname fv))
                           (mk-binder lamp ty r (fvar-bname fv))))))
    r))

(defun mk-pi-fvars (fvars body) (mk-binding-fvars nil (coerce fvars 'simple-vector) body))
(defun mk-lambda-fvars (fvars body) (mk-binding-fvars t (coerce fvars 'simple-vector) body))

(defun instantiate-lparams (e params levels)
  (if (or (null params) (not (has-lparam-p e)))
      e
      (let ((cache (make-hash-table :test 'eq)))
        (labels ((lv (l) (level-instantiate l params levels))
                 (go1 (e)
                   (if (not (has-lparam-p e))
                       e
                       (or (gethash e cache)
                           (setf (gethash e cache)
                                 (etypecase e
                                   (sort (mk-sort (lv (sort-level e))))
                                   (const (mk-const (const-name e) (mapcar #'lv (const-levels e))))
                                   (app (mk-app (go1 (app-fn e)) (go1 (app-arg e))))
                                   (lam (mk-lam (go1 (binder-dom e)) (go1 (binder-body e))
                                                (binder-bname e) (binder-bi e)))
                                   (pi (mk-pi (go1 (binder-dom e)) (go1 (binder-body e))
                                              (binder-bname e) (binder-bi e)))
                                   (let-e (mk-let (go1 (let-e-type e)) (go1 (let-e-val e))
                                                  (go1 (let-e-body e)) (let-e-bname e)))
                                   (proj (mk-proj (proj-sname e) (proj-idx e) (go1 (proj-struct e))))
                                   (fvar e)))))))
          (go1 e)))))

(defun expr-has-const-p (e pred)
  "Does E contain a constant whose name satisfies PRED?"
  (let ((seen (make-hash-table :test 'eq)))
    (labels ((go1 (e)
               (unless (gethash e seen)
                 (setf (gethash e seen) t)
                 (typecase e
                   (const (when (funcall pred (const-name e)) (return-from expr-has-const-p t)))
                   (app (go1 (app-fn e)) (go1 (app-arg e)))
                   (binder (go1 (binder-dom e)) (go1 (binder-body e)))
                   (let-e (go1 (let-e-type e)) (go1 (let-e-val e)) (go1 (let-e-body e)))
                   (proj (go1 (proj-struct e)))))))
      (go1 e) nil)))

(defun expr-has-fvar-in (e fvset)
  "Does E contain any fvar in the list FVSET?"
  (and (has-fvar-p e)
       (let ((seen (make-hash-table :test 'eq)))
         (labels ((go1 (e)
                    (when (and (has-fvar-p e) (not (gethash e seen)))
                      (setf (gethash e seen) t)
                      (typecase e
                        (fvar (when (member e fvset :test #'eq) (return-from expr-has-fvar-in t)))
                        (app (go1 (app-fn e)) (go1 (app-arg e)))
                        (binder (go1 (binder-dom e)) (go1 (binder-body e)))
                        (let-e (go1 (let-e-type e)) (go1 (let-e-val e)) (go1 (let-e-body e)))
                        (proj (go1 (proj-struct e)))))))
           (go1 e) nil))))

;;; Structural equality (EQ fast path; full check needed across the temp-table reset).
(defun expr-equal (a b)
  (or (eq a b)
      (and (= (expr-hash a) (expr-hash b))
           (typecase a
             (bvar (and (bvar-p b) (= (bvar-idx a) (bvar-idx b))))
             (sort (and (sort-p b) (eq (sort-level a) (sort-level b))))
             (const (and (const-p b) (eq (const-name a) (const-name b))
                         (equal (const-levels a) (const-levels b))))
             (app (and (app-p b) (expr-equal (app-fn a) (app-fn b)) (expr-equal (app-arg a) (app-arg b))))
             (lam (and (lam-p b) (expr-equal (binder-dom a) (binder-dom b))
                       (expr-equal (binder-body a) (binder-body b))))
             (pi (and (pi-p b) (expr-equal (binder-dom a) (binder-dom b))
                      (expr-equal (binder-body a) (binder-body b))))
             (let-e (and (let-e-p b) (expr-equal (let-e-type a) (let-e-type b))
                         (expr-equal (let-e-val a) (let-e-val b)) (expr-equal (let-e-body a) (let-e-body b))))
             (natlit (and (natlit-p b) (= (natlit-val a) (natlit-val b))))
             (strlit (and (strlit-p b) (string= (strlit-val a) (strlit-val b))))
             (proj (and (proj-p b) (eq (proj-sname a) (proj-sname b)) (= (proj-idx a) (proj-idx b))
                        (expr-equal (proj-struct a) (proj-struct b))))
             (t nil)))))

;;; ------------------------------------------------------------------
;;; Printing (for diagnostics only)

(defun expr-to-string (e &optional (depth 12))
  (with-output-to-string (s)
    (labels ((p (e d)
               (if (<= d 0)
                   (write-string "…" s)
                   (etypecase e
                     (bvar (format s "#~D" (bvar-idx e)))
                     (fvar (format s "~A@~D" (or (fvar-bname e) "x") (fvar-id e)))
                     (sort (format s "Sort ~A" (level-to-string (sort-level e))))
                     (const (format s "~A" (name-to-string (const-name e)))
                      (when (const-levels e)
                        (format s ".{~{~A~^, ~}}" (mapcar #'level-to-string (const-levels e)))))
                     (app (multiple-value-bind (f args) (get-app-args-list e)
                            (write-string "(" s) (p f (1- d))
                            (dolist (a args) (write-string " " s) (p a (1- d)))
                            (write-string ")" s)))
                     (lam (write-string "(fun " s) (p (binder-dom e) (1- d)) (write-string " => " s)
                      (p (binder-body e) (1- d)) (write-string ")" s))
                     (pi (write-string "((" s) (p (binder-dom e) (1- d)) (write-string ") -> " s)
                      (p (binder-body e) (1- d)) (write-string ")" s))
                     (let-e (write-string "(let " s) (p (let-e-type e) (1- d)) (write-string " := " s)
                      (p (let-e-val e) (1- d)) (write-string "; " s) (p (let-e-body e) (1- d))
                      (write-string ")" s))
                     (natlit (format s "~D" (natlit-val e)))
                     (strlit (format s "~S" (strlit-val e)))
                     (proj (p (proj-struct e) (1- d)) (format s ".~D" (1+ (proj-idx e))))))))
      (p e depth))))

(defmethod print-object ((e expr) s) (write-string (expr-to-string e 6) s))
