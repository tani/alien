theory Lean_Declaration
  imports Lean_Inductive_Block
begin

section \<open>Checked declarations\<close>

definition unused_name :: "environment \<Rightarrow> name \<Rightarrow> bool" where
  "unused_name env n \<longleftrightarrow> n \<noteq> Anonymous \<and> get_const env n = None"

definition check_header :: "environment \<Rightarrow> header \<Rightarrow> level checked" where
  "check_header env h = do {
    require (unused_name env (decl_name h)) (STR ''duplicate or anonymous declaration name'');
    require (distinct (level_params h)) (STR ''duplicate universe parameter'');
    sort_of True (context_of h) (decl_type h)
  }"

definition check_body :: "environment \<Rightarrow> header \<Rightarrow> expr \<Rightarrow> unit outcome" where
  "check_body env h e = check_type env (context_of h) e (decl_type h)"

definition seal_after :: "environment \<Rightarrow> header \<Rightarrow> kind \<Rightarrow> 'a checked \<Rightarrow> environment outcome" where
  "seal_after env h k check =
    run_computation (dispatch env) (do {check; accept (put_const h k env)})"

fun with_safety :: "safety \<Rightarrow> header \<Rightarrow> header" where
  "with_safety mode (Header n us t _) = Header n us t mode"

fun definitions_of :: "lean_decl list \<Rightarrow> (header \<times> expr) list option" where
  "definitions_of [] = Some []"
| "definitions_of (Definition h e # ds) = map_option ((#) (h,e)) (definitions_of ds)"
| "definitions_of (_ # ds) = None"

fun check_each :: "('a \<Rightarrow> 'b checked) \<Rightarrow> 'a list \<Rightarrow> unit checked" where
  "check_each p [] = accept ()"
| "check_each p (x # xs) = do {p x; check_each p xs}"

definition put_sealed :: "environment \<Rightarrow> header \<times> expr \<Rightarrow> environment" where
  "put_sealed env pair = put_const (fst pair) Sealed env"

definition check_mutual :: "environment \<Rightarrow> lean_decl list \<Rightarrow> environment outcome" where
  "check_mutual env ds = (case definitions_of ds of
     Some (first # rest) \<Rightarrow>
       let pairs = first # rest;
           h = fst first;
           group_env = foldl put_sealed env pairs;
           matching = (\<lambda>(h',_). decl_safety h' = decl_safety h \<and> level_params h' = level_params h)
       in run_computation (dispatch env) (do {
         require (decl_safety h \<noteq> Safe \<and> list_all matching pairs) (STR ''invalid mutual definition'');
         require (distinct (map (decl_name \<circ> fst) pairs)) (STR ''duplicate declaration name'');
         check_each (check_header env \<circ> fst) pairs;
         check_each (\<lambda>(h',e). Done (check_body group_env h' e)) pairs;
         accept group_env
       })
   | _ \<Rightarrow> Rejected (STR ''empty or malformed mutual definition''))"

section \<open>Quotients\<close>

definition quotient_headers :: "(header \<times> quot_kind) list" where
  "quotient_headers =
    (let u = atomic_name (STR ''u'');
         v = atomic_name (STR ''v'');
         lu = Param u; lv = Param v;
         prop = Sort Zero;
         a = FVar 0; r = FVar 1; b = FVar 2; f = FVar 3;
         ar = [(0,Sort lu),(1,Pi a (Pi a prop))];
         q = apply_args (Const (atomic_name (STR ''Quot'')) [lu]) [a,r];
         qmk = (\<lambda>x. apply_args (Const (name_of_parts [STR ''Quot'',STR ''mk'']) [lu]) [a,r,x]);
         eq = (\<lambda>x y. apply_args (Const (atomic_name (STR ''Eq'')) [lv]) [b,x,y]);
         compatible = pis [(6,a),(7,a),(8,apply_args r [FVar 6,FVar 7])]
           (eq (App f (FVar 6)) (App f (FVar 7)));
         induction_case = pis [(6,a)] (App (FVar 2) (qmk (FVar 6)))
     in [(Header (atomic_name (STR ''Quot'')) [u] (pis ar (Sort lu)) Safe, QType),
         (Header (name_of_parts [STR ''Quot'',STR ''mk'']) [u]
            (pis (ar @ [(2,a)]) q) Safe, QMake),
         (Header (name_of_parts [STR ''Quot'',STR ''lift'']) [u,v]
            (pis (ar @ [(2,Sort lv),(3,Pi a b),(4,compatible),(5,q)]) b) Safe, QLift),
         (Header (name_of_parts [STR ''Quot'',STR ''ind'']) [u]
            (pis (ar @ [(2,Pi q prop),(3,induction_case),(4,q)]) (App (FVar 2) (FVar 4))) Safe, QInd)])"

definition put_quotient :: "environment \<Rightarrow> header \<times> quot_kind \<Rightarrow> environment" where
  "put_quotient env pair = put_const (fst pair) (IsQuot (snd pair)) env"

definition check_eq_for_quotient :: "environment \<Rightarrow> bool" where
  "check_eq_for_quotient env = (case get_const env (atomic_name (STR ''Eq'')) of
      Some (eq_header,IsFamily (Family _ np ni _ [refl_name] _ _ _)) \<Rightarrow>
      (case (level_params eq_header,get_const env refl_name) of
         ([u],Some (rh,_)) \<Rightarrow>
           let a = FVar 0;
               expected = pis [(0,Sort (Param u))] (Pi a (Pi a (Sort Zero)));
               reflexivity = pis [(0,Sort (Param u)),(1,a)]
                 (apply_args (Const (decl_name eq_header) [Param u]) [a,FVar 1,FVar 1])
           in np = 2 \<and> ni = 1 \<and> decl_type eq_header = expected \<and> level_params rh = [u] \<and> decl_type rh = reflexivity
       | _ \<Rightarrow> False)
    | _ \<Rightarrow> False)"

fun check_quotient_headers ::
  "environment \<Rightarrow> environment \<Rightarrow> (header \<times> quot_kind) list \<Rightarrow> unit outcome"
where
  "check_quotient_headers env group_env [] = Accepted ()"
| "check_quotient_headers env group_env ((h,k) # rest) =
    (let others = Mapping.delete (name_key (decl_name h)) group_env in
     case run_computation (dispatch others) (check_header others h) of
       Rejected msg \<Rightarrow> Rejected msg
     | Accepted _ \<Rightarrow> if unused_name env (decl_name h) then check_quotient_headers env group_env rest
         else Rejected (STR ''quotient name already exists''))"

definition check_quotients :: "environment \<Rightarrow> (header \<times> quot_kind) list \<Rightarrow> environment outcome" where
  "check_quotients env xs =
    (if \<not> check_eq_for_quotient env then Rejected (STR ''Quot requires Eq'')
     else if \<not> distinct (map (decl_name \<circ> fst) xs) \<or> \<not> list_ex (\<lambda>x. snd x = QType) xs
       then Rejected (STR ''missing or duplicate Quot declaration'')
     else let group_env = foldl put_quotient env quotient_headers in
       case check_quotient_headers env group_env quotient_headers of
         Rejected msg \<Rightarrow> Rejected msg
       | Accepted _ \<Rightarrow> if list_all (List.member quotient_headers) xs then Accepted group_env
         else Rejected (STR ''invalid quotient metadata''))"

definition add_decl :: "environment \<Rightarrow> lean_decl \<Rightarrow> environment outcome" where
  "add_decl env d = (case d of
    Axiom h \<Rightarrow> seal_after env h Postulate (check_header env h)
  | Theorem h e \<Rightarrow> seal_after env h Sealed (do {
      u \<leftarrow> check_header env h;
      require (level_is_zero u) (STR ''theorem is not a proposition'');
      query_check (context_of h) e (decl_type h)
    })
  | Opaque h e \<Rightarrow> seal_after env h Sealed (do {
      check_header env h;
      query_check (context_of (with_safety Safe h)) e (decl_type h)
    })
  | Definition h e \<Rightarrow>
      let mode = (if decl_safety h = Unsafe then Unsafe else Safe);
          checked_h = with_safety mode h;
          body_env = (if decl_safety h = Unsafe then put_const h Sealed env else env);
          k = (if decl_safety h = Safe then Transparent e else Sealed)
      in seal_after env h k (do {check_header env checked_h; Done (check_body body_env checked_h e)})
  | Mutual ds \<Rightarrow> check_mutual env ds
  | Quotients qs \<Rightarrow> check_quotients env qs
  | Inductive fs cs rs \<Rightarrow> add_inductive env fs cs rs)"

fun check_ordered :: "environment \<Rightarrow> (nat \<times> lean_decl) list \<Rightarrow> (nat \<times> String.literal) option" where
  "check_ordered env [] = None"
| "check_ordered env ((line,d) # rest) = (case add_decl env d of
     Accepted next \<Rightarrow> check_ordered next rest
   | Rejected msg \<Rightarrow> Some (line,msg))"

definition check_declarations :: "(nat \<times> lean_decl) list \<Rightarrow> (nat \<times> String.literal) option" where
  "check_declarations = check_ordered empty_env"

end
