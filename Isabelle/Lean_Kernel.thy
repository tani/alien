theory Lean_Kernel
  imports Lean_Eval "HOL-Library.Monad_Syntax" "HOL-Library.RBT_Mapping"
    "HOL-Library.List_Lexorder" "HOL-Library.Code_Bit_Shifts_for_Arithmetic"
begin

unbundle bit_operations_syntax

section \<open>Contexts and typing requests\<close>

datatype typing_context = Context
  (local_safety: safety) (local_universes: "name list")
  (local_types: telescope) (local_values: telescope)

type_synonym environment = "(nat list list, header \<times> kind) mapping"

definition empty_env :: environment where "empty_env = Mapping.empty"

definition get_const :: "environment \<Rightarrow> name \<Rightarrow> (header \<times> kind) option" where
  "get_const env n = Mapping.lookup env (name_key n)"

definition put_const :: "header \<Rightarrow> kind \<Rightarrow> environment \<Rightarrow> environment" where
  "put_const h k env = Mapping.update (name_key (decl_name h)) (h,k) env"

lemma lookup_put_const[simp]:
  "get_const (put_const h k env) n = (if n = decl_name h then Some (h,k) else get_const env n)"
  by (simp add: get_const_def put_const_def name_key_injective)

definition context_of :: "header \<Rightarrow> typing_context" where
  "context_of h = Context (decl_safety h) (level_params h) [] []"

fun fresh :: "typing_context \<Rightarrow> int" where
  "fresh (Context _ _ [] _) = 0"
| "fresh (Context _ _ ((i,t) # ds) _) = i + 1"

fun extend :: "typing_context \<Rightarrow> expr \<Rightarrow> typing_context" where
  "extend (Context s us ts vs) t =
    Context s us ((fresh (Context s us ts vs),t) # ts) vs"

fun extend_let :: "typing_context \<Rightarrow> expr \<Rightarrow> expr \<Rightarrow> typing_context" where
  "extend_let (Context s us ts vs) t v =
    (let i = fresh (Context s us ts vs) in Context s us ((i,t) # ts) ((i,v) # vs))"

definition level_in_scope :: "typing_context \<Rightarrow> level \<Rightarrow> bool" where
  "level_in_scope c u = list_all (List.member (local_universes c)) (parameters u)"

datatype 'a outcome = Accepted 'a | Rejected String.literal
datatype request =
    Infer bool typing_context expr
  | Check typing_context expr expr
  | Normalize typing_context expr
  | Head_Step bool typing_context expr
  | Convert typing_context expr expr
  | Congruence typing_context expr expr

datatype answer =
    Type_Answer (type_answer: "expr outcome")
  | Check_Answer (check_answer: "unit outcome")
  | Reduction_Answer (reduction_answer: "expr option")
  | Conversion_Answer (conversion_answer: bool)

type_synonym 'a query = "('a,request,answer) computation"
type_synonym 'a checked = "'a outcome query"

definition accept :: "'a \<Rightarrow> 'a checked" where "accept x = Done (Accepted x)"
definition reject :: "String.literal \<Rightarrow> 'a checked" where "reject msg = Done (Rejected msg)"

definition then_check :: "'a checked \<Rightarrow> ('a \<Rightarrow> 'b checked) \<Rightarrow> 'b checked" where
  "then_check work next = then_compute work (\<lambda>r. case r of
    Accepted x \<Rightarrow> next x | Rejected msg \<Rightarrow> reject msg)"

adhoc_overloading Monad_Syntax.bind \<rightleftharpoons> then_check

definition require :: "bool \<Rightarrow> String.literal \<Rightarrow> unit checked" where
  "require b msg = (if b then accept () else reject msg)"

definition need :: "'a option \<Rightarrow> String.literal \<Rightarrow> 'a checked" where
  "need r msg = (case r of Some x \<Rightarrow> accept x | None \<Rightarrow> reject msg)"

abbreviation query_type :: "bool \<Rightarrow> typing_context \<Rightarrow> expr \<Rightarrow> expr checked" where
  "query_type check c e \<equiv> Ask (Infer check c e) (Done \<circ> type_answer)"
abbreviation query_check :: "typing_context \<Rightarrow> expr \<Rightarrow> expr \<Rightarrow> unit checked" where
  "query_check c e t \<equiv> Ask (Check c e t) (Done \<circ> check_answer)"
abbreviation query_eq :: "typing_context \<Rightarrow> expr \<Rightarrow> expr \<Rightarrow> bool query" where
  "query_eq c a b \<equiv> Ask (Convert c a b) (Done \<circ> conversion_answer)"
abbreviation query_congruence :: "typing_context \<Rightarrow> expr \<Rightarrow> expr \<Rightarrow> bool query" where
  "query_congruence c a b \<equiv> Ask (Congruence c a b) (Done \<circ> conversion_answer)"

abbreviation query_step :: "bool \<Rightarrow> typing_context \<Rightarrow> expr \<Rightarrow> expr option query" where
  "query_step deep c e \<equiv> Ask (Head_Step deep c e) (Done \<circ> reduction_answer)"
abbreviation query_normal :: "typing_context \<Rightarrow> expr \<Rightarrow> expr option query" where
  "query_normal c e \<equiv> Ask (Normalize c e) (Done \<circ> reduction_answer)"

definition or_else :: "bool query \<Rightarrow> bool query \<Rightarrow> bool query" where
  "or_else p q = then_compute p (\<lambda>b. if b then Done True else q)"

definition and_then :: "bool query \<Rightarrow> bool query \<Rightarrow> bool query" where
  "and_then p q = then_compute p (\<lambda>b. if b then q else Done False)"

fun all_queries :: "('a \<Rightarrow> bool query) \<Rightarrow> 'a list \<Rightarrow> bool query" where
  "all_queries p [] = Done True"
| "all_queries p (x # xs) = and_then (p x) (all_queries p xs)"

definition with_normal :: "typing_context \<Rightarrow> expr \<Rightarrow> (expr \<Rightarrow> 'a query) \<Rightarrow> 'a query" where
  "with_normal c e k = then_compute (query_normal c e)
    (\<lambda>r. k (case r of None \<Rightarrow> e | Some t \<Rightarrow> t))"

definition sort_of :: "bool \<Rightarrow> typing_context \<Rightarrow> expr \<Rightarrow> level checked" where
  "sort_of check c e = do {
    t \<leftarrow> query_type check c e;
    with_normal c t (\<lambda>r. case r of Sort u \<Rightarrow> accept u | _ \<Rightarrow> reject (STR ''type expected''))
  }"

definition require_eq :: "typing_context \<Rightarrow> expr \<Rightarrow> expr \<Rightarrow> unit checked" where
  "require_eq c a b = then_compute (query_eq c a b) (\<lambda>eq. require eq (STR ''type mismatch''))"

section \<open>Typing rules\<close>

fun mentions_binder :: "nat \<Rightarrow> expr \<Rightarrow> bool" where
  "mentions_binder d (BVar i) = (i = d)"
| "mentions_binder d (App a b) = (mentions_binder d a \<or> mentions_binder d b)"
| "mentions_binder d (Lam a b) = (mentions_binder d a \<or> mentions_binder (Suc d) b)"
| "mentions_binder d (Pi a b) = (mentions_binder d a \<or> mentions_binder (Suc d) b)"
| "mentions_binder d (LetE a v b) =
     (mentions_binder d a \<or> mentions_binder d v \<or> mentions_binder (Suc d) b)"
| "mentions_binder d (Proj n i e) = mentions_binder d e"
| "mentions_binder d e = False"

fun consume_params :: "typing_context \<Rightarrow> expr list \<Rightarrow> expr \<Rightarrow> expr checked" where
  "consume_params c [] t = accept t"
| "consume_params c (x # xs) t = with_normal c t (\<lambda>r. case r of
    Pi a b \<Rightarrow> consume_params c xs (instantiate x b)
    | _ \<Rightarrow> reject (STR ''malformed constructor telescope''))"

definition permit_projection :: "typing_context \<Rightarrow> bool \<Rightarrow> expr \<Rightarrow> unit checked" where
  "permit_projection c p t = (if p then do {
    u \<leftarrow> sort_of False c t;
    require (level_is_zero u) (STR ''projection out of Prop'')
  } else accept ())"

fun projection_field ::
  "typing_context \<Rightarrow> name \<Rightarrow> expr \<Rightarrow> bool \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> expr \<Rightarrow> expr checked"
where
  "projection_field c family subject p i 0 t = with_normal c t (\<lambda>r. case r of
    Pi a b \<Rightarrow> do {permit_projection c p a; accept a}
    | _ \<Rightarrow> reject (STR ''projection index is out of range''))"
| "projection_field c family subject p i (Suc j) t = with_normal c t (\<lambda>r. case r of
    Pi a b \<Rightarrow> do {
      permit_projection c (p \<and> mentions_binder 0 b) a;
      projection_field c family subject p (Suc i) j (instantiate (Proj family i subject) b)
    } | _ \<Rightarrow> reject (STR ''projection index is out of range''))"

definition projection_type ::
  "environment \<Rightarrow> typing_context \<Rightarrow> name \<Rightarrow> nat \<Rightarrow> expr \<Rightarrow> expr \<Rightarrow> expr checked"
where
  "projection_type env c n j a ty = with_normal c ty (\<lambda>t. case spine t of
    (Const m us,args) \<Rightarrow>
      if m \<noteq> n then reject (STR ''projection has the wrong structure type'')
      else (case get_const env n of
        Some (_, IsFamily (Family _ np ni _ [ctor] _ _ _)) \<Rightarrow> do {
          require (length args = np + ni) (STR ''projection has the wrong arity'');
          (h,_) \<leftarrow> need (get_const env ctor) (STR ''unknown projection constructor'');
          u \<leftarrow> sort_of False c ty;
          fields \<leftarrow> consume_params c (take np args)
            (substitute_levels (level_params h) us (decl_type h));
          projection_field c n a (level_is_zero u) 0 j fields
        } | _ \<Rightarrow> reject (STR ''projection requires a single constructor''))
    | _ \<Rightarrow> reject (STR ''projection has the wrong structure type''))"

definition literal_type :: "environment \<Rightarrow> String.literal \<Rightarrow> expr checked" where
  "literal_type env s = do {
    need (get_const env (atomic_name s)) (STR ''undeclared literal type'');
    accept (const s)
  }"

fun synthesize :: "environment \<Rightarrow> bool \<Rightarrow> typing_context \<Rightarrow> expr \<Rightarrow> expr checked" where
  "synthesize env check c (BVar i) = reject (STR ''unbound de Bruijn index'')"
| "synthesize env check c (FVar i) = need (map_of (local_types c) i) (STR ''unbound local variable'')"
| "synthesize env check c (Sort u) = do {
    require (level_in_scope c u) (STR ''undeclared universe parameter'');
    accept (Sort (Succ u))
  }"
| "synthesize env check c (Const n us) = do {
    (h,_) \<leftarrow> need (get_const env n) (STR ''undeclared constant'');
    require (length us = length (level_params h)) (STR ''wrong number of universe arguments'');
    require (list_all (level_in_scope c) us) (STR ''undeclared universe parameter'');
    require (local_safety c = Unsafe \<or> decl_safety h = Safe
      \<or> (local_safety c = Partial \<and> decl_safety h = Partial)) (STR ''forbidden reference'');
    accept (substitute_levels (level_params h) us (decl_type h))
  }"
| "synthesize env check c (App f a) = do {
    t \<leftarrow> query_type check c f;
    with_normal c t (\<lambda>ty. case ty of
      Pi d b \<Rightarrow> do {
        (if check then query_check c a d else accept ());
        accept (instantiate a b)
      } | _ \<Rightarrow> reject (STR ''function expected in application''))
  }"
| "synthesize env check c (Lam a b) = do {
    (if check then do {sort_of check c a; accept ()} else accept ());
    let i = fresh c;
    t \<leftarrow> query_type check (extend c a) (instantiate (FVar i) b);
    accept (Pi a (abstract_local i t))
  }"
| "synthesize env check c (Pi a b) = do {
    u \<leftarrow> sort_of check c a;
    v \<leftarrow> sort_of check (extend c a) (instantiate (FVar (fresh c)) b);
    accept (Sort (IMax u v))
  }"
| "synthesize env check c (LetE a v b) = do {
    (if check then do {sort_of check c a; query_check c v a} else accept ());
    let i = fresh c;
    t \<leftarrow> query_type check (extend_let c a v) (instantiate (FVar i) b);
    accept (instantiate v (abstract_local i t))
  }"
| "synthesize env check c (Proj n j a) = do {
    t \<leftarrow> query_type check c a;
    projection_type env c n j a t
  }"
| "synthesize env check c (NatLit _) = literal_type env (STR ''Nat'')"
| "synthesize env check c (StrLit _) = literal_type env (STR ''String'')"

fun judge :: "typing_context \<Rightarrow> expr \<Rightarrow> expr \<Rightarrow> unit checked" where
  "judge c (Lam a b) (Pi t p) = do {
    sort_of True c a;
    require_eq c a t;
    let x = FVar (fresh c);
    query_check (extend c a) (instantiate x b) (instantiate x p)
  }"
| "judge c (LetE a v b) t = do {
    sort_of True c a;
    query_check c v a;
    query_check (extend_let c a v) (instantiate (FVar (fresh c)) b) t
  }"
| "judge c e t = do {a \<leftarrow> query_type True c e; require_eq c a t}"

section \<open>Computation rules\<close>

definition qualified_const :: "String.literal list \<Rightarrow> expr" where
  "qualified_const xs = Const (name_of_parts xs) []"

definition char_list :: "nat list \<Rightarrow> expr" where
  "char_list cs = (let char = const (STR ''Char'');
      nil = Const (name_of_parts [STR ''List'', STR ''nil'']) [Zero];
      cons = Const (name_of_parts [STR ''List'', STR ''cons'']) [Zero];
      ofNat = qualified_const [STR ''Char'', STR ''ofNat'']
    in foldr (\<lambda>n tail. apply_args cons [char,App ofNat (NatLit n),tail]) cs (App nil char))"

fun constructor_view :: "expr \<Rightarrow> expr \<times> expr list" where
  "constructor_view (NatLit 0) = (qualified_const [STR ''Nat'', STR ''zero''],[])"
| "constructor_view (NatLit (Suc n)) = (qualified_const [STR ''Nat'', STR ''succ''],[NatLit n])"
| "constructor_view (StrLit cs) = (qualified_const [STR ''String'', STR ''ofList''],[char_list cs])"
| "constructor_view e = spine e"

definition bool_lit :: "bool \<Rightarrow> expr" where
  "bool_lit b = qualified_const [STR ''Bool'', if b then STR ''true'' else STR ''false'']"

definition nat_operators :: "(name \<times> (nat \<Rightarrow> nat \<Rightarrow> expr)) list" where
  "nat_operators = map (\<lambda>(s,f). (name_of_parts [STR ''Nat'',s],f))
     [(STR ''add'', \<lambda>a b. NatLit (a + b)), (STR ''sub'', \<lambda>a b. NatLit (a - b)),
      (STR ''mul'', \<lambda>a b. NatLit (a * b)), (STR ''pow'', \<lambda>a b. NatLit (a ^ b)),
      (STR ''gcd'', \<lambda>a b. NatLit (gcd a b)), (STR ''div'', \<lambda>a b. NatLit (a div b)),
      (STR ''mod'', \<lambda>a b. NatLit (a mod b)), (STR ''beq'', \<lambda>a b. bool_lit (a = b)),
      (STR ''ble'', \<lambda>a b. bool_lit (a \<le> b)),
      (STR ''land'', \<lambda>a b. NatLit (a AND b)), (STR ''lor'', \<lambda>a b. NatLit (a OR b)),
      (STR ''xor'', \<lambda>a b. NatLit (a XOR b)),
      (STR ''shiftLeft'', \<lambda>a b. NatLit (push_bit b a)),
      (STR ''shiftRight'', \<lambda>a b. NatLit (drop_bit b a))]"

definition numeral_value :: "expr \<Rightarrow> nat option" where
  "numeral_value e = (case e of NatLit n \<Rightarrow> Some n
    | _ \<Rightarrow> if e = qualified_const [STR ''Nat'', STR ''zero''] then Some 0 else None)"

fun beta_spine :: "expr list \<Rightarrow> expr \<Rightarrow> expr list \<Rightarrow> expr" where
  "beta_spine values (Lam a b) (v # rest) = beta_spine (v # values) b rest"
| "beta_spine values body rest = apply_args (instantiate_many values body) rest"

definition view_head :: "bool \<Rightarrow> typing_context \<Rightarrow> expr \<Rightarrow> (expr \<times> expr list) query" where
  "view_head deep c e = (case e of StrLit cs \<Rightarrow>
    if deep then with_normal c (App (qualified_const [STR ''String'', STR ''ofList'']) (char_list cs)) (Done \<circ> spine)
    else Done (constructor_view e)
    | _ \<Rightarrow> Done (constructor_view e))"

definition when_deep :: "bool \<Rightarrow> typing_context \<Rightarrow> expr \<Rightarrow> (expr \<Rightarrow> 'a query) \<Rightarrow> 'a query" where
  "when_deep deep c e k = (if deep then with_normal c e k else k e)"

definition quotient_step ::
  "bool \<Rightarrow> typing_context \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> expr list \<Rightarrow> expr option query"
where
  "quotient_step deep c i j args =
    (case drop i args of major # rest \<Rightarrow> when_deep deep c major (\<lambda>e.
      case spine e of (Const n _, [_,_,a]) \<Rightarrow>
        if n = name_of_parts [STR ''Quot'', STR ''mk''] then
          Done (map_option (\<lambda>f. apply_args (App f a) rest) (at_index j args))
        else Done None | _ \<Rightarrow> Done None)
    | [] \<Rightarrow> Done None)"

definition recursor_step ::
  "bool \<Rightarrow> typing_context \<Rightarrow> name \<Rightarrow> name list \<Rightarrow> level list \<Rightarrow>
   nat \<Rightarrow> nat \<Rightarrow> expr rule list \<Rightarrow> expr list \<Rightarrow> expr option query"
where
  "recursor_step deep c n ns us prefix ni rules args =
    (let leading = take (prefix + ni) args in case drop (prefix + ni) args of
      [] \<Rightarrow> Done None
    | major # rest \<Rightarrow>
      let fallback = (if deep then Done None else then_compute (query_step False c major)
           (\<lambda>r. Done (map_option (\<lambda>t. apply_args (Const n us) (leading @ t # rest)) r)))
      in when_deep deep c major (\<lambda>term. then_compute (view_head deep c term) (\<lambda>v.
        case v of (Const cn _,fields) \<Rightarrow>
          (case filter (\<lambda>r. case r of Rule m _ _ \<Rightarrow> m = cn) rules of
            [Rule _ nf rhs] \<Rightarrow> if nf \<le> length fields then
              Done (Some (apply_args (substitute_levels ns us rhs)
                (take prefix leading @ drop (length fields - nf) fields @ rest)))
              else fallback
          | _ \<Rightarrow> fallback)
        | _ \<Rightarrow> fallback)))"

definition constant_step ::
  "environment \<Rightarrow> bool \<Rightarrow> typing_context \<Rightarrow> name \<Rightarrow> level list \<Rightarrow> expr list \<Rightarrow> expr option query"
where
  "constant_step env deep c n us args =
    (case get_const env n of None \<Rightarrow> Done None
     | Some (h,kind) \<Rightarrow> case kind of
        Transparent body \<Rightarrow>
          (let unfold = Done (Some (apply_args (substitute_levels (level_params h) us body) args))
           in if deep then (case (map_of nat_operators n, args) of
                (Some operation,[x,y]) \<Rightarrow> with_normal c x (\<lambda>a. case numeral_value a of None \<Rightarrow> unfold
                    | Some i \<Rightarrow> with_normal c y (\<lambda>b. case numeral_value b of
                        None \<Rightarrow> unfold | Some j \<Rightarrow> Done (Some (operation i j))))
                | _ \<Rightarrow> unfold) else unfold)
      | IsRecursor (Recursor _ _ np ni nm nb k rules) \<Rightarrow>
          recursor_step deep c n (level_params h) us (np + nm + nb) ni rules args
      | IsConstructor _ \<Rightarrow> (case args of [a] \<Rightarrow>
          if deep \<and> n = name_of_parts [STR ''Nat'', STR ''succ''] then
            with_normal c a (\<lambda>t. Done (map_option (NatLit \<circ> Suc) (numeral_value t)))
          else Done None | _ \<Rightarrow> Done None)
      | IsQuot QLift \<Rightarrow> quotient_step deep c 5 3 args
      | IsQuot QInd \<Rightarrow> quotient_step deep c 4 3 args
      | _ \<Rightarrow> Done None)"

definition project_value ::
  "environment \<Rightarrow> name \<Rightarrow> nat \<Rightarrow> expr \<times> expr list \<Rightarrow> expr option"
where
  "project_value env n i view = (case view of (Const cn _, args) \<Rightarrow>
    (case get_const env cn of Some (_,IsConstructor (Constructor _ parent _ np _)) \<Rightarrow>
      if parent = n then at_index (np + i) args else None | _ \<Rightarrow> None)
    | _ \<Rightarrow> None)"

definition head_step ::
  "environment \<Rightarrow> bool \<Rightarrow> typing_context \<Rightarrow> expr \<Rightarrow> expr option query"
where
  "head_step env deep c e = (case spine e of
    (FVar i,args) \<Rightarrow> Done (map_option (\<lambda>v. apply_args v args) (map_of (local_values c) i))
  | (Lam a b,v # rest) \<Rightarrow> Done (Some (if deep then beta_spine [v] b rest
                                                    else apply_args (instantiate v b) rest))
  | (LetE a v b,args) \<Rightarrow> Done (Some (apply_args (instantiate v b) args))
  | (Const n us,args) \<Rightarrow> constant_step env deep c n us args
  | (Proj n i target,args) \<Rightarrow>
      let reduce_target = (if deep then query_normal c target else Done None);
          rebuild = (\<lambda>t. apply_args (Proj n i t) args)
      in then_compute reduce_target (\<lambda>changed.
        let subject = (case changed of None \<Rightarrow> target | Some t \<Rightarrow> t)
        in then_compute (view_head deep c subject) (\<lambda>v. case project_value env n i v of
          Some field \<Rightarrow> Done (Some (apply_args field args))
        | None \<Rightarrow> if deep then Done (map_option rebuild changed)
          else then_compute (query_step False c target) (Done \<circ> map_option rebuild)))
  | _ \<Rightarrow> Done None)"

section \<open>Conversion\<close>

definition convert_binders :: "typing_context \<Rightarrow> expr \<Rightarrow> expr \<Rightarrow> expr \<Rightarrow> expr \<Rightarrow> bool query" where
  "convert_binders c t p s q =
    (let x = FVar (fresh c)
     in and_then (query_eq c t s) (query_eq (extend c t) (instantiate x p) (instantiate x q)))"

definition compare_arguments ::
  "typing_context \<Rightarrow> expr list \<Rightarrow> expr list \<Rightarrow> bool query"
where
  "compare_arguments c args bs = (if length args = length bs
    then all_queries (\<lambda>(a,b). query_eq c a b) (zip args bs)
    else Done False)"

definition literal_congruence :: "typing_context \<Rightarrow> expr \<Rightarrow> expr \<Rightarrow> bool query" where
  "literal_congruence c lit e = (case (constructor_view lit,spine e) of ((f,args),(g,bs)) \<Rightarrow>
    if f = g then compare_arguments c args bs else Done False)"

definition expand_string :: "expr \<Rightarrow> expr" where
  "expand_string s = (case constructor_view s of (f,args) \<Rightarrow> apply_args f args)"

definition congruent :: "typing_context \<Rightarrow> expr \<Rightarrow> expr \<Rightarrow> bool query" where
  "congruent c a b = (if a = b then Done True else case (a,b) of
    (Sort u,Sort v) \<Rightarrow> Done (level_eq u v)
  | (Const n us,Const m vs) \<Rightarrow> Done (n = m \<and> length us = length vs
      \<and> list_all (\<lambda>(u,v). level_eq u v) (zip us vs))
  | (App _ _,App _ _) \<Rightarrow> (case (spine a,spine b) of ((f,args),(g,bs)) \<Rightarrow>
      if length args = length bs then and_then (query_congruence c f g) (compare_arguments c args bs)
      else Done False)
  | (Pi t p,Pi s q) \<Rightarrow> convert_binders c t p s q
  | (Lam t p,Lam s q) \<Rightarrow> convert_binders c t p s q
  | (Proj n i t,Proj m j u) \<Rightarrow> (if n = m \<and> i = j then query_eq c t u else Done False)
  | (NatLit _,_) \<Rightarrow> literal_congruence c a b
  | (_,NatLit _) \<Rightarrow> literal_congruence c b a
  | (StrLit _,StrLit _) \<Rightarrow> Done False
  | (StrLit _,_) \<Rightarrow> or_else (literal_congruence c a b) (query_eq c (expand_string a) b)
  | (_,StrLit _) \<Rightarrow> or_else (literal_congruence c b a) (query_eq c a (expand_string b))
  | _ \<Rightarrow> Done False)"

fun advance_together :: "nat \<Rightarrow> typing_context \<Rightarrow> expr \<Rightarrow> expr \<Rightarrow> bool query" where
  "advance_together 0 c t s = Done False"
| "advance_together (Suc fuel) c t s = then_compute (query_step False c t) (\<lambda>x.
    case x of Some u \<Rightarrow> if u = s then Done True else
      then_compute (query_step False c s) (\<lambda>y. case y of
         None \<Rightarrow> advance_together fuel c u s
       | Some v \<Rightarrow> if t = v \<or> u = v then Done True else advance_together fuel c u v)
    | None \<Rightarrow> then_compute (query_step False c s) (\<lambda>y.
        case y of None \<Rightarrow> Done False
        | Some v \<Rightarrow> if t = v then Done True else advance_together fuel c t v))"

fun advances :: "nat \<Rightarrow> typing_context \<Rightarrow> (expr \<Rightarrow> bool query) \<Rightarrow> expr \<Rightarrow> bool query" where
  "advances 0 c accept_step t = Done False"
| "advances (Suc fuel) c accept_step t = then_compute (query_step False c t) (\<lambda>v.
    case v of None \<Rightarrow> Done False
       | Some u \<Rightarrow> or_else (accept_step u) (advances fuel c accept_step u))"

definition reach_argument :: "typing_context \<Rightarrow> expr \<times> expr \<Rightarrow> bool query" where
  "reach_argument c pair = (case pair of (t,s) \<Rightarrow> if t = s then Done True else
    foldr or_else [
      advances 16 c (\<lambda>u. Done (u = s)) t,
      advances 16 c (\<lambda>u. Done (u = t)) s,
      (if \<not> has_local t \<and> \<not> has_local s then
        with_normal c t (\<lambda>x. with_normal c s (query_congruence c x)) else Done False)
    ] (Done False))"

definition meets :: "typing_context \<Rightarrow> expr \<Rightarrow> expr \<Rightarrow> bool query" where
  "meets c expected = advances 32 c (\<lambda>t. if t = expected then Done True else
    case (spine t,spine expected) of ((Const n us,args),(Const m vs,bs)) \<Rightarrow>
      if n = m \<and> us = vs \<and> length args = length bs
      then all_queries (reach_argument c) (zip args bs)
      else Done False
    | _ \<Rightarrow> Done False)"

definition resolve_application ::
  "environment \<Rightarrow> typing_context \<Rightarrow> expr \<Rightarrow> expr \<Rightarrow> bool query"
where
  "resolve_application env c expected t = (case spine expected of
    (Const n us,_ # _) \<Rightarrow>
      (let f = Const n us in if fst (spine t) = f then Done False else
        case get_const env n of Some (_,Transparent _) \<Rightarrow>
          advances 384 c (\<lambda>u. if fst (spine u) = f then query_congruence c u expected
                     else Done False) t
        | _ \<Rightarrow> Done False)
    | _ \<Rightarrow> Done False)"

definition proof_irrelevance :: "typing_context \<Rightarrow> expr \<Rightarrow> expr \<Rightarrow> bool query" where
  "proof_irrelevance c a b = then_compute (query_type False c a) (\<lambda>left. case left of
    Rejected _ \<Rightarrow> Done False
  | Accepted ta \<Rightarrow> then_compute (sort_of False c ta) (\<lambda>sort. case sort of
      Rejected _ \<Rightarrow> Done False
    | Accepted u \<Rightarrow> if level_is_zero u then then_compute (query_type False c b)
         (\<lambda>right. case right of Accepted tb \<Rightarrow> query_eq c ta tb | Rejected _ \<Rightarrow> Done False)
      else Done False))"

definition function_eta :: "typing_context \<Rightarrow> expr \<Rightarrow> expr \<Rightarrow> bool query" where
  "function_eta c lam term = (case lam of Lam t p \<Rightarrow>
    then_compute (query_type False c term) (\<lambda>answer. case answer of Rejected _ \<Rightarrow> Done False
    | Accepted ty \<Rightarrow> with_normal c ty (\<lambda>u. case u of Pi s _ \<Rightarrow>
      let x = FVar (fresh c) in
        and_then (query_eq c t s)
          (query_eq (extend c t) (instantiate x p) (App term x))
      | _ \<Rightarrow> Done False))
    | _ \<Rightarrow> Done False)"

definition structure_info :: "environment \<Rightarrow> name \<Rightarrow> (name \<times> nat \<times> nat) option" where
  "structure_info env f = (case get_const env f of
    Some (_,IsFamily (Family _ np 0 _ [cn] _ False _)) \<Rightarrow>
       (case get_const env cn of
          Some (_,IsConstructor (Constructor _ parent _ _ nf)) \<Rightarrow>
           if parent = f then Some (cn,np,nf) else None
        | _ \<Rightarrow> None)
  | _ \<Rightarrow> None)"

definition has_unit_type :: "environment \<Rightarrow> typing_context \<Rightarrow> expr \<Rightarrow> bool query" where
  "has_unit_type env c ty = with_normal c ty (\<lambda>t. case spine t of (Const n _,args) \<Rightarrow>
    Done (case structure_info env n of Some (_,np,0) \<Rightarrow> length args = np | _ \<Rightarrow> False)
  | _ \<Rightarrow> Done False)"

definition unit_eta :: "environment \<Rightarrow> typing_context \<Rightarrow> expr \<Rightarrow> expr \<Rightarrow> bool query" where
  "unit_eta env c a b = then_compute (query_type False c a) (\<lambda>answer. case answer of
    Rejected _ \<Rightarrow> Done False
  | Accepted ta \<Rightarrow> and_then (has_unit_type env c ta) (then_compute (query_type False c b)
      (\<lambda>r. case r of Accepted tb \<Rightarrow> query_eq c ta tb | Rejected _ \<Rightarrow> Done False)))"

definition structure_eta :: "environment \<Rightarrow> typing_context \<Rightarrow> expr \<Rightarrow> expr \<Rightarrow> bool query" where
  "structure_eta env c a b = (case constructor_view a of (Const n _,args) \<Rightarrow>
    (case get_const env n of Some (_,IsConstructor (Constructor _ f _ np nf)) \<Rightarrow>
      (case structure_info env f of Some (cn,_,_) \<Rightarrow>
        if cn = n \<and> length args = np + nf then
          then_compute (query_type False c b) (\<lambda>right. case right of Rejected _ \<Rightarrow> Done False
          | Accepted tb \<Rightarrow> then_compute (query_type False c a) (\<lambda>left. case left of Rejected _ \<Rightarrow> Done False
            | Accepted ta \<Rightarrow> and_then (query_eq c tb ta)
                (all_queries (\<lambda>(i,e). query_eq c e (Proj f i b)) (zip [0..<nf] (drop np args)))))
        else Done False | _ \<Rightarrow> Done False)
    | _ \<Rightarrow> Done False)
  | _ \<Rightarrow> Done False)"

definition normalized_conversion ::
  "environment \<Rightarrow> typing_context \<Rightarrow> expr \<Rightarrow> expr \<Rightarrow> bool query"
where
  "normalized_conversion env c a b = then_compute (query_normal c a) (\<lambda>x.
    then_compute (query_normal c b) (\<lambda>y.
      let t = (case x of None \<Rightarrow> a | Some v \<Rightarrow> v);
          s = (case y of None \<Rightarrow> b | Some v \<Rightarrow> v)
      in foldr or_else [
          (if x = None \<and> y = None then Done False else query_congruence c t s),
          function_eta c t s, function_eta c s t,
          structure_eta env c t s, structure_eta env c s t,
          unit_eta env c a b
      ] (Done False)))"

fun local_definition :: "typing_context \<Rightarrow> expr \<Rightarrow> expr option" where
  "local_definition c (FVar i) = map_of (local_values c) i"
| "local_definition c _ = None"

definition conversion :: "environment \<Rightarrow> typing_context \<Rightarrow> expr \<Rightarrow> expr \<Rightarrow> bool query" where
  "conversion env c a b = (if a = b then Done True else
    case local_definition c a of Some t \<Rightarrow> query_eq c t b | None \<Rightarrow>
      (case local_definition c b of Some t \<Rightarrow> query_eq c a t | None \<Rightarrow>
        (case (a,b) of
          (Pi t p,Pi s q) \<Rightarrow> convert_binders c t p s q
        | (Lam t p,Lam s q) \<Rightarrow> convert_binders c t p s q
        | (Sort u, Sort v) \<Rightarrow> Done (level_eq u v)
        | _ \<Rightarrow> foldr or_else [
          advance_together 24 c a b,
          query_congruence c a b,
          meets c b a, meets c a b,
          proof_irrelevance c a b,
          resolve_application env c a b, resolve_application env c b a
        ] (normalized_conversion env c a b))))"

fun dispatch :: "environment \<Rightarrow> request \<Rightarrow> answer query" where
  "dispatch env (Infer check c e) = then_compute (synthesize env check c e) (Done \<circ> Type_Answer)"
| "dispatch env (Check c e t) = then_compute (judge c e t) (Done \<circ> Check_Answer)"
| "dispatch env (Head_Step deep c e) = then_compute (head_step env deep c e) (Done \<circ> Reduction_Answer)"
| "dispatch env (Normalize c e) = then_compute (query_step True c e) (\<lambda>r. case r of
    None \<Rightarrow> Done (Reduction_Answer None)
  | Some t \<Rightarrow> then_compute (query_normal c t)
    (\<lambda>u. Done (Reduction_Answer (Some (case u of None \<Rightarrow> t | Some v \<Rightarrow> v)))))"
| "dispatch env (Convert c a b) = then_compute (conversion env c a b) (Done \<circ> Conversion_Answer)"
| "dispatch env (Congruence c a b) = then_compute (congruent c a b) (Done \<circ> Conversion_Answer)"

definition infer_type :: "environment \<Rightarrow> typing_context \<Rightarrow> expr \<Rightarrow> expr outcome" where
  "infer_type env c e = run_computation (dispatch env) (query_type True c e)"

definition check_type :: "environment \<Rightarrow> typing_context \<Rightarrow> expr \<Rightarrow> expr \<Rightarrow> unit outcome" where
  "check_type env c e t = run_computation (dispatch env) (query_check c e t)"

definition normalize :: "environment \<Rightarrow> typing_context \<Rightarrow> expr \<Rightarrow> expr" where
  "normalize env c e = run_computation (dispatch env) (with_normal c e Done)"

definition definitionally_equal :: "environment \<Rightarrow> typing_context \<Rightarrow> expr \<Rightarrow> expr \<Rightarrow> bool" where
  "definitionally_equal env c a b = run_computation (dispatch env) (query_eq c a b)"

end
