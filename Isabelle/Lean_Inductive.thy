theory Lean_Inductive
  imports Lean_Kernel
begin

section \<open>Inductive families and constructor signatures\<close>

datatype inductive_type = Inductive_Type header "header list"
datatype shape = Shape (shape_header: header) (shape_indices: telescope) (shape_type: expr)
datatype field = Field int expr "(telescope \<times> name \<times> expr list) option"
datatype constructor_intro = Introduction ctor "field list" "expr list"

fun then_outcome :: "'a outcome \<Rightarrow> ('a \<Rightarrow> 'b outcome) \<Rightarrow> 'b outcome" where
  "then_outcome (Accepted a) f = f a"
| "then_outcome (Rejected msg) f = Rejected msg"

adhoc_overloading Monad_Syntax.bind \<rightleftharpoons> then_outcome

definition guard :: "bool \<Rightarrow> String.literal \<Rightarrow> unit outcome" where
  "guard condition msg = (if condition then Accepted () else Rejected msg)"

definition from_option :: "'a option \<Rightarrow> String.literal \<Rightarrow> 'a outcome" where
  "from_option result msg = (case result of Some x \<Rightarrow> Accepted x | None \<Rightarrow> Rejected msg)"

fun traverse_outcome :: "('a \<Rightarrow> 'b outcome) \<Rightarrow> 'a list \<Rightarrow> 'b list outcome" where
  "traverse_outcome f [] = Accepted []"
| "traverse_outcome f (x # xs) = do {
    v \<leftarrow> f x;
    vs \<leftarrow> traverse_outcome f xs;
    Accepted (v # vs)
  }"

abbreviation shape_name :: "shape \<Rightarrow> name" where
  "shape_name s \<equiv> decl_name (shape_header s)"

abbreviation variables :: "telescope \<Rightarrow> expr list" where
  "variables xs \<equiv> map (FVar \<circ> fst) xs"

definition qualify :: "name \<Rightarrow> String.literal \<Rightarrow> name" where
  "qualify n s = Segment n (map nat_of_integer (String.asciis_of_literal s))"

abbreviation rec_name :: "name \<Rightarrow> name" where "rec_name n \<equiv> qualify n (STR ''rec'')"

partial_function (tailrec) telescope_from ::
  "environment \<Rightarrow> typing_context \<Rightarrow> expr \<Rightarrow> telescope \<Rightarrow> telescope \<times> expr \<times> typing_context"
where
  "telescope_from env c e rev_bindings =
    (case normalize env c e of Pi a b \<Rightarrow>
       let i = fresh c in
       telescope_from env (extend c a) (instantiate (FVar i) b) ((i,a) # rev_bindings)
     | t \<Rightarrow> (rev rev_bindings,t,c))"

declare telescope_from.simps[code]

abbreviation telescope_of :: "environment \<Rightarrow> typing_context \<Rightarrow> expr \<Rightarrow> telescope \<times> expr \<times> typing_context" where
  "telescope_of env c e \<equiv> telescope_from env c e []"

fun with_params :: "environment \<Rightarrow> typing_context \<Rightarrow> telescope \<Rightarrow> expr \<Rightarrow> expr outcome" where
  "with_params env c [] e = Accepted e"
| "with_params env c ((i,t) # ps) e = (case normalize env c e of
     Pi a b \<Rightarrow> do {
       guard (definitionally_equal env c a t) (STR ''parameter type mismatch'');
       with_params env (extend c t) ps (instantiate (FVar i) b)
     }
   | _ \<Rightarrow> Rejected (STR ''fewer binders than parameters''))"

partial_function (tailrec) strip_parameter_marker :: "expr \<Rightarrow> expr" where
  "strip_parameter_marker e = (case spine e of (Const n _,a # _) \<Rightarrow>
     if List.member (map atomic_name [STR ''optParam'',STR ''autoParam'',STR ''outParam'',STR ''semiOutParam'']) n
     then strip_parameter_marker a else e
   | _ \<Rightarrow> e)"

declare strip_parameter_marker.simps[code]

definition clean_binder :: "int \<times> expr \<Rightarrow> int \<times> expr" where
  "clean_binder p = map_prod id strip_parameter_marker p"

definition string_names :: "nat list \<Rightarrow> name list" where
  "string_names cs =
    [atomic_name (STR ''String''),name_of_parts [STR ''String'',STR ''ofList''],
     name_of_parts [STR ''List'',STR ''nil'']] @
    (if cs = [] then [] else [name_of_parts [STR ''List'',STR ''cons''],name_of_parts [STR ''Char'',STR ''ofNat'']])"

fun references_any :: "name list \<Rightarrow> expr \<Rightarrow> bool" where
  "references_any ns (Const n _) = List.member ns n"
| "references_any ns (Proj n _ e) = (List.member ns n \<or> references_any ns e)"
| "references_any ns (App a b) = (references_any ns a \<or> references_any ns b)"
| "references_any ns (Lam a b) = (references_any ns a \<or> references_any ns b)"
| "references_any ns (Pi a b) = (references_any ns a \<or> references_any ns b)"
| "references_any ns (LetE a v b) = (references_any ns a \<or> references_any ns v \<or> references_any ns b)"
| "references_any ns (NatLit _) = List.member ns (atomic_name (STR ''Nat''))"
| "references_any ns (StrLit cs) = list_ex (List.member ns) (string_names cs)"
| "references_any ns _ = False"

definition family_application :: "shape list \<Rightarrow> expr list \<Rightarrow> level list \<Rightarrow> expr \<Rightarrow> (name \<times> expr list) outcome" where
  "family_application shapes ps us e = (case spine e of (Const n vs,args) \<Rightarrow> do {
      target \<leftarrow> from_option (List.find (\<lambda>s. shape_name s = n) shapes) (STR ''unknown family'');
      let params = take (length ps) args;
      let indices = drop (length ps) args;
      let names = map shape_name shapes;
      guard (vs = us \<and> params = ps \<and> length indices = length (shape_indices target)
        \<and> list_all (\<lambda>t. \<not> references_any names t) indices) (STR ''invalid recursive or constructor result application'');
      Accepted (n,indices)
    } | _ \<Rightarrow> Rejected (STR ''inductive application expected''))"

definition infer_sort :: "environment \<Rightarrow> typing_context \<Rightarrow> expr \<Rightarrow> level outcome" where
  "infer_sort env c e = run_computation (dispatch env) (sort_of True c e)"

definition check_field ::
  "environment \<Rightarrow> typing_context \<Rightarrow> telescope \<Rightarrow> level list \<Rightarrow> level \<Rightarrow> shape list \<Rightarrow> int \<times> expr \<Rightarrow> field outcome"
where
  "check_field env c ps us universe shapes p = (case p of (i,t) \<Rightarrow> do {
      u \<leftarrow> infer_sort env c t;
      guard (level_is_zero universe \<or> level_le u universe) (STR ''constructor field universe is too large'');
      let names = map shape_name shapes;
      if references_any names t then
        (case telescope_of env c t of (ds,result,_) \<Rightarrow> do {
          guard (list_all (\<lambda>q. \<not> references_any names (snd q)) ds) (STR ''nonpositive occurrence'');
          (family,indices) \<leftarrow> family_application shapes (variables ps) us result;
          Accepted (Field i t (Some (ds,family,indices)))
        })
      else Accepted (Field i t None)
    })"

definition check_intro ::
  "environment \<Rightarrow> typing_context \<Rightarrow> typing_context \<Rightarrow> telescope \<Rightarrow> level list \<Rightarrow> level \<Rightarrow> shape list
     \<Rightarrow> name \<Rightarrow> nat \<times> header \<Rightarrow> constructor_intro outcome"
where
  "check_intro env base cp ps us universe shapes family p = (case p of (i,h) \<Rightarrow> do {
      infer_sort env base (decl_type h);
      body \<leftarrow> with_params env base ps (decl_type h);
      (fs,result,cf) \<leftarrow> Accepted (telescope_of env cp body);
      (target,indices) \<leftarrow> family_application shapes (variables ps) us result;
      guard (target = family) (STR ''constructor returns the wrong family'');
      fields \<leftarrow> traverse_outcome (check_field env cf ps us universe shapes) fs;
      let ch = Header (decl_name h) (local_universes base) (decl_type h) (local_safety base);
      Accepted (Introduction (Constructor ch family i (length ps) (length fs)) fields indices)
    })"

fun reserved_nested :: "name \<Rightarrow> bool" where
  "reserved_nested Anonymous = False"
| "reserved_nested (Segment Anonymous cs) = (Segment Anonymous cs = atomic_name (STR ''_nested''))"
| "reserved_nested (Segment n cs) = reserved_nested n"
| "reserved_nested (Number n i) = reserved_nested n"

fun scoped_children :: "nat \<Rightarrow> expr \<Rightarrow> (nat \<times> expr) list" where
  "scoped_children d (App a b) = [(d,a),(d,b)]"
| "scoped_children d (Lam a b) = [(d,a),(Suc d,b)]"
| "scoped_children d (Pi a b) = [(d,a),(Suc d,b)]"
| "scoped_children d (LetE a v b) = [(d,a),(d,v),(Suc d,b)]"
| "scoped_children d (Proj n i a) = [(d,a)]"
| "scoped_children d _ = []"

definition uniform_children ::
  "name list \<Rightarrow> level list \<Rightarrow> nat \<Rightarrow> nat \<times> expr \<Rightarrow> (nat \<times> expr) list option"
where
  "uniform_children names us np work = (case work of (d,e) \<Rightarrow>
    (case spine e of (Const n vs,args) \<Rightarrow>
      if List.member names n then
        (if vs = us \<and> np \<le> d \<and> np \<le> length args
          \<and> take np args = map (\<lambda>i. BVar (d - Suc i)) [0..<np]
        then Some (map (Pair d) (drop np args)) else None)
      else if reserved_nested n then None
      else Some (scoped_children d e)
    | _ \<Rightarrow> case e of Proj n i a \<Rightarrow>
       if reserved_nested n then None else Some [(d,a)]
      | _ \<Rightarrow> Some (scoped_children d e)))"

type_synonym scoped_work = "(nat \<times> expr) list"

definition uniform_step ::
  "name list \<Rightarrow> level list \<Rightarrow> nat \<Rightarrow> scoped_work \<Rightarrow> (bool,scoped_work,bool) computation"
where
  "uniform_step names us np work = (case work of [] \<Rightarrow> Done True
  | job # rest \<Rightarrow> (case uniform_children names us np job of
      None \<Rightarrow> Done False | Some children \<Rightarrow> Ask (children @ rest) Done))"

definition uniform_parameters :: "name list \<Rightarrow> level list \<Rightarrow> nat \<Rightarrow> expr \<Rightarrow> bool" where
  "uniform_parameters names us np t =
    run_computation (uniform_step names us np) (Ask [(0,t)] Done)"

end
