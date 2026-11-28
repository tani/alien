theory Lean_Inductive_Block
  imports Lean_Recursor
begin

section \<open>Verifying an inductive block\<close>

fun family_header :: "family \<Rightarrow> header" where "family_header (Family h _ _ _ _ _ _ _) = h"
fun ctor_header :: "ctor \<Rightarrow> header" where "ctor_header (Constructor h _ _ _ _) = h"
fun recursor_header :: "'a recursor \<Rightarrow> header" where "recursor_header (Recursor h _ _ _ _ _ _ _) = h"
fun inductive_header :: "inductive_type \<Rightarrow> header" where "inductive_header (Inductive_Type h _) = h"

fun intro_ctor :: "constructor_intro \<Rightarrow> ctor" where
  "intro_ctor (Introduction c _ _) = c"

fun intro_fields :: "constructor_intro \<Rightarrow> field list" where
  "intro_fields (Introduction _ fs _) = fs"

fun is_recursive_field :: "field \<Rightarrow> bool" where
  "is_recursive_field (Field _ _ (Some _)) = True"
| "is_recursive_field _ = False"

fun is_reflexive_field :: "field \<Rightarrow> bool" where
  "is_reflexive_field (Field _ (Pi _ _) (Some _)) = True"
| "is_reflexive_field _ = False"

definition check_inductive_header :: "environment \<Rightarrow> header \<Rightarrow> level outcome" where
  "check_inductive_header env h = do {
    guard (decl_name h \<noteq> Anonymous \<and> get_const env (decl_name h) = None)
      (STR ''duplicate or anonymous declaration name'');
    guard (distinct (level_params h)) (STR ''duplicate universe parameter'');
    infer_sort env (context_of h) (decl_type h)
  }"

definition input_family ::
  "header \<Rightarrow> nat \<Rightarrow> name list \<Rightarrow> (name \<times> header) list \<Rightarrow> family \<Rightarrow> inductive_type outcome"
where
  "input_family base np names constructors f = (case f of Family h n _ input_names cn _ _ _ \<Rightarrow> do {
    guard (n = np \<and> level_params h = level_params base \<and> decl_safety h = decl_safety base
      \<and> input_names = names) (STR ''inconsistent inductive header'');
    hs \<leftarrow> traverse_outcome (\<lambda>c. from_option (map_of constructors c) (STR ''missing constructor'')) cn;
    Accepted (Inductive_Type h hs)
  })"

definition validate_input ::
  "environment \<Rightarrow> environment \<Rightarrow> typing_context \<Rightarrow> name list \<Rightarrow> level list \<Rightarrow> nat
     \<Rightarrow> inductive_type \<Rightarrow> unit outcome"
where
  "validate_input env families base names us np t = (case t of Inductive_Type h hs \<Rightarrow> do {
    check_inductive_header env h;
    traverse_outcome (\<lambda>c. do {
      guard (uniform_parameters names us np (decl_type c)) (STR ''nonuniform inductive parameters or reserved name'');
      infer_sort families base (decl_type c)
    }) hs;
    Accepted ()
  })"

definition infer_shape ::
  "environment \<Rightarrow> typing_context \<Rightarrow> typing_context \<Rightarrow> telescope \<Rightarrow> inductive_type \<Rightarrow> shape outcome"
where
  "infer_shape env base cp ps t = (case t of Inductive_Type h _ \<Rightarrow> do {
    check_inductive_header env h;
    body \<leftarrow> with_params env base ps (decl_type h);
    (case telescope_of env cp body of (indices,Sort u,_) \<Rightarrow> Accepted (Shape h indices (Sort u))
      | _ \<Rightarrow> Rejected (STR ''inductive type does not end in a sort''))
  })"

fun type_universe :: "shape \<Rightarrow> level option" where
  "type_universe (Shape _ _ (Sort u)) = Some u"
| "type_universe _ = None"

definition intros_of ::
  "environment \<Rightarrow> typing_context \<Rightarrow> typing_context \<Rightarrow> telescope \<Rightarrow> level list \<Rightarrow> level
     \<Rightarrow> shape list \<Rightarrow> inductive_type \<Rightarrow> constructor_intro list outcome"
where
  "intros_of env base cp ps us universe targets t = (case t of Inductive_Type h constructors \<Rightarrow>
    traverse_outcome (check_intro env base cp ps us universe targets (decl_name h))
      (zip [0..<length constructors] constructors))"

definition new_family ::
  "nat \<Rightarrow> name list \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> inductive_type \<times> shape \<Rightarrow> family"
where
  "new_family np names recursive reflexive p = (case p of (Inductive_Type _ cs,Shape h ix _) \<Rightarrow>
    Family h np (length ix) names (map decl_name cs) 0 recursive reflexive)"

definition add_family_signatures :: "environment \<Rightarrow> inductive_type list \<Rightarrow> environment" where
  "add_family_signatures env ts = foldl (\<lambda>e t. put_const (inductive_header t) Sealed e) env ts"

definition derive_block ::
  "environment \<Rightarrow> typing_context \<Rightarrow> typing_context \<Rightarrow> telescope \<Rightarrow> level list
     \<Rightarrow> inductive_type list \<Rightarrow> (family list \<times> ctor list \<times> expr recursor list) outcome"
where
  "derive_block env base cp ps us types = do {
    shapes \<leftarrow> traverse_outcome (infer_shape env base cp ps) types;
    let names = map shape_name shapes;
    let families = add_family_signatures env types;
    case shapes of [] \<Rightarrow> Rejected (STR ''missing inductive sort'')
    | first # rest \<Rightarrow> do {
       universe \<leftarrow> from_option (type_universe first) (STR ''missing inductive sort'');
       guard (list_all (\<lambda>s. case type_universe s of Some u \<Rightarrow> level_eq universe u | None \<Rightarrow> False) rest)
         (STR ''mutual inductive universes differ'');
       groups \<leftarrow> traverse_outcome (intros_of families base cp ps us universe (map (add_target ps us) shapes)) types;
       let intros = concat groups;
       recs \<leftarrow> generate_recursors families cp (map clean_binder ps) universe types shapes intros;
       let fields = concat (map intro_fields intros);
       let fs = map (new_family (length ps) names (list_ex is_recursive_field fields)
         (list_ex is_reflexive_field fields)) (zip types shapes);
       Accepted (fs,map intro_ctor intros,recs)
    }
  }"

definition install_inductive :: "family list \<Rightarrow> ctor list \<Rightarrow> expr recursor list \<Rightarrow> environment \<Rightarrow> environment" where
  "install_inductive fs cs rs env =
    (let env1 = foldl (\<lambda>e f. put_const (family_header f) (IsFamily f) e) env fs;
         env2 = foldl (\<lambda>e c. put_const (ctor_header c) (IsConstructor c) e) env1 cs
     in foldl (\<lambda>e r. put_const (recursor_header r) (IsRecursor r) e) env2 rs)"

definition records_match :: "('a \<Rightarrow> name) \<Rightarrow> 'a list \<Rightarrow> 'a list \<Rightarrow> bool" where
  "records_match key computed supplied =
    (length computed = length supplied \<and> distinct (map key computed) \<and> distinct (map key supplied)
     \<and> list_all (List.member supplied) computed)"

definition check_recursors :: "environment \<Rightarrow> expr recursor list \<Rightarrow> unit outcome" where
  "check_recursors env rs = do {
    traverse_outcome (\<lambda>r. let h = recursor_header r in infer_sort env (context_of h) (decl_type h)) rs;
    Accepted ()
  }"

fun nested_count :: "family \<Rightarrow> nat" where
  "nested_count (Family _ _ _ _ _ n _ _) = n"

definition add_inductive ::
  "environment \<Rightarrow> family list \<Rightarrow> ctor list \<Rightarrow> expr recursor list \<Rightarrow> environment outcome"
where
  "add_inductive env input_fs input_cs input_rs =
    (case input_fs of [] \<Rightarrow> Rejected (STR ''empty inductive block'')
     | (Family first np _ _ _ _ _ _) # _ \<Rightarrow> do {
       let names = map (decl_name \<circ> family_header) input_fs;
       let base = context_of first;
       let us = map Param (level_params first);
       let ps = take np (fst (telescope_of env base (decl_type first)));
       guard (length ps = np) (STR ''invalid number of inductive parameters'');
       guard (distinct (names @ map (decl_name \<circ> ctor_header) input_cs
         @ map (decl_name \<circ> recursor_header) input_rs)) (STR ''duplicate declaration name'');
       let cs = map (\<lambda>x. let h = ctor_header x in (decl_name h,h)) input_cs;
       original \<leftarrow> traverse_outcome (input_family first np names cs) input_fs;
       let signatures = add_family_signatures env original;
       traverse_outcome (validate_input env signatures base names us np) original;
       guard (list_all (\<lambda>f. nested_count f = 0) input_fs)
         (STR ''nested inductive expansion pending'');
       let cp = foldl (\<lambda>c (_,t). extend c t) base ps;
       (fs,constructors,recursors) \<leftarrow> derive_block env base cp ps us original;
       guard (fs = input_fs) (STR ''inductive metadata mismatch'');
       guard (records_match (decl_name \<circ> ctor_header) constructors input_cs)
         (STR ''constructor metadata mismatch'');
       guard (records_match (decl_name \<circ> recursor_header) recursors input_rs)
         (STR ''recursor metadata mismatch'');
       let result = install_inductive fs constructors recursors env;
       check_recursors result recursors;
       Accepted result
     })"

end
