theory Lean_Export
  imports Lean_Declaration
begin

definition kernel_smoke :: bool where
  "kernel_smoke =
    (let c = Context Safe [] [] [];
         id_term = Lam (Sort Zero) (BVar 0);
         id_type = Pi (Sort Zero) (Sort Zero)
     in check_type empty_env c id_term id_type = Accepted ()
       \<and> infer_type empty_env c id_term = Accepted id_type
       \<and> normalize empty_env c (App id_term (Sort Zero)) = Sort Zero
       \<and> (case check_type empty_env c id_term (Pi (Sort (Succ Zero)) (Sort Zero))
            of Rejected _ \<Rightarrow> True | Accepted _ \<Rightarrow> False)
       \<and> level_eq (IMax (Succ Zero) Zero) Zero)"

lemma kernel_smoke_passes: kernel_smoke by eval

definition local_id :: "integer \<Rightarrow> int" where "local_id = int_of_integer"

export_code Anonymous Segment Number Zero Succ Max IMax Param
  BVar FVar Sort Const App Lam Pi LetE Proj NatLit StrLit
  Safe Unsafe Partial QType QMake QLift QInd Header Family Constructor Rule Recursor
  Axiom Definition Theorem Opaque Mutual Quotients Inductive Accepted Rejected
  nat_of_integer local_id add_decl check_declarations kernel_smoke instantiate instantiate_many abstract_local spine level_le level_eq level_is_zero
  empty_env put_const context_of infer_type check_type normalize definitionally_equal
  in Haskell module_name Clean_Isabelle file_prefix Clean_Isabelle

end
