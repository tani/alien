theory Lean_Level
  imports Lean_Syntax
begin

section \<open>Universe comparison\<close>

fun parameters :: "level \<Rightarrow> name list" where
  "parameters Zero = []"
| "parameters (Param n) = [n]"
| "parameters (Succ a) = parameters a"
| "parameters (Max a b) = parameters a @ parameters b"
| "parameters (IMax a b) = parameters a @ parameters b"

fun replace_level :: "(name \<times> level) list \<Rightarrow> level \<Rightarrow> level" where
  "replace_level env Zero = Zero"
| "replace_level env (Param n) = map_of_default env n (Param n)"
| "replace_level env (Succ a) = Succ (replace_level env a)"
| "replace_level env (Max a b) = Max (replace_level env a) (replace_level env b)"
| "replace_level env (IMax a b) = IMax (replace_level env a) (replace_level env b)"

fun map_levels :: "(level \<Rightarrow> level) \<Rightarrow> expr \<Rightarrow> expr" where
  "map_levels f (Sort u) = Sort (f u)"
| "map_levels f (Const n us) = Const n (map f us)"
| "map_levels f (App a b) = App (map_levels f a) (map_levels f b)"
| "map_levels f (Lam a b) = Lam (map_levels f a) (map_levels f b)"
| "map_levels f (Pi a b) = Pi (map_levels f a) (map_levels f b)"
| "map_levels f (LetE a v b) = LetE (map_levels f a) (map_levels f v) (map_levels f b)"
| "map_levels f (Proj n i t) = Proj n i (map_levels f t)"
| "map_levels f e = e"

definition substitute_levels :: "name list \<Rightarrow> level list \<Rightarrow> expr \<Rightarrow> expr" where
  "substitute_levels ns us =
    (if ns = [] \<or> map Param ns = us then id
     else map_levels (replace_level (zip ns us)))"

fun eval_level :: "(name \<Rightarrow> nat) \<Rightarrow> level \<Rightarrow> nat" where
  "eval_level env Zero = 0"
| "eval_level env (Param n) = env n"
| "eval_level env (Succ a) = Suc (eval_level env a)"
| "eval_level env (Max a b) = max (eval_level env a) (eval_level env b)"
| "eval_level env (IMax a b) =
    (let k = eval_level env b in if k = 0 then 0 else max (eval_level env a) k)"

fun positive :: "name list \<Rightarrow> level \<Rightarrow> bool" where
  "positive ps Zero = False"
| "positive ps (Param n) = List.member ps n"
| "positive ps (Succ _) = True"
| "positive ps (Max a b) = (positive ps a \<or> positive ps b)"
| "positive ps (IMax a b) = positive ps b"

fun zero_variables :: "level \<Rightarrow> name list option" where
  "zero_variables Zero = Some []"
| "zero_variables (Param n) = Some [n]"
| "zero_variables (Succ a) = None"
| "zero_variables (Max a b) = (case zero_variables a of None \<Rightarrow> None
    | Some as \<Rightarrow> map_option ((@) as) (zero_variables b))"
| "zero_variables (IMax a b) = zero_variables b"

fun branch_variables :: "level \<Rightarrow> name list" where
  "branch_variables (Succ a) = branch_variables a"
| "branch_variables (Max a b) = branch_variables a @ branch_variables b"
| "branch_variables (IMax a b) =
     (case zero_variables b of None \<Rightarrow> [] | Some ns \<Rightarrow> ns)
       @ branch_variables a @ branch_variables b"
| "branch_variables _ = []"

fun level_pieces :: "name list \<Rightarrow> name list \<Rightarrow> level \<Rightarrow> (name option \<times> nat) list" where
  "level_pieces zs ps Zero = [(None,0)]"
| "level_pieces zs ps (Param n) =
     (if List.member zs n then [(None,0)] else [(Some n, if List.member ps n then 1 else 0)])"
| "level_pieces zs ps (Succ a) = map (\<lambda>(n,k). (n,Suc k)) (level_pieces zs ps a)"
| "level_pieces zs ps (Max a b) = level_pieces zs ps a @ level_pieces zs ps b"
| "level_pieces zs ps (IMax a b) = (if positive ps b
     then level_pieces zs ps a @ level_pieces zs ps b else [(None,0)])"

fun forall_cases :: "name list \<Rightarrow> (name list \<Rightarrow> name list \<Rightarrow> bool) \<Rightarrow> bool" where
  "forall_cases [] p = p [] []"
| "forall_cases (n # ns) p = forall_cases ns (\<lambda>zs ps. p (n # zs) ps \<and> p zs (n # ps))"

fun covered_by :: "(name option \<times> nat) list \<Rightarrow> name option \<times> nat \<Rightarrow> bool" where
  "covered_by ys (None,k) = list_ex (\<lambda>(_,j). k \<le> j) ys"
| "covered_by ys (Some n,k) = list_ex (\<lambda>(m,j). m = Some n \<and> k \<le> j) ys"

definition level_le :: "level \<Rightarrow> level \<Rightarrow> bool" where
  "level_le a b \<longleftrightarrow>
    a = b \<or> forall_cases (remdups (branch_variables a @ branch_variables b))
      (\<lambda>zs ps. let right = level_pieces zs ps b
        in list_all (covered_by right) (level_pieces zs ps a))"

definition level_eq :: "level \<Rightarrow> level \<Rightarrow> bool" where
  "level_eq a b \<longleftrightarrow> level_le a b \<and> level_le b a"

definition level_is_zero :: "level \<Rightarrow> bool" where
  "level_is_zero a \<longleftrightarrow> level_le a Zero"

lemma positive_correct:
  "positive ps u = (eval_level (\<lambda>n. if n \<in> set ps then 1 else 0) u > 0)"
  by (induction u) (auto simp: Let_def)

lemma level_le_refl[simp]: "level_le a a"
  by (simp add: level_le_def)

end
