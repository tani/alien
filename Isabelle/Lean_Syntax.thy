theory Lean_Syntax
  imports "HOL-Library.Code_Target_Numeral"
begin

section \<open>Lean expressions and declarations\<close>

text \<open>
  Bound variables use de Bruijn indices. Open telescopes use integer identifiers
  for local variables. Negative identifiers are available for synthesised motives
  and minor premises. String literals carry Unicode scalar values.
\<close>

datatype name = Anonymous | Segment name "nat list" | Number name nat
datatype level = Zero | Succ level | Max level level | IMax level level | Param name
datatype expr =
    BVar nat | FVar int | Sort level | Const name "level list"
  | App expr expr | Lam expr expr | Pi expr expr | LetE expr expr expr
  | Proj name nat expr | NatLit nat | StrLit "nat list"

datatype safety = Safe | Unsafe | Partial
datatype quot_kind = QType | QMake | QLift | QInd
datatype header = Header (decl_name: name) (level_params: "name list")
  (decl_type: expr) (decl_safety: safety)
datatype family = Family header nat nat "name list" "name list" nat bool bool
datatype ctor = Constructor header name nat nat nat
datatype 'a rule = Rule name nat 'a
datatype 'a recursor = Recursor header "name list" nat nat nat nat bool "'a rule list"
datatype lean_decl =
    Axiom header | Definition header expr | Theorem header expr | Opaque header expr
  | Mutual "lean_decl list" | Quotients "(header \<times> quot_kind) list"
  | Inductive "family list" "ctor list" "expr recursor list"

datatype kind =
    Postulate | Transparent expr | Sealed | IsFamily family
  | IsConstructor ctor | IsRecursor "expr recursor" | IsQuot quot_kind

type_synonym telescope = "(int \<times> expr) list"

definition name_of_parts :: "String.literal list \<Rightarrow> name" where
  "name_of_parts = foldl (\<lambda>n s. Segment n (map nat_of_integer (String.asciis_of_literal s))) Anonymous"

definition atomic_name :: "String.literal \<Rightarrow> name" where
  "atomic_name s = name_of_parts [s]"

fun name_key :: "name \<Rightarrow> nat list list" where
  "name_key Anonymous = []"
| "name_key (Segment n cs) = (1 # cs) # name_key n"
| "name_key (Number n i) = [0,i] # name_key n"

lemma name_key_injective: "name_key n = name_key m \<longleftrightarrow> n = m"
proof (induction n arbitrary: m)
  case Anonymous
  show ?case by (cases m) simp_all
next
  case (Segment n cs)
  then show ?case by (cases m) auto
next
  case (Number n i)
  then show ?case by (cases m) auto
qed

definition const :: "String.literal \<Rightarrow> expr" where
  "const s = Const (atomic_name s) []"

definition apply_args :: "expr \<Rightarrow> expr list \<Rightarrow> expr" where
  "apply_args = foldl App"

fun spine_from :: "expr \<Rightarrow> expr list \<Rightarrow> expr \<times> expr list" where
  "spine_from (App f a) xs = spine_from f (a # xs)"
| "spine_from e xs = (e,xs)"

definition spine :: "expr \<Rightarrow> expr \<times> expr list" where
  "spine e = spine_from e []"

lemma apply_args_append: "apply_args e (xs @ ys) = apply_args (apply_args e xs) ys"
  by (simp add: apply_args_def foldl_append)

lemma spine_from_rebuild: "case spine_from e xs of (h,as) \<Rightarrow> apply_args h as = apply_args e xs"
  by (induction e xs rule: spine_from.induct) (simp_all add: apply_args_def)

lemma spine_rebuild: "case spine e of (h,xs) \<Rightarrow> apply_args h xs = e"
  using spine_from_rebuild[of e "[]"] by (simp add: spine_def apply_args_def)

fun at_index :: "nat \<Rightarrow> 'a list \<Rightarrow> 'a option" where
  "at_index i [] = None"
| "at_index 0 (x # xs) = Some x"
| "at_index (Suc i) (x # xs) = at_index i xs"

fun loose :: "expr \<Rightarrow> nat" where
  "loose (BVar i) = Suc i"
| "loose (App f a) = max (loose f) (loose a)"
| "loose (Lam a b) = max (loose a) (loose b - 1)"
| "loose (Pi a b) = max (loose a) (loose b - 1)"
| "loose (LetE a v b) = max (loose a) (max (loose v) (loose b - 1))"
| "loose (Proj n i t) = loose t"
| "loose _ = 0"

fun has_local :: "expr \<Rightarrow> bool" where
  "has_local (FVar i) = True"
| "has_local (App f a) = (has_local f \<or> has_local a)"
| "has_local (Lam a b) = (has_local a \<or> has_local b)"
| "has_local (Pi a b) = (has_local a \<or> has_local b)"
| "has_local (LetE a v b) = (has_local a \<or> has_local v \<or> has_local b)"
| "has_local (Proj n i t) = has_local t"
| "has_local _ = False"

fun map_variables ::
  "(nat \<Rightarrow> nat \<Rightarrow> expr) \<Rightarrow> (nat \<Rightarrow> int \<Rightarrow> expr) \<Rightarrow> nat \<Rightarrow> expr \<Rightarrow> expr"
where
  "map_variables bound free d (BVar i) = bound d i"
| "map_variables bound free d (FVar i) = free d i"
| "map_variables bound free d (App f a) =
     App (map_variables bound free d f) (map_variables bound free d a)"
| "map_variables bound free d (Lam a b) =
     Lam (map_variables bound free d a) (map_variables bound free (Suc d) b)"
| "map_variables bound free d (Pi a b) =
     Pi (map_variables bound free d a) (map_variables bound free (Suc d) b)"
| "map_variables bound free d (LetE a v b) =
     LetE (map_variables bound free d a) (map_variables bound free d v)
       (map_variables bound free (Suc d) b)"
| "map_variables bound free d (Proj n i t) = Proj n i (map_variables bound free d t)"
| "map_variables bound free d t = t"

definition lift_by :: "nat \<Rightarrow> expr \<Rightarrow> expr" where
  "lift_by k = (if k = 0 then id
    else map_variables (\<lambda>d i. BVar (if i < d then i else i + k)) (\<lambda>_. FVar) 0)"

definition instantiate_many :: "expr list \<Rightarrow> expr \<Rightarrow> expr" where
  "instantiate_many args =
    (if args = [] then id else
      map_variables (\<lambda>d i. if i < d then BVar i else
        (case at_index (i - d) args of Some v \<Rightarrow> lift_by d v
         | None \<Rightarrow> BVar (i - length args))) (\<lambda>_. FVar) 0)"

definition instantiate :: "expr \<Rightarrow> expr \<Rightarrow> expr" where
  "instantiate a = instantiate_many [a]"

definition abstract_local :: "int \<Rightarrow> expr \<Rightarrow> expr" where
  "abstract_local x = map_variables (\<lambda>d i. BVar (if i < d then i else Suc i))
    (\<lambda>d i. if i = x then BVar d else FVar i) 0"

definition bind_telescope :: "(expr \<Rightarrow> expr \<Rightarrow> expr) \<Rightarrow> telescope \<Rightarrow> expr \<Rightarrow> expr" where
  "bind_telescope binder ds e = foldr (\<lambda>(i,t) b. binder t (abstract_local i b)) ds e"

abbreviation pis where "pis \<equiv> bind_telescope Pi"
abbreviation lams where "lams \<equiv> bind_telescope Lam"

lemma instantiate_bound_here[simp]: "instantiate a (BVar 0) = a"
  by (simp add: instantiate_def instantiate_many_def lift_by_def)
lemma instantiate_bound_outer[simp]: "instantiate a (BVar (Suc i)) = BVar i"
  by (simp add: instantiate_def instantiate_many_def)
lemma abstract_local_here[simp]: "abstract_local i (FVar i) = BVar 0"
  by (simp add: abstract_local_def)

definition map_of_default :: "('a \<times> 'b) list \<Rightarrow> 'a \<Rightarrow> 'b \<Rightarrow> 'b" where
  "map_of_default xs k fallback = (case map_of xs k of None \<Rightarrow> fallback | Some v \<Rightarrow> v)"

fun nth_children :: "expr \<Rightarrow> expr list" where
  "nth_children (App f a) = [f,a]"
| "nth_children (Lam a b) = [a,b]"
| "nth_children (Pi a b) = [a,b]"
| "nth_children (LetE a v b) = [a,v,b]"
| "nth_children (Proj n i t) = [t]"
| "nth_children _ = []"

end
