theory Lean_Recursor
  imports Lean_Inductive
begin

section \<open>Elimination universes, motives and minor premises\<close>

partial_function (tailrec) decimal_from :: "nat \<Rightarrow> nat list \<Rightarrow> nat list" where
  "decimal_from n digits =
    (if n < 10 then (48 + n) # digits
     else decimal_from (n div 10) ((48 + n mod 10) # digits))"

declare decimal_from.simps[code]

fun motive_universe_name :: "nat \<Rightarrow> name" where
  "motive_universe_name 0 = atomic_name (STR ''u'')"
| "motive_universe_name (Suc i) = Segment Anonymous ([117,95] @ decimal_from (Suc i) [])"

partial_function (tailrec) fresh_universe :: "name list \<Rightarrow> nat \<Rightarrow> name" where
  "fresh_universe used i = (let n = motive_universe_name i in
    if List.member used n then fresh_universe used (Suc i) else n)"

declare fresh_universe.simps[code]

fun field_binding :: "field \<Rightarrow> int \<times> expr" where
  "field_binding (Field i t _) = (i,t)"

fun recursive_fields :: "field list \<Rightarrow> (int \<times> telescope \<times> name \<times> expr list) list" where
  "recursive_fields [] = []"
| "recursive_fields (Field _ _ None # fs) = recursive_fields fs"
| "recursive_fields (Field i _ (Some (ds,n,indices)) # fs) = (i,ds,n,indices) # recursive_fields fs"

definition elimination ::
  "environment \<Rightarrow> typing_context \<Rightarrow> level \<Rightarrow> inductive_type list \<Rightarrow> constructor_intro list \<Rightarrow> (level \<times> bool) outcome"
where
  "elimination env cp universe types intros =
    (let large = Param (fresh_universe (local_universes cp) 0)
     in if positive [] universe then Accepted (large,False)
     else case (types,intros) of ([_],[]) \<Rightarrow> Accepted (large,False)
     | ([_],[Introduction _ fields indices]) \<Rightarrow>
       (let cf = foldl (\<lambda>c field. extend c (snd (field_binding field))) cp fields;
            permitted = (\<lambda>field. case field_binding field of (i,t) \<Rightarrow> do {
              u \<leftarrow> infer_sort env cf t;
              Accepted (level_is_zero u \<or> List.member indices (FVar i))
            })
        in do {
          permissions \<leftarrow> traverse_outcome permitted fields;
          Accepted (if list_all id permissions then large else Zero,
                     level_is_zero universe \<and> fields = [])
        })
     | _ \<Rightarrow> Accepted (Zero,False))"

fun add_target :: "telescope \<Rightarrow> level list \<Rightarrow> shape \<Rightarrow> shape" where
  "add_target ps us (Shape h ix _) =
    Shape h ix (apply_args (Const (decl_name h) us) (variables ps @ variables ix))"

definition motive_of :: "(int \<times> shape) list \<Rightarrow> name \<Rightarrow> expr outcome" where
  "motive_of motives n = (case map_of (map (\<lambda>(i,s). (shape_name s,i)) motives) n
    of Some i \<Rightarrow> Accepted (FVar i) | None \<Rightarrow> Rejected (STR ''missing motive''))"

definition motive_binding :: "nat \<Rightarrow> level \<Rightarrow> int \<times> shape \<Rightarrow> int \<times> expr" where
  "motive_binding np universe p = (case p of (i,Shape _ indices target) \<Rightarrow>
    (i,pis (map clean_binder indices @ [(int (np + length indices),target)]) (Sort universe)))"

definition induction_hypothesis ::
  "(int \<times> shape) list \<Rightarrow> int \<times> (int \<times> telescope \<times> name \<times> expr list) \<Rightarrow> (int \<times> expr) outcome"
where
  "induction_hypothesis motives p = (case p of (j,i,params,n,indices) \<Rightarrow> do {
    motive \<leftarrow> motive_of motives n;
    Accepted (j,pis (map clean_binder params)
      (apply_args motive (indices @ [apply_args (FVar i) (variables params)])))
  })"

definition minor_binding ::
  "telescope \<Rightarrow> level list \<Rightarrow> (int \<times> shape) list \<Rightarrow> nat \<Rightarrow> int \<times> constructor_intro \<Rightarrow> (int \<times> expr) outcome"
where
  "minor_binding ps us motives nb p = (case p of (j,Introduction (Constructor h n _ _ _) fields indices) \<Rightarrow> do {
    let fs = map (clean_binder \<circ> field_binding) fields;
    let rec_fields = recursive_fields fields;
    motive \<leftarrow> motive_of motives n;
    hypotheses \<leftarrow> traverse_outcome (induction_hypothesis motives)
      (zip (map (\<lambda>i. j - int (nb + i)) [0..<length rec_fields]) rec_fields);
    let value = apply_args (Const (decl_name h) us) (variables ps @ variables fs);
    Accepted (j,pis (fs @ hypotheses) (apply_args motive (indices @ [value])))
  })"

definition recursion_call ::
  "name list \<Rightarrow> telescope \<Rightarrow> (int \<times> telescope \<times> name \<times> expr list) \<Rightarrow> expr"
where
  "recursion_call us binders p = (case p of (i,params,n,indices) \<Rightarrow>
    lams (map clean_binder params)
      (apply_args (Const (rec_name n) (map Param us))
        (variables binders @ indices @ [apply_args (FVar i) (variables params)])))"

definition recursor_rule ::
  "name list \<Rightarrow> telescope \<Rightarrow> int \<times> constructor_intro \<Rightarrow> expr rule"
where
  "recursor_rule us binders p = (case p of (j,Introduction (Constructor h _ _ _ nf) fields _) \<Rightarrow>
    let fs = map (clean_binder \<circ> field_binding) fields;
        calls = map (recursion_call us binders) (recursive_fields fields)
    in Rule (decl_name h) nf (lams (binders @ fs) (apply_args (FVar j) (variables fs @ calls))))"

fun intro_family :: "constructor_intro \<Rightarrow> name" where
  "intro_family (Introduction (Constructor _ n _ _ _) _ _) = n"

definition make_recursor ::
  "typing_context \<Rightarrow> nat \<Rightarrow> name list \<Rightarrow> level \<Rightarrow> bool \<Rightarrow> telescope
     \<Rightarrow> (int \<times> constructor_intro) list \<Rightarrow> int \<times> shape \<Rightarrow> expr recursor"
where
  "make_recursor cp np names universe k binders minors p = (case p of (m,Shape h indices target) \<Rightarrow>
    let params = local_universes cp;
        us = (case universe of Param u \<Rightarrow> u # params | _ \<Rightarrow> params);
        ni = length indices;
        major = (int (np + ni),target);
        result = apply_args (FVar m) (variables indices @ [FVar (fst major)]);
        t = pis (binders @ map clean_binder indices @ [major]) result;
        rh = Header (rec_name (decl_name h)) us t (local_safety cp);
        rules = map (recursor_rule us binders) (filter (\<lambda>i. intro_family (snd i) = decl_name h) minors)
    in Recursor rh names np ni (length names) (length minors) k rules)"

definition generate_recursors ::
  "environment \<Rightarrow> typing_context \<Rightarrow> telescope \<Rightarrow> level \<Rightarrow> inductive_type list
     \<Rightarrow> shape list \<Rightarrow> constructor_intro list \<Rightarrow> expr recursor list outcome"
where
  "generate_recursors env cp ps u types shapes intros = do {
    (universe,k) \<leftarrow> elimination env cp u types intros;
    let us = map Param (local_universes cp);
    let names = map shape_name shapes;
    let targets = map (add_target ps us) shapes;
    let motives = zip (map (\<lambda>i. - int (Suc i)) [0..<length shapes]) targets;
    let minors = zip (map (\<lambda>i. - int (Suc (length shapes + i))) [0..<length intros]) intros;
    minor_types \<leftarrow> traverse_outcome (minor_binding ps us motives (length minors)) minors;
    let binders = ps @ map (motive_binding (length ps) universe) motives @ minor_types;
    Accepted (map (make_recursor cp (length ps) names universe k binders minors) motives)
  }"

end
