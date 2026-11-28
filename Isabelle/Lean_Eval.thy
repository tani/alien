theory Lean_Eval
  imports Lean_Level
begin

section \<open>Recursive demands\<close>

text \<open>
  Normalization, inference and conversion can ask for each other's results.
  A demand carries the continuation for the requested result. The interpreter
  only takes tail calls, so executable recursion needs no reduction fuel.
\<close>

datatype ('a,'q,'r) computation =
    Done 'a
  | Ask 'q "'r \<Rightarrow> ('a,'q,'r) computation"

primrec then_compute ::
  "('a,'q,'r) computation \<Rightarrow> ('a \<Rightarrow> ('b,'q,'r) computation) \<Rightarrow> ('b,'q,'r) computation"
where
  "then_compute (Done a) k = k a"
| "then_compute (Ask q resume) k = Ask q (\<lambda>r. then_compute (resume r) k)"

partial_function (tailrec) run_computation ::
  "('q \<Rightarrow> ('r,'q,'r) computation) \<Rightarrow> ('a,'q,'r) computation \<Rightarrow> 'a"
where
  "run_computation dispatch work =
    (case work of Done a \<Rightarrow> a
     | Ask q resume \<Rightarrow> run_computation dispatch (then_compute (dispatch q) resume))"

declare run_computation.simps[code]

lemma run_done[simp]: "run_computation dispatch (Done a) = a"
  by (subst run_computation.simps) simp

lemma run_ask:
  "run_computation dispatch (Ask q resume) =
   run_computation dispatch (then_compute (dispatch q) resume)"
  by (subst run_computation.simps) simp

end
