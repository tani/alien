import Init.Prelude

namespace Regression
inductive U where
  | z

abbrev Pred (α : Type) := α → Prop
inductive Rel : Pred U where
  | z : Rel U.z

structure Box (α : Type) where
  field : α

inductive Tree where
  | leaf : Tree
  | wrap : Box Tree → Tree

theorem unbox (p : Box Tree) :
    @Tree.rec_1 (fun _ => U) (fun _ => Tree) U.z (fun _ _ => U.z) (fun x _ => x) p = p.field :=
  Eq.refl p.field
end Regression
