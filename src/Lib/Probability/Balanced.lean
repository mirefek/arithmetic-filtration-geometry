import Mathlib

/-! Selected declarations from abc-lean, with longer proofs omitted. -/

open Function
namespace Discrete
variable {α β γ δ : Type} {f f' : α → β}
/-- A map `f : α → β` is balanced if it is the first coordinate of a bijection of `α` with a product
`β × γ`. For finite sets this says that all fibres of `f` have the same size, so that `f` takes the
uniform distribution to the uniform distribution. -/
def IsBalanced (f : α → β) : Prop := ∃ (γ : Type) (r : α → γ), Bijective fun a => (f a, r a)

end Discrete
