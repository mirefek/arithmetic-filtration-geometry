import Mathlib

/-! Selected declarations from abc-lean, with longer proofs omitted. -/

open Real
open scoped BigOperators
namespace Finset
variable {Ω Ω' α β : Type*} (s : Finset Ω)
open Classical in
/-- The probability of the event `E` for the uniform law on `s`: the proportion of the points of `s`
that satisfy `E`. It is `0` if `s` is empty. -/
noncomputable def prob (E : Ω → Prop) : ℝ := #{ω ∈ s | E ω} / #s

variable {s} {X : Ω → α} {Y : Ω → β} {E F : Ω → Prop}
end Finset
