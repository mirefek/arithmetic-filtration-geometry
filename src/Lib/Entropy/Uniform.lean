import Lib.Probability.Uniform

/-! Selected declarations from abc-lean, with longer proofs omitted. -/

open Real
open scoped BigOperators
namespace Finset
variable {Ω α β : Type*} (s : Finset Ω)
/-- The surprisal `-log P(X = a)` of the value `a`. -/
noncomputable def surprisal (X : Ω → α) (a : α) : ℝ := -log (s.prob (X · = a))

/-- The entropy `H(X)` for the uniform law on `s`. -/
protected noncomputable def entropy (X : Ω → α) : ℝ := 𝔼 ω ∈ s, s.surprisal X (X ω)

variable {s} {X : Ω → α} {Y : Ω → β} {E : Ω → Prop} {ω : Ω}
end Finset
