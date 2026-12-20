import Lib.Entropy.Uniform
import Lib.Probability.Independent

/-! Selected declarations from abc-lean, with longer proofs omitted. -/

open Function Filter Real Finset
open scoped BigOperators
namespace Discrete
variable {Γ Δ α β : Type} [Fintype Γ] [Fintype Δ]
/-- The Shannon entropy `H(X) = -∑ P(X = a) log P(X = a)` of a random variable `X` on `SampleSpace`,
a countable product of finite rings with independent uniform coordinates. The outcome
`ofPattern I w` has the pattern `w` on the finite set `I` and is zero elsewhere. In this way
`X` becomes a variable on the finite set of the patterns on `I`, and `H(X)` is the limit of its
entropy as `I` grows. If `X` depends on only finitely many coordinates, the limit exists: the
entropy is constant as soon as `I` contains them. Where there is no limit, the value is
unspecified. -/
noncomputable def entropy (X : SampleSpace → α) : ℝ :=
  limUnder atTop fun I => univ.entropy (X ∘ ofPattern I)

variable {X : SampleSpace → α} {Y : SampleSpace → β} {T : SampleSpace → Γ}
attribute [irreducible] entropy
end Discrete
