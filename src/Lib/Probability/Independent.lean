import Lib.Probability.SampleSpace
import Lib.Probability.Balanced

/-! Selected declarations from abc-lean, with longer proofs omitted. -/

open Function Filter
namespace Discrete
variable {α β γ δ σ τ : Type} {I J : Finset Site}
/-- A random variable is uniform if it is a balanced function of the pattern on a finite set of
sites, that is, a function whose fibres all have the same size. It then takes every value of its
type with the same probability. -/
def Uniform (E : SampleSpace → α) : Prop := ∃ I π, IsBalanced π ∧ E = π ∘ pattern I

variable {E E₁ E₂ : SampleSpace → α} {E' : SampleSpace → β}
variable {Z : SampleSpace → α} {Z' : SampleSpace → β} {Y : SampleSpace → γ} {Y' : SampleSpace → δ}
/-- Two random variables are independent if they are functions of the two members of a uniform pair.
Then both are local and their joint law is the product of their laws. The converse holds too, but is
not proved here: if both are functions of a pattern with `N` values, and `Z = a` and `Z' = b` hold
for `n` and `n'` of these, then after adding a site with `N` symbols both hold for `n n'` patterns,
which can be arranged as a rectangle in an `N × N` square. -/
def Independent (Z : SampleSpace → α) (Z' : SampleSpace → β) : Prop :=
  ∃ (γ δ : Type) (E : SampleSpace → γ) (E' : SampleSpace → δ) (f : γ → α) (f' : δ → β),
    Uniform (pair E E') ∧ Z = f ∘ E ∧ Z' = f' ∘ E'

end Discrete
