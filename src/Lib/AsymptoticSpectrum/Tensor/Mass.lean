import Lib.AsymptoticSpectrum.Tensor.Scalars
import Lib.Combinatorics.Setoid

/-! Selected declarations from abc-lean, with longer proofs omitted. -/

open Finset Real
namespace Tensor
variable {K : Type} [ValuedSeminormedRing K] {V W Ω Θ : Type} [Fintype Ω] [Fintype Θ]
  {μ : Ω → K} {ν : Θ → K}  {h h' : ℝ}
/-- The mass of the weights `μ`: the sum of their seminorms. -/
def mass {K : Type} [SeminormedAddGroup K] (μ : Ω → K) : ℝ := ∑ s, ‖μ s‖

end Tensor
