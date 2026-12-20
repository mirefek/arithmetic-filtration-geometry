import Lib.CatZero.Embedding
import New.ModP.Family.Info
import Lib.Entropy.Basic

/-! Selected declarations from abc-lean, with longer proofs omitted. -/

open Function Finset Real Discrete CatZeroCone
open Fintype (card)
open scoped NNReal RealInnerProductSpace
namespace ModP
variable {X : Type*} [CatZeroCone X] [EntropyCone X] {α β γ Γ Δ : Type}
  [Fintype Γ] [Nonempty Γ] [Fintype Δ] [Nonempty Δ] {Z : SampleSpace → α} {Z' : SampleSpace → β}
/-- **The squared norm of the information point is the entropy**: `‖𝓘(Z)‖² = H(Z)` for every local
variable `Z`. -/
theorem norm_info_sq (hZ : DependsOnFinite Z) : ‖info X Z‖ ^ 2 = entropy Z := by sorry

/-- For local `Z`, `Z'` the distance of `𝓘(Z, Z')` and `𝓘(Z')` is at most `√H(Z)`. -/
theorem dist_info_pair_le (hZ : DependsOnFinite Z) (hZ' : DependsOnFinite Z') :
    dist (info X (pair Z Z')) (info X Z') ≤ √(entropy Z) := by sorry

/-- If two local variables determine each other given a local `V`, their information points are
within `2 √H(V)`. -/
theorem dist_info_le_of_iff {V : SampleSpace → γ} (hZ : DependsOnFinite Z)
    (hZ' : DependsOnFinite Z')
    (hV : DependsOnFinite V) (h : ∀ ω ω', V ω = V ω' → (Z ω = Z ω' ↔ Z' ω = Z' ω')) :
    dist (info X Z) (info X Z') ≤ 2 * √(entropy V) := by sorry

end ModP
