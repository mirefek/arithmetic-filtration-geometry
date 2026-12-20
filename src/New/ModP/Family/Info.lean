import New.ModP.Family.EntropyCone
import Lib.Entropy.Basic

/-! Selected declarations from abc-lean, with longer proofs omitted. -/

open Function Discrete CatZeroCone
open scoped NNReal RealInnerProductSpace
namespace ModP
open EntropyCone
variable {X : Type*} [CatZeroCone X] [EntropyCone X] {α β : Type} {Z : SampleSpace → α}
  {Z' : SampleSpace → β} {y : X} {I J : Finset Site} {g : LocalPerm}
local notation "F" I:max => point X (PartitionProfile.block 1 I)
variable (X Z) in
/-- The information point `𝓘(Z)` of a local variable `Z`: the point nearest to `F(I)` among those
that depend only on `Z`, for a finite set `I` of sites that determines `Z`; the choice of `I` does
not matter (`info_eq_condProj`). It imitates the conditional expectation of `F(I)` given `Z`. For
`Z` the pattern on `I` it is `F(I)`, and its squared norm is the entropy of `Z`
(`ModP.norm_info_sq`). -/
noncomputable def info : X :=
  condProj Z (F (Classical.epsilon fun I => Z.FactorsThrough (pattern I)))

/-- The information point `𝓘(Z)` is centered (`IsCentered`): it lies in the subcone where points on
independent variables are orthogonal, like random variables of mean zero. -/
instance : IsCentered (info X Z) := by sorry

end ModP
