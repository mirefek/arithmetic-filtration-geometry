import New.Model.Gaussian.Profile.Copies
import Lib.CatZero.Associativity
import Lib.CatZero.Ultralimit

/-! Selected declarations from abc-lean, with longer proofs omitted. -/

open Function Filter Topology Discrete CatZeroCone
open scoped NNReal RealInnerProductSpace
namespace ModP
variable {X : Type*} [CatZeroCone X] [MulAction LocalPerm X] {α β γ : Type} {I J : Finset Site}
/-- The point `y` depends only on the random variable `Z`: it is fixed by every local permutation
that leaves `Z` unchanged. This imitates measurability with respect to `Z`, as for the action on
`L²` of the sample space. -/
def DependsOnVar (y : X) (Z : SampleSpace → α) : Prop := ∀ g : LocalPerm, g • Z = Z → g • y = y

variable [IsIsometricSMul LocalPerm X] [SMulCommClass LocalPerm ℝ≥0 X]
  {Z : SampleSpace → α} {Z' : SampleSpace → β} {x y u : X} {g : LocalPerm}
/-- The points that depend only on `Z` form a subcone: the set is closed, contains the apex and is
stable under nonnegative multiples and `∔`. -/
theorem isSubcone_dependsOnVar (Z : SampleSpace → α) : IsSubcone {y : X | DependsOnVar y Z} := by sorry

variable (Z u)
/-- The points that depend only on `Z` form a CAT(0) cone. -/
instance : CatZeroCone {y : X // DependsOnVar y Z} := (isSubcone_dependsOnVar Z).catZeroCone

/-- The inclusion of the points that depend only on `Z` preserves inner products, hence distances,
multiples and sums (`IsConeEmbedding`). -/
theorem isConeEmbedding_val : IsConeEmbedding (Subtype.val : {y // DependsOnVar y Z} → X) := by sorry

/-- The conditional projection `P_Z u` given `Z`: the point nearest to `u` among those that depend
only on `Z`. It imitates the conditional expectation `𝔼[u | Z]`, the orthogonal projection in
`L²`. -/
noncomputable def condProj : X := (isConeEmbedding_val Z).nearest u

variable {Z u}
attribute [irreducible] condProj
end ModP
