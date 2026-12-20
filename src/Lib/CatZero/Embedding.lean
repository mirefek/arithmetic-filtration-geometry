import Lib.CatZero.Associativity
import Lib.CatZero.Gradient

/-! Selected declarations from abc-lean, with longer proofs omitted. -/

open Set
open scoped NNReal RealInnerProductSpace
namespace CatZeroCone
variable {X Y Z : Type*} [CatZeroCone X] [CatZeroCone Y] [CatZeroCone Z]
/-- A 1-Lipschitz map of CAT(0) cones that preserves the distance to the apex. Such a map commutes
with scaling and does not decrease inner products. Examples are the norm, as a map to the half-line,
and the push-forward of filtrations along a monotone map of lattices that preserves dimension and
`⊤` (`RealFiltration.isNormPreservingContraction_map`). -/
structure IsNormPreservingContraction (f : X → Y) : Prop where
  /-- The map preserves the distance to the apex. -/
  map_norm x : ‖f x‖ = ‖x‖
  /-- The map does not increase distances. -/
  dist_le x y : dist (f x) (f y) ≤ dist x y

/-- A *cone embedding* is a map of CAT(0) cones that preserves inner products, and hence distances,
multiples and sums. An example is a linear isometry between Hilbert spaces. -/
structure IsConeEmbedding (j : Y → X) : Prop where
  /-- The map preserves inner products. -/
  map_inner y y' : ⟪j y, j y'⟫ = ⟪y, y'⟫

namespace IsConeEmbedding
variable {j : Y → X} (hj : IsConeEmbedding j) (c : ℝ≥0) (x : X) (y y' : Y)
include hj
/-- A cone embedding is `1`-Lipschitz and preserves norms (`IsNormPreservingContraction`); this
gives its laws for multiples and sums. -/
theorem isNormPreservingContraction :
    IsNormPreservingContraction j := by sorry

/-- The point of `Y` whose image under the cone embedding `j` is nearest to `x` (`dist_sq_add_le`),
that is, the gradient of `⟪x, j ·⟫`. For Hilbert spaces this is the adjoint of `j` applied to `x`. -/
noncomputable def nearest (_ : IsConeEmbedding j) (x : X) : Y := gradientOn univ (⟪x, j ·⟫)

end IsConeEmbedding
end CatZeroCone
