import Lib.CatZero.Embedding
import Lib.CatZero.Associativity
import Lib.ValuedLattice.RealFiltration.Sum

/-! Selected declarations from abc-lean, with longer proofs omitted. -/

open Filter Topology Set MeasureTheory MetricLattice CompleteMetricLattice CatZeroCone
open scoped NNReal RealInnerProductSpace
variable {L L' : Type*} [CompleteMetricLattice L] [CompleteMetricLattice L']
namespace RealFiltration
variable (f : MetricLatticeHom L L') (x y : RealFiltration L)
/-- The push-forward of `x`, with the steps `f (x_a)`, along a monotone map `f` that preserves the
dimension `val` and `⊤`. -/
noncomputable def map : RealFiltration L' :=
  x.mapLipschitz f.toBoundedOrderHom f.lipschitzWith

variable {x}
variable (x)
/-- **The push-forward is a contraction**: it preserves norms and is 1-Lipschitz. -/
theorem isNormPreservingContraction_map :
    IsNormPreservingContraction (map f) := by sorry

end RealFiltration
