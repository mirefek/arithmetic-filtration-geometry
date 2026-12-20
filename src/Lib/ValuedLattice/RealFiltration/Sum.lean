import Lib.CatZero.Associativity
import Lib.ValuedLattice.RealFiltration.Metric

/-! Selected declarations from abc-lean, with longer proofs omitted. -/

open Filter Topology Set MeasureTheory MetricLattice CompleteMetricLattice
open scoped NNReal RealInnerProductSpace CatZeroCone
variable {L : Type*} [CompleteMetricLattice L]
namespace RealFiltration
variable {x y z x' y' : RealFiltration L}
/-- The sum `x ∔ y` is the filtration whose step at `c` is the meet of the `x_a ⊔ y_b` with
`a + b = c`. It is not associative in general. -/
@[irreducible] noncomputable instance : ConeAdd (RealFiltration L) where
  coneAdd x y :=
    have anti : Antitone fun c => ⨅ a, x.step a ⊔ y.step (c - a) :=
      fun _ _ le => iInf_mono fun a => sup_le_sup_left ((y.shift a).antitone_step le) _
    { step c := ⨅ a, x.step a ⊔ y.step (c - a)
      antitone_step := by sorry
      continuousWithinAt_step c := by sorry
      integrable_mul := by sorry }

unseal instConeAdd
/-- **Filtrations form a CAT(0) cone.** The inner product obeys the law of cosines, is positively
homogeneous and superadditive on sums, and `‖x ∔ y‖²` is at most the expansion of `‖x + y‖²`. -/
noncomputable instance : CatZeroCone (RealFiltration L) where
  inner_eq := by sorry
  inner_smul_left t x y := by sorry
  inner_add_inner_le := by sorry
  inner_coneAdd_self_le := by sorry

end RealFiltration
