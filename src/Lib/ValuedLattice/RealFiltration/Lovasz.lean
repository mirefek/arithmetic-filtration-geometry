import Lib.ValuedLattice.RealFiltration.Basic

/-! Selected declarations from abc-lean, with longer proofs omitted. -/

open Filter Topology Set MeasureTheory MetricLattice CompleteMetricLattice
open scoped NNReal RealInnerProductSpace
namespace RealFiltration
variable {L : Type*} [CompleteMetricLattice L] {x y : RealFiltration L} {χ ψ : L → ℝ}
variable (x y) (S : L)
/-- The inner product of two filtrations is the Lovász extension of `val (S ⊓ T)` in both variables,
the integral over `(a, b)` of
`val (x_a ⊓ y_b) - val (x_a ⊓ 0_b) - val (0_a ⊓ y_b) + val (0_a ⊓ 0_b)`. It imitates Hoeffding's
formula for `E XY`. -/
@[irreducible] noncomputable instance : Inner ℝ (RealFiltration L) :=
  ⟨fun x y => lovasz (fun S => lovasz (fun T => val (S ⊓ T)) y) x⟩

unseal instInnerReal
end RealFiltration
