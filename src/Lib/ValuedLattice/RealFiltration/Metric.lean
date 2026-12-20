import Lib.CatZero.Basic
import Lib.ValuedLattice.RealFiltration.Lovasz

/-! Selected declarations from abc-lean, with longer proofs omitted. -/

open Filter Topology Set MeasureTheory MetricLattice CompleteMetricLattice
open scoped NNReal RealInnerProductSpace
open IsSortingLattice
variable {L : Type*} [CompleteMetricLattice L] {s : ℝ → L}
namespace RealFiltration
variable (x y z : RealFiltration L)
/-- The integrand of half the squared distance of `x` and `y`. At `q = (a, b)` it is the dimension
of `x_a` modulo `y_b` if `b < a`, and of `y_b` modulo `x_a` otherwise. If `x_a` and `y_b` are the
events `{X ≥ a}` and `{Y ≥ b}` for random variables `X` and `Y`, it is the probability that
`Y < b < a ≤ X` or `X < a ≤ b ≤ Y`; these `(a, b)` fill a triangle of area `(X - Y) ^ 2 / 2`. -/
noncomputable def levelGap (q : ℝ × ℝ) : ℝ :=
  if q.2 < q.1 then relVal (x.step q.1) (y.step q.2) else relVal (y.step q.2) (x.step q.1)

/-- The distance of two filtrations is the square root of twice the integral of `levelGap` over the
plane. It imitates the `L²` distance of random variables. -/
@[irreducible] noncomputable instance : Dist (RealFiltration L) :=
  ⟨fun x y => √(2 * ∫ q, levelGap x y q)⟩

unseal instDist
/-- The distance of filtrations obeys the triangle inequality. -/
noncomputable instance : PseudoMetricSpace (RealFiltration L) where
  dist_self := by sorry
  dist_comm := by sorry
  dist_triangle x y z := by sorry

/-- Replacing pairs of filtrations by their meets and joins does not increase the sum of the squared
distances between two pairs. This is the integral of the same inequality for the dimensions of steps
modulo steps. -/
instance : IsSortingLattice (RealFiltration L) 2 := by sorry

/-- **Filtrations form a metric space.** -/
noncomputable instance : MetricSpace (RealFiltration L) where
  eq_of_dist_eq_zero {x y} zero := by sorry

/-- **The metric space of filtrations is complete.** -/
instance : CompleteSpace (RealFiltration L) := by sorry

end RealFiltration
