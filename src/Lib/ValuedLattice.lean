import Mathlib

/-!
# Lattices with a real dimension

The proof works with a module whose subspaces have a real dimension; from step 3 of the overview
(Gaussian model) on, random variables define filtrations of it. This folder has the lattice theory
for that. This file defines lattices with a real dimension, and the subfolder `RealFiltration`, read
next, shows that their filtrations form a CAT(0) cone (main file `RealFiltration.Sum`). The files
`Closure` and `OuterMeasure` (which uses `Closure`) are supplements that do not need the subfolder.

A *valued lattice* `L` (`ValuedLattice`) has an increasing *dimension* `val : L → ℝ` with
`val (a ⊔ b) + val (a ⊓ b) = val a + val b`. Think of the subspaces of `Kⁿ` with `dim / n`, or of
events up to null sets with their probability. Then `relVal a b = val a - val (a ⊓ b)` is the
dimension of `a` modulo `b`, and `val ⊤` is the total dimension. A *metric lattice*
(`MetricLattice`) also carries the metric `val (a ⊔ b) - val (a ⊓ b)`; there the dimension is
strictly increasing. Main results: joins and meets do not increase distances
(`IsSortingLattice`), and if the metric is complete and there are `⊥` and `⊤`
(`CompleteMetricLattice`), then every set has a supremum (`exists_isLUB`).

Reference: Birkhoff, Lattice Theory, 3rd ed., 1967, ch. X; von Neumann, Continuous Geometry, 1960;
cf. von Neumann, Examples of continuous geometries, 1936.
-/

open Filter Topology Set
/-- A lattice with a distance in which meets and joins behave like the minimum and the maximum of
random variables in `Lᵖ`:
`d(x ⊓ y, x' ⊓ y')ᵖ + d(x ⊔ y, x' ⊔ y')ᵖ ≤ d(x, x')ᵖ + d(y, y')ᵖ`. For real numbers this says that
sorting two pairs does not increase their `ℓᵖ` distance. Metric lattices satisfy it with `p = 1`,
filtrations and their ultralimits with `p = 2`. For `p = 0` it holds trivially. -/
class IsSortingLattice (X : Type*) [PseudoMetricSpace X] [Lattice X] (p : outParam ℕ) : Prop where
  /-- Sorting a pair into its meet and its join is `1`-Lipschitz for the `ℓᵖ` product metric. -/
  sort (x x' y y' : X) :
    dist (x ⊓ y) (x' ⊓ y') ^ p + dist (x ⊔ y) (x' ⊔ y') ^ p ≤ dist x x' ^ p + dist y y' ^ p

namespace IsSortingLattice
variable {X : Type*} [PseudoMetricSpace X] [Lattice X] {p : ℕ} [IsSortingLattice X p] [NeZero p]
include p
instance (priority := 100) instTopologicalLattice {X : Type*} [PseudoMetricSpace X] [Lattice X]
    {p : ℕ} [IsSortingLattice X p] [NeZero p] : TopologicalLattice X := by sorry

/-- If the distance separates points, the order is closed, as `a ≤ b` means `a ⊓ b = a`. -/
instance (priority := 100) instOrderClosedTopologyOfT2Space {X : Type*} [PseudoMetricSpace X] [Lattice X]
    {p : ℕ} [IsSortingLattice X p] [NeZero p] [T2Space X] : OrderClosedTopology X := by sorry

end IsSortingLattice
open IsSortingLattice
/-- A *valued lattice*: a lattice with a monotone modular real function `val`, the *dimension*.
(Birkhoff calls it an isotone valuation; it is unrelated to valuations of fields.) Examples are
the subspaces of a finite-dimensional vector space, and the events of a probability space up to null
sets, with their probability. -/
class ValuedLattice (L : Type*) [Lattice L] where
  /-- The dimension of an element, a real number. -/
  val : L → ℝ
  /-- The dimension is modular, like the dimension of subspaces. -/
  val_sup_add_val_inf : ∀ a b, val (a ⊔ b) + val (a ⊓ b) = val a + val b
  /-- The dimension is monotone. -/
  val_mono : Monotone val

export ValuedLattice (val)
/-- A *metric lattice* in the sense of Birkhoff: a valued lattice with the metric
`val (a ⊔ b) - val (a ⊓ b)`. For events this is the probability of the symmetric difference. The
field `val_mono` is filled in by default, since distances are nonnegative. -/
class MetricLattice (L : Type*) [Lattice L] extends ValuedLattice L, MetricSpace L where
  /-- The distance of two elements is the dimension of their join minus that of their meet. -/
  dist_eq : ∀ a b, dist a b = val (a ⊔ b) - val (a ⊓ b)
  val_mono := by sorry

/-- A *complete metric lattice*: a metric lattice with `⊥` and `⊤` and with `val ⊥ = 0` whose
metric is complete. It is then also complete as a lattice (`exists_isLUB`). -/
class CompleteMetricLattice (L : Type*) extends
    Lattice L, BoundedOrder L, MetricLattice L, CompleteSpace L where
  /-- The least element has dimension zero. -/
  val_bot : val (⊥ : L) = 0

namespace MetricLattice
export ValuedLattice (val val_sup_add_val_inf val_mono)
variable {L L' : Type*} [Lattice L] [Lattice L'] {a b c : L}
section Valued
variable [ValuedLattice L]
/-- The *relative dimension* `val a - val (a ⊓ b)`, the dimension of `a` modulo `b`. For events it
is the probability that `a` holds and `b` fails. In a metric lattice it is zero exactly when
`a ≤ b`. -/
def relVal (a b : L) : ℝ := val a - val (a ⊓ b)

end Valued
variable [MetricLattice L] [MetricLattice L']
/-- **Birkhoff's contraction inequality.** When `a` is replaced by `b` and `a'` by `b'`, the
distances by which the join and the meet move add up to at most `dist a b + dist a' b'`. -/
instance (priority := 100) : IsSortingLattice L 1 := by sorry

variable [CompleteSpace L]
/-- In a bounded metric lattice whose metric is complete, every set has a supremum. -/
theorem exists_isLUB [BoundedOrder L] (s : Set L) : ∃ b, IsLUB s b := by sorry

end MetricLattice
namespace CompleteMetricLattice
open MetricLattice
/-- A complete metric lattice is a complete lattice. -/
noncomputable instance (priority := 100) {L : Type*} [i : CompleteMetricLattice L] :
    CompleteLattice L where
  __ := i
  sSup s := (exists_isLUB s).choose
  sInf s := (exists_isLUB (lowerBounds s)).choose
  isLUB_sSup s := by sorry
  isGLB_sInf s := by sorry

variable {L : Type*} [CompleteMetricLattice L]
end CompleteMetricLattice
section Hom
open MetricLattice CompleteMetricLattice
variable {L L' : Type*} [CompleteMetricLattice L] [CompleteMetricLattice L']
variable (L L') in
/-- A monotone map of complete metric lattices that preserves the dimension and `⊤`. Despite the
name it need not preserve joins or meets. The extension of scalars of subspaces preserves them. The
reduction `S ↦ (S ∩ ℤⁿ) mod p` of subspaces of `ℚⁿ` does not: the lines through `(1, 0)` and
`(1, p)` meet in `0`, but have the same reduction. -/
structure MetricLatticeHom extends BoundedOrderHom L L' where
  /-- The map preserves the dimension. -/
  val_map : ∀ a, val (toFun a) = val a
  -- The least element is the only one of dimension zero, so it is preserved.
  map_bot' := by sorry

instance : CoeFun (MetricLatticeHom L L') fun _ => L → L' := ⟨fun f => f.toFun⟩

/-- A monotone map that preserves the dimension does not increase distances. -/
theorem MetricLatticeHom.lipschitzWith (f : MetricLatticeHom L L') : LipschitzWith 1 (f : L → L') := by sorry

end Hom
