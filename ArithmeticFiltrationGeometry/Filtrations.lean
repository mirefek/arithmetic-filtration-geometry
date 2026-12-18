import Mathlib

/-!
# Valued lattices and filtration distance

A filtration is a decreasing family of lattice elements. Its law records their
values as tail masses. The joint law uses the values of pairwise meets.
-/

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators

noncomputable section
namespace ArithmeticProofFramework

universe u

/-- A lattice with a strictly increasing modular real valuation and order bounds attaining the limiting values of bounded monotone sequences. -/
class SequentiallyCompleteValuedLattice (L : Type*) [Lattice L] where
  val : L → ℝ
  /-- The values of the join and the meet sum to the values of the two lattice elements. -/
  val_sup_add_val_inf : ∀ a b, val (a ⊔ b) + val (a ⊓ b) = val a + val b
  strict : StrictMono val
  up : ∀ a : ℕ → L, Monotone a → BddAbove (Set.range fun n => val (a n)) →
    ∃ b, (∀ n, a n ≤ b) ∧ Tendsto (fun n => val (a n)) atTop (𝓝 (val b))
  down : ∀ a : ℕ → L, Antitone a → BddBelow (Set.range fun n => val (a n)) →
    ∃ b, (∀ n, b ≤ a n) ∧ Tendsto (fun n => val (a n)) atTop (𝓝 (val b))

export SequentiallyCompleteValuedLattice (val)

namespace SequentiallyCompleteValuedLattice
variable {L : Type*} [Lattice L] [SequentiallyCompleteValuedLattice L]

def rel (a b : L) : ℝ := val a - val (a ⊓ b)

/-- The distance between lattice elements is the value of their join minus the value of their meet. -/
def latticeDistance (a b : L) : ℝ := val (a ⊔ b) - val (a ⊓ b)

end SequentiallyCompleteValuedLattice

/-- A complete lattice with the sequentially complete real valuation normalized to zero at bottom. -/
class NormalizedCompleteValuedLattice (L : Type*) extends CompleteLattice L, SequentiallyCompleteValuedLattice L where
  val_bot : val (⊥ : L) = 0

/-- The total value of a complete valued lattice is the value of top. -/
def topValue (L : Type*) [NormalizedCompleteValuedLattice L] : ℝ := val (⊤ : L)

/-- A sequentially complete valued lattice with a real shift action, a rank governing the shift in value, and a normalized reference element. -/
class ShiftedValuedLattice (L : Type*) [Lattice L] extends SequentiallyCompleteValuedLattice L where
  rank : ℝ
  shift : ℝ → L ≃o L
  shift_add : ∀ s t a, shift (s + t) a = shift s (shift t a)
  /-- A shift adds its parameter multiplied by the lattice rank to the value. -/
  val_shift : ∀ s a, val (shift s a) = val a + s * rank
  base : L
  /-- The reference element has lattice valuation zero. -/
  val_base : val base = 0
  /-- The reference element lies below each of its nonnegative shifts. -/
  base_le_shift_of_nonneg : ∀ s, 0 ≤ s → base ≤ shift s base

/-- A complete metric space with a midpoint satisfying the CAT(0) squared-distance inequality. -/
class CompleteCAT0Space (X : Type*) [MetricSpace X] : Prop extends CompleteSpace X where
  /-- There is a point satisfying the CAT(0) midpoint squared-distance inequality for every comparison point. -/
  exists_midpoint_sqDist_le : ∀ x y : X, ∃ m : X, ∀ z,
    dist z m ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4

namespace CompleteCAT0Space
variable {X : Type*} [MetricSpace X] [CompleteCAT0Space X]

/-- For a parameter in the unit interval, there is a point satisfying the CAT(0) weighted squared-distance bound. -/
theorem exists_cat0InterpolationPoint (x y : X) (t : ℝ) : ∃ p : X, t ∈ Set.Icc (0:ℝ) 1 → ∀ z,
    dist z p ^ 2 ≤ (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2 := by
  sorry

/-- Choose the interpolation point from x to y at the given parameter, with the geodesic properties on the unit interval. -/
def geodesicPoint (x y : X) (t : ℝ) : X := (exists_cat0InterpolationPoint x y t).choose

def mid (x y : X) : X := geodesicPoint x y (1 / 2)

/-- A set contains the geodesic interpolations between any two of its points. -/
def IsGeodesicallyConvex (K : Set X) : Prop := ∀ x ∈ K, ∀ y ∈ K, ∀ t ∈ Set.Icc (0:ℝ) 1, geodesicPoint x y t ∈ K

/-- A nonempty closed set that contains geodesic segments between its points. -/
structure IsNonemptyClosedGeodesicallyConvex (K : Set X) : Prop where
  closed : IsClosed K
  convex : IsGeodesicallyConvex K
  ne : K.Nonempty

/-- Take the limit of the difference of the two squared distances to a ray point, divided by twice the time parameter. -/
def asymptoticRayPairing (γ : ℝ≥0 → X) (n : X) : ℝ :=
  limUnder atTop fun t : ℝ≥0 => (dist (γ 0) (γ t) ^ 2 - dist n (γ t) ^ 2) / (2 * t)

end CompleteCAT0Space

/-- A pointed metric space with a nonnegative scalar action that scales distances and has the prescribed distance along every scalar ray. -/
class MetricSpaceWithScaling (X : Type*) [MetricSpace X] extends Zero X, MulAction ℝ≥0 X where
  zero_smul' : ∀ x : X, (0 : ℝ≥0) • x = 0
  /-- Simultaneous nonnegative scaling of two points scales their distance by the same factor. -/
  dist_smul_smul : ∀ (a : ℝ≥0) (x y : X), dist (a • x) (a • y) = a * dist x y
  /-- The distance of two nonnegative multiples of one point equals the absolute difference of the scales times its distance from zero. -/
  dist_smul_smul_same : ∀ (a b : ℝ≥0) (x : X), dist (a • x) (b • x) = |(a:ℝ) - b| * dist x 0

namespace MetricSpaceWithScaling
variable {X : Type*} [MetricSpace X] [MetricSpaceWithScaling X]

/-- The length of a point is its distance from the distinguished zero. -/
def distToZero (x : X) : ℝ := dist x 0

/-- Half the sum of the squared lengths minus half the squared distance between the points. -/
def metricPairing (x y : X) : ℝ := (distToZero x ^ 2 + distToZero y ^ 2 - dist x y ^ 2) / 2

variable [CompleteCAT0Space X]

/-- The operation ⊞₂ scales the midpoint by two. -/
def doubleMidpoint (x y : X) : X := (2 : ℝ≥0) • CompleteCAT0Space.mid x y

scoped infixl:65 " ⊞₂ " => doubleMidpoint

end MetricSpaceWithScaling

/-- A decreasing left-continuous real-indexed family of lattice elements with full and trivial limits and finite weighted valuation tails. -/
@[ext] structure LatticeFiltration (L : Type*) [NormalizedCompleteValuedLattice L] where
  step : ℝ → L
  anti : Antitone step
  left : ∀ a, step a = ⨅ b ∈ Set.Iio a, step b
  top : ⨆ a, step a = ⊤
  bot : ⨅ a, step a = ⊥
  /-- The product of a positive level and its step value is integrable over positive levels. -/
  integrable_weightedStepValue_pos : IntegrableOn (fun a => a * val (step a)) (Set.Ioi 0)
  /-- The product of a negative level and the step's deficit from the total value is integrable over negative levels. -/
  integrable_weightedStepDeficit_neg : IntegrableOn (fun a => a * (topValue L - val (step a))) (Set.Iio 0)

/-- The steps are decreasing and left-continuous, approach the top and bottom subobjects at the two ends, and satisfy the two weighted integrability conditions. -/
structure IsFiltrationSteps {L : Type*} [NormalizedCompleteValuedLattice L] (step : ℝ → L) : Prop where
  anti : Antitone step
  left : ∀ a, step a = ⨅ b ∈ Set.Iio a, step b
  top : ⨆ a, step a = ⊤
  bot : ⨅ a, step a = ⊥
  /-- The positive-level weighted step values satisfy the integrability condition for filtration steps. -/
  integrable_weightedValue_pos : IntegrableOn (fun a => a * val (step a)) (Set.Ioi 0)
  /-- The negative-level weighted deficits satisfy the integrability condition for filtration steps. -/
  integrable_weightedDeficit_neg : IntegrableOn (fun a => a * (topValue L - val (step a))) (Set.Iio 0)

namespace LatticeFiltration
variable {L : Type*} [NormalizedCompleteValuedLattice L]

/-- Constructs a filtration from a step function and its filtration axioms. -/
@[reducible] def ofFiltrationSteps (s : ℝ → L) (h : IsFiltrationSteps s) : LatticeFiltration L := ⟨s, h.anti, h.left, h.top, h.bot, h.integrable_weightedValue_pos, h.integrable_weightedDeficit_neg⟩

/-- Integrates the directed lattice defect between the first filtration at a threshold and the second filtration at the threshold minus a shift. -/
def integratedShiftedStepDefect (x y : LatticeFiltration L) (r : ℝ) : ℝ := ∫ a, SequentiallyCompleteValuedLattice.rel (x.step a) (y.step (a - r))

/-- The square root of twice the integral over positive shifts of the sum of the two directed shifted-step defects. -/
def filtrationDistance (x y : LatticeFiltration L) : ℝ := √(2 * ∫ r in Set.Ioi (0:ℝ), (integratedShiftedStepDefect x y r + integratedShiftedStepDefect y x r))

/-- The top-to-bottom step function at a constant height gives valid filtration steps. -/
theorem isFiltrationSteps_const (c : ℝ) : IsFiltrationSteps (L := L) fun a => if a ≤ c then ⊤ else ⊥ := by
  sorry

def const (c : ℝ) : LatticeFiltration L := ofFiltrationSteps (fun a => if a ≤ c then ⊤ else ⊥) (isFiltrationSteps_const c)

/-- Translating the threshold of a filtration gives valid filtration steps. -/
theorem isFiltrationSteps_translate (x : LatticeFiltration L) (c : ℝ) : IsFiltrationSteps fun a => x.step (a - c) := by
  sorry

/-- Translate a filtration by c using its old step at a − c for the new step at a. -/
def translateThresholds (x : LatticeFiltration L) (c : ℝ) : LatticeFiltration L := ofFiltrationSteps (fun a => x.step (a - c)) (isFiltrationSteps_translate x c)

/-- Nonnegative rescaling gives valid steps, with the constant threshold at zero in the zero-scale case. -/
theorem isFiltrationSteps_rescale (t : ℝ≥0) (x : LatticeFiltration L) :
    IsFiltrationSteps fun a => if t = 0 then (const 0 : LatticeFiltration L).step a else x.step (a / t) := by
  sorry

/-- Rescale thresholds by a nonnegative factor, with the constant filtration at zero when the factor is zero. -/
def rescaleFiltration (t : ℝ≥0) (x : LatticeFiltration L) : LatticeFiltration L :=
  ofFiltrationSteps (fun a => if t = 0 then (const 0 : LatticeFiltration L).step a else x.step (a / t)) (isFiltrationSteps_rescale t x)

/-- An order map that preserves values and top sends filtration steps to filtration steps. -/
theorem isFiltrationSteps_map_of_valuePreserving {L' : Type*} [NormalizedCompleteValuedLattice L'] (f : L →o L') (hval : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)
    (x : LatticeFiltration L) : IsFiltrationSteps fun a => f (x.step a) := by
  sorry

/-- Apply a value-preserving order map that sends top to top to each filtration step. -/
def mapStepsPreservingValue {L' : Type*} [NormalizedCompleteValuedLattice L'] (f : L →o L') (hval : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤) (x : LatticeFiltration L) :
    LatticeFiltration L' := ofFiltrationSteps (fun a => f (x.step a)) (isFiltrationSteps_map_of_valuePreserving f hval ht x)

/-- A finite measure on the plane represents all pairwise intersections of the two filtration steps as upper-orthant masses. -/
theorem exists_joint_measure_of_filtrationStep_intersections (x y : LatticeFiltration L) : ∃ ν : Measure (ℝ × ℝ), IsFiniteMeasure ν ∧
    ∀ a b, ν.real (Set.Ici a ×ˢ Set.Ici b) = val (x.step a ⊓ y.step b) := by
  sorry

/-- A chosen measure whose upper rectangle masses are the values of intersections of filtration steps. -/
def jointFiltrationLaw (x y : LatticeFiltration L) : Measure (ℝ × ℝ) := (exists_joint_measure_of_filtrationStep_intersections x y).choose

instance (x y : LatticeFiltration L) : IsFiniteMeasure (jointFiltrationLaw x y) :=
  (exists_joint_measure_of_filtrationStep_intersections x y).choose_spec.1

/-- The value of an intersection of steps gives the joint upper tail. -/
theorem jointFiltrationLaw_real_Ici_prod_Ici (x y : LatticeFiltration L) (a b : ℝ) :
    (jointFiltrationLaw x y).real (Set.Ici a ×ˢ Set.Ici b) = val (x.step a ⊓ y.step b) :=
  (exists_joint_measure_of_filtrationStep_intersections x y).choose_spec.2 a b

/-- The first marginal of the joint law of a filtration with itself. -/
def filtrationLaw (x : LatticeFiltration L) : Measure ℝ := (jointFiltrationLaw x x).map Prod.fst

/-- The integral of the identity against the filtration law. -/
def filtrationMean (x : LatticeFiltration L) : ℝ := ∫ a, a ∂x.filtrationLaw

end LatticeFiltration

/-- Translates every threshold by the negative filtration mean. -/
def LatticeFiltration.centerFiltration {L : Type*} [NormalizedCompleteValuedLattice L] (y : LatticeFiltration L) : LatticeFiltration L := y.translateThresholds (-y.filtrationMean)

namespace LatticeFiltration

variable {L : Type*} [NormalizedCompleteValuedLattice L]

/-- A filtration has zero filtration distance from itself. -/
theorem filtrationDistance_self (x : LatticeFiltration L) : filtrationDistance x x = 0 := by
  sorry

/-- Filtration distance is symmetric. -/
theorem filtrationDistance_comm (x y : LatticeFiltration L) : filtrationDistance x y = filtrationDistance y x := by simp only [filtrationDistance, add_comm]

/-- Filtration distance satisfies the triangle inequality. -/
theorem filtrationDistance_triangle (x y z : LatticeFiltration L) : filtrationDistance x z ≤ filtrationDistance x y + filtrationDistance y z := by
  sorry

/-- Filtrations at zero filtration distance coincide. -/
theorem eq_of_filtrationDistance_eq_zero {x y : LatticeFiltration L} (h : filtrationDistance x y = 0) : x = y := by
  sorry

instance : MetricSpace (LatticeFiltration L) where
  dist := filtrationDistance
  dist_self := filtrationDistance_self
  dist_comm := filtrationDistance_comm
  dist_triangle := filtrationDistance_triangle
  eq_of_dist_eq_zero := eq_of_filtrationDistance_eq_zero

/-- The squared filtration distance is the expected squared difference under their joint filtration law. -/
theorem dist_sq_eq_integral_sq_diff_jointFiltrationLaw (x y : LatticeFiltration L) : dist x y ^ 2 = ∫ p, (p.1 - p.2) ^ 2 ∂jointFiltrationLaw x y := by
  sorry

instance : CompleteCAT0Space (LatticeFiltration L) := by
  sorry

/-- Rescaling a filtration by one fixes it. -/
theorem rescaleFiltration_one (x : LatticeFiltration L) : rescaleFiltration 1 x = x := by
  apply LatticeFiltration.ext
  funext a
  simp [rescaleFiltration, ofFiltrationSteps]

/-- Rescaling by a product agrees with successively rescaling by its factors. -/
theorem rescaleFiltration_mul (s t : ℝ≥0) (x : LatticeFiltration L) : rescaleFiltration (s * t) x = rescaleFiltration s (rescaleFiltration t x) := by
  apply LatticeFiltration.ext
  funext a
  by_cases hs : s = 0
  · simp [hs, rescaleFiltration, ofFiltrationSteps]
  by_cases ht : t = 0
  · simp [ht, hs, rescaleFiltration, ofFiltrationSteps, const, div_le_iff₀ (show 0 < (s : ℝ) by positivity)]
  simp [hs, ht, rescaleFiltration, ofFiltrationSteps, div_div]

/-- Rescaling a filtration by zero gives the constant-zero filtration. -/
theorem rescaleFiltration_zero (x : LatticeFiltration L) : rescaleFiltration 0 x = const 0 := by
  apply LatticeFiltration.ext
  funext a
  simp [rescaleFiltration, ofFiltrationSteps]

/-- The distance between two filtrations is multiplied by their shared nonnegative rescaling factor. -/
theorem dist_rescaleFiltration_rescaleFiltration (t : ℝ≥0) (x y : LatticeFiltration L) : dist (rescaleFiltration t x) (rescaleFiltration t y) = t * dist x y := by
  sorry

/-- The distance between two rescalings of a filtration is the difference of the scales in absolute value times its distance from zero. -/
theorem dist_rescaleFiltration_same (s t : ℝ≥0) (x : LatticeFiltration L) :
    dist (rescaleFiltration s x) (rescaleFiltration t x) = |(s:ℝ) - t| * dist x (const 0) := by
  sorry

instance : MetricSpaceWithScaling (LatticeFiltration L) where
  zero := const 0
  smul := rescaleFiltration
  one_smul := rescaleFiltration_one
  mul_smul := rescaleFiltration_mul
  zero_smul' := rescaleFiltration_zero
  dist_smul_smul := dist_rescaleFiltration_rescaleFiltration
  dist_smul_smul_same := dist_rescaleFiltration_same

end LatticeFiltration

end ArithmeticProofFramework
