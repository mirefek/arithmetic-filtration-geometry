import ArithmeticFiltrationGeometry.GaussianModel

/-!
# Entropy as squared distance

The image of a random variable depends on the partition into its fibers.
For finite-coordinate variables the law of this image is centered Gaussian
with variance equal to Shannon entropy in nats.
-/

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators

noncomputable section
namespace ArithmeticProofFramework

namespace ResidueGeometry

open MetricSpaceWithScaling CompleteCAT0Space

/-- An outcome in the product with countably many copies of each finite alphabet of size at least two. -/
abbrev Outcome := ProductSampleSpace ProductCoordinate

/-- The product of the uniform probability measures on the coordinate alphabets. -/
def uniformProductMeasure : Measure Outcome :=
  Measure.infinitePi fun m => (PMF.uniformOfFintype (Fin (CoordinateSizes.size m))).toMeasure

instance : IsProbabilityMeasure uniformProductMeasure := by
  unfold uniformProductMeasure
  infer_instance

/-- The real-valued probability of the event given by a predicate on outcomes. -/
def eventProbability (A : Outcome → Prop) : ℝ := uniformProductMeasure.real {ω | A ω}

section Variables
variable {Γ Δ : Type}

/-- The variable is determined by the values on some finite set of coordinates. -/
def DependsOnFiniteCoordinates (Z : Outcome → Γ) : Prop := ∃ I : Finset ProductCoordinate, DependsOn Z (I : Set ProductCoordinate)

/-- Pair two variables evaluated at the same outcome. -/
abbrev jointVariable (Z : Outcome → Γ) (Z' : Outcome → Δ) : Outcome → Γ × Δ := fun ω => (Z ω, Z' ω)

/-- Both variables depend on finitely many coordinates and each joint atom has probability equal to the product of its marginals. -/
def IndependentVariables (Z : Outcome → Γ) (Z' : Outcome → Δ) : Prop :=
  DependsOnFiniteCoordinates Z ∧ DependsOnFiniteCoordinates Z' ∧ ∀ c z, eventProbability (fun ω => Z ω = c ∧ Z' ω = z) = eventProbability (fun ω => Z ω = c) * eventProbability (fun ω => Z' ω = z)

/-- The first variable is constant on every fiber of the second. -/
def DeterminedBy (Z' : Outcome → Δ) (Z : Outcome → Γ) : Prop := ∀ ω ω', Z ω = Z ω' → Z' ω = Z' ω'

/-- Every function of a finite-coordinate variable depends on the same coordinates. -/
theorem DependsOnFiniteCoordinates.of_determinedBy {Z : Outcome → Γ} {Z' : Outcome → Δ}
    (h : DependsOnFiniteCoordinates Z) (h' : DeterminedBy Z' Z) : DependsOnFiniteCoordinates Z' :=
  h.imp fun _ hI => fun _ _ e => h' _ _ (hI e)

/-- A pair of variables depends on the union of their coordinate sets. -/
theorem DependsOnFiniteCoordinates.joint {Z : Outcome → Γ} {Z' : Outcome → Δ}
    (h : DependsOnFiniteCoordinates Z) (h' : DependsOnFiniteCoordinates Z') :
    DependsOnFiniteCoordinates (jointVariable Z Z') := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨J, hJ⟩ := h'
  exact ⟨I ∪ J, fun _ _ e => Prod.ext (hI fun n hn => e n (by simp [show n ∈ I from hn]))
    (hJ fun n hn => e n (by simp [show n ∈ J from hn]))⟩

/-- Sum −p log p over the atom probabilities using a finite-support sum. For finite-coordinate variables this is Shannon entropy in nats. -/
def shannonEntropy (Z : Outcome → Γ) : ℝ := ∑ᶠ c, Real.negMulLog (eventProbability fun ω => Z ω = c)

end Variables

variable {K : Type} [Field K] (W : GaussianFiltrationModel K) {Γ Δ : Type}

/-- Apply the model map to the step family of the kernel partition of a random variable. -/
def randomVariableFiltration (Z : Outcome → Γ) : W.M.F := W.F (PartitionFamily.partitionStep (Setoid.ker Z))

variable {W}

/-- The kernel partition of a variable refines that of every variable it determines. -/
theorem ker_le_of_determinedBy {Z : Outcome → Γ} {Z' : Outcome → Δ} (h : DeterminedBy Z' Z) : Setoid.ker Z ≤ Setoid.ker Z' :=
  fun _ _ e => h _ _ e

/-- The kernel of a pair is the meet of the two kernel partitions. -/
theorem ker_joint_eq_inf (Z : Outcome → Γ) (Z' : Outcome → Δ) : Setoid.ker (jointVariable Z Z') = Setoid.ker Z ⊓ Setoid.ker Z' :=
  Setoid.ext fun _ _ => Prod.ext_iff

/-- The step family of the kernel of a finite-coordinate variable is admissible. -/
theorem admissible_partitionStep_ker {Z : Outcome → Γ} (h : DependsOnFiniteCoordinates Z) : (PartitionFamily.partitionStep (Setoid.ker Z)).IsAdmissible := by
  sorry

/-- Variables that determine one another have the same image filtration. -/
theorem filtration_eq_of_mutual_determination {Z : Outcome → Γ} {Z' : Outcome → Δ} (h : DeterminedBy Z Z') (h' : DeterminedBy Z' Z) : randomVariableFiltration W Z = randomVariableFiltration W Z' := by
  rw [randomVariableFiltration, randomVariableFiltration, le_antisymm (ker_le_of_determinedBy h') (ker_le_of_determinedBy h)]

/-- A constant variable maps to the zero filtration. -/
theorem randomVariableFiltration_const (c : Γ) : randomVariableFiltration W (fun _ => c) = 0 := by
  sorry

/-- The image of a finite-coordinate variable has centered Gaussian law with variance equal to its entropy. -/
theorem filtrationLaw_eq_gaussian_of_finiteCoordinates {Z : Outcome → Γ} (h : DependsOnFiniteCoordinates Z) : (randomVariableFiltration W Z).filtrationLaw = ProbabilityTheory.gaussianReal 0 (shannonEntropy Z).toNNReal := by
  sorry

/-- For a finite-coordinate variable, the squared distance of its image from zero is its Shannon entropy. -/
theorem distToZero_sq_eq_entropy {Z : Outcome → Γ} (h : DependsOnFiniteCoordinates Z) : distToZero (randomVariableFiltration W Z) ^ 2 = shannonEntropy Z := by
  sorry

/-- Pairing the image of a finite-coordinate variable with that of a variable it determines gives the latter’s entropy. -/
theorem pairing_eq_entropy_of_determinedBy {Z : Outcome → Γ} {Z' : Outcome → Δ} (h : DependsOnFiniteCoordinates Z) (h' : DeterminedBy Z' Z) :
    metricPairing (randomVariableFiltration W Z) (randomVariableFiltration W Z') = shannonEntropy Z' := by
  sorry

/-- If Z depends on finitely many coordinates and determines Y, the squared distance of their images is H(Z) − H(Y). -/
theorem dist_sq_eq_entropy_sub_of_determinedBy {Z : Outcome → Γ} {Z' : Outcome → Δ} (h : DependsOnFiniteCoordinates Z) (h' : DeterminedBy Z' Z) :
    dist (randomVariableFiltration W Z) (randomVariableFiltration W Z') ^ 2 = shannonEntropy Z - shannonEntropy Z' := by
  have hp := pairing_eq_entropy_of_determinedBy (W := W) h h'
  unfold metricPairing at hp
  rw [distToZero_sq_eq_entropy h, distToZero_sq_eq_entropy (h.of_determinedBy h')] at hp
  linarith

/-- For finite-coordinate variables, the distance is bounded by the sum of the square roots of the two joint-minus-marginal entropy differences. -/
theorem dist_le_sum_sqrt_conditionalEntropies {Z : Outcome → Γ} {Z' : Outcome → Δ} (h : DependsOnFiniteCoordinates Z) (h' : DependsOnFiniteCoordinates Z') :
    dist (randomVariableFiltration W Z) (randomVariableFiltration W Z') ≤ √(shannonEntropy (jointVariable Z Z') - shannonEntropy Z') + √(shannonEntropy (jointVariable Z Z') - shannonEntropy Z) := by
  have fst : DeterminedBy Z (jointVariable Z Z') := fun _ _ e => congrArg Prod.fst e
  have snd : DeterminedBy Z' (jointVariable Z Z') := fun _ _ e => congrArg Prod.snd e
  rw [← dist_sq_eq_entropy_sub_of_determinedBy (W := W) (h.joint h') snd,
    ← dist_sq_eq_entropy_sub_of_determinedBy (W := W) (h.joint h') fst,
    Real.sqrt_sq dist_nonneg, Real.sqrt_sq dist_nonneg, add_comm,
    dist_comm (randomVariableFiltration W (jointVariable Z Z')) (randomVariableFiltration W Z)]
  exact dist_triangle _ _ _

/-- For independent variables, the joint image is the doubled midpoint of the two images and their metric pairing vanishes. -/
theorem joint_eq_doubleMidpoint_and_pairing_eq_zero_of_indep {Z : Outcome → Γ} {Z' : Outcome → Δ} (h : IndependentVariables Z Z') :
    randomVariableFiltration W (jointVariable Z Z') = randomVariableFiltration W Z ⊞₂ randomVariableFiltration W Z' ∧ metricPairing (randomVariableFiltration W Z) (randomVariableFiltration W Z') = 0 := by
  sorry

end ResidueGeometry

end ArithmeticProofFramework
