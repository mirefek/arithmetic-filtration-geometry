import ArithmeticFiltrationGeometry.Geometry

/-!
# Arithmetic degree and matrix defects

The degree is additional data on a given geometry. Its existence ensures
that the weighted local defect is finite for generated subobjects.
-/

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators

noncomputable section
namespace ArithmeticProofFramework

open MetricSpaceWithScaling CompleteCAT0Space

/-- The maximum natural absolute value of the entries of an integer matrix, with default zero. -/
def maxEntryNatAbs {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) : ℕ :=
  Finset.univ.sup fun p : κ × ι => (t p.1 p.2).natAbs

open Classical in
/-- The integer matrix selecting the left coordinates from a sum of index types. -/
def sumLeftProjectionMatrix (ι κ : Type) : Matrix ι (ι ⊕ κ) ℤ := fun i j => if j = .inl i then 1 else 0

open Classical in
/-- The integer matrix including a vector into the right coordinates of a sum of index types. -/
def sumRightInclusionMatrix (ι κ : Type) : Matrix (ι ⊕ κ) κ ℤ := fun j k => if j = .inr k then 1 else 0

open Classical in
/-- The matrix of the coordinate bijection induced by an equivalence of index types. -/
def reindexingMatrix (R : Type) [CommRing R] {ι κ : Type} (e : ι ≃ κ) : Matrix κ ι R := fun k i => if e i = k then 1 else 0

open Classical in
/-- Sum log of one plus the number of nonzero entries over all rows. -/
def logRowSupportSum {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) : ℝ :=
  ∑ k, Real.log (1 + (Finset.univ.filter fun i => g k i ≠ 0).card)

namespace ArithmeticFiltrationGeometry
variable (A : ArithmeticFiltrationGeometry) {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The local relative dimension of the image comparison before conversion to a real number. -/
def localMapDefectENNReal (ℓ : Nat.Primes) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : ℝ≥0∞ :=
  (A.primeFiltrationLift ℓ).completedModel.rel (A.localizeSubobject ℓ (S.map (castIntegerMatrix ℚ t))) ((A.localizeSubobject ℓ S).map t)

/-- The log-weighted prime sum of local map defects in the extended nonnegative reals. -/
def weightedMapDefectENNReal (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : ℝ≥0∞ :=
  ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * A.localMapDefectENNReal ℓ t S

/-- Compare the localization of a join with the join of the two localizations at a prime. -/
def localJoinDefect (ℓ : Nat.Primes) (S S' : A.M.Sub ι) : ℝ :=
  ((A.primeFiltrationLift ℓ).completedModel.rel (A.localizeSubobject ℓ (S ⊔ S')) (A.localizeSubobject ℓ S ⊔ A.localizeSubobject ℓ S')).toReal

variable {A}

/-- Map a subobject by an integer matrix viewed as a rational matrix. -/
abbrev mapIntegerMatrix (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.M.Sub κ := AdmissibleSubobjectModel.Sub.map (castIntegerMatrix ℚ t) S

/-- The preimage of a rational subobject under inclusion of the right coordinate block. -/
abbrev comapSumRightInclusion (S : A.M.Sub (ι ⊕ κ)) : A.M.Sub κ := AdmissibleSubobjectModel.Sub.comapMatrix (castIntegerMatrix ℚ (sumRightInclusionMatrix ι κ)) S

/-- Take the image of a subobject under projection to the left coordinates. -/
abbrev projectSumLeft (S : A.M.Sub (ι ⊕ κ)) : A.M.Sub ι := AdmissibleSubobjectModel.Sub.map (castIntegerMatrix ℚ (sumLeftProjectionMatrix ι κ)) S

/-- Map a subobject along the coordinate bijection induced by an equivalence. -/
abbrev reindexSubobject (e : ι ≃ κ) (S : A.M.Sub ι) : A.M.Sub κ := AdmissibleSubobjectModel.Sub.map (reindexingMatrix ℚ e) S

/-- Place two subobjects in the two blocks of a sum of index types. -/
abbrev directSumSubobject (S : A.M.Sub ι) (S' : A.M.Sub κ) : A.M.Sub (ι ⊕ κ) := AdmissibleSubobjectModel.Sub.sumProduct S S'

end ArithmeticFiltrationGeometry

open ArithmeticFiltrationGeometry in
/-- A real degree on subobjects with finiteness, additivity, entropy bounds and matrix inequalities under the specified admissibility conditions. -/
structure FiltrationDegreeTheory (A : ArithmeticFiltrationGeometry) where
  /-- The real degree assigned to each rational model subobject in each finite coordinate space. -/
  subobjectDegree : ∀ {ι : Type} [Fintype ι], A.M.Sub ι → ℝ
  /-- The logarithmically weighted prime sum of local relative dimension defects is finite for a generated source subobject. -/
  weightedMapDefectENNReal_ne_top : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι), A.IsGeneratedSubobject S → A.weightedMapDefectENNReal t S ≠ ∞
  /-- Generated subobjects have nonpositive degree. -/
  subobjectDegree_nonpos : ∀ {ι} [Fintype ι] (S : A.M.Sub ι), A.IsGeneratedSubobject S → subobjectDegree S ≤ 0
  /-- The degree of a direct sum of generated arithmetic subobjects is the sum of their degrees. -/
  deg_directSum : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (S' : A.M.Sub κ), A.IsGeneratedSubobject S → A.IsGeneratedSubobject S' →
    subobjectDegree (directSumSubobject S S') = subobjectDegree S + subobjectDegree S'
  /-- Reindexing the coordinates of a generated subobject preserves its degree. -/
  subobjectDegree_reindexSubobject : ∀ {ι κ} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (S : A.M.Sub ι), A.IsGeneratedSubobject S → subobjectDegree (reindexSubobject e S) = subobjectDegree S
  /-- The degree of a generated subobject is invariant under the finite coordinate renaming action. -/
  subobjectDegree_coordinateAction : ∀ g {ι} [Fintype ι] (S : A.M.Sub ι), A.IsGeneratedSubobject S → subobjectDegree ((A.act.hom g).app ι S) = subobjectDegree S
  /-- The degree of a generating step is bounded below by the negative binary entropy of its dimension. -/
  neg_binEntropy_le_subobjectDegree_step : ∀ U ∈ A.generatingSteps, -Real.binEntropy (FiniteTotalDimensionModel.subobjectDimension U) ≤ subobjectDegree U
  /-- The degree of an injective integer matrix image is bounded below by the source degree plus the weighted defect, less the coefficient and row support penalties. -/
  deg_mapIntegerMatrix_lower_bound : ∀ {ι κ} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) (S : A.M.Sub ι), A.IsGeneratedSubobject S →
    Function.Injective g.mulVec →
    subobjectDegree S + A.weightedMapDefect g S - FiniteTotalDimensionModel.subobjectDimension S * Real.log (maxEntryNatAbs g) - logRowSupportSum g ≤ subobjectDegree (ArithmeticFiltrationGeometry.mapIntegerMatrix g S)
  /-- The source degree plus the weighted defect of projection, less the coordinate-count penalty, is bounded by the sum of degrees of the right slice and left projection. -/
  subobjectDegree_cut_le : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : A.M.Sub (ι ⊕ κ)), A.IsGeneratedSubobject S →
    subobjectDegree S + A.weightedMapDefect (sumLeftProjectionMatrix ι κ) S - Fintype.card (ι ⊕ κ) * Real.log 2 ≤ subobjectDegree (comapSumRightInclusion S) + subobjectDegree (projectSumLeft S)

/-- Every arithmetic filtration geometry admits a degree theory. -/
theorem nonempty_filtrationDegreeTheory (A : ArithmeticFiltrationGeometry) : Nonempty (FiltrationDegreeTheory A) := by
  sorry

namespace ArithmeticFiltrationGeometry

variable {A : ArithmeticFiltrationGeometry} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (ℓ : Nat.Primes)

open AdmissibleSubobjectModel AdmissibleSubobjectModel.Sub

/-- Localizing top gives the product of copies of the distinguished local unit subobject. -/
theorem localize_top : A.localizeSubobject ℓ (⊤ : A.M.Sub ι) = (A.primeFiltrationLift ℓ).completedModel.o.pow ι := by
  sorry

/-- Localization preserves bottom. -/
theorem localize_bot : A.localizeSubobject ℓ (⊥ : A.M.Sub ι) = ⊥ := by
  sorry

/-- Localization commutes with binary intersections. -/
theorem localize_inf (S S' : A.M.Sub ι) : A.localizeSubobject ℓ (S ⊓ S') = A.localizeSubobject ℓ S ⊓ A.localizeSubobject ℓ S' := by
  sorry

/-- Localization commutes with the image of an integer matrix that has an integer left inverse. -/
theorem localize_mapIntegerMatrix_of_leftInverse [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) :
    A.localizeSubobject ℓ (mapIntegerMatrix t S) = (A.localizeSubobject ℓ S).map t := by
  sorry

/-- The defect vanishes for an integer matrix with an integer left inverse. -/
theorem localMapDefectENNReal_eq_zero_of_leftInverse [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) :
    A.localMapDefectENNReal ℓ t S = 0 := by
  exact (A.primeFiltrationLift ℓ).completedModel.relativeDimension_eq_zero_of_le
    (localize_mapIntegerMatrix_of_leftInverse ℓ h S).le

/-- The defect of a composite is bounded above by the sum of the two defects evaluated on the starting subobject and its intermediate image. -/
theorem localMapDefectENNReal_mul_le (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.localMapDefectENNReal ℓ (s * t) S ≤ A.localMapDefectENNReal ℓ s (mapIntegerMatrix t S) + A.localMapDefectENNReal ℓ t S := by
  sorry

/-- Scaling the matrix by a nonzero integer adds the prime valuation of that integer times the dimension of the rational image. -/
theorem localMapDefectENNReal_smul {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.localMapDefectENNReal ℓ (q • t) S = A.localMapDefectENNReal ℓ t S + ENNReal.ofReal (padicValInt ℓ q * FiniteTotalDimensionModel.subobjectDimension (mapIntegerMatrix t S)) := by
  sorry

/-- The real local defect is the real conversion of the extended nonnegative local defect. -/
theorem localMapDefect_eq_toReal (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.localMapDefect ℓ t S = (A.localMapDefectENNReal ℓ t S).toReal := rfl

/-- Converting a prime-log weighted local defect to the reals gives the log prime times the real local defect. -/
private theorem toReal_logPrime_mul_localMapDefectENNReal (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (ENNReal.ofReal (Real.log ℓ) * A.localMapDefectENNReal ℓ t S).toReal = Real.log ℓ * A.localMapDefect ℓ t S := by
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _), localMapDefect_eq_toReal]

/-- When the extended weighted sum is finite, its real conversion equals the real weighted defect. -/
theorem weightedMapDefect_eq_toReal {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.weightedMapDefectENNReal t S ≠ ∞) : A.weightedMapDefect t S = (A.weightedMapDefectENNReal t S).toReal := by
  rw [weightedMapDefectENNReal, ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top h), weightedMapDefect]
  simp only [toReal_logPrime_mul_localMapDefectENNReal]

/-- Finiteness of the extended weighted defect gives summability of the real log-prime-weighted terms. -/
theorem summable_weightedLocalMapDefect {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.weightedMapDefectENNReal t S ≠ ∞) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.localMapDefect ℓ t S := by
  simpa only [toReal_logPrime_mul_localMapDefectENNReal] using ENNReal.summable_toReal h

/-- Scaling by a nonzero integer adds the dimension of the rational image times the logarithm of the absolute scalar to the weighted defect. -/
theorem weightedMapDefectENNReal_smul {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.weightedMapDefectENNReal (q • t) S = A.weightedMapDefectENNReal t S + ENNReal.ofReal (FiniteTotalDimensionModel.subobjectDimension (mapIntegerMatrix t S) * Real.log |(q : ℝ)|) := by
  sorry

variable (P : Nat.Primes)

/-- Reduction preserves top at every finite index type. -/
theorem reduce_top_subobject : A.reduceSubobject P (⊤ : A.M.Sub ι) = ⊤ := by
  apply FiniteTotalDimensionModel.subobject_eq_of_le_of_dimension_ge le_top
  rw [A.subobjectDimension_reduceSubobject, FiniteTotalDimensionModel.dimension_top,
    FiniteTotalDimensionModel.dimension_top, A.mass, (A.residueGaussianModel P).mass]

/-- Reduction preserves bottom at every finite index type. -/
theorem reduce_bot_subobject : A.reduceSubobject P (⊥ : A.M.Sub ι) = ⊥ := by
  symm
  apply FiniteTotalDimensionModel.subobject_eq_of_le_of_dimension_ge bot_le
  rw [A.subobjectDimension_reduceSubobject, FiniteTotalDimensionModel.dimension_bot,
    FiniteTotalDimensionModel.dimension_bot]

/-- At each real threshold, the step of the reduced filtration is the reduction of the original step. -/
theorem reduceFiltration_step (y : A.M.F) (a : ℝ) : (A.reduceFiltration P y).step a = A.reduceSubobject P (y.step a) := rfl

/-- Reduction commutes with scaling a filtration by a nonnegative real. -/
theorem reduceFiltration_smul (ξ : ℝ≥0) (y : A.M.F) : A.reduceFiltration P (ξ • y) = ξ • A.reduceFiltration P y := by
  apply LatticeFiltration.ext
  funext a
  change A.reduceSubobject P ((LatticeFiltration.rescaleFiltration ξ y).step a) =
    (LatticeFiltration.rescaleFiltration ξ (A.reduceFiltration P y)).step a
  by_cases h : ξ = 0
  · simp only [h, LatticeFiltration.rescaleFiltration_zero, LatticeFiltration.const,
      LatticeFiltration.ofFiltrationSteps]
    split
    · exact A.reduce_top P
    · exact reduce_bot_subobject P
  simp only [LatticeFiltration.rescaleFiltration, LatticeFiltration.ofFiltrationSteps,
    ite_eq_right h, reduceFiltration_step]

/-- Reduction commutes with translating all filtration thresholds by a real constant. -/
theorem reduceFiltration_translate (y : A.M.F) (c : ℝ) : A.reduceFiltration P (y.translateThresholds c) = (A.reduceFiltration P y).translateThresholds c := by
  rfl

/-- Reducing after the action of a coordinate permutation agrees with acting on the reduced filtration. -/
theorem reduceFiltration_coordinateAction (g : finiteCoordinateRenamingSubgroup ProductCoordinate) (y : A.M.F) : A.reduceFiltration P (A.toGaussianFiltrationModel.actOnFiltration g y) = (A.residueGaussianModel P).actOnFiltration g (A.reduceFiltration P y) := by
  exact LatticeFiltration.ext (funext fun a => A.reduceSubobject_coordinateAction P g Unit (y.step a))

/-- Reduction preserves the probability law of a filtration. -/
theorem filtrationLaw_reduceFiltration (y : A.M.F) : (A.reduceFiltration P y).filtrationLaw = y.filtrationLaw := by
  sorry

/-- Reduction preserves the mean of a filtration. -/
theorem filtrationMean_reduceFiltration (y : A.M.F) : (A.reduceFiltration P y).filtrationMean = y.filtrationMean := by
  unfold LatticeFiltration.filtrationMean
  rw [filtrationLaw_reduceFiltration]

/-- The reduced filtration has the same distance from zero as the original. -/
theorem distToZero_reduceFiltration (y : A.M.F) : distToZero (A.reduceFiltration P y) = distToZero y := by
  sorry

/-- Reduction is 1-Lipschitz for the filtration metrics. -/
theorem lipschitzWith_reduceFiltration : LipschitzWith 1 (A.reduceFiltration P) := by
  sorry

/-- Simultaneously reducing both filtrations can only increase their metric pairing. -/
theorem metricPairing_le_reduceFiltration (y z : A.M.F) : metricPairing y z ≤ metricPairing (A.reduceFiltration P y) (A.reduceFiltration P z) := by
  have hd := (lipschitzWith_reduceFiltration (A := A) P).dist_le_mul y z
  rw [NNReal.coe_one, one_mul] at hd
  unfold metricPairing
  rw [distToZero_reduceFiltration, distToZero_reduceFiltration]
  gcongr

end ArithmeticFiltrationGeometry

end ArithmeticProofFramework
