import ArithmeticFiltrationGeometry.Degree
import ArithmeticFiltrationGeometry.Entropy

/-!
# Arithmetic filtration geometry

Start with `ArithmeticProofFramework.ArithmeticFiltrationGeometry` in
`Geometry.lean`. Here we assemble the existence statements and use reduction
to compare the images of one random variable over ℚ and in characteristic p.

This is a reading edition. Longer proofs are marked with `sorry`. Results
proved from those statements depend on the same omissions.
-/

open ArithmeticProofFramework

namespace ArithmeticDevelopment.GaussianWittRules

/-- Existence of the binary input model used in the arithmetic construction. -/
theorem nonempty_binaryFiltrationModel : HasBinaryFiltrationModel := by
  sorry

end ArithmeticDevelopment.GaussianWittRules

namespace ArithmeticProofFramework

/-- Combine existence of the binary model with the arithmetic construction. -/
theorem nonempty_arithmeticFiltrationGeometry : Nonempty ArithmeticFiltrationGeometry := by
  obtain ⟨m⟩ := ArithmeticDevelopment.GaussianWittRules.nonempty_binaryFiltrationModel
  exact nonempty_arithmeticFiltrationGeometry_of_binaryModel m

/-- One can choose a geometry together with a degree theory on its rational subobjects. -/
theorem exists_geometry_with_degree : ∃ A : ArithmeticFiltrationGeometry, Nonempty (FiltrationDegreeTheory A) := by
  obtain ⟨A⟩ := nonempty_arithmeticFiltrationGeometry
  exact ⟨A, nonempty_filtrationDegreeTheory A⟩

namespace ArithmeticFiltrationGeometry

open ResidueGeometry MetricSpaceWithScaling

variable (A : ArithmeticFiltrationGeometry) (p : Nat.Primes) {Γ : Type} {Z : Outcome → Γ}

/-- Reducing the rational filtration of a variable gives its residue model filtration. -/
theorem reduce_randomVariableFiltration (h : DependsOnFiniteCoordinates Z) :
    A.reduceFiltration p (randomVariableFiltration A.toGaussianFiltrationModel Z) =
      randomVariableFiltration (A.residueGaussianModel p) Z :=
  A.reduceFiltration_map p (admissible_partitionStep_ker h)

/-- The squared distance to zero still recovers Shannon entropy after reduction at any prime. -/
theorem distToZero_sq_reduce_eq_entropy (h : DependsOnFiniteCoordinates Z) :
    distToZero (A.reduceFiltration p (randomVariableFiltration A.toGaussianFiltrationModel Z)) ^ 2 =
      shannonEntropy Z := by
  rw [A.reduce_randomVariableFiltration p h]
  exact distToZero_sq_eq_entropy h

/-- The degree theory supplies the finiteness needed to sum the real local defects. -/
theorem summable_weightedLocalMapDefect_of_generated {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι ℤ) (S : A.M.Sub ι) (h : A.IsGeneratedSubobject S) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.localMapDefect ℓ t S := by
  obtain ⟨D⟩ := nonempty_filtrationDegreeTheory A
  exact summable_weightedLocalMapDefect (D.weightedMapDefectENNReal_ne_top t S h)

open scoped ENNReal

/-- For a generated source, the log-weighted sum of image defects in the residue
models is finite. The pointwise comparison and the degree theory are the two
ingredients, and using extended reals keeps finiteness explicit. -/
theorem weighted_residue_image_defect_lt_top {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι ℤ) (S : A.M.Sub ι) (h : A.IsGeneratedSubobject S) :
    (∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) *
      (A.residueGaussianModel ℓ).M.rel
        (A.reduceSubobject ℓ (S.map (castIntegerMatrix ℚ t)))
        ((A.reduceSubobject ℓ S).map (castIntegerMatrix _ t))) < ∞ := by
  obtain ⟨D⟩ := nonempty_filtrationDegreeTheory A
  refine lt_of_le_of_lt ?_ (lt_top_iff_ne_top.mpr (D.weightedMapDefectENNReal_ne_top t S h))
  exact ENNReal.tsum_le_tsum fun ℓ =>
    mul_le_mul_right (A.reduceSubobject_mapIntegerMatrix_comparison ℓ t S).2 _

end ArithmeticFiltrationGeometry
end ArithmeticProofFramework
