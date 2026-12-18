import ArithmeticFiltrationGeometry.GaussianModel
import ArithmeticFiltrationGeometry.LocalModel

/-!
# Arithmetic filtration geometry

The rational model has a localization and a reduction at every prime.
Localization takes values in a completed integer model. Reduction takes
values in a Gaussian model over an algebraic closure of the prime field.
The last field bounds the failure of reduction to commute with matrix
images by the corresponding defect of localization.
-/

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators

noncomputable section
namespace ArithmeticProofFramework

open MetricSpaceWithScaling CompleteCAT0Space

/-- An algebraic closure of the prime field at P. -/
abbrev ResidueFieldClosure (P : Nat.Primes) : Type := @AlgebraicClosure (ZMod P.1) (@ZMod.instField P.1 ⟨P.2⟩)

instance (P : Nat.Primes) : Field (ResidueFieldClosure P) :=
  @AlgebraicClosure.instField (ZMod P.1) (@ZMod.instField P.1 ⟨P.2⟩)

instance (P : Nat.Primes) : Infinite (ResidueFieldClosure P) := IsAlgClosed.instInfinite

instance (P : Nat.Primes) : CharP (ResidueFieldClosure P) P.1 :=
  haveI : Fact P.1.Prime := ⟨P.2⟩
  (inferInstance : CharP (AlgebraicClosure (ZMod P.1)) P.1)

/-- A rational Gaussian filtration model with local data at each prime and compatible reductions over algebraic closures of the prime fields. -/
structure ArithmeticFiltrationGeometry extends GaussianFiltrationModel ℚ where
  /-- The Gaussian image of partitions with disjoint supports satisfies the product filtration law. -/
  disjointSupportProductLaw : HasDisjointSupportProductLaw PartitionFamily.IsAdmissible F
  /-- In each coordinate space the generated subobjects approximate every subobject in lattice distance. -/
  exists_generatedSubobject_close : ∀ ι [Fintype ι] (S : M.Sub ι), ∀ ε > 0, ∃ S', toGaussianFiltrationModel.IsGeneratedSubobject S' ∧ SequentiallyCompleteValuedLattice.latticeDistance S S' < ε
  /-- At each prime the local completed model and its lift of rational unit-subobject filtrations. -/
  primeFiltrationLift : Nat.Primes → FiltrationLiftToShiftedLattice (M.Sub Unit)
  /-- The target of the filtration lift at each prime is the full shifted lattice. -/
  primeFiltrationLift_target_eq_univ : ∀ ℓ, (primeFiltrationLift ℓ).convexTarget = Set.univ
  /-- In the completed model at a prime, each nonzero integer acts by shifting by its valuation at that prime. -/
  primeScalingLaws : ∀ ℓ {ι} [Fintype ι] [DecidableEq ι], ∀ S ∈ (primeFiltrationLift ℓ).completedModel.C ι, ∀ q : ℤ, q ≠ 0 →
    AdmissibleSubobjectModel.Sub.map (q • (1 : Matrix ι ι ℤ)) S = (primeFiltrationLift ℓ).completedModel.shiftCompletedSubobject (padicValInt ℓ q) S
  /-- The monotone map from rational subobjects in each coordinate space to their counterparts in the completed model at a prime. -/
  localizeSubobject : ∀ ℓ {ι : Type} [Fintype ι], M.Sub ι →o (primeFiltrationLift ℓ).completedModel.toAdmissibleSubobjectModel.Sub ι
  /-- On unit coordinates localization agrees with the unit-subobject embedding underlying the prime filtration lift. -/
  localizeSubobject_unit : ∀ ℓ S, localizeSubobject ℓ S = (primeFiltrationLift ℓ).toCompletedUnitSubobject S
  /-- The localization is shift-saturated integral and has normalized rank equal to the original rational subobject dimension. -/
  localizeSubobject_saturated_and_rank : ∀ ℓ {ι} [Fintype ι] (S : M.Sub ι), (primeFiltrationLift ℓ).completedModel.IsShiftSaturatedIntegralSubobject (localizeSubobject ℓ S) ∧ (primeFiltrationLift ℓ).completedModel.normalizedCompletedSubobjectRank (localizeSubobject ℓ S) = FiniteTotalDimensionModel.subobjectDimension S
  /-- Prime localization commutes with forming the product of subobjects in disjoint coordinates. -/
  localizeSubobject_sumProduct : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (S : M.Sub ι) (S' : M.Sub κ),
    localizeSubobject ℓ (S.sumProduct S' : M.Sub (ι ⊕ κ)) = (localizeSubobject ℓ S).sumProduct (localizeSubobject ℓ S')
  /-- Prime localization commutes with intersection with an integer matrix preimage. -/
  localizeSubobject_inf_comapIntegerMatrix : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι) (S' : M.Sub κ),
    localizeSubobject ℓ (S ⊓ S'.comapMatrix (castIntegerMatrix ℚ t)) = localizeSubobject ℓ S ⊓ (localizeSubobject ℓ S').comapMatrix t
  /-- The image of a localized subobject under an integer matrix is contained in the localization of the rational matrix image. -/
  mapIntegerMatrix_localizeSubobject_le : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
    (localizeSubobject ℓ S).map t ≤ localizeSubobject ℓ (S.map (castIntegerMatrix ℚ t))
  /-- The action of finite coordinate renamings on the completed subobject model at each prime. -/
  primeCoordinateAction : ∀ ℓ, (primeFiltrationLift ℓ).completedModel.CompletedSubobjectModelAction (finiteCoordinateRenamingSubgroup ProductCoordinate)
  /-- Localization intertwines the rational coordinate action and the prime-local coordinate action. -/
  primeCoordinateAction_localizeSubobject : ∀ ℓ g ι [Fintype ι] (S : M.Sub ι), (primeCoordinateAction ℓ).app g (localizeSubobject ℓ S) = localizeSubobject ℓ ((act.hom g).app ι S)
  /-- For a chain adjoining integer matrix columns that reaches top, there are admissible weights whose determinant bound controls the logarithmically weighted sum of local dimension defects. -/
  exists_integerColumnWeights_bound_primeDefects : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] (n : ℕ) (U : ρ → M.Sub Unit) (v : Matrix ρ (Fin n) ℤ)
    (S : ℕ → M.Sub ρ), (∀ j, U j ∈ toGaussianFiltrationModel.generatingSteps) → S 0 = BinaryForms.coordinateProductSubobject U →
    (∀ i : Fin n, S (i + 1) = S i ⊔ AdmissibleSubobjectModel.Sub.imageAlongVector (fun j => (v j i : ℚ)) ⊤) → S n = ⊤ →
    ∃ w, IsAdmissibleMatrixWeight (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v)
        (Sum.elim (fun j => FiniteTotalDimensionModel.subobjectDimension (U j)) fun i : Fin n => FiniteTotalDimensionModel.subobjectDimension (S (i + 1)) - FiniteTotalDimensionModel.subobjectDimension (S i)) w ∧
      ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * ∑ i : Fin n, (primeFiltrationLift ℓ).completedModel.rel (localizeSubobject ℓ (S (i + 1)))
        (localizeSubobject ℓ (S i) ⊔ AdmissibleSubobjectModel.Sub.imageAlongVector (fun j => v j i) (primeFiltrationLift ℓ).completedModel.o) ≤
      ENNReal.ofReal (matrixWeightLogEntropy (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) w)
  /-- The Gaussian filtration model over the algebraic closure of the residue field at the prime. -/
  residueGaussianModel : ∀ P : Nat.Primes, GaussianFiltrationModel (ResidueFieldClosure P)
  /-- The monotone map reducing rational subobjects to the corresponding residue-field model. -/
  reduceSubobject : ∀ P {ι : Type} [Fintype ι], M.Sub ι →o (residueGaussianModel P).M.Sub ι
  /-- Reduction at a prime preserves the dimension of each rational subobject. -/
  subobjectDimension_reduceSubobject : ∀ P {ι} [Fintype ι] (S : M.Sub ι), FiniteTotalDimensionModel.subobjectDimension (M := (residueGaussianModel P).M) (reduceSubobject P S) = FiniteTotalDimensionModel.subobjectDimension S
  /-- Reduction of the step of an admissible partition family's rational filtration agrees with the corresponding residue Gaussian filtration step. -/
  reduceSubobject_gaussianFiltration_step : ∀ P (x : PartitionFamily ProductCoordinate) a, x.IsAdmissible → reduceSubobject P ((F x).step a) = ((residueGaussianModel P).F x).step a
  /-- Reduction intertwines the rational and residue-field actions of coordinate renamings. -/
  reduceSubobject_coordinateAction : ∀ P g ι [Fintype ι] (S : M.Sub ι),
    reduceSubobject P ((act.hom g).app ι S) = ((residueGaussianModel P).act.hom g).app ι (reduceSubobject P S)
  /-- Reduction at a prime preserves the product of rational subobjects over disjoint coordinate blocks. -/
  reduceSubobject_sumProduct : ∀ P {ι κ} [Fintype ι] [Fintype κ] (S : M.Sub ι) (S' : M.Sub κ),
    reduceSubobject P (S.sumProduct S' : M.Sub (ι ⊕ κ)) = (reduceSubobject P S).sumProduct (reduceSubobject P S')
  /-- The residue image of the reduced subobject lies in the reduction of the rational image, and its relative dimension defect is bounded by the prime-completed defect. -/
  reduceSubobject_mapIntegerMatrix_comparison : ∀ P {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
    (reduceSubobject P S).map (castIntegerMatrix _ t) ≤ reduceSubobject P (S.map (castIntegerMatrix ℚ t)) ∧
    (residueGaussianModel P).M.rel (reduceSubobject P (S.map (castIntegerMatrix ℚ t))) ((reduceSubobject P S).map (castIntegerMatrix _ t)) ≤
      (primeFiltrationLift P).completedModel.rel (localizeSubobject P (S.map (castIntegerMatrix ℚ t))) ((localizeSubobject P S).map t)

namespace ArithmeticFiltrationGeometry
variable (A : ArithmeticFiltrationGeometry) {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The real relative dimension comparing the localization of an image with the image of the localization. -/
def localMapDefect (ℓ : Nat.Primes) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : ℝ :=
  ((A.primeFiltrationLift ℓ).completedModel.rel (A.localizeSubobject ℓ (S.map (castIntegerMatrix ℚ t))) ((A.localizeSubobject ℓ S).map t)).toReal

/-- Sum the real local map defects over primes with weights log p. -/
def weightedMapDefect (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : ℝ := ∑' ℓ : Nat.Primes, Real.log ℓ * A.localMapDefect ℓ t S

/-- Reduction preserves the top subobject at the singleton index. -/
theorem reduce_top (P : Nat.Primes) : A.reduceSubobject P (⊤ : A.M.Sub Unit) = ⊤ := by
  apply FiniteTotalDimensionModel.subobject_eq_of_le_of_dimension_ge le_top
  rw [A.subobjectDimension_reduceSubobject, FiniteTotalDimensionModel.dimension_top,
    FiniteTotalDimensionModel.dimension_top, A.mass, (A.residueGaussianModel P).mass]

/-- Apply reduction at the given prime to the steps of a filtration. -/
def reduceFiltration (P : Nat.Primes) (y : A.M.F) : (A.residueGaussianModel P).M.F :=
  LatticeFiltration.mapStepsPreservingValue (L' := (A.residueGaussianModel P).M.Sub Unit) (A.reduceSubobject P) (A.subobjectDimension_reduceSubobject P) (A.reduce_top P) y

/-- The filtration has finitely many distinct steps, all belonging to the subobject system generated by the model's admissible partition steps. -/
def IsFiniteGeneratedFiltration (y : A.M.F) : Prop := (Set.range y.step).Finite ∧ ∀ a, A.toGaussianFiltrationModel.IsGeneratedSubobject (y.step a)

/-- The type of points in the shifted lattice of the completed arithmetic model at a prime. -/
abbrev PrimeLatticePoint (ℓ : Nat.Primes) := (A.primeFiltrationLift ℓ).completedModel.toShiftedSublatticeDimensionModel.X

instance (ℓ : Nat.Primes) : MulAction (finiteCoordinateRenamingSubgroup ProductCoordinate) (A.PrimeLatticePoint ℓ) := (A.primeCoordinateAction ℓ).shiftedLatticePointMulAction

/-- The prime-local coordinate action preserves signed dimension relative to the reference and fixes the shifted lattice origin. -/
theorem coordinateAction_preserves_referenceDimension_and_origin (ℓ) (g : finiteCoordinateRenamingSubgroup ProductCoordinate) (n : A.PrimeLatticePoint ℓ) :
    (A.primeFiltrationLift ℓ).relativeDimensionToReference (g • n) = (A.primeFiltrationLift ℓ).relativeDimensionToReference n ∧ g • (ShiftedLatticePoint.o : A.PrimeLatticePoint ℓ) = ShiftedLatticePoint.o :=
  ⟨(A.primeCoordinateAction ℓ).relativeDimensionToReference_app g n.pt.2, (A.primeCoordinateAction ℓ).actOnShiftedLatticePoint_origin g⟩

/-- The completed model underlying each prime filtration lift has the characteristic prime valuation scaling law. -/
theorem primeScalingLaws_primeFiltrationLift (ℓ : Nat.Primes) : (A.primeFiltrationLift ℓ).completedModel.HasPadicScalarShift ℓ := A.primeScalingLaws ℓ

/-- The centered filtration is zero if every supported coordinate renaming fixes the filtration. -/
theorem centered_eq_zero_of_fixed (y : A.M.F) (h : ∀ g : finiteCoordinateRenamingSubgroup ProductCoordinate, A.toGaussianFiltrationModel.actOnFiltration g y = y) : y.centerFiltration = 0 := by
  sorry

/-- For admissible families, reducing the rational image gives the image in the residue field model. -/
theorem reduceFiltration_map (P : Nat.Primes) {x : PartitionFamily ProductCoordinate} (h : x.IsAdmissible) : A.reduceFiltration P (A.F x) = (A.residueGaussianModel P).F x :=
  LatticeFiltration.ext (funext fun a => A.reduceSubobject_gaussianFiltration_step P x a h)

/-- Centering and lifting to the prime model commute with coordinate renaming, and simultaneous renaming of a ray and a test point preserves their pairing. -/
theorem primeCenteredLift_and_rayPairing_coordinateAction (ℓ) (g : finiteCoordinateRenamingSubgroup ProductCoordinate) (y z : A.M.F) (n : A.PrimeLatticePoint ℓ) :
    (A.primeFiltrationLift ℓ).liftCenteredFiltration (A.toGaussianFiltrationModel.actOnFiltration g y) = g • (A.primeFiltrationLift ℓ).liftCenteredFiltration y ∧
    (A.primeFiltrationLift ℓ).centeredFiltrationRayPairing (A.toGaussianFiltrationModel.actOnFiltration g z) (g • n) = (A.primeFiltrationLift ℓ).centeredFiltrationRayPairing z n := by
  sorry

end ArithmeticFiltrationGeometry

/-- A binary filtration model suffices to obtain an arithmetic filtration geometry. -/
theorem nonempty_arithmeticFiltrationGeometry_of_binaryModel (m : BinaryFiltrationModel) : Nonempty ArithmeticFiltrationGeometry := by
  sorry

end ArithmeticProofFramework
