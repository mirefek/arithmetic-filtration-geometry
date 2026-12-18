import ArithmeticFiltrationGeometry.Subobjects
import ArithmeticFiltrationGeometry.Partitions

/-!
# Gaussian filtration models

The chain law prescribes joint Gaussian tails from the entropy pairing for
comparable partitions. The full model also records actions and replication.
-/

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators

noncomputable section
namespace ArithmeticProofFramework

universe u

section

open Classical in
/-- Intersect the two pulled-back subobjects on the product of their index types. -/
def AdmissibleSubobjectModel.Sub.subobjectProduct {R : Type} [CommRing R] {M : AdmissibleSubobjectModel.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
    (S : M.Sub ι) (T : M.Sub κ) : M.Sub (ι × κ) :=
  (AdmissibleSubobjectModel.Sub.productSlices fun _ : κ => S) ⊓
    (AdmissibleSubobjectModel.Sub.productSlices fun _ : ι => T).comapMatrix fun (p : κ × ι) (q : ι × κ) => if p = q.swap then 1 else 0

variable {N : Type} [CoordinateSizes N] [DecidableEq N] {K : Type} [Field K]

/-- Take the join of the images of one subobject per matrix column under the corresponding column maps. -/
def matrixColumnJoin {M : FiniteTotalDimensionModel.{u} K} {ρ κ : Type} [Fintype ρ] (v : Matrix ρ κ ℤ) (U : κ → M.Sub Unit) :
    M.Sub ρ :=
  ⨆ i, AdmissibleSubobjectModel.Sub.imageAlongVector (fun j => (v j i : K)) (U i)

open Classical in
/-- Integrate the dimension of the join of the shifted filtration steps after subtracting the full dimension below zero. -/
def integratedColumnDimension {M : FiniteTotalDimensionModel.{u} K} (F : PartitionFamily N → M.F) : MatrixPartitionFunctional N := fun {ρ _} s =>
  if h : Finite ρ then
    haveI := @Fintype.ofFinite ρ h
    ∫ b, (FiniteTotalDimensionModel.subobjectDimension (matrixColumnJoin s.coefficientMatrix fun i => (F (s.columnPartitions i)).step (b - s.columnThresholds i)) -
      if b < 0 then (Fintype.card ρ : ℝ) else 0)
  else 0

/-- The subobjects obtained as steps of images of partition families admissible on the given support and satisfying Q. -/
def filtrationStepsOn {M : FiniteTotalDimensionModel.{u} K} (Q : PartitionFamily N → Prop) (F : PartitionFamily N → M.F) (I : Finset N) :
    Set (M.Sub Unit) :=
  {U | ∃ x a, Q x ∧ x.AdmissibleOn I ∧ U = (F x).step a}

/-- For disjoint coordinate supports, the dimension of the product of supported subobjects is the product of their dimensions. -/
def HasDisjointSupportProductLaw {M : FiniteTotalDimensionModel.{u} K} (Q : PartitionFamily N → Prop) (F : PartitionFamily N → M.F) : Prop :=
  ∀ (I I' : Finset N), Disjoint I I' → ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
    (S : M.Sub ι) (T : M.Sub κ), AdmissibleSubobjectModel.GeneratedSubobject (filtrationStepsOn Q F I) ι S → AdmissibleSubobjectModel.GeneratedSubobject (filtrationStepsOn Q F I') κ T →
    FiniteTotalDimensionModel.subobjectDimension (M := M) (S.subobjectProduct T) = FiniteTotalDimensionModel.subobjectDimension S * FiniteTotalDimensionModel.subobjectDimension T

/-- For admissible families comparable at every supported step, the dimension of an intersection of image steps is the Gaussian joint tail with the specified covariance entries. -/
def HasGaussianChainLaw {M : FiniteTotalDimensionModel.{u} K} (Q : PartitionFamily N → Prop) (F : PartitionFamily N → M.F) : Prop :=
  ∀ (I : Finset N) (x x' : PartitionFamily N), Q x → Q x' → PartitionFamily.AreComparableOn I x x' → ∀ p q r : ℝ,
    p ^ 2 = PartitionFamily.entropyProfilePairing I x x → p * q = PartitionFamily.entropyProfilePairing I x x' →
    q ^ 2 + r ^ 2 = PartitionFamily.entropyProfilePairing I x' x' →
    ∀ a b, FiniteTotalDimensionModel.subobjectDimension (M := M) ((F x).step a ⊓ (F x').step b) = gaussianJointTail p q r a b

open MetricSpaceWithScaling in
/-- A rational dimension model for binary coordinates with a filtration map, a Gaussian intersection condition and auxiliary local data. -/
structure BinaryFiltrationModel where
  M : FiniteTotalDimensionModel.{0} ℚ
  mass : M.unitDimension = 1
  F : PartitionFamily BinaryCoordinate → M.F
  move : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (x : κ → PartitionFamily BinaryCoordinate) (a : κ → ℝ)
    (g : Equiv.Perm (ProductSampleSpace BinaryCoordinate)), (∀ i, (x i).IsPositiveAdmissible) → IsFiniteCoordinateRenaming g →
    FiniteTotalDimensionModel.subobjectDimension (matrixColumnJoin v fun i => (F ((x i).move g)).step (a i)) =
      FiniteTotalDimensionModel.subobjectDimension (matrixColumnJoin v fun i => (F (x i)).step (a i))
  normal : HasGaussianChainLaw PartitionFamily.IsPositiveAdmissible F
  add : ∀ (I I' : Finset BinaryCoordinate) (x x' : PartitionFamily BinaryCoordinate), x.IsPositiveAdmissible → x'.IsPositiveAdmissible → x.AdmissibleOn I → x'.AdmissibleOn I' →
    Disjoint I I' → F (x.add x') = F x ⊞₂ F x'
  prod : HasDisjointSupportProductLaw PartitionFamily.IsPositiveAdmissible F
  Δ : ℕ → MatrixPartitionFunctional BinaryCoordinate
  /-- The integrated column dimension filtration functional satisfies a prime matrix defect bound with the stated parameters. -/
  hasPrimeMatrixDefectBound : HasPrimeMatrixDefectBound PartitionFamily.IsPositiveAdmissible (integratedColumnDimension F) Δ

/-- There exists a binary filtration model. -/
def HasBinaryFiltrationModel : Prop := Nonempty BinaryFiltrationModel

end

open MetricSpaceWithScaling CompleteCAT0Space

/-- A mass-one dimension model representing admissible partition families by filtrations with Gaussian step-intersection laws. -/
structure GaussianFiltrationModel (K : Type) [Field K] where
  M : FiniteTotalDimensionModel.{0} K
  mass : M.unitDimension = 1
  F : PartitionFamily ProductCoordinate → M.F
  act : AdmissibleSubobjectModel.SubobjectModelAction (finiteCoordinateRenamingSubgroup ProductCoordinate) M.toAdmissibleSubobjectModel
  /-- The finite coordinate renaming action preserves the dimension of every finite-arity admissible subobject. -/
  action_preservesSubobjectDimension : ∀ g ι [Fintype ι] (S : M.Sub ι), FiniteTotalDimensionModel.subobjectDimension (M := M) ((act.hom g).app ι S) = FiniteTotalDimensionModel.subobjectDimension S
  /-- The action on each filtration step agrees with moving the admissible partition family. -/
  action_filtrationStep : ∀ (g : finiteCoordinateRenamingSubgroup ProductCoordinate) (x : PartitionFamily ProductCoordinate) a, x.IsAdmissible → (act.hom g).app Unit ((F x).step a) = (F (x.move g.1)).step a
  chain : HasGaussianChainLaw PartitionFamily.IsAdmissible F
  normal : ∀ x x' : PartitionFamily ProductCoordinate, x.IsAdmissible → x'.IsAdmissible → ∃ p q r, ∀ a b,
    FiniteTotalDimensionModel.subobjectDimension (M := M) ((F x).step a ⊓ (F x').step b) = gaussianJointTail p q r a b
  scale : ∀ (ξ : ℝ≥0) (x : PartitionFamily ProductCoordinate), ξ ≠ 0 → x.IsAdmissible → F (x.rescaleThresholds ξ) = ξ • F x
  add : ∀ I I' (x x' : PartitionFamily ProductCoordinate), x.AdmissibleOn I → x'.AdmissibleOn I' → Disjoint I I' → F (x.add x') = F x ⊞₂ F x'
  lift : ∀ (ϱ : ℝ≥0) I (x : PartitionFamily ProductCoordinate), x.AdmissibleOn I → F (x.lift ϱ I) = (ϱ • F (PartitionFamily.partitionStep (coordinatePartition I))) ⊞₂ F x
  /-- Lifting two partition families admissible on the same support preserves the distance between their filtrations. -/
  dist_filtration_lift_eq : ∀ (ϱ : ℝ≥0) I (x x' : PartitionFamily ProductCoordinate), x.AdmissibleOn I → x'.AdmissibleOn I →
    dist (F (x.lift ϱ I)) (F (x'.lift ϱ I)) = dist (F x) (F x')
  power : ∀ {m} (c : DisjointFamilyReplication m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K)
    (x : κ → Fin m → PartitionFamily ProductCoordinate) (a : κ → ℝ), (∀ i j, (x i j).AdmissibleOn (c.I j)) →
    FiniteTotalDimensionModel.subobjectDimension (M := M) (⨆ i, AdmissibleSubobjectModel.Sub.imageAlongVector (fun r => v r i) ((F (c.pow (x i))).step (a i))) =
      FiniteTotalDimensionModel.subobjectDimension (M := M) (⨆ i, AdmissibleSubobjectModel.Sub.imageAlongVector (fun r => v r i)
        ((F (PartitionFamily.listSum (List.ofFn (x i)))).step (a i)))

namespace GaussianFiltrationModel
variable {K : Type} [Field K] (A : GaussianFiltrationModel K)

/-- Apply the model's dimension-preserving action to each filtration step. -/
def actOnFiltration (g : finiteCoordinateRenamingSubgroup ProductCoordinate) (y : A.M.F) : A.M.F := FiniteTotalDimensionModel.mapUnitFiltration (A.act.hom g) (A.action_preservesSubobjectDimension g Unit) y

/-- The step of the acted-on filtration is the original step acted on at the singleton index. -/
theorem step_actOnFiltration (g : finiteCoordinateRenamingSubgroup ProductCoordinate) (y : A.M.F) (a : ℝ) : (A.actOnFiltration g y).step a = (A.act.hom g).app Unit (y.step a) := rfl

/-- The identity renaming acts trivially on filtrations. -/
theorem actOnFiltration_one (y : A.M.F) : A.actOnFiltration 1 y = y := LatticeFiltration.ext (funext fun _ => A.act.one Unit _)

/-- The action on filtrations respects products of coordinate renamings. -/
theorem actOnFiltration_mul (g h : finiteCoordinateRenamingSubgroup ProductCoordinate) (y : A.M.F) : A.actOnFiltration (g * h) y = A.actOnFiltration g (A.actOnFiltration h y) :=
  LatticeFiltration.ext (funext fun _ => A.act.mul g h Unit _)

/-- Acting on the image of an admissible partition family agrees with moving the family by the coordinate permutation. -/
theorem act_partitionFamily (g : finiteCoordinateRenamingSubgroup ProductCoordinate) {x : PartitionFamily ProductCoordinate} (h : x.IsAdmissible) : A.actOnFiltration g (A.F x) = A.F (x.move g.1) :=
  LatticeFiltration.ext (funext fun a => A.action_filtrationStep g x a h)

/-- The unit subobjects realized as steps of images of admissible partition families. -/
def generatingSteps : Set (A.M.Sub Unit) := {U | ∃ x a, PartitionFamily.IsAdmissible x ∧ U = (A.F x).step a}

/-- The subobject belongs to the system generated by the model's admissible unit steps. -/
def IsGeneratedSubobject {ι : Type} [Fintype ι] (S : A.M.Sub ι) : Prop := AdmissibleSubobjectModel.GeneratedSubobject A.generatingSteps ι S

end GaussianFiltrationModel

end ArithmeticProofFramework
