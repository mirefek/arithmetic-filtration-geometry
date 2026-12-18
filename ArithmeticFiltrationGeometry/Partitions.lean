import Mathlib

/-!
# Partition families on a product of finite alphabets

Thresholds encode the entropy profile of a family. The matrix conditions
below describe the auxiliary data used for the binary existence theorem.
-/

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators

-- Setoids here are explicit partitions, never instances to be found by typeclass search.
set_option warn.classDefReducibility false

noncomputable section
namespace ArithmeticProofFramework

open Finset

/-- Assign a finite alphabet of size at least two to every coordinate. -/
class CoordinateSizes (N : Type) where
  size : N → ℕ
  two_le : ∀ n, 2 ≤ size n

/-- Natural-number coordinates with two possible values each. -/
def BinaryCoordinate : Type := ℕ

instance : DecidableEq BinaryCoordinate := inferInstanceAs (DecidableEq ℕ)

instance : CoordinateSizes BinaryCoordinate := ⟨fun _ => 2, fun _ => le_rfl⟩

/-- The coordinate (i, j) has i + 2 possible values. The second index enumerates copies of that alphabet. -/
def ProductCoordinate : Type := ℕ × ℕ

instance : DecidableEq ProductCoordinate := inferInstanceAs (DecidableEq (ℕ × ℕ))

instance : CoordinateSizes ProductCoordinate := ⟨fun n => n.1 + 2, fun _ => Nat.le_add_left _ _⟩

variable (N : Type) [CoordinateSizes N] [DecidableEq N]

/-- An outcome chooses one value from each coordinate alphabet. -/
abbrev ProductSampleSpace : Type := (n : N) → Fin (CoordinateSizes.size n)

/-- A partition of the product space represented by an equivalence relation. Finer partitions are smaller. -/
abbrev SamplePartition : Type := Setoid (ProductSampleSpace N)

variable {N}

instance (n : N) : NeZero (CoordinateSizes.size n) := ⟨by have := CoordinateSizes.two_le n; omega⟩

/-- Two outcomes are equivalent when they agree on every coordinate in I. -/
def coordinatePartition (I : Finset N) : SamplePartition N := Setoid.ker fun (ω : ProductSampleSpace N) (n : I) => ω n

/-- Two outcomes are equivalent when they agree outside I. -/
def outsidePartition (I : Finset N) : SamplePartition N := Setoid.ker fun (ω : ProductSampleSpace N) (n : {n // n ∉ I}) => ω n

/-- Agreement on I implies equivalence under the partition. -/
def SamplePartition.PartitionDependsOn (Y : SamplePartition N) (I : Finset N) : Prop := coordinatePartition I ≤ Y

/-- The permutation preserves the coordinates outside I and sends outcomes agreeing on I to outcomes agreeing on I. -/
def IsRenamingOn (g : Equiv.Perm (ProductSampleSpace N)) (I : Finset N) : Prop :=
  (∀ ω, (outsidePartition I) (g ω) ω) ∧ ∀ ω ω', (coordinatePartition I) ω ω' → (coordinatePartition I) (g ω) (g ω')

/-- Some finite coordinate set supports the permutation. -/
def IsFiniteCoordinateRenaming (g : Equiv.Perm (ProductSampleSpace N)) : Prop := ∃ I, IsRenamingOn g I

def SamplePartition.move (g : Equiv.Perm (ProductSampleSpace N)) (Y : SamplePartition N) : SamplePartition N := Setoid.comap g.symm Y

/-- Extend a partial assignment on I to an outcome by putting zero on every other coordinate. -/
def extendByZero (I : Finset N) (a : (n : I) → Fin (CoordinateSizes.size (n : N))) : ProductSampleSpace N :=
  fun n => if h : n ∈ I then a ⟨n, h⟩ else 0

open Classical in
/-- Average the negative log of the class probability over uniform assignments on I extended by zero. -/
def partitionEntropy (I : Finset N) (Y : SamplePartition N) : ℝ :=
  𝔼 a : (n : I) → Fin (CoordinateSizes.size (n : N)),
    -Real.log (dens (univ.filter fun b : (n : I) → Fin (CoordinateSizes.size (n : N)) =>
      Y (extendByZero I a) (extendByZero I b)) : ℝ)

/-- A real-indexed family of partitions. Admissibility supplies the monotonicity and support conditions. -/
abbrev PartitionFamily (N : Type) [CoordinateSizes N] : Type := ℝ → Setoid ((n : N) → Fin (CoordinateSizes.size n))

namespace PartitionFamily

/-- At threshold t, take the join with agreement on I so that the resulting partition depends only on I. -/
def restrictPartitionAt (x : PartitionFamily N) (I : Finset N) (t : ℝ) : SamplePartition N := x t ⊔ coordinatePartition I

/-- A monotone finite-range family with left-constant steps, extremal tails and the prescribed coordinate behavior on I. -/
structure AdmissibleOn (x : PartitionFamily N) (I : Finset N) : Prop where
  mono : Monotone x
  finite : (Set.range x).Finite
  left : ∀ t, ∃ ε > 0, ∀ s ∈ Set.Ioc (t - ε) t, x s = x t
  low : ∃ t, x t = ⊥
  high : ∃ t, x t = ⊤
  pos : ∀ t, 0 < t → SamplePartition.PartitionDependsOn (x t) I
  neg : ∀ t, t ≤ 0 → x t = x.restrictPartitionAt I t ⊓ outsidePartition I

/-- The partition family satisfies the step and support conditions for some finite coordinate set. -/
def IsAdmissible (x : PartitionFamily N) : Prop := ∃ I, x.AdmissibleOn I

/-- The family is admissible and has bottom partition at each nonpositive threshold. -/
def IsPositiveAdmissible (x : PartitionFamily N) : Prop := x.IsAdmissible ∧ ∀ t ≤ 0, x t = ⊥

/-- The family is bottom up to time zero, the given partition on (0, 1], and top after time one. -/
def partitionStep (Y : SamplePartition N) : PartitionFamily N := fun t => if t ≤ 0 then ⊥ else if t ≤ 1 then Y else ⊤

/-- The positive step family associated to the indiscrete partition. -/
def zeroPartitionFamily : PartitionFamily N := partitionStep ⊤

/-- Precompose a partition family with division by the scale parameter. -/
def rescaleThresholds (ξ : ℝ) (x : PartitionFamily N) : PartitionFamily N := fun t => x (t / ξ)

def add (x x' : PartitionFamily N) : PartitionFamily N :=
  fun t => if t ≤ 0 then x t ⊔ x' t else x t ⊓ x' t

def move (g : Equiv.Perm (ProductSampleSpace N)) (x : PartitionFamily N) : PartitionFamily N := fun t => SamplePartition.move g (x t)

def lift (ϱ : ℝ) (I : Finset N) (x : PartitionFamily N) : PartitionFamily N :=
  fun t => if t ≤ 0 then x.restrictPartitionAt I (t - ϱ) ⊓ outsidePartition I else x.restrictPartitionAt I (t - ϱ)

/-- Both families are admissible on I and their restricted partitions are comparable at every pair of thresholds. -/
def AreComparableOn (I : Finset N) (x x' : PartitionFamily N) : Prop :=
  x.AdmissibleOn I ∧ x'.AdmissibleOn I ∧ ∀ s t, x.restrictPartitionAt I s ≤ x'.restrictPartitionAt I t ∨ x'.restrictPartitionAt I t ≤ x.restrictPartitionAt I s

/-- The supremum of thresholds at which the restricted partition entropy is at least the specified value. -/
def entropyThreshold (x : PartitionFamily N) (I : Finset N) (h : ℝ) : ℝ :=
  sSup {t | h ≤ partitionEntropy I (x.restrictPartitionAt I t)}

/-- Integrate the product of the two entropy thresholds over the entropy interval for I. -/
def entropyProfilePairing (I : Finset N) (x x' : PartitionFamily N) : ℝ :=
  ∫ h in (0 : ℝ)..partitionEntropy I (coordinatePartition I), x.entropyThreshold I h * x'.entropyThreshold I h

end PartitionFamily

/-- An integer matrix together with a partition family and real threshold assigned to each column. -/
structure MatrixPartitionSystem (N : Type) [CoordinateSizes N] (ρ κ : Type) where
  /-- The integer coefficients of the system, with one column for each partition family. -/
  coefficientMatrix : Matrix ρ κ ℤ
  /-- The partition family assigned to each column. -/
  columnPartitions : κ → PartitionFamily N
  /-- The real threshold assigned to each column. -/
  columnThresholds : κ → ℝ

namespace MatrixPartitionSystem
variable {ρ κ ρ' κ' : Type}

/-- Each column partition satisfies the given predicate, and the coefficient columns include the standard coordinate vectors. -/
def IsAdmissibleFor [DecidableEq ρ] (Q : PartitionFamily N → Prop) (s : MatrixPartitionSystem N ρ κ) : Prop :=
  (∀ i, Q (s.columnPartitions i)) ∧ ∀ j, ∃ i, ∀ j', s.coefficientMatrix j' i = if j' = j then 1 else 0

/-- All column partition families are admissible on the same specified finite set of sample coordinates. -/
def IsAdmissibleOn (s : MatrixPartitionSystem N ρ κ) (I : Finset N) : Prop := ∀ i, (s.columnPartitions i).AdmissibleOn I

/-- Combines two matrix partition systems by a block upper triangular matrix with the specified cross block and concatenated column data. -/
def upperTriangularBlock (s : MatrixPartitionSystem N ρ κ) (u : Matrix ρ κ' ℤ) (s' : MatrixPartitionSystem N ρ' κ') : MatrixPartitionSystem N (ρ ⊕ ρ') (κ ⊕ κ') :=
  ⟨Matrix.fromBlocks s.coefficientMatrix u 0 s'.coefficientMatrix, Sum.elim s.columnPartitions s'.columnPartitions, Sum.elim s.columnThresholds s'.columnThresholds⟩

/-- Forms the direct sum of two systems using zero in the upper off-diagonal block. -/
def blockDiagonal (s : MatrixPartitionSystem N ρ κ) (s' : MatrixPartitionSystem N ρ' κ') : MatrixPartitionSystem N (ρ ⊕ ρ') (κ ⊕ κ') := s.upperTriangularBlock 0 s'

/-- Builds a system with identity coefficient matrix and the supplied column partitions and thresholds. -/
def identitySystem [DecidableEq ρ] (x : ρ → PartitionFamily N) (β : ρ → ℝ) : MatrixPartitionSystem N ρ ρ := ⟨1, x, β⟩

/-- Applies a map to each column partition family while retaining the coefficients and thresholds. -/
def mapColumnPartitions (f : PartitionFamily N → PartitionFamily N) (s : MatrixPartitionSystem N ρ κ) : MatrixPartitionSystem N ρ κ := ⟨s.coefficientMatrix, fun i => f (s.columnPartitions i), s.columnThresholds⟩

/-- Replaces the column thresholds while retaining the coefficient matrix and column partitions. -/
def withColumnThresholds (s : MatrixPartitionSystem N ρ κ) (β : κ → ℝ) : MatrixPartitionSystem N ρ κ := ⟨s.coefficientMatrix, s.columnPartitions, β⟩

/-- Multiplies one coefficient column by an integer and adds a real shift to that column's threshold. -/
def scaleColumnAndShift [DecidableEq κ] (s : MatrixPartitionSystem N ρ κ) (i : κ) (q : ℤ) (c : ℝ) : MatrixPartitionSystem N ρ κ :=
  ⟨fun j i' => if i' = i then q * s.coefficientMatrix j i' else s.coefficientMatrix j i', s.columnPartitions,
    fun i' => if i' = i then s.columnThresholds i' + c else s.columnThresholds i'⟩

end MatrixPartitionSystem

/-- A real-valued functional on matrix partition systems for arbitrary row and column types. -/
abbrev MatrixPartitionFunctional (N : Type) [CoordinateSizes N] : Type 1 := ∀ {ρ κ : Type}, MatrixPartitionSystem N ρ κ → ℝ

/-- A nonnegative weight matrix supported on the nonzero integer coefficients, with row sums one and the specified column sums. -/
structure IsAdmissibleMatrixWeight {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (sh : κ → ℝ)
    (w : Matrix ρ κ ℝ) : Prop where
  nonneg : ∀ j i, 0 ≤ w j i
  /-- Weights vanish at entries where the corresponding integer coefficient is zero. -/
  eq_zero_of_coefficient_eq_zero : ∀ j i, v j i = 0 → w j i = 0
  /-- Each row of the weight matrix has total weight one. -/
  row_sum_eq_one : ∀ j, ∑ i, w j i = 1
  /-- Each weight-matrix column sums to its prescribed column mass. -/
  column_sum_eq : ∀ i, ∑ j, w j i = sh i

/-- The sum of weighted logarithms of absolute matrix coefficients and the entropy contributions of the weights. -/
def matrixWeightLogEntropy {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ)
    (w : Matrix ρ κ ℝ) : ℝ :=
  ∑ j, ∑ i, (w j i * Real.log |(v j i : ℝ)| + Real.negMulLog (w j i))

/-- The supplied column masses define a supporting affine lower bound for the functional as the column thresholds vary. -/
def IsColumnThresholdSubgradient {ρ κ : Type} [Fintype κ] (J : MatrixPartitionFunctional N) (s : MatrixPartitionSystem N ρ κ) (sh : κ → ℝ) : Prop :=
  ∀ β, J s + ∑ i, sh i * (β i - s.columnThresholds i) ≤ J (s.withColumnThresholds β)

/-- The additivity, normalization, matrix comparison, invariance and threshold-shift laws of a functional on admissible matrix partition systems. -/
structure HasMatrixPartitionFunctionalLaws (Q : PartitionFamily N → Prop) (f : MatrixPartitionFunctional N) : Prop where
  add : ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
    [Fintype κ'] (s : MatrixPartitionSystem N ρ κ) (s' : MatrixPartitionSystem N ρ' κ'), s.IsAdmissibleFor Q → s'.IsAdmissibleFor Q →
    f (s.blockDiagonal s') = f s + f s'
  diag : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] (x : ρ → PartitionFamily N) (β : ρ → ℝ), (∀ j, Q (x j)) →
    f (MatrixPartitionSystem.identitySystem x β) = ∑ j, β j
  mono : ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
    [Fintype κ'] (s : MatrixPartitionSystem N ρ κ) (s' : MatrixPartitionSystem N ρ' κ') (p : Matrix ρ' ρ ℤ) (p' : Matrix ρ ρ' ℤ)
    (q : Matrix κ κ' ℤ), s.IsAdmissibleFor Q → s'.IsAdmissibleFor Q → p * p' = 1 → p' * p = 1 → s'.coefficientMatrix = p * s.coefficientMatrix * q →
    (∀ i i', q i i' ≠ 0 → s.columnPartitions i = s'.columnPartitions i' ∧ s'.columnThresholds i' ≤ s.columnThresholds i) → f s' ≤ f s
  /-- Replacing the zero cross block by an admissible upper cross block can only increase the matrix partition functional. -/
  blockDiagonal_le_upperTriangularBlock : ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
    [Fintype κ'] (s : MatrixPartitionSystem N ρ κ) (u : Matrix ρ κ' ℤ) (s' : MatrixPartitionSystem N ρ' κ'), s.IsAdmissibleFor Q → s'.IsAdmissibleFor Q →
    (s.upperTriangularBlock u s').IsAdmissibleFor Q → f (s.blockDiagonal s') ≤ f (s.upperTriangularBlock u s')
  move : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : MatrixPartitionSystem N ρ κ)
    (g : Equiv.Perm (ProductSampleSpace N)), s.IsAdmissibleFor Q → IsFiniteCoordinateRenaming g → f (s.mapColumnPartitions (PartitionFamily.move g)) = f s
  context : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : MatrixPartitionSystem N ρ κ) (I I' : Finset N)
    (x' : PartitionFamily N), s.IsAdmissibleFor Q → s.IsAdmissibleOn I → Q x' → x'.AdmissibleOn I' → Disjoint I I' →
    f (s.mapColumnPartitions fun x => x.add x') = f s
  raise : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : MatrixPartitionSystem N ρ κ) (c : ℝ),
    s.IsAdmissibleFor Q → f (s.withColumnThresholds fun i => s.columnThresholds i + c) = f s + Fintype.card ρ * c

/-- The prime functionals obey the matrix laws, prime scaling invariance and domination, with their weighted total defect bounded by admissible matrix entropy up to any positive tolerance. -/
structure HasPrimeMatrixDefectBound (Q : PartitionFamily N → Prop) (J : MatrixPartitionFunctional N) (Δ : ℕ → MatrixPartitionFunctional N) : Prop where
  /-- At each prime the local functional satisfies the matrix partition functional laws. -/
  primeFunctional_laws : ∀ ℓ, ℓ.Prime → HasMatrixPartitionFunctionalLaws Q (Δ ℓ)
  prime : ∀ ℓ : ℕ, ℓ.Prime → ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
    (s : MatrixPartitionSystem N ρ κ) (i : κ), s.IsAdmissibleFor Q → (s.scaleColumnAndShift i ℓ 1).IsAdmissibleFor Q → Δ ℓ (s.scaleColumnAndShift i ℓ 1) = Δ ℓ s
  le : ∀ ℓ : ℕ, ℓ.Prime → ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : MatrixPartitionSystem N ρ κ),
    s.IsAdmissibleFor Q → Δ ℓ s ≤ J s
  star : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : MatrixPartitionSystem N ρ κ), s.IsAdmissibleFor Q →
    ∀ (P : Finset ℕ), (∀ ℓ ∈ P, ℓ.Prime) → ∀ ε > 0, ∃ sh w, IsColumnThresholdSubgradient J s sh ∧ IsAdmissibleMatrixWeight s.coefficientMatrix sh w ∧
      ∑ ℓ ∈ P, Real.log ℓ * (J s - Δ ℓ s) ≤ matrixWeightLogEntropy s.coefficientMatrix w + ε

/-- The probability that pU and qU + rV are at least their respective thresholds, where U and V are independent standard normal variables. -/
def gaussianJointTail (p q r a b : ℝ) : ℝ :=
  ((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1)).real
    {z | a ≤ p * z.1 ∧ b ≤ q * z.1 + r * z.2}

section
variable {N : Type} [CoordinateSizes N] [DecidableEq N]

theorem IsRenamingOn.mono {g : Equiv.Perm (ProductSampleSpace N)} {I I' : Finset N} (h : IsRenamingOn g I) (le : I ⊆ I') :
    IsRenamingOn g I' := by
  sorry

-- Keep the same section arguments as the source for the group operations.
set_option linter.unusedSectionVars false in
theorem IsRenamingOn.mul {g h : Equiv.Perm (ProductSampleSpace N)} {I : Finset N} (hg : IsRenamingOn g I) (hh : IsRenamingOn h I) :
    IsRenamingOn (g * h) I :=
  ⟨fun ω => (outsidePartition I).trans (hg.1 (h ω)) (hh.1 ω), fun _ _ e => hg.2 _ _ (hh.2 _ _ e)⟩

/-- The inverse of a renaming supported on I is supported on I. -/
theorem IsRenamingOn.inv_renaming {g : Equiv.Perm (ProductSampleSpace N)} {I : Finset N} (hg : IsRenamingOn g I) : IsRenamingOn g⁻¹ I := by
  sorry

set_option linter.unusedSectionVars false in
/-- The identity is a renaming supported on every finite coordinate set. -/
theorem IsRenamingOn.one_renaming (I : Finset N) : IsRenamingOn (1 : Equiv.Perm (ProductSampleSpace N)) I :=
  ⟨fun _ => (outsidePartition I).refl' _, fun _ _ h => h⟩

theorem IsFiniteCoordinateRenaming.mul {g h : Equiv.Perm (ProductSampleSpace N)} (hg : IsFiniteCoordinateRenaming g) (hh : IsFiniteCoordinateRenaming h) :
    IsFiniteCoordinateRenaming (g * h) :=
  let ⟨I, hI⟩ := hg
  let ⟨J, hJ⟩ := hh
  ⟨I ∪ J, (hI.mono Finset.subset_union_left).mul (hJ.mono Finset.subset_union_right)⟩

/-- The subgroup of outcome permutations that are renamings supported on some finite coordinate set. -/
def finiteCoordinateRenamingSubgroup (N : Type) [CoordinateSizes N] [DecidableEq N] : Subgroup (Equiv.Perm (ProductSampleSpace N)) where
  carrier := {g | IsFiniteCoordinateRenaming g}
  mul_mem' := IsFiniteCoordinateRenaming.mul
  one_mem' := ⟨∅, IsRenamingOn.one_renaming ∅⟩
  inv_mem' := fun ⟨I, h⟩ => ⟨I, h.inv_renaming⟩

end

namespace PartitionFamily

/-- Adds a list of partition families by a right fold starting with the zero family. -/
def listSum (l : List (PartitionFamily ProductCoordinate)) : PartitionFamily ProductCoordinate := l.foldr PartitionFamily.add PartitionFamily.zeroPartitionFamily

end PartitionFamily

/-- Gives a positive number of renamed copies for each of finitely many disjoint supports, with all target supports pairwise disjoint. -/
structure DisjointFamilyReplication (m : ℕ) where
  I : Fin m → Finset ProductCoordinate
  /-- The original supports in the family are pairwise disjoint. -/
  pairwise_disjoint_original : Pairwise fun j j' => Disjoint (I j) (I j')
  q : Fin m → ℕ
  pos : ∀ j, 0 < q j
  g : ∀ j, Fin (q j) → finiteCoordinateRenamingSubgroup ProductCoordinate
  I' : ∀ j, Fin (q j) → Finset ProductCoordinate
  /-- Each renaming sends the original coordinate partition to the corresponding copy's coordinate partition. -/
  move_coordinatePartition : ∀ j k, SamplePartition.move (g j k).1 (coordinatePartition (I j)) = coordinatePartition (I' j k)
  /-- Each renaming sends the original outside partition to the corresponding copy's outside partition. -/
  move_outsidePartition : ∀ j k, SamplePartition.move (g j k).1 (outsidePartition (I j)) = outsidePartition (I' j k)
  /-- The replicated supports are pairwise disjoint across the dependent family of copy indices. -/
  pairwise_disjoint_copies : Pairwise fun a b : Σ j, Fin (q j) => Disjoint (I' a.1 a.2) (I' b.1 b.2)

def DisjointFamilyReplication.pow {m : ℕ} (c : DisjointFamilyReplication m) (x : Fin m → PartitionFamily ProductCoordinate) : PartitionFamily ProductCoordinate :=
  PartitionFamily.listSum (List.ofFn fun j =>
    (PartitionFamily.listSum (List.ofFn fun k => (x j).move (c.g j k).1)).rescaleThresholds (1 / √(c.q j)))

end ArithmeticProofFramework
