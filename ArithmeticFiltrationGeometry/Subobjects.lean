import ArithmeticFiltrationGeometry.Filtrations

/-!
# Subobjects and relative dimension

An admissible system selects submodules of each finite coordinate power.
The relative dimension becomes a real lattice valuation in the finite case.
-/

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators

noncomputable section
namespace ArithmeticProofFramework

universe u

/-- The linear map on module-valued tuples obtained by multiplying by the given scalar matrix. -/
def matrixLinearMap {R : Type} [CommRing R] (W : Type u) [AddCommGroup W] [Module R W] {ι κ : Type} [Fintype ι]
    (t : Matrix κ ι R) : (ι → W) →ₗ[R] (κ → W) where
  toFun x k := ∑ i, t k i • x i
  map_add' x y := by ext k; simp [Finset.sum_add_distrib]
  map_smul' c x := by ext k; simp [Finset.smul_sum, smul_comm c]

/-- The submodule on sum coordinates whose two restrictions belong to the respective submodules. -/
def sumProductSubmodule {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W] {ι κ : Type}
    (A : Submodule R (ι → W)) (B : Submodule R (κ → W)) : Submodule R (ι ⊕ κ → W) :=
  A.comap (LinearMap.funLeft R W Sum.inl) ⊓ B.comap (LinearMap.funLeft R W Sum.inr)

section Calculus
variable {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W] {ι κ μ ι' κ' : Type}

/-- A coordinate of the matrix-linear map is the weighted sum from the corresponding matrix row. -/
theorem matrixLinearMap_apply_coordinate [Fintype ι] (t : Matrix κ ι R) (x : ι → W) (k : κ) : matrixLinearMap W t x k = ∑ i, t k i • x i := rfl

open Classical in
/-- The matrix that reads coordinate f k into output coordinate k. -/
def coordinateSelectionMatrix (R : Type) [CommRing R] (f : κ → ι) : Matrix κ ι R := fun k i => if i = f k then 1 else 0

/-- The linear map of a coordinate-selection matrix is precomposition with the coordinate map. -/
@[simp] theorem matrixLinearMap_coordinateSelection [Fintype ι] (f : κ → ι) : matrixLinearMap W (coordinateSelectionMatrix R f) = LinearMap.funLeft R W f := by
  refine LinearMap.ext fun x => funext fun k => ?_
  rw [matrixLinearMap_apply_coordinate, Finset.sum_eq_single (f k) (fun i _ h => by simp [coordinateSelectionMatrix, h]) (by simp)]
  simp [coordinateSelectionMatrix, LinearMap.funLeft_apply]

end Calculus

/-- A module with designated coordinate submodules closed under lattice operations and images and preimages of scalar matrices. -/
structure AdmissibleSubobjectModel (R : Type) [CommRing R] : Type (max 1 (u + 1)) where
  W : Type u
  /-- The additive commutative group structure on the carrier module. -/
  [addCommGroupCarrier : AddCommGroup W]
  [mod : Module R W]
  D : ∀ ι : Type, Set (Submodule R (ι → W))
  bot_mem : ∀ ι [Fintype ι], ⊥ ∈ D ι
  inf_mem : ∀ {ι} [Fintype ι] {A B}, A ∈ D ι → B ∈ D ι → A ⊓ B ∈ D ι
  sup_mem : ∀ {ι} [Fintype ι] {A B}, A ∈ D ι → B ∈ D ι → A ⊔ B ∈ D ι
  map_mem : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A}, A ∈ D ι → A.map (matrixLinearMap W t) ∈ D κ
  /-- The matrix preimage of a designated submodule is designated in the source coordinate space. -/
  comap_mem_admissibleSubmodules : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {B}, B ∈ D κ → B.comap (matrixLinearMap W t) ∈ D ι

attribute [instance] AdmissibleSubobjectModel.addCommGroupCarrier AdmissibleSubobjectModel.mod

namespace AdmissibleSubobjectModel
variable {R : Type} [CommRing R] (M : AdmissibleSubobjectModel.{u} R)

/-- The whole coordinate module belongs to the designated system of submodules. -/
theorem top_mem_admissibleSubmodules (ι : Type) [Fintype ι] : ⊤ ∈ M.D ι := by
  have h := M.comap_mem_admissibleSubmodules (ι := ι) (κ := ι) 0 (M.bot_mem ι)
  convert h using 1
  ext x; simp [matrixLinearMap, funext_iff]

/-- The product of two designated submodules belongs to the system on the sum of their index types. -/
theorem sumProduct_mem_admissibleSubmodules {ι κ : Type} [Fintype ι] [Fintype κ] {A B} (hA : A ∈ M.D ι) (hB : B ∈ M.D κ) :
    sumProductSubmodule A B ∈ M.D (ι ⊕ κ) := by
  simpa [sumProductSubmodule] using M.inf_mem (M.comap_mem_admissibleSubmodules (coordinateSelectionMatrix R Sum.inl) hA) (M.comap_mem_admissibleSubmodules (coordinateSelectionMatrix R Sum.inr) hB)

/-- A finite intersection of designated submodules is designated. -/
theorem iInf_mem_admissibleSubmodules {ι J : Type} [Fintype ι] [Finite J] {A : J → Submodule R (ι → M.W)} (h : ∀ j, A j ∈ M.D ι) :
    ⨅ j, A j ∈ M.D ι := by
  have := Fintype.ofFinite J
  rw [← Finset.inf_univ_eq_iInf]
  exact Finset.inf_induction (M.top_mem_admissibleSubmodules ι) (fun _ ha _ hb => M.inf_mem ha hb) fun j _ => h j

def Sub (ι : Type) : Type u := {A // A ∈ M.D ι}

variable {M} {ι κ : Type} [Fintype ι] [Fintype κ]

instance : Lattice (M.Sub ι) := Subtype.lattice (fun _ _ => M.sup_mem) (fun _ _ => M.inf_mem)

instance : BoundedOrder (M.Sub ι) where
  top := ⟨⊤, M.top_mem_admissibleSubmodules ι⟩
  le_top _ := (le_top : _ ≤ (⊤ : Submodule R (ι → M.W)))
  bot := ⟨⊥, M.bot_mem ι⟩
  bot_le _ := (bot_le : (⊥ : Submodule R (ι → M.W)) ≤ _)

def Sub.map (t : Matrix κ ι R) (A : M.Sub ι) : M.Sub κ := ⟨A.1.map (matrixLinearMap M.W t), M.map_mem t A.2⟩

/-- Takes the inverse image of a subobject under the linear map induced by a matrix. -/
def Sub.comapMatrix (t : Matrix κ ι R) (B : M.Sub κ) : M.Sub ι := ⟨B.1.comap (matrixLinearMap M.W t), M.comap_mem_admissibleSubmodules t B.2⟩

/-- Forms the product of two subobjects on the disjoint sum of their coordinate types. -/
def Sub.sumProduct (A : M.Sub ι) (B : M.Sub κ) : M.Sub (ι ⊕ κ) := ⟨ArithmeticProofFramework.sumProductSubmodule A.1 B.1, M.sumProduct_mem_admissibleSubmodules A.2 B.2⟩

/-- The intersection of the inverse images of designated slices belongs to the designated system on the product of the index types. -/
theorem productSlices_mem_admissibleSubmodules {J : Type} [Fintype J] (A : J → M.Sub ι) :
    (⨅ j, (A j).1.comap (LinearMap.funLeft R M.W fun i => (i, j))) ∈ M.D (ι × J) :=
  M.iInf_mem_admissibleSubmodules fun j => by simpa using M.comap_mem_admissibleSubmodules (coordinateSelectionMatrix R fun i => (i, j)) (A j).2

/-- The subobject whose slice at each second coordinate belongs to the subobject prescribed there. -/
def Sub.productSlices {J : Type} [Fintype J] (A : J → M.Sub ι) : M.Sub (ι × J) :=
  ⟨⨅ j, (A j).1.comap (LinearMap.funLeft R M.W fun i => (i, j)), productSlices_mem_admissibleSubmodules A⟩

/-- The submodule with each coordinate in a prescribed unit subobject belongs to the designated system. -/
theorem coordinatePower_mem_admissibleSubmodules (ι : Type) [Fintype ι] (U : M.Sub Unit) :
    (⨅ i : ι, U.1.comap (LinearMap.pi fun _ => LinearMap.proj i) : Submodule R (ι → M.W)) ∈ M.D ι :=
  M.iInf_mem_admissibleSubmodules fun i => by
    have h := M.comap_mem_admissibleSubmodules (coordinateSelectionMatrix R fun _ : Unit => i) U.2
    rw [matrixLinearMap_coordinateSelection] at h
    exact h

def Sub.pow (ι : Type) [Fintype ι] (U : M.Sub Unit) : M.Sub ι :=
  ⟨⨅ i : ι, U.1.comap (LinearMap.pi fun _ => LinearMap.proj i), coordinatePower_mem_admissibleSubmodules ι U⟩

/-- Maps a unit-indexed subobject to tuples obtained by multiplying its element by each coordinate of a scalar vector. -/
def Sub.imageAlongVector (v : ι → R) (U : M.Sub Unit) : M.Sub ι := U.map (Matrix.of fun i _ => v i)

structure Hom (M : AdmissibleSubobjectModel.{u} R) (N : AdmissibleSubobjectModel.{u} R) where
  app : ∀ (ι : Type) [Fintype ι], BoundedLatticeHom (M.Sub ι) (N.Sub ι)
  /-- A subobject model morphism commutes with the image under each scalar matrix. -/
  app_mapMatrix : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) A, app κ (A.map t) = (app ι A).map t
  /-- A subobject model morphism commutes with the preimage under each scalar matrix. -/
  app_comapMatrix : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) B, app ι (B.comapMatrix t) = (app κ B).comapMatrix t

end AdmissibleSubobjectModel
namespace AdmissibleSubobjectModel
variable {R : Type} [CommRing R] {M : AdmissibleSubobjectModel.{u} R}

/-- The least system containing the chosen unit subobjects and bottom and closed under meets, joins, matrix images and matrix preimages. -/
inductive GeneratedSubobject (𝒰 : Set (M.Sub Unit)) : ∀ (ι : Type) [Fintype ι], M.Sub ι → Prop
  | gen {U} : U ∈ 𝒰 → GeneratedSubobject 𝒰 Unit U
  | bot (ι) [Fintype ι] : GeneratedSubobject 𝒰 ι ⊥
  | inf {ι} [Fintype ι] {A B} : GeneratedSubobject 𝒰 ι A → GeneratedSubobject 𝒰 ι B → GeneratedSubobject 𝒰 ι (A ⊓ B)
  | sup {ι} [Fintype ι] {A B} : GeneratedSubobject 𝒰 ι A → GeneratedSubobject 𝒰 ι B → GeneratedSubobject 𝒰 ι (A ⊔ B)
  | map {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A} : GeneratedSubobject 𝒰 ι A → GeneratedSubobject 𝒰 κ (A.map t)
  | comap {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {B} : GeneratedSubobject 𝒰 κ B → GeneratedSubobject 𝒰 ι (B.comapMatrix t)

end AdmissibleSubobjectModel

/-- A group action on an admissible subobject model by lattice morphisms compatible with the matrix operations. -/
structure AdmissibleSubobjectModel.SubobjectModelAction {R : Type} [CommRing R] (G : Type) [Group G] (M : AdmissibleSubobjectModel.{u} R) where
  hom : G → M.Hom M
  one : ∀ ι [Fintype ι] A, (hom 1).app ι A = A
  mul : ∀ g h ι [Fintype ι] A, (hom (g * h)).app ι A = (hom g).app ι ((hom h).app ι A)

/-- An admissible subobject model with a possibly infinite relative dimension, additive on nested subobjects and compatible with matrix image and preimage. -/
structure RelativeDimensionModel (R : Type) [CommRing R] extends AdmissibleSubobjectModel.{u} R where
  rel : ∀ {ι : Type} [Fintype ι], toAdmissibleSubobjectModel.Sub ι → toAdmissibleSubobjectModel.Sub ι → ℝ≥0∞
  /-- The relative dimension of a subobject over a containing subobject is zero. -/
  relativeDimension_eq_zero_of_le : ∀ {ι} [Fintype ι] {A B : toAdmissibleSubobjectModel.Sub ι}, A ≤ B → rel A B = 0
  /-- The relative dimension equals that of the first subobject over its intersection with the second. -/
  relativeDimension_inf_right : ∀ {ι} [Fintype ι] (A B : toAdmissibleSubobjectModel.Sub ι), rel A (A ⊓ B) = rel A B
  rel_add : ∀ {ι} [Fintype ι] {A B C : toAdmissibleSubobjectModel.Sub ι}, C ≤ B → B ≤ A → rel A C = rel A B + rel B C
  rel_map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : toAdmissibleSubobjectModel.Sub ι) (B : toAdmissibleSubobjectModel.Sub κ),
    rel (A.map t ⊔ B) B = rel A (B.comapMatrix t)

/-- Monotone and antitone sequences with finite relative dimension displacement have a bound with relative dimension difference tending to zero. -/
structure RelativeDimensionModel.IsSequentiallyComplete {R : Type} [CommRing R] (M : RelativeDimensionModel.{u} R) : Prop where
  up : ∀ {ι} [Fintype ι] (A : ℕ → M.toAdmissibleSubobjectModel.Sub ι), Monotone A → (⨆ n, M.rel (A n) (A 0)) ≠ ∞ →
    ∃ B, (∀ n, M.rel (A n) B = 0) ∧ Tendsto (fun n => M.rel B (A n)) atTop (𝓝 0)
  down : ∀ {ι} [Fintype ι] (A : ℕ → M.toAdmissibleSubobjectModel.Sub ι), Antitone A → (⨆ n, M.rel (A 0) (A n)) ≠ ∞ →
    ∃ B, (∀ n, M.rel B (A n) = 0) ∧ Tendsto (fun n => M.rel (A n) B) atTop (𝓝 0)

/-- A sequentially complete relative dimension model in which zero relative dimension implies subobject inclusion. -/
structure CompleteStrictRelativeDimensionModel (R : Type) [CommRing R] extends RelativeDimensionModel.{u} R where
  strict : ∀ {ι} [Fintype ι] {A B : toAdmissibleSubobjectModel.Sub ι}, rel A B = 0 → A ≤ B
  complete : toRelativeDimensionModel.IsSequentiallyComplete

/-- A complete strict relative dimension model with finite dimension of top over bottom at the singleton index. -/
structure FiniteTotalDimensionModel (R : Type) [CommRing R] extends CompleteStrictRelativeDimensionModel.{u} R where
  fin : rel (⊤ : toAdmissibleSubobjectModel.Sub Unit) ⊥ ≠ ∞

namespace FiniteTotalDimensionModel
variable {R : Type} [CommRing R] (M : FiniteTotalDimensionModel.{u} R)

abbrev Sub (ι : Type) := M.toAdmissibleSubobjectModel.Sub ι

variable {M} {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The real dimension of a subobject is its relative dimension over bottom, converted to a real number. -/
def subobjectDimension (A : M.Sub ι) : ℝ := (M.rel A ⊥).toReal

/-- Every set of subobjects at a fixed index type has a least upper bound. -/
theorem exists_isLUB_subobjects (s : Set (M.Sub ι)) : ∃ b, IsLUB s b := by
  sorry

/-- Every set of subobjects at a fixed index type has a greatest lower bound. -/
theorem exists_isGLB_subobjects (s : Set (M.Sub ι)) : ∃ b, IsGLB s b := by
  sorry

/-- The dimensions of the join and the meet sum to the dimensions of the original two subobjects. -/
theorem dimension_sup_add_inf (A B : M.Sub ι) : subobjectDimension (A ⊔ B) + subobjectDimension (A ⊓ B) = subobjectDimension A + subobjectDimension B := by
  sorry

/-- Dimension is strictly monotone on comparable subobjects. -/
theorem strictMono_subobjectDimension : StrictMono (subobjectDimension : M.Sub ι → ℝ) := by
  sorry

/-- A comparison of subobjects is an equality if dimension cannot increase. -/
theorem subobject_eq_of_le_of_dimension_ge {A B : M.Sub ι} (h : A ≤ B)
    (h' : subobjectDimension B ≤ subobjectDimension A) : A = B :=
  h.eq_or_lt.resolve_right fun hlt => (strictMono_subobjectDimension hlt).not_ge h'

/-- A monotone sequence whose dimensions are bounded above has an upper bound with dimension equal to the limit of the sequence of dimensions. -/
theorem exists_upper_bound_with_dimension_limit (a : ℕ → M.Sub ι) (h : Monotone a) (_ : BddAbove (Set.range fun n => subobjectDimension (a n))) :
    ∃ b, (∀ n, a n ≤ b) ∧ Tendsto (fun n => subobjectDimension (a n)) atTop (𝓝 (subobjectDimension b)) := by
  sorry

/-- An antitone sequence whose dimensions are bounded below has a lower bound with dimension equal to the limit of the sequence of dimensions. -/
theorem exists_lower_bound_with_dimension_limit (a : ℕ → M.Sub ι) (h : Antitone a) (_ : BddBelow (Set.range fun n => subobjectDimension (a n))) :
    ∃ b, (∀ n, b ≤ a n) ∧ Tendsto (fun n => subobjectDimension (a n)) atTop (𝓝 (subobjectDimension b)) := by
  sorry

/-- The bottom subobject has dimension zero. -/
theorem dimension_bot : subobjectDimension (⊥ : M.Sub ι) = 0 := by rw [subobjectDimension, M.relativeDimension_eq_zero_of_le le_rfl]; rfl

instance : NormalizedCompleteValuedLattice (M.Sub ι) where
  __ := (inferInstance : Lattice (M.toAdmissibleSubobjectModel.Sub ι))
  __ := (inferInstance : BoundedOrder (M.toAdmissibleSubobjectModel.Sub ι))
  sSup s := (exists_isLUB_subobjects s).choose
  sInf s := (exists_isGLB_subobjects s).choose
  isLUB_sSup s := (exists_isLUB_subobjects s).choose_spec
  isGLB_sInf s := (exists_isGLB_subobjects s).choose_spec
  val := subobjectDimension
  val_sup_add_val_inf := dimension_sup_add_inf
  strict := strictMono_subobjectDimension
  up := exists_upper_bound_with_dimension_limit
  down := exists_lower_bound_with_dimension_limit
  val_bot := dimension_bot

/-- The dimension of the top subobject at the singleton index type. -/
def unitDimension (M : FiniteTotalDimensionModel.{u} R) : ℝ := subobjectDimension (⊤ : M.Sub Unit)

/-- The dimension of the top subobject is the index cardinality times the dimension at Unit. -/
theorem dimension_top : subobjectDimension (⊤ : M.Sub ι) = Fintype.card ι * M.unitDimension := by
  sorry

/-- The dimension of a subobject is the sum of the dimension of its matrix image and the dimension of its intersection with the matrix kernel. -/
theorem dimension_eq_map_add_inf_kernel (t : Matrix κ ι R) (A : M.Sub ι) : subobjectDimension A = subobjectDimension (A.map t) + subobjectDimension (A ⊓ AdmissibleSubobjectModel.Sub.comapMatrix t ⊥) := by
  sorry

/-- Dimension is additive under the direct sum of subobjects. -/
theorem dimension_directSum (A : M.Sub ι) (B : M.Sub κ) : subobjectDimension (A.sumProduct B : M.Sub (ι ⊕ κ)) = subobjectDimension A + subobjectDimension B := by
  sorry

abbrev F (M : FiniteTotalDimensionModel.{u} R) := LatticeFiltration (M.Sub Unit)

/-- Map a unit filtration stepwise along a homomorphism that preserves dimensions of unit subobjects. -/
def mapUnitFiltration {M N : FiniteTotalDimensionModel.{u} R} (φ : M.toAdmissibleSubobjectModel.Hom N.toAdmissibleSubobjectModel) (h : ∀ A : M.Sub Unit, subobjectDimension (M := N) (φ.app Unit A) = subobjectDimension A)
    (x : M.F) : N.F :=
  LatticeFiltration.mapStepsPreservingValue (⟨φ.app Unit, OrderHomClass.mono (φ.app Unit)⟩ : M.Sub Unit →o N.Sub Unit) h (φ.app Unit).map_top' x

end FiniteTotalDimensionModel

/-- Casts every entry of an integer matrix into the chosen commutative ring. -/
abbrev castIntegerMatrix (R : Type) [CommRing R] {ι κ : Type} (t : Matrix κ ι ℤ) : Matrix κ ι R := t.map (↑)

namespace BinaryForms
variable {K : Type} [Field K] {M : FiniteTotalDimensionModel.{0} K}

open Classical in
/-- The product of one-coordinate subobjects, specified as the intersection of their coordinate inverse images. -/
def coordinateProductSubobject {J : Type} [Fintype J] (A : J → M.Sub Unit) : M.Sub J :=
  ⨅ j, (A j).comapMatrix fun (_ : Unit) i => if i = j then 1 else 0

end BinaryForms

end ArithmeticProofFramework
