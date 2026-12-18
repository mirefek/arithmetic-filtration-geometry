import ArithmeticFiltrationGeometry.Subobjects

/-!
# Prime-local geometry

A real shift acts on a sublattice around a reference object. The completed
integer model extends these shifts. A lift sends a finite-step filtration
to the least upper bound of its embedded steps shifted by the negative threshold.
-/

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators

noncomputable section
namespace ArithmeticProofFramework

universe u

open MetricSpaceWithScaling CompleteCAT0Space

/-- A lattice element below its nonnegative shifts and with integrable relative dimension tails in both directions from the reference. -/
@[ext] structure ShiftedLatticePoint (L : Type*) [Lattice L] [ShiftedValuedLattice L] where
  pt : L
  chain : ∀ s, 0 ≤ s → pt ≤ ShiftedValuedLattice.shift s pt
  /-- The relative value of the point over a positively shifted reference has an integrable tail. -/
  integrable_relativeValue_to_shiftedBase : IntegrableOn (fun r => SequentiallyCompleteValuedLattice.rel pt (ShiftedValuedLattice.shift r ShiftedValuedLattice.base)) (Set.Ioi 0)
  /-- The relative value of the reference over the positively shifted point has an integrable tail. -/
  integrable_relativeValue_from_base : IntegrableOn (fun r => SequentiallyCompleteValuedLattice.rel ShiftedValuedLattice.base (ShiftedValuedLattice.shift r pt)) (Set.Ioi 0)

namespace ShiftedLatticePoint
variable {L : Type*} [Lattice L] [ShiftedValuedLattice L]

/-- The relative lattice value of the first point over the second point shifted by the supplied level. -/
def shiftedRelativeValue (F G : ShiftedLatticePoint L) (r : ℝ) : ℝ := SequentiallyCompleteValuedLattice.rel F.pt (ShiftedValuedLattice.shift r G.pt)

/-- The square root of twice the integral of the sum of the two shifted relative values over positive levels. -/
def shiftedLatticePointDistance (F G : ShiftedLatticePoint L) : ℝ := √(2 * ∫ r in Set.Ioi (0:ℝ), (shiftedRelativeValue F G r + shiftedRelativeValue G F r))

/-- The relative value from the reference to its positive shifts is zero and hence integrable. -/
theorem integrable_relativeValue_base_shiftedBase : IntegrableOn
    (fun r => SequentiallyCompleteValuedLattice.rel (ShiftedValuedLattice.base : L) (ShiftedValuedLattice.shift r ShiftedValuedLattice.base)) (Set.Ioi 0) := by
  sorry

def o : ShiftedLatticePoint L := ⟨ShiftedValuedLattice.base, ShiftedValuedLattice.base_le_shift_of_nonneg, integrable_relativeValue_base_shiftedBase, integrable_relativeValue_base_shiftedBase⟩

/-- The shifted lattice point distance of a point to itself is zero. -/
theorem shiftedLatticePointDistance_self (F : ShiftedLatticePoint L) : shiftedLatticePointDistance F F = 0 := by
  sorry

/-- The shifted lattice point distance is symmetric. -/
theorem shiftedLatticePointDistance_comm (F G : ShiftedLatticePoint L) : shiftedLatticePointDistance F G = shiftedLatticePointDistance G F := by simp only [shiftedLatticePointDistance, add_comm]

/-- The shifted lattice point distance satisfies the triangle inequality. -/
theorem shiftedLatticePointDistance_triangle (F G H : ShiftedLatticePoint L) : shiftedLatticePointDistance F H ≤ shiftedLatticePointDistance F G + shiftedLatticePointDistance G H := by
  sorry

/-- Zero shifted lattice distance implies equality of the two points. -/
theorem eq_of_shiftedLatticePointDistance_eq_zero {F G : ShiftedLatticePoint L} (h : shiftedLatticePointDistance F G = 0) : F = G := by
  sorry

instance : MetricSpace (ShiftedLatticePoint L) where
  dist := shiftedLatticePointDistance
  dist_self := shiftedLatticePointDistance_self
  dist_comm := shiftedLatticePointDistance_comm
  dist_triangle := shiftedLatticePointDistance_triangle
  eq_of_dist_eq_zero := eq_of_shiftedLatticePointDistance_eq_zero

instance : CompleteCAT0Space (ShiftedLatticePoint L) := by
  sorry

end ShiftedLatticePoint

/-- A complete relative dimension model with designated sublattices of finite relative dimension around a reference subobject and a real translation action. -/
structure ShiftedSublatticeDimensionModel (R : Type) [CommRing R] extends CompleteStrictRelativeDimensionModel.{u} R where
  o : toAdmissibleSubobjectModel.Sub Unit
  L : ∀ (ι : Type) [Fintype ι], Sublattice (toAdmissibleSubobjectModel.Sub ι)
  /-- The coordinate power of the unit reference subobject belongs to the designated sublattice. -/
  referencePower_mem : ∀ ι [Fintype ι], o.pow ι ∈ L ι
  fin : ∀ {ι} [Fintype ι], ∀ A ∈ L ι, rel A (o.pow ι) ≠ ∞ ∧ rel (o.pow ι) A ≠ ∞
  /-- Intersection with a matrix preimage preserves membership in the designated sublattice. -/
  inf_comap_mem_shiftSublattice : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R), ∀ A ∈ L ι, ∀ B ∈ L κ, A ⊓ B.comapMatrix t ∈ L ι
  /-- Joining a matrix image with another designated lattice subobject remains in the designated sublattice. -/
  map_sup_mem_shiftSublattice : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R), ∀ A ∈ L ι, ∀ B ∈ L κ, A.map t ⊔ B ∈ L κ
  map_mem' : ∀ {ι κ} [Fintype ι] [Fintype κ] [DecidableEq κ] (t : Matrix κ ι R) (s : Matrix ι κ R), t * s = 1 →
    (∀ A ∈ L ι, A.map t ∈ L κ) ∧ ∀ A ∈ L ι, A.comapMatrix s ∈ L κ
  /-- The product of designated lattice subobjects belongs to the designated sublattice on the sum of their coordinate types. -/
  sumProduct_mem_shiftSublattice : ∀ {ι κ} [Fintype ι] [Fintype κ], ∀ A ∈ L ι, ∀ B ∈ L κ, A.sumProduct B ∈ L (ι ⊕ κ)
  closed : ∀ {ι} [Fintype ι] (A : ℕ → toAdmissibleSubobjectModel.Sub ι) (B), (∀ n, A n ∈ L ι) →
    Tendsto (fun n => rel (A n) B + rel B (A n)) atTop (𝓝 0) → B ∈ L ι
  shift : ℝ → ∀ (ι : Type) [Fintype ι], L ι ≃o L ι
  shift_add : ∀ s t ι [Fintype ι] A, shift (s + t) ι A = shift s ι (shift t ι A)
  /-- Shifting both lattice subobjects by the same real parameter preserves their relative dimension. -/
  relativeDimension_shift_shift : ∀ s ι [Fintype ι] (A B : L ι), rel (shift s ι A).1 (shift s ι B).1 = rel A.1 B.1
  /-- A nonnegative shift enlarges the reference power by relative dimension equal to the shift times the number of coordinates. -/
  shift_referencePower_of_nonneg : ∀ s ι [Fintype ι], 0 ≤ s → o.pow ι ≤ (shift s ι ⟨_, referencePower_mem ι⟩).1 ∧
    rel (shift s ι ⟨_, referencePower_mem ι⟩).1 (o.pow ι) = ENNReal.ofReal (s * Fintype.card ι)
  /-- Shifting a join of a matrix image and another designated subobject agrees with shifting both subobjects before applying the join and image operations. -/
  shift_map_sup : ∀ s {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : L ι) (B : L κ),
    (shift s κ ⟨_, map_sup_mem_shiftSublattice t A.1 A.2 B.1 B.2⟩).1 = (shift s ι A).1.map t ⊔ (shift s κ B).1
  /-- Shifting a meet with a matrix preimage agrees with shifting both subobjects before forming the preimage and meet. -/
  shift_inf_comap : ∀ s {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : L ι) (B : L κ),
    (shift s ι ⟨_, inf_comap_mem_shiftSublattice t A.1 A.2 B.1 B.2⟩).1 = (shift s ι A).1 ⊓ (shift s κ B).1.comapMatrix t
  /-- Under the stated right-inverse condition, shifts commute with the matrix image and the paired preimage on designated lattice subobjects. -/
  shift_map_and_comap_of_rightInverse : ∀ r {ι κ} [Fintype ι] [Fintype κ] [DecidableEq κ] (t : Matrix κ ι R) (s : Matrix ι κ R)
    (h : t * s = 1) (A : L ι), (shift r κ ⟨_, (map_mem' t s h).1 A.1 A.2⟩).1 = (shift r ι A).1.map t ∧
      (shift r κ ⟨_, (map_mem' t s h).2 A.1 A.2⟩).1 = (shift r ι A).1.comapMatrix s
  /-- Shifting a product on disjoint coordinates agrees with taking the product of the shifted factors. -/
  shift_sumProduct : ∀ r {ι κ} [Fintype ι] [Fintype κ] (A : L ι) (B : L κ),
    (shift r (ι ⊕ κ) ⟨_, sumProduct_mem_shiftSublattice A.1 A.2 B.1 B.2⟩).1 = (shift r ι A).1.sumProduct (shift r κ B).1

namespace ShiftedSublatticeDimensionModel
variable {R : Type} [CommRing R] (N : ShiftedSublatticeDimensionModel.{u} R) (ι : Type) [Fintype ι]

/-- The signed real difference of the two relative dimensions between a subobject and the reference power. -/
def relativeDimensionToReference {ι : Type} [Fintype ι] (A : N.toAdmissibleSubobjectModel.Sub ι) : ℝ :=
  (N.rel A (N.o.pow ι)).toReal - (N.rel (N.o.pow ι) A).toReal

variable {N ι} in
/-- Reference dimension satisfies the lattice valuation identity for joins and meets of designated subobjects. -/
theorem relativeDimensionToReference_sup_add_inf (A B : N.L ι) : N.relativeDimensionToReference (A ⊔ B).1 + N.relativeDimensionToReference (A ⊓ B).1 = N.relativeDimensionToReference A.1 + N.relativeDimensionToReference B.1 := by
  sorry

/-- Reference dimension is strictly increasing on the designated sublattice. -/
theorem strictMono_relativeDimensionToReference : StrictMono fun A : N.L ι => N.relativeDimensionToReference A.1 := by
  sorry

/-- A monotone sequence of lattice subobjects with bounded reference dimension has a common upper bound whose reference dimension is the sequence limit. -/
theorem exists_monotone_upperBound_and_tendsto_referenceDimension (a : ℕ → N.L ι) (h : Monotone a) (hb : BddAbove (Set.range fun n => N.relativeDimensionToReference (a n).1)) :
    ∃ b : N.L ι, (∀ n, a n ≤ b) ∧ Tendsto (fun n => N.relativeDimensionToReference (a n).1) atTop (𝓝 (N.relativeDimensionToReference b.1)) := by
  sorry

/-- An antitone sequence whose reference dimensions are bounded below has a common lower bound with the limiting reference dimension. -/
theorem exists_antitone_lowerBound_and_tendsto_referenceDimension (a : ℕ → N.L ι) (h : Antitone a) (hb : BddBelow (Set.range fun n => N.relativeDimensionToReference (a n).1)) :
    ∃ b : N.L ι, (∀ n, b ≤ a n) ∧ Tendsto (fun n => N.relativeDimensionToReference (a n).1) atTop (𝓝 (N.relativeDimensionToReference b.1)) := by
  sorry

/-- Shifting by any real parameter adds the parameter multiplied by the number of coordinates to the reference dimension. -/
theorem relativeDimensionToReference_shift (s : ℝ) (A : N.L ι) : N.relativeDimensionToReference (N.shift s ι A).1 = N.relativeDimensionToReference A.1 + s * Fintype.card ι := by
  sorry

/-- The reference power has dimension zero relative to itself. -/
theorem relativeDimensionToReference_referencePower : N.relativeDimensionToReference (N.o.pow ι) = 0 := sub_self _

instance : ShiftedValuedLattice (N.L ι) where
  val A := N.relativeDimensionToReference A.1
  val_sup_add_val_inf := relativeDimensionToReference_sup_add_inf
  strict := N.strictMono_relativeDimensionToReference ι
  up := N.exists_monotone_upperBound_and_tendsto_referenceDimension ι
  down := N.exists_antitone_lowerBound_and_tendsto_referenceDimension ι
  rank := Fintype.card ι
  shift s := N.shift s ι
  shift_add s t := N.shift_add s t ι
  val_shift := N.relativeDimensionToReference_shift ι
  base := ⟨_, N.referencePower_mem ι⟩
  val_base := N.relativeDimensionToReference_referencePower ι
  base_le_shift_of_nonneg s hs := (N.shift_referencePower_of_nonneg s ι hs).1

abbrev X := ShiftedLatticePoint (N.L Unit)

end ShiftedSublatticeDimensionModel

/-- An integer shifted subobject model with a larger lattice of admissible subobjects, an extended shift action, and a completeness axiom for compatible reference truncations. -/
structure CompletedIntegerShiftedSubobjectModel extends ShiftedSublatticeDimensionModel.{0} ℤ where
  C : ∀ (ι : Type) [Fintype ι], Sublattice (toAdmissibleSubobjectModel.Sub ι)
  /-- The original designated shift sublattice is contained in the completed sublattice. -/
  shiftSublattice_le_completedSublattice : ∀ ι [Fintype ι], L ι ≤ C ι
  bot_mem' : ∀ ι [Fintype ι], ⊥ ∈ C ι
  /-- The completed sublattice is closed under matrix images. -/
  map_mem_completedSublattice : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ C ι, S.map t ∈ C κ
  /-- The completed sublattice is closed under intersection with a matrix preimage from another completed sublattice. -/
  inf_comap_mem_completedSublattice : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ C ι, ∀ T ∈ C κ, S ⊓ T.comapMatrix t ∈ C ι
  /-- The completed sublattice is closed under products on disjoint coordinates. -/
  sumProduct_mem_completedSublattice : ∀ {ι κ} [Fintype ι] [Fintype κ], ∀ S ∈ C ι, ∀ T ∈ C κ, S.sumProduct T ∈ C (ι ⊕ κ)
  /-- The real-indexed shift on ambient subobjects used by the completed sublattice. -/
  shiftCompletedSubobject : ℝ → ∀ {ι : Type} [Fintype ι], toAdmissibleSubobjectModel.Sub ι → toAdmissibleSubobjectModel.Sub ι
  /-- The extended shift preserves membership in the completed sublattice. -/
  shiftCompletedSubobject_mem : ∀ t {ι} [Fintype ι], ∀ S ∈ C ι, shiftCompletedSubobject t S ∈ C ι
  /-- On the original sublattice the extended shift acts by the original shift with the negative parameter. -/
  shiftCompletedSubobject_eq_shift_neg : ∀ t {ι} [Fintype ι] (A : L ι), shiftCompletedSubobject t A.1 = (shift (-t) ι A).1
  /-- A nonnegative extended shift gives a subobject contained in the original completed subobject. -/
  shiftCompletedSubobject_le_of_nonneg : ∀ t, 0 ≤ t → ∀ {ι} [Fintype ι], ∀ S ∈ C ι, shiftCompletedSubobject t S ≤ S
  /-- Joining a shifted subobject with a shifted reference power agrees with shifting the corresponding join with the adjusted reference parameter. -/
  shiftCompletedSubobject_sup_shiftReference : ∀ t φ {ι} [Fintype ι], ∀ S ∈ C ι, shiftCompletedSubobject t S ⊔ shiftCompletedSubobject φ (o.pow ι) = shiftCompletedSubobject t (S ⊔ shiftCompletedSubobject (φ - t) (o.pow ι))
  /-- Joining a completed subobject with a shifted reference power lands in the original designated shift sublattice. -/
  sup_shiftReference_mem_shiftSublattice : ∀ φ {ι} [Fintype ι], ∀ S ∈ C ι, S ⊔ shiftCompletedSubobject φ (o.pow ι) ∈ L ι
  /-- The relative dimension on completed subobjects is the supremum of the relative dimensions after adjoining the shifted reference powers. -/
  relativeDimension_eq_iSup_referenceTruncations : ∀ {ι} [Fintype ι], ∀ S ∈ C ι, ∀ T ∈ C ι,
    rel S T = ⨆ φ : ℕ, rel (S ⊔ T ⊔ shiftCompletedSubobject φ (o.pow ι)) (T ⊔ shiftCompletedSubobject φ (o.pow ι))
  limit : ∀ {ι} [Fintype ι] (S : ℕ → toAdmissibleSubobjectModel.Sub ι), (∀ n, S n ∈ L ι) →
    (∀ n, S n = S (n + 1) ⊔ shiftCompletedSubobject n (o.pow ι)) → ∃ T ∈ C ι, ∀ n : ℕ, T ⊔ shiftCompletedSubobject n (o.pow ι) = S n
  tails : ∀ {ι} [Fintype ι], ∀ A ∈ L ι, Tendsto (fun φ : ℝ =>
    rel A (shiftCompletedSubobject (-φ) (o.pow ι)) + rel (shiftCompletedSubobject φ (o.pow ι)) A) atTop (𝓝 0)

namespace CompletedIntegerShiftedSubobjectModel
variable (T : CompletedIntegerShiftedSubobjectModel) {ι κ : Type} [Fintype ι] [Fintype κ]

abbrev Sub (ι : Type) := T.toAdmissibleSubobjectModel.Sub ι

abbrev X := T.toShiftedSublatticeDimensionModel.X

/-- A completed subobject inside the reference power whose positive shifts are obtained by intersecting with the corresponding shifted reference powers. -/
def IsShiftSaturatedIntegralSubobject (S : T.toAdmissibleSubobjectModel.Sub ι) : Prop :=
  S ∈ T.C ι ∧ S ≤ T.o.pow ι ∧ ∀ t, 0 ≤ t → S ⊓ T.shiftCompletedSubobject t (T.o.pow ι) = T.shiftCompletedSubobject t S

/-- The relative dimension of the subobject above the reference power shifted by one, taken as a real number. -/
def normalizedCompletedSubobjectRank (S : T.toAdmissibleSubobjectModel.Sub ι) : ℝ := (T.rel S (T.shiftCompletedSubobject 1 (T.o.pow ι))).toReal

/-- Multiplication by every nonzero integer agrees with the extended shift indexed by its p-adic valuation. -/
def HasPadicScalarShift (ℓ : ℕ) : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι], ∀ S ∈ T.C ι, ∀ q : ℤ, q ≠ 0 →
  AdmissibleSubobjectModel.Sub.map (q • (1 : Matrix ι ι ℤ)) S = T.shiftCompletedSubobject (padicValInt ℓ q) S

/-- A group action on the completed subobjects preserving relative dimension, the reference powers, matrix operations, products, and shifts. -/
structure CompletedSubobjectModelAction (T : CompletedIntegerShiftedSubobjectModel) (Γ : Type) [Group Γ] where
  app : Γ → ∀ {ι : Type} [Fintype ι], T.Sub ι → T.Sub ι
  mem : ∀ g {ι} [Fintype ι], ∀ S ∈ T.C ι, app g S ∈ T.C ι
  one : ∀ {ι} [Fintype ι], ∀ S ∈ T.C ι, app 1 S = S
  mul : ∀ g h {ι} [Fintype ι], ∀ S ∈ T.C ι, app (g * h) S = app g (app h S)
  rel : ∀ g {ι} [Fintype ι], ∀ S ∈ T.C ι, ∀ S' ∈ T.C ι, T.rel (app g S) (app g S') = T.rel S S'
  o : ∀ g ι [Fintype ι], app g (T.o.pow ι) = T.o.pow ι
  sup : ∀ g {ι} [Fintype ι], ∀ S ∈ T.C ι, ∀ S' ∈ T.C ι, app g (S ⊔ S') = app g S ⊔ app g S'
  map : ∀ g {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ T.C ι, app g (S.map t) = (app g S).map t
  /-- The action commutes with the intersection of one completed subobject and a matrix preimage of another. -/
  app_inf_comapMatrix : ∀ g {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ T.C ι, ∀ B ∈ T.C κ,
    app g (S ⊓ B.comapMatrix t) = app g S ⊓ (app g B).comapMatrix t
  /-- The action commutes with products of completed subobjects on disjoint coordinates. -/
  app_sumProduct : ∀ g {ι κ} [Fintype ι] [Fintype κ], ∀ S ∈ T.C ι, ∀ B ∈ T.C κ,
    app g (S.sumProduct B) = (app g S).sumProduct (app g B)
  /-- The action commutes with the extended shift on completed subobjects. -/
  app_shiftCompletedSubobject : ∀ g t {ι} [Fintype ι], ∀ S ∈ T.C ι, app g (T.shiftCompletedSubobject t S) = T.shiftCompletedSubobject t (app g S)

namespace CompletedSubobjectModelAction

variable {T : CompletedIntegerShiftedSubobjectModel} {Γ : Type} [Group Γ] (a : T.CompletedSubobjectModelAction Γ) {ι κ : Type} [Fintype ι] [Fintype κ]
  {S S' : T.Sub ι}

/-- The action carries the original shift sublattice into itself. -/
theorem app_mem_shiftSublattice (g : Γ) (hS : S ∈ T.L ι) : a.app g S ∈ T.L ι := by
  sorry

/-- The dimension relative to the reference is invariant under the group action on the original designated lattice. -/
theorem relativeDimensionToReference_app (g : Γ) (hS : S ∈ T.L ι) : T.toShiftedSublatticeDimensionModel.relativeDimensionToReference (a.app g S) = T.toShiftedSublatticeDimensionModel.relativeDimensionToReference S := by
  sorry

/-- The action of a group element on the original designated unit sublattice. -/
def actOnUnitShiftSublattice (g : Γ) (A : T.L Unit) : T.L Unit := ⟨a.app g A.1, a.app_mem_shiftSublattice g A.2⟩

/-- The original unit sublattice's reference element is fixed by the group action. -/
theorem actOnUnitShiftSublattice_base (g : Γ) : a.actOnUnitShiftSublattice g ShiftedValuedLattice.base = ShiftedValuedLattice.base := Subtype.ext (a.o g Unit)

/-- The action sends a metric lattice point's underlying element to one contained in each of its nonnegative shifts. -/
theorem actOnUnitShiftSublattice_le_nonneg_shift (g : Γ) (n : T.X) (s : ℝ) (hs : 0 ≤ s) :
    a.actOnUnitShiftSublattice g n.pt ≤ ShiftedValuedLattice.shift s (a.actOnUnitShiftSublattice g n.pt) := by
  sorry

/-- The relative dimension from an acted-on metric lattice point to the shifted reference has integrable positive-shift tail. -/
theorem integrable_relativeDimension_actOnUnitLattice_shiftBase (g : Γ) (n : T.X) : IntegrableOn
    (fun r => SequentiallyCompleteValuedLattice.rel (a.actOnUnitShiftSublattice g n.pt) (ShiftedValuedLattice.shift r ShiftedValuedLattice.base)) (Set.Ioi 0) := by
  sorry

/-- The relative dimension from the reference to the shift of an acted-on metric lattice point has integrable positive-shift tail. -/
theorem integrable_relativeDimension_base_shiftActOnUnitLattice (g : Γ) (n : T.X) : IntegrableOn
    (fun r => SequentiallyCompleteValuedLattice.rel ShiftedValuedLattice.base (ShiftedValuedLattice.shift r (a.actOnUnitShiftSublattice g n.pt))) (Set.Ioi 0) := by
  sorry

/-- Acts on a metric lattice point using the group action on its underlying unit subobject. -/
def actOnShiftedLatticePoint (g : Γ) (n : T.X) : T.X := ⟨a.actOnUnitShiftSublattice g n.pt, a.actOnUnitShiftSublattice_le_nonneg_shift g n, a.integrable_relativeDimension_actOnUnitLattice_shiftBase g n, a.integrable_relativeDimension_base_shiftActOnUnitLattice g n⟩

/-- The identity group element fixes every metric lattice point. -/
theorem actOnShiftedLatticePoint_one (n : T.X) : a.actOnShiftedLatticePoint 1 n = n := ShiftedLatticePoint.ext (Subtype.ext (a.one _ (T.shiftSublattice_le_completedSublattice _ n.pt.2)))

/-- The action of a group product on metric lattice points is the corresponding composition. -/
theorem actOnShiftedLatticePoint_mul (g h : Γ) (n : T.X) : a.actOnShiftedLatticePoint (g * h) n = a.actOnShiftedLatticePoint g (a.actOnShiftedLatticePoint h n) :=
  ShiftedLatticePoint.ext (Subtype.ext (a.mul g h _ (T.shiftSublattice_le_completedSublattice _ n.pt.2)))

/-- Every group element fixes the origin in the metric lattice. -/
theorem actOnShiftedLatticePoint_origin (g : Γ) : a.actOnShiftedLatticePoint g ShiftedLatticePoint.o = ShiftedLatticePoint.o := ShiftedLatticePoint.ext (a.actOnUnitShiftSublattice_base g)

set_option warn.classDefReducibility false in
/-- Packages the action on the metric lattice points as a multiplicative group action. -/
def shiftedLatticePointMulAction : MulAction Γ T.X where
  smul := a.actOnShiftedLatticePoint
  one_smul := a.actOnShiftedLatticePoint_one
  mul_smul := a.actOnShiftedLatticePoint_mul

end CompletedSubobjectModelAction

end CompletedIntegerShiftedSubobjectModel

/-- A ranked embedding into completed unit subobjects and its continuous extension from filtrations to a closed geodesically convex set in the shifted lattice. -/
structure FiltrationLiftToShiftedLattice (𝔏 : Type) [NormalizedCompleteValuedLattice 𝔏] where
  /-- The completed integer subobject model in which the lifted filtration is realized. -/
  completedModel : CompletedIntegerShiftedSubobjectModel
  /-- The source lattice has top value one. -/
  topValue_eq_one : topValue 𝔏 = 1
  /-- The monotone map from source lattice elements to completed unit subobjects. -/
  toCompletedUnitSubobject : 𝔏 →o completedModel.toAdmissibleSubobjectModel.Sub Unit
  /-- Each mapped unit subobject is shift-saturated and integral. -/
  isShiftSaturatedIntegral : ∀ S, completedModel.IsShiftSaturatedIntegralSubobject (toCompletedUnitSubobject S)
  /-- The rank of a mapped unit subobject equals the source lattice value. -/
  normalizedRank_eq_value : ∀ S, completedModel.normalizedCompletedSubobjectRank (toCompletedUnitSubobject S) = val S
  /-- The set of shifted lattice points containing the image of the filtration lift. -/
  convexTarget : Set completedModel.toShiftedSublatticeDimensionModel.X
  /-- The target of the lift is nonempty, closed and geodesically convex. -/
  isNonemptyClosedGeodesicallyConvex_target : IsNonemptyClosedGeodesicallyConvex convexTarget
  /-- The map sending a filtration to its point in the shifted lattice of the completed model. -/
  liftFiltration : LatticeFiltration 𝔏 → completedModel.toShiftedSublatticeDimensionModel.X
  /-- Every lifted filtration belongs to the convex target. -/
  liftFiltration_mem_target : ∀ y, liftFiltration y ∈ convexTarget
  /-- The lifted point depends continuously on the filtration. -/
  continuous_liftFiltration : Continuous liftFiltration
  /-- For finite-step filtrations the lifted subobject is the least upper bound of all embedded steps shifted by the negative threshold. -/
  isLUB_shiftedSteps_of_finite_range : ∀ y : LatticeFiltration 𝔏, (Set.range y.step).Finite →
    IsLUB (Set.range fun β : ℝ => completedModel.shiftCompletedSubobject (-β) (toCompletedUnitSubobject (y.step β))) (liftFiltration y).pt.1

namespace FiltrationLiftToShiftedLattice
variable {𝔏 : Type} [NormalizedCompleteValuedLattice 𝔏] (v : FiltrationLiftToShiftedLattice 𝔏)

/-- The signed relative dimension of the subobject underlying a shifted lattice point over the reference. -/
def relativeDimensionToReference (n : v.completedModel.toShiftedSublatticeDimensionModel.X) : ℝ := v.completedModel.toShiftedSublatticeDimensionModel.relativeDimensionToReference n.pt.1

/-- The shifted lattice point obtained by lifting the filtration with thresholds centered by its mean. -/
def liftCenteredFiltration (y : LatticeFiltration 𝔏) : v.completedModel.toShiftedSublatticeDimensionModel.X := v.liftFiltration y.centerFiltration

/-- The asymptotic pairing with the ray obtained by lifting all nonnegative multiples of the centered filtration. -/
def centeredFiltrationRayPairing (y : LatticeFiltration 𝔏) (n : v.completedModel.toShiftedSublatticeDimensionModel.X) : ℝ := asymptoticRayPairing (fun ξ : ℝ≥0 => v.liftCenteredFiltration (ξ • y)) n

/-- The lift of filtrations to shifted lattice points is one-Lipschitz. -/
theorem lipschitzWith_liftFiltration : LipschitzWith 1 v.liftFiltration := by
  sorry

/-- The signed dimension of the lifted filtration point relative to the reference equals the filtration mean. -/
theorem relativeDimensionToReference_liftFiltration_eq_mean (y : LatticeFiltration 𝔏) : v.relativeDimensionToReference (v.liftFiltration y) = y.filtrationMean := by
  sorry

end FiltrationLiftToShiftedLattice

end ArithmeticProofFramework
