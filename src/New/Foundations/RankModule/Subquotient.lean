import New.Foundations.RankModule.Filtration

/-! Selected declarations from abc-lean, with longer proofs omitted. -/

open MetricLattice
noncomputable section
namespace ValuedModule
variable {R S ι κ : Type} [CommRing R] [CommRing S] {N : ValuedModule R}
  [Fintype ι] [Fintype κ]
variable (N) in
/-- A family of subspaces of the powers `W ^ ι` that is closed for the distance of subspaces, is
stable under relative images `t A + B` and relative preimages `A ∩ t⁻¹ B`, and has a least member
`⊥` and a greatest member `⊤` in each power. It imitates the family of the submodules of the powers
of a module of length `n`; an example is the family of the lattices between `(ϖ ^ n o) ^ ι` and
`o ^ ι` over a discrete valuation ring `o` with uniformiser `ϖ`. -/
structure Subquotient (n : ℕ) where
  /-- The set of the members in each power `W ^ ι`. -/
  carrier : ∀ (ι : Type) [Fintype ι], Set (N.Sub ι)
  /-- The members in `W ^ ι` form a closed set in the metric space of the subspaces. -/
  isClosed : ∀ ι [Fintype ι], IsClosed (carrier ι)
  /-- With `A` and `B`, also `t A + B` and `A ∩ t⁻¹ B` are members, for every matrix `t`. -/
  mapSup_infComap_mem : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R), ∀ A ∈ carrier ι,
    ∀ B ∈ carrier κ, A.mapSup t B ∈ carrier κ ∧ A.infComap t B ∈ carrier ι
  /-- In each power there are a least and a greatest member. -/
  [boundedOrder : ∀ ι [Fintype ι], BoundedOrder (carrier ι)]
  /-- In `W ^ ι` the values of the greatest and the least member differ by `n |ι|`. -/
  val_top : ∀ ι [Fintype ι], val (⊤ : carrier ι).1 - val (⊥ : carrier ι).1 = n * Fintype.card ι

attribute [instance] Subquotient.boundedOrder
namespace Subquotient
variable {n : ℕ} (𝒲 : N.Subquotient n)
/-- The annihilator of `⊤ / ⊥`: the ideal of the scalars that map the greatest member in `W` into
the least. Matrices congruent modulo it act alike on members (`mem_hom_congr`). -/
def annihilator : Ideal R :=
  ((⊤ : 𝒲.carrier Unit).1.hom (⊥ : 𝒲.carrier Unit).1).comap (LinearMap.toSpanSingleton R _ 1)

local notation "π" => Ideal.Quotient.mk 𝒲.annihilator
section Congr
variable {𝒲} {A : 𝒲.carrier ι} {B : 𝒲.carrier κ} {t t' : Matrix κ ι R}
/-- Of two matrices that are congruent modulo the annihilator, one maps the member `A` into the
member `B` iff the other does. -/
theorem mem_hom_congr (eq : t.map π = t'.map π) : t ∈ A.1.hom B.1 ↔ t' ∈ A.1.hom B.1 := by sorry

end Congr
variable [NeZero n] (ℓ : S →+* R ⧸ 𝒲.annihilator)
local notation "lift" => fun c => Quotient.out (ℓ c)
attribute [local simp] Function.comp_def
/-- The members of the subquotient `𝒲` of the valued module `N` over `R`, that is the subspaces in
its families `𝒲.carrier ι`, as the objects of a valued module over a ring `S` with a map `ℓ` to `R`
modulo `𝒲.annihilator`. The value of a member `A` of arity `ι` is `(val A.1 - val ⊥) / n`, where
`⊥` is the least member of that arity and `n |ι|` is the value of the greatest less that of the
least. A matrix `t` over `S` acts like `t.map lift`, whose entries are chosen representatives in
`R` of those of `ℓ t`. The map `lift` respects sums and products only modulo the annihilator, but
congruent matrices act alike (`mem_hom_congr`), so the laws pass over from `N`. -/
def valuedModule : ValuedModule S where
  Obj ι _ := 𝒲.carrier ι
  hom A B :=
    { carrier := {t | t.map lift ∈ A.1.hom B.1}
      zero_mem' := (mem_hom_congr (by simp)).2 (zero_mem _)
      add_mem' hs ht := (mem_hom_congr (by ext; simp)).2 (add_mem hs ht)
      smul_mem' c _ ht := (mem_hom_congr (by ext; simp)).2 (Submodule.smul_mem _ (lift c) ht) }
  mapSup A t B := ⟨_, (𝒲.mapSup_infComap_mem (t.map lift) _ A.2 _ B.2).1⟩
  infComap A t B := ⟨_, (𝒲.mapSup_infComap_mem (t.map lift) _ A.2 _ B.2).2⟩
  val {ι} _ A := (val A.1 - val (⊥ : 𝒲.carrier ι).1) / n
  nonempty _ _ := ⟨⊥⟩
  one_mem A := (mem_hom_congr (by simp)).2 (N.one_mem A.1)
  mul_mem hs ht := (mem_hom_congr (by simp)).2 (N.mul_mem hs ht)
  mem_mapSup := N.mem_mapSup.trans (and_congr_left' (mem_hom_congr (by simp)))
  mem_infComap := N.mem_infComap.trans (and_congr_right' (mem_hom_congr (by simp)))
  modular A t B := by linear_combination val_mapSup_add_val_infComap A.1 (t.map lift) B.1 / n
  eq_of_val_le le ge := Subtype.ext (N.eq_of_val_le ((mem_hom_congr (by simp)).1 le)
    (by simpa [div_le_div_iff_of_pos_right, NeZero.pos] using! ge))

section Inclusion
variable {𝒲 ℓ} {A A' : (𝒲.valuedModule ℓ).Sub ι} {B : (𝒲.valuedModule ℓ).Sub κ}
  {t : Matrix κ ι S} {t' : Matrix κ ι R}
/-- Differences of values in the subquotient are those in `N` divided by `n`. -/
theorem val_sub (A A' : (𝒲.valuedModule ℓ).Sub ι) : val A - val A' = (val A.1 - val A'.1) / n := by sorry

/-- A matrix `t` over `S` maps `A` into `B` iff a lift `t'` of `ℓ t` to `R` does so in `N`. -/
theorem mem_hom_iff (eq : t.map ℓ = t'.map π) : t ∈ A.hom B ↔ t' ∈ A.1.hom B.1 := by sorry

/-- Members are ordered in the subquotient as they are in `N`. -/
theorem coe_le_coe : A.1 ≤ A'.1 ↔ A ≤ A' := by sorry

/-- The sum `t A + B` may be taken in `N` as well, with any lift `t'` of `ℓ t` to `R`. -/
theorem coe_mapSup (eq : t.map ℓ = t'.map π) : (A.mapSup t B).1 = A.1.mapSup t' B.1 := by sorry

/-- The members carry the uniform structure induced from `N`, as distances are multiplied by `n`. -/
theorem isUniformInducing_coe :
    IsUniformInducing fun A : (𝒲.valuedModule ℓ).Sub ι => A.1 := by sorry

end Inclusion
/-- **Subquotients.** If `N` is complete, the members form a rank module with dimension
`(val A.1 - val ⊥) / n`, over any ring `S` with a map `ℓ` to `R` modulo the annihilator. For the
lattices between `(ϖ ^ n o) ^ ι` and `o ^ ι` over `R = o`, the annihilator is `ϖ ^ n o`, and one may
take `S = o / ϖ ^ n o` and for `ℓ` the identity. The module is complete because the inclusion in `N`
multiplies distances by `n` and has closed range. -/
def rankModule [∀ ι [Fintype ι], CompleteSpace (N.Sub ι)] : RankModule S where
  toValuedModule := 𝒲.valuedModule ℓ
  boundedOrder ι _ :=
    { bot := (⊥ : 𝒲.carrier ι)
      top := (⊤ : 𝒲.carrier ι)
      bot_le _ := coe_le_coe.1 (bot_le (α := 𝒲.carrier ι))
      le_top _ := coe_le_coe.1 (le_top (α := 𝒲.carrier ι)) }
  completeSpace ι _ :=
    isUniformInducing_coe.completeSpace (Subtype.range_val.symm ▸ (𝒲.isClosed ι).isComplete)
  valuation_bot _ _ := div_eq_zero_iff.2 (.inl (sub_self _))
  val_top ι _ := div_eq_of_eq_mul (NeZero.ne _) ((𝒲.val_top ι).trans (mul_comm ..))

/-- An action of `G` on the subspaces of `N` that maps members to members restricts to an action on
the members. -/
def action {G : Type*} [Monoid G] (a : G →* N.Hom N)
    (keeps : ∀ g ι [Fintype ι], ∀ A ∈ 𝒲.carrier ι, (a g).app A ∈ 𝒲.carrier ι) :
    G →* (𝒲.valuedModule ℓ).Hom (𝒲.valuedModule ℓ) where
  toFun g :=
    { app A := ⟨_, keeps g _ _ A.2⟩
      app_infComap _ _ _ := Subtype.ext ((a g).app_infComap ..)
      val_sub A B := (val_sub ..).trans (by rw [Reduction.val_sub, val_sub]) }
  map_one' := Hom.ext fun _ _ _ => Subtype.ext (by simp)
  map_mul' _ _ := Hom.ext fun _ _ _ => Subtype.ext (by simp)

end Subquotient
end ValuedModule
