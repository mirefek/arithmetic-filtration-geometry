import New.Foundations.RankModule.Premodule

/-! Selected declarations from abc-lean, with longer proofs omitted. -/

open Matrix Filter
noncomputable section
/-- The filter of the sets `S` such that above every element there is one from which on all elements
lie in `S`. On a directed order this is `atTop`. -/
def Filter.generic (α : Type*) [Preorder α] : Filter α where
  sets := {S | ∀ a, ∃ b ≥ a, Set.Ici b ⊆ S}
  univ_sets a := by sorry
  sets_of_superset hS le a := by sorry
  inter_sets hS hT a := by sorry

namespace ValuedModule
open Premodule
variable {R : Type} [CommRing R] {M : ValuedModule R} {ι κ μ : Type} [Fintype ι] [Fintype κ]
  [Fintype μ] {A : M.Obj ι} {B : M.Obj κ} {X : M.Obj μ} {t : Matrix κ ι R}
variable (X) in
/-- A cover of `X`: an object `Y` with a matrix `p` that maps it onto `X`, that is `p Y = X` said
without elements. The projection from `X ⊕ A` to `X` is an example. -/
structure Cover where
  /-- The arity of `Y`. -/
  {ν : Type}
  [fintype : Fintype ν]
  /-- The object `Y`. -/
  obj : M.Obj ν
  /-- The matrix `p`. -/
  map : Matrix μ ν R
  /-- The matrix `u * p` maps `Y` into `D` if and only if `u` maps `X` into `D`. For `u = 1` this
  says that `p Y` lies in `X` and in no smaller object, which is surjectivity without elements. -/
  onto : ∀ {ι} [Fintype ι] {u : Matrix ι μ R} {D}, u * map ∈ M.hom obj D ↔ u ∈ M.hom X D

attribute [instance] Cover.fintype
/-- The finite chains `Y₀ ← Y₁ ← ⋯ ← Yₙ`, each object a cover of the one before, with a given last
object. The first object `Y₀` is arbitrary, so that every object occurs. -/
inductive ChainTo : ∀ {ν : Type} [Fintype ν], M.Obj ν → Type 1
  | nil {ν : Type} [Fintype ν] (Y : M.Obj ν) : ChainTo Y
  | cons {ν : Type} [Fintype ν] {Y : M.Obj ν} : ChainTo Y → (c : Cover Y) → ChainTo c.obj

variable (M) in
/-- A finite chain `Y₀ ← Y₁ ← ⋯ ← Yₙ` of objects, each a cover of the one before. -/
structure Chain where
  /-- The arity of the last object. -/
  {ν : Type}
  [fintype : Fintype ν]
  /-- The last object. -/
  {obj : M.Obj ν}
  /-- The covers that lead to the last object. -/
  links : ChainTo obj

attribute [instance] Chain.fintype
/-- The chain extended by a cover of its last object. -/
abbrev Chain.extend (σ : M.Chain) (c : Cover σ.obj) : M.Chain := ⟨σ.links.cons c⟩

/-- A chain lies below its extensions by finitely many covers. -/
instance : Preorder M.Chain where
  le := Relation.ReflTransGen fun σ τ => ∃ c, σ.extend c = τ
  le_refl _ := by sorry
  le_trans _ _ _ := by sorry

local notation "generic" => generic (Chain M)
attribute [irreducible] Filter.generic
variable (M) in
/-- The compatible families of rows, from which the vectors of `W` are made. A family assigns to
each chain `σ` a row vector `w σ`, read as a linear form on the last object of `σ`. It is compatible
if, from some extension of each chain on, the extension of `σ` by a cover `p` has the row `w σ * p`,
the pull-back of the form. -/
def CompatibleRows : Submodule R (∀ σ : M.Chain, σ.ν → R) where
  carrier := {w | ∀ᶠ σ in generic, ∀ c, w (σ.extend c) = w σ ᵥ* c.map}
  zero_mem' := by sorry
  add_mem' h h' := by sorry
  smul_mem' _ _ h := by sorry

/-- The matrix of a tuple `x` of compatible families at the chain `σ`: its `i`-th row is the value
of `x i` at `σ`. -/
def Chain.eval (σ : M.Chain) : (ι → M.CompatibleRows) →ₗ[R] Matrix ι σ.ν R :=
  (ofLinearEquiv R).toLinearMap ∘ₗ (LinearMap.proj σ ∘ₗ M.CompatibleRows.subtype).compLeft ι

variable (A) in
/-- The tuples of compatible families whose matrix at `σ` maps the last object of `σ` into `A`, for
almost all chains `σ`. Their classes in `W ^ ι` are the points of `A` (`points`). -/
def tuplesInto : Submodule R (ι → M.CompatibleRows) where
  carrier := {x | ∀ᶠ σ in generic, σ.eval x ∈ M.hom σ.obj A}
  zero_mem' := by sorry
  add_mem' h h' := by sorry
  smul_mem' _ _ h := by sorry

variable (M) in
/-- The `R`-module `W` that represents `M`: each object of arity `ι` becomes a submodule of `W ^ ι`
(`points`). A vector is given by a family of rows, one for each chain of covers `Y₀ ← ⋯ ← Yₙ`
(`Chain`): a linear form on `Yₙ`, compatible with pull-back (`CompatibleRows`). A family is *null*
if it maps into each object of arity one (`tuplesInto`). Null families are set to zero, so that a
least object stands for `0`. For the subspaces of the `K ^ ι`, null means that at almost all chains
the form vanishes on `Yₙ`, which a nonzero row can do. For the lattices in the `K ^ ι` over a
discrete valuation ring, it means that the row is zero at almost all chains. In both cases `W` is
much larger than `K`, but inclusions and the two operations are the same. -/
def Carrier := M.CompatibleRows ⧸ ⨅ U : M.Obj Unit, (tuplesInto U).comap (.pi fun _ => .id)

deriving AddCommGroup, Module R
/-- The quotient map to `W = Carrier`: the vector of `W` that a compatible family of rows
represents. -/
def toCarrier : M.CompatibleRows →ₗ[R] M.Carrier := Submodule.mkQ _

/-- The submodule of `W ^ ι` that represents the object `A` of arity `ι`: the image of
`tuplesInto A` under the quotient map `toCarrier` by the null families. So a vector of `W ^ ι` is
given by one matrix for each chain `Y₀ ← ⋯ ← Yₙ` (`Chain`), with rows indexed by `ι`, and it lies in
`points A` if this matrix maps `Yₙ` into `A` for almost all chains (`Filter.generic`). For example,
if `Y₀ = A` take the composite `Yₙ → A`, and otherwise `0`. This is a general point of `A`: a matrix
`t` takes it to a point of `B` only if `t` maps `A` into `B`. -/
@[irreducible] def points (A : M.Obj ι) : Submodule R (ι → M.Carrier) :=
  (tuplesInto A).map (toCarrier.compLeft ι)

variable (M) in
/-- The subspaces of `W ^ ι`: the objects of `M` of arity `ι`, each read as the submodule `points A`
that it stands for. Not every submodule of `W ^ ι` is a subspace. -/
@[implicit_reducible] def Sub (ι : Type) [Fintype ι] : Type 1 := M.Obj ι

/-- An object is determined by the submodule of `W ^ ι` that it stands for: if `A` and `B` have the
same points, then the identity maps `A` into `B`. -/
theorem points_injective : Function.Injective (α := M.Sub ι) points := by sorry

instance : SetLike (M.Sub ι) (ι → M.Carrier) where
  coe A := points A
  coe_injective := by sorry

namespace Sub
/-- The relative image: the subspace `t A + B` of `W ^ κ`, for a matrix `t`. It replaces the image
`t A`, which need not be a subspace if `0` is not. -/
abbrev mapSup (A : M.Sub ι) (t : Matrix κ ι R) (B : M.Sub κ) : M.Sub κ := M.mapSup A t B

/-- The relative preimage: the subspace `A ∩ t⁻¹ B` of `W ^ ι`, for a matrix `t` (`mem_infComap`).
It replaces the preimage `t⁻¹ B`, which need not be a member of `M.Sub ι`: for `t = 0` it is all of
`W ^ ι`, and a family of lattices, say, has no largest member. -/
abbrev infComap (A : M.Sub ι) (t : Matrix κ ι R) (B : M.Sub κ) : M.Sub ι := M.infComap A t B

/-- The `R`-module of the matrices that map every vector of `A` into `B` (`mem_hom`). -/
abbrev hom (A : M.Sub ι) (B : M.Sub κ) : Submodule R (Matrix κ ι R) := M.hom A B

variable {A : M.Sub ι} {B : M.Sub κ}
/-- The vectors of `A ∩ t⁻¹ B` are the vectors of `A` that `t` maps into `B`. -/
@[simp] theorem mem_infComap {x} : x ∈ A.infComap t B ↔ x ∈ A ∧ t.onTuples x ∈ B := by sorry

/-- The vectors of `t A + B` are the `t x + z` with `x ∈ A` and `z ∈ B`. -/
theorem mem_mapSup {y} : y ∈ A.mapSup t B ↔ ∃ x ∈ A, ∃ z ∈ B, t.onTuples x + z = y := by sorry

end Sub
end ValuedModule
