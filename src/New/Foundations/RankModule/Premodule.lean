import Lib.LinearAlgebra
import Lib.ValuedLattice

/-!
# Abstract modules and their points
-/

/-!
## Premodules and valued modules

This section opens the part `Foundations` (the *Basics* of the overview). Its central notion is in
`RankModule.Defs`, whose short head may be read first; the present file is its technical base.

**The part** is read in the order `RankModule`, `Place`, `Filtration` (its `BusemannPairing` and
`FiltrationPairing` before `Place.Pairing`), `Sections`. It rests on `Lib` alone. `RankModule` is
linear algebra in which subspaces have a real dimension. `Place` describes lattices at a place by
axioms, recovers subspaces as compatible sequences of lattices modulo `π ^ n`, and proves the local
term of the slope inequality (`pair_indicator_add_index_le`). `Filtration` treats flags with real
jumps as random variables and gives the rules of the local pairing `b (y, x)` of two flags
(`FiltrationPairing`). `Sections` interpolates flags along `ℙ¹` by the Harder–Narasimhan filtration
(`harderNarasimhanFiltration_eq`).

One function `val` occurs throughout. On subspaces it is the *dimension* (`dim`), on lattices the
*log volume*, a length relative to the base lattice, and on subbundles and rays the *rank*. In the
comments *degree* is kept for polynomials, gradings, bundles on `ℙ¹` and the Arakelov degree of
step 4.

**The folder.** Steps 3 to 8 of the overview compute with subspaces and filtrations in a rank
module. The Gaussian model (step 3) starts from numbers alone, real functions of matrices that
behave like log volumes of sums of lattices, and the folder builds a module that has such lattices
(main file `RankModule.LogVolume`). Its submodules begin as formulas, pairs of matrices with a
number attached. Formulas have no elements, and this is why the first notion below has none. There
are four layers:

* `Premodule` (this section): objects without elements, two operations and a real value.
* `ValuedModule` (this section): the value is strictly increasing; then the objects are submodules of
  the powers `W ^ ι` of a module `W` (`RankModule.Points`).
* `RankModule` (`RankModule.Defs`): complete, with `0` and `W ^ ι` among the objects, and the value
  a dimension. Think of the subspaces of `(K ^ N) ^ ι`, dimensions divided by `N`.
* `PlaceModule` (next folder): complete, with objects like lattices over a valuation ring.

Read `Premodule`, `Points` (its proofs can be skipped), `Defs`, `Operations`, `Products`, `Hom`,
`Definable`, `Continuity`, `Dimension`, `Filtration`, `Subquotient`, `Completion`, `GeneratedHom`
and `LogVolume`; `Levels` is first read in step 5.

**This section.** Let `R` be a commutative ring, `ι`, `κ` finite types and `t` a matrix over `R`. An
*object* of *arity* `ι` (`Premodule.Obj`) stands for a submodule of `W ^ ι`. The set `hom A B`
stands for the `t` with `t A ⊆ B`, and `A ≤ B` means `1 ∈ hom A B`. The *two operations* are the
*relative image* `t A + B` (`mapSup`) and the *relative preimage* `A ∩ t⁻¹ B` (`infComap`). The
*value* `val` is a monotone real function of objects, not a valuation of a field, with the *modular
law* `val (t A + B) + val (A ∩ t⁻¹ B) = val A + val B`. One model is subspaces with their dimension.
The other is `O`-lattices in `K ^ ι`, for a discrete valuation ring `O`, with their log volume,
`val (π ^ a O) = -a`; here `0` is no object. For `A = O`, `t = (π)`, `B = π ^ 2 O` both operations
give `π O`, and the law reads `-1 - 1 = 0 - 2`. Main result
(`Premodule.dist_mapSup_add_dist_infComap_le`): the two operations contract the pseudometric
`2 val (A + A') - val A - val A'`, so they pass to the completion.

### Glossary

These words of the later files of the folder are not needed in this one.

* *points* (`ValuedModule.points`): the submodule of `W ^ ι` that an object stands for.
* *subspace* (`ValuedModule.Sub`): an object of a valued module, read as its points; not every
  submodule is one.
* *box*, *power* (`Sub.box`, `Sub.pow`): `∏ i, U i` and `U ^ ι`, for subspaces `U i`, `U` of `W`.
  The image of a box under a matrix with columns `v i` is the *span* `∑ i, v i • U i`.
* *lax* (`IsLax`): said of a function `f` on subspaces if `t A ≤ B` implies `t (f A) ≤ f B`.
* *reduction* (`ValuedModule.Reduction`): a lax function along a change of scalars that preserves
  differences of values, like `A ↦ A ∩ Oⁿ` modulo a prime.
* *map of valued modules* (`ValuedModule.Hom`): a reduction without change of scalars that commutes
  with the two operations.
* *definable subspace* (`IsDefinableFrom`): one built from given subspaces, `0` and `W` by the two
  operations. The given subspaces *generate* if their definable subspaces are dense.
* *formula* (`PPFormula`): a positive primitive formula `∃ x, x j ∈ U (a j) ∧ k x = 0 ∧ p x = y`,
  given by matrices `k`, `p` with labelled columns, `k` stacked on `p` surjective.
* *filtration* (`RankModule.Filtration`): a decreasing left-continuous family of subspaces of `W`
  with real index and finite second moment; its members are its *steps*.
* *subquotient* (`Subquotient`): a topologically closed family of subspaces, stable under the two
  operations, with least and greatest members `b`, `a`; it imitates the submodules of `a / b`.
* *log volume* (`LogVolume`): a function of matrices with labelled columns that on surjective ones
  imitates the log volume of `∑ i, v i • U i`.
-/

section

/-- Linear algebra without elements: objects that stand for submodules of the finite powers `W ^ ι`
of an `R`-module, the matrices that map one object into another, the operations `t A + B` and
`A ∩ t⁻¹ B` given by their universal properties, and a monotone modular real function `val`. The
simplest example is the family of all subspaces of the powers of a finite-dimensional vector space,
with the dimension. For the lattices in the powers of the fraction field of a discrete valuation
ring, with `val B - val A` the length of `B / A` when `A ≤ B`, the modular law comes from
`A / (A ∩ t⁻¹ B) ≃ (t A + B) / B`. The notion needs no module, so it passes to formulas and to
completions. -/
structure Premodule (R : Type) [CommRing R] where
  /-- The objects of arity `ι`, which stand for submodules of `W ^ ι`. -/
  Obj : ∀ (ι : Type) [Fintype ι], Type 1
  /-- The `R`-module of the matrices `t` that map the object `A` into the object `B`, that is
  `t A ≤ B`. -/
  hom : ∀ {ι κ : Type} [Fintype ι] [Fintype κ], Obj ι → Obj κ → Submodule R (Matrix κ ι R)
  /-- The relative image `t A + B`. -/
  mapSup : ∀ {ι κ : Type} [Fintype ι] [Fintype κ], Obj ι → Matrix κ ι R → Obj κ → Obj κ
  /-- The relative preimage `A ∩ t⁻¹ B`. -/
  infComap : ∀ {ι κ : Type} [Fintype ι] [Fintype κ], Obj ι → Matrix κ ι R → Obj κ → Obj ι
  /-- The value, a real number for each object; it imitates the dimension of a subspace or the log
  volume (minus the logarithm of the covolume) of an `O`-lattice. -/
  val : ∀ {ι : Type} [Fintype ι], Obj ι → ℝ
  /-- There is an object of every arity. -/
  nonempty : ∀ ι [Fintype ι], Nonempty (Obj ι)
  /-- The identity maps each object into itself. -/
  one_mem : ∀ {ι} [Fintype ι] [DecidableEq ι] (A : Obj ι), 1 ∈ hom A A
  /-- If `t` maps `A` into `B` and `s` maps `B` into `C`, then `s * t` maps `A` into `C`. -/
  mul_mem : ∀ {ι κ μ} [Fintype ι] [Fintype κ] [Fintype μ] {A : Obj ι} {B : Obj κ} {C : Obj μ} {s t},
    s ∈ hom B C → t ∈ hom A B → s * t ∈ hom A C
  /-- The universal property of `t A + B`: a matrix `s` maps it into `Y` if and only if `s * t` maps
  `A` into `Y` and `s` maps `B` into `Y`. -/
  mem_mapSup : ∀ {ι κ μ} [Fintype ι] [Fintype κ] [Fintype μ] {A : Obj ι} {B : Obj κ} {Y : Obj μ}
    {s t}, s ∈ hom (mapSup A t B) Y ↔ s * t ∈ hom A Y ∧ s ∈ hom B Y
  /-- The universal property of `A ∩ t⁻¹ B`: a matrix `s` maps `X` into it if and only if `s` maps
  `X` into `A` and `t * s` maps `X` into `B`. -/
  mem_infComap : ∀ {ι κ μ} [Fintype ι] [Fintype κ] [Fintype μ] {A : Obj ι} {B : Obj κ} {X : Obj μ}
    {s t}, s ∈ hom X (infComap A t B) ↔ s ∈ hom X A ∧ t * s ∈ hom X B
  /-- The value is monotone for the preorder in which `A ≤ B` means that `1` maps `A` into `B`. -/
  val_mono : ∀ {ι} [Fintype ι] [DecidableEq ι] {A B : Obj ι}, 1 ∈ hom A B → val A ≤ val B
  /-- The modular law `val (t A + B) + val (A ∩ t⁻¹ B) = val A + val B`, a form of rank–nullity. -/
  modular : ∀ {ι κ} [Fintype ι] [Fintype κ] (A : Obj ι) (t) (B : Obj κ),
    val (mapSup A t B) + val (infComap A t B) = val A + val B

/-- A premodule whose value `val` is strictly increasing: a module with a dimension or log volume
function on chosen submodules. Its objects are submodules of the powers of a module `W` (see
`ValuedModule.points`); those of one arity are closed under sum and intersection and form a
`MetricLattice`. The value is a function of these submodules, not of vectors, and has nothing to do
with Mathlib's `Valued`. The field `val_mono` is filled in by default: if `A ≤ B` had
`val B < val A`, the two objects would be equal. -/
structure ValuedModule (R : Type) [CommRing R] extends Premodule R where
  /-- An object contained in another of no greater value is equal to it. -/
  eq_of_val_le : ∀ {ι} [Fintype ι] [DecidableEq ι] {A B : Obj ι}, 1 ∈ hom A B →
    val B ≤ val A → A = B
  val_mono := by sorry

noncomputable section
namespace Premodule
variable {R : Type} [CommRing R] {C : Premodule R} {ι κ : Type} [Fintype ι] [Fintype κ]
  {A A' : C.Obj ι} {B B' : C.Obj κ} {t : Matrix κ ι R}
open Matrix in
/-- **Products exist**, like `A × B` in `W ^ 3` for `A` in `W ^ 2` and `B` in `W`. Let `e` split the
coordinates `ι` into blocks `μ j`, so that `e ∘ .mk j` lists the coordinates of the block `j`, and
let `A j` be an object of arity `μ j`. The first matrix below is the inclusion of the block `j`, and
the second (`selectionMatrix`) is the projection to it. For some object `S` of arity `ι` each
inclusion maps `A j` into `S` and each projection maps `S` into `A j`. -/
theorem exists_pi [DecidableEq ι] {μ : κ → Type} [∀ j, Fintype (μ j)] (e : (Σ j, μ j) ≃ ι)
    (A : ∀ j, C.Obj (μ j)) :
    ∃ S, ∀ j, (1 : Matrix ι ι R).submatrix id (e ∘ .mk j) ∈ C.hom (A j) S ∧
      selectionMatrix R (e ∘ .mk j) ∈ C.hom S (A j) := by sorry

/-- Two finite types as a family indexed by `Bool`, so that a direct sum of two objects is a case of
a finite product. -/
instance (b : Bool) : Fintype (bif b then κ else ι) := b.rec ‹Fintype ι› ‹Fintype κ›

open Classical
/-- The pseudometric `2 val (A + A') - val A - val A'` on the objects of one arity. By the modular
law it equals `val (A + A') - val (A ∩ A')`. -/
@[reducible] def pseudoMetricSpace : PseudoMetricSpace (C.Obj ι) where
  dist A A' := 2 * C.val (C.mapSup A 1 A') - C.val A - C.val A'
  dist_self A := by sorry
  dist_comm A A' := by sorry
  dist_triangle A B D := by sorry

attribute [local instance] pseudoMetricSpace
end Premodule

end
end

/-!
## The points of a valued module

This section represents the abstract objects of a valued module as submodules, in the manner of the
Freyd–Mitchell embedding, so that later files can argue with elements. Its proofs can be skipped;
later files read the last two sections. For a `ValuedModule` `M` over a commutative ring
`R` we build an `R`-module `W` (`Carrier`) and for each object `A` of arity `ι` a submodule
`points A` of `W ^ ι`; objects read in this way are the *subspaces* `M.Sub ι`. A matrix maps `A`
into `B` if and only if it maps vectors to vectors (`Sub.mem_hom`), and `t A + B`, `A ∩ t⁻¹ B` are
the usual operations (`Sub.mem_mapSup`, `Sub.mem_infComap`). This `W` is only a device: for the
subspaces of the `K ^ ι` it is much larger than `K`, but has the same inclusions and operations.

Think of a matrix from an object `X` into `A` as a point of `A` with parameters in `X`; the identity
of `A` is its general point. A point of `t A + B` need not be of the form `t x + z`, but it is after
pulling back to a *cover* of `X`, an object that maps onto `X` (`exists_cover_sub_mem`). So we take
all finite chains of covers. They form a forest, not a directed set, so "eventually" is replaced by
"from some extension of each chain on". A vector of `W` is a row vector for each chain, a linear
form on its last object, that is pulled back along further covers (`CompatibleRows`).
-/

section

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

end
end
