import New.Foundations.RankModule.Premodule
import Lib.LinearAlgebra

/-!
# Rank modules and their subspaces
-/

/-!
## Subspaces of a valued module and rank modules

This section defines `RankModule`, in which steps 3 to 8 of the overview compute. A rank module over a
commutative ring `R` is an `R`-module `W` with chosen submodules of the powers `W ^ ι`, its
*subspaces*, each with a real dimension `val` (written `dim` from `RankModule.Dimension` on). They
include `0` and `W ^ ι`, of dimensions `0` and `|ι|`, are stable under `t A + B` and `A ∩ t⁻¹ B` for
matrices `t`, obey rank–nullity, and are complete for the distance `val (A + B) - val (A ∩ B)`. The
first example is the family of all `K`-subspaces of the `(K ^ N) ^ ι`, with the dimension divided by
`N`. An example fixes the subspaces and their values; the code then takes for `W` the larger module
`M.Carrier` of `RankModule.Points`, with the same inclusions and operations. So for `N = 1` this `W`
has many submodules, but only the subspaces `0` and `W`. A reader may keep `W = K ^ N` in mind.

The first two sections hold in any `ValuedModule` `M`, also for the lattices in `K ^ ι` over a
valuation ring, where `0` and `K ^ ι` are no subspaces. On the subspaces `M.Sub ι` of
`RankModule.Points`, with the operations `Sub.mapSup` and `Sub.infComap`, they define the lattice
structure, products (`Sub.pi`, `Sub.box`, `Sub.pow`) and the metric. Then come `RankModule`, images
and kernels.
-/

section

open Matrix
noncomputable section
namespace ValuedModule
variable {R : Type} [CommRing R] {M : ValuedModule R}
  {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J]
instance : Nonempty (M.Sub ι) := by sorry

namespace Sub
open Classical in
/-- Subspaces are ordered by inclusion; join and meet are the two operations at `t = 1`, sum and
intersection. -/
instance : Lattice (M.Sub ι) :=
  let _ := PartialOrder.lift _ (points_injective (M := M) (ι := ι))
  let _ : Max (M.Sub ι) := ⟨(mapSup · 1 ·)⟩
  let _ : Min (M.Sub ι) := ⟨(infComap · 1 ·)⟩
  points_injective.lattice _ .rfl .rfl
    (fun _ _ => Submodule.ext fun _ => mem_mapSup.trans (by simpa using! Submodule.mem_sup.symm))
    fun _ _ => Submodule.ext fun _ => mem_infComap.trans <| by
      rw [onTuples_one]
      rfl

variable {μ : J → Type} [∀ j, Fintype (μ j)] (e : (Σ j, μ j) ≃ ι) (A : ∀ j, M.Sub (μ j))
open Classical in
/-- The product `∏ j, A j` as a subspace of `W ^ ι`: the tuples whose `j`-th block of coordinates
lies in `A j` for all `j` (`mem_pi` in `RankModule.Operations`). The bijection `e` says which
coordinates form the block `μ j`, and in which order. -/
def pi : M.Sub ι := (M.exists_pi e A).choose

/-- The direct sum `A ⊕ B`, a subspace of `W ^ (ι ⊕ κ)`. -/
def directSum (A : M.Sub ι) (B : M.Sub κ) : M.Sub (ι ⊕ κ) :=
  pi (Equiv.sumEquivSigmaBool ι κ).symm (Bool.rec A B)

/-- The box `∏ i, U i` in `W ^ ι` whose sides `U i` are subspaces of `W`. -/
def box (U : ι → M.Sub Unit) : M.Sub ι := pi (.sigmaPUnit ι) U

/-- The power `U ^ ι` in `W ^ ι`: the box with all sides equal to the subspace `U` of `W`. -/
abbrev pow (U : M.Sub Unit) (ι : Type) [Fintype ι] : M.Sub ι := box fun _ => U

end Sub
open Classical in
/-- The subspaces of `W ^ ι` form a metric lattice: `val` is strictly increasing and modular, and
the distance is `val (A + B) - val (A ∩ B)`. -/
instance : MetricLattice (M.Sub ι) where
  __ := M.pseudoMetricSpace
  val := M.val
  val_sup_add_val_inf A B := by sorry
  dist_eq A B := by sorry
  eq_of_dist_eq_zero {A B} zero := by sorry

open MetricLattice in
/-- **The modular law** for subspaces: `val (t A + B) + val (A ∩ t⁻¹ B) = val A + val B`. -/
theorem val_mapSup_add_val_infComap (A : M.Sub ι) (t : Matrix κ ι R) (B : M.Sub κ) :
    val (A.mapSup t B) + val (A.infComap t B) = val A + val B := by sorry

/-- A rank module is a complete valued module with least subspaces, of value zero, and greatest
subspaces; these are `0` and `W ^ ι`. So it is a module whose subspaces have a real-valued dimension
(`RankModule.dim`) that obeys rank–nullity, normalised by `dim (W ^ ι) = |ι|`. Examples: all
`K`-subspaces of the `(K ^ N) ^ ι` with the dimension divided by `N`, matrices over `K` acting on
the index `ι` only; and all subgroups of the `(ℤ / p ^ n) ^ ι` with the length divided by `n`. We
write `W = K ^ N` and `W = ℤ / p ^ n` for these, although `Carrier` is larger. As `N` doubles again
and again, the completed limit has subspaces of every dimension in `[0, 1]`, as in von Neumann's
continuous geometry: subspaces of `W` play events, and `dim` their probability. -/
structure _root_.RankModule (R : Type) [CommRing R] extends ValuedModule R where
  /-- Each power has a least and a greatest subspace. -/
  [boundedOrder : ∀ ι [Fintype ι], BoundedOrder (toValuedModule.Sub ι)]
  /-- Cauchy sequences of subspaces converge, for the distance `val (A + B) - val (A ∩ B)`. -/
  [completeSpace : ∀ ι [Fintype ι], CompleteSpace (toValuedModule.Sub ι)]
  /-- The least subspace has the value `val` zero (no valuation of a ring is meant). -/
  valuation_bot : ∀ ι [Fintype ι], MetricLattice.val (⊥ : toValuedModule.Sub ι) = 0
  /-- The power `W ^ ι` has the value `|ι|`. So `W` has the value one, like the total mass of a
  probability measure. -/
  val_top : ∀ ι [Fintype ι], MetricLattice.val (⊤ : toValuedModule.Sub ι) = Fintype.card ι

attribute [instance] RankModule.boundedOrder RankModule.completeSpace
instance : CoeOut (RankModule R) (ValuedModule R) := ⟨RankModule.toValuedModule⟩

/-- In a rank module arbitrary joins and meets of subspaces exist, as limits of finite ones. -/
instance (M : RankModule R) : CompleteMetricLattice (M.Sub ι) where
  val_bot := by sorry

namespace Sub
variable [∀ ι [Fintype ι], BoundedOrder (M.Sub ι)]
/-- The image `t A` of a subspace under a matrix, that is, `t A + 0`. -/
def map (t : Matrix κ ι R) (A : M.Sub ι) : M.Sub κ := A.mapSup t ⊥

/-- The relative kernel `A ∩ ker t`, that is, `A ∩ t⁻¹ 0`. -/
def infKer (A : M.Sub ι) (t : Matrix κ ι R) : M.Sub ι := A.infComap t ⊥

end Sub
end ValuedModule

end
end

/-!
## Rules for images and preimages of subspaces

This section collects the elementary rules of calculation with subspaces, used without comment in steps
3 to 8. Let `M` be a `ValuedModule` over a commutative ring `R`. Its subspaces `M.Sub ι` are chosen
submodules of `W ^ ι`, where `W = M.Carrier`; those of `W` itself are `M.Sub Unit`, read as
submodules of `W` by `toSubmodule`. A matrix `t` acts by `t.onTuples`, that is
`x ↦ (∑ i, t k i • x i)ₖ`.

* `A.mapSup t B` is the *relative image* `t A + B`, `A.infComap t B` the *relative preimage*
  `A ∩ t⁻¹ B`, and `A.hom B` the module of the `t` with `t A ≤ B`.
* `pi e A`, `A.directSum B`, `box U` and `U.pow ι` are `∏ j, A j`, `A ⊕ B`, `∏ i, U i` and `U ^ ι`.
* `A.map t`, `B.comap t` and `A.infKer t` are `t A`, `t⁻¹ B` and `A ∩ ker t`.

The last three need least and greatest subspaces, which are then `0` and `W ^ ι` (`mem_bot`,
`mem_top`). Among the lattices in `K ^ ι` over a valuation ring there are none, which is why the
relative operations are the basic ones. After the membership lemmas come the known identities
between submodules, such as `mapSup_le_iff`, `gc_map_comap` and `infComap_map`.
-/

section

namespace ValuedModule.Sub
open Matrix
variable {R : Type} [CommRing R] {M : ValuedModule R} {ι κ μ J : Type}
  [Fintype ι] [Fintype κ] [Fintype μ] [Fintype J]
  {A A' : M.Sub ι} {B B' : M.Sub κ} {U V : M.Sub Unit} {t : Matrix κ ι R}
section Relative
/-- We have `t A + B ≤ B'` if and only if `t A ≤ B'` and `B ≤ B'`. -/
theorem mapSup_le_iff : A.mapSup t B ≤ B' ↔ t ∈ A.hom B' ∧ B ≤ B' := by sorry

/-- We have `B ≤ t A + B`. -/
theorem right_le_mapSup (A : M.Sub ι) (t : Matrix κ ι R) (B : M.Sub κ) : B ≤ A.mapSup t B := by sorry

/-- We have `A ∩ t⁻¹ B ≤ A`. -/
theorem infComap_le_left (A : M.Sub ι) (t : Matrix κ ι R) (B : M.Sub κ) : A.infComap t B ≤ A := by sorry

end Relative
variable [∀ ι [Fintype ι], BoundedOrder (M.Sub ι)]
end ValuedModule.Sub

end

/-!
## Lax functions, reductions and maps of valued modules

This section defines the morphisms of the folder; they are functions on subspaces and need not come
from linear maps. Reductions model reduction modulo a prime (step 4); maps of valued modules carry
the symmetries of the Gaussian model (step 3). Let `M`, `N` be valued modules over rings `R`, `S`,
with ring maps `R ← O → S`. Their subspaces are chosen submodules of the powers `W ^ ι`, stable
under the two operations `t A + B` and `A ∩ t⁻¹ B`, each with a real value `val`.

A function `f` on subspaces is *lax* (`IsLax`) if `t A ≤ B` implies `t (f A) ≤ f B` for all matrices
`t` over `O`. It then commutes with finite products (`IsLax.map_pi`), and with the two operations up
to an inclusion. A `Reduction` is a lax function that preserves differences of values. The example
is `A ↦ (A ∩ Oⁿ) mod π` on the subspaces of `Kⁿ`, for a discrete valuation ring `O` with fraction
field `K`. It does not keep the operations: `t = (π)` maps `K` onto `K` but is zero modulo `π`. A
*map of valued modules* (`Hom`) is a reduction without change of scalars that commutes with
`A ∩ t⁻¹ B`, hence with `t A + B` (`Hom.app_mapSup`); it is not the image `A.map t`, nor the set of
matrices `A.hom B`. A monoid `G` acts by a homomorphism `G →* M.Hom M`.
-/

section

namespace ValuedModule
variable {R : Type} [CommRing R] {M N : ValuedModule R} {ι κ J : Type}
  [Fintype ι] [Fintype κ] [Fintype J] {O S : Type} [CommRing O] [CommRing S] [Algebra O R]
section Lax
variable {N : ValuedModule S} (σ : O →+* S) (f : ∀ {ι : Type} [Fintype ι], M.Sub ι → N.Sub ι)
/-- A function `f` on subspaces of all powers is lax if `t A ≤ B` implies `t (f A) ≤ f B` for every
matrix `t` over `O`, which acts on the source as `R` is an `O`-algebra and through `σ : O → S` on
the target. Such a function commutes with `t A + B` and `A ∩ t⁻¹ B` up to an inclusion. An example
is `A ↦ A ∩ Oⁿ` modulo a prime of `O`, for subspaces `A` of `Kⁿ` over the field of fractions
`R = K`. -/
structure IsLax : Prop where
  /-- A matrix over `O` that maps `A` into `B` maps `f A` into `f B`. -/
  mem_hom : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι O) {A : M.Sub ι} {B : M.Sub κ},
    t.mapAlgebraMap R ∈ A.hom B → t.map σ ∈ (f A).hom (f B)

variable {σ f}
variable (h : IsLax σ f)
include h
open Matrix
/-- A lax function is monotone. -/
theorem IsLax.monotone : Monotone (f (ι := ι)) := by sorry

end Lax
open MetricLattice
variable (M) in
/-- A reduction of `M` (over the `O`-algebra `R`) to `N` (over `S`) along `σ : O →+* S`: a lax
function on subspaces that preserves differences of values in each power. It imitates
`A ↦ (A ∩ Oⁿ) mod 𝔭` for subspaces `A` of `Kⁿ`, with `O` a discrete valuation ring, `R = K` its
fraction field and `𝔭` its maximal ideal. It need not come from a linear map. Only differences are
kept, so that `A ↦ π A` on `O`-lattices, which lowers all log volumes in `K ^ ι` by `|ι|`, is
covered too. The name comes from the example: the notion also covers the passage from `K` to its
completion (`PlaceModule.IntegralStructure`) and all maps of valued modules (`Hom`). -/
structure Reduction (σ : O →+* S) (N : ValuedModule S) where
  /-- The function on subspaces: `app A` is the reduction of `A`. -/
  app : ∀ {ι : Type} [Fintype ι], M.Sub ι → N.Sub ι
  /-- If a matrix `t` over `O` maps `A` into `B`, then `σ(t)` maps `app A` into `app B`. -/
  isLax : IsLax σ app
  /-- All values in `W ^ ι` change by one constant. -/
  val_sub : ∀ {ι} [Fintype ι] (A B : M.Sub ι), val (app A) - val (app B) = val A - val B

variable (M N) in
/-- A map of valued modules over `R`: a reduction along the identity of `R` that commutes with
`A ∩ t⁻¹ B`. So it commutes with `t A + B` and keeps the distance `val (A + B) - val (A ∩ B)` of
subspaces. An example is `A ↦ A ⊕ A`, from `W = K ^ d` to `W = K ^ (2 d)`; it keeps values, which
are the dimensions divided by `d` and by `2 d` (`RankModule`). -/
structure Hom extends M.Reduction (.id R) N where
  /-- The function commutes with relative preimages `A ∩ t⁻¹ B`; this makes it lax. -/
  app_infComap : ∀ {ι κ} [Fintype ι] [Fintype κ] (A : M.Sub ι) (t : Matrix κ ι R) B,
    app (A.infComap t B) = (app A).infComap t (app B)
  isLax := by sorry

namespace Hom
@[ext] theorem ext {φ ψ : M.Hom N} (h : ∀ ι [Fintype ι] (A : M.Sub ι), φ.app A = ψ.app A) :
    φ = ψ := by sorry

/-- The maps from a valued module to itself form a monoid under composition. -/
instance : Monoid (M.Hom M) where
  one :=
    { app A := A
      app_infComap _ _ _ := rfl
      val_sub _ _ := by sorry }
  mul φ ψ :=
    { app A := φ.app (ψ.app A)
      app_infComap A t B := by sorry
      val_sub A B := by sorry }
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl

@[simp] theorem one_app (A : M.Sub ι) : (1 : M.Hom M).app A = A := rfl
@[simp] theorem mul_app (φ ψ : M.Hom M) (A : M.Sub ι) : (φ * ψ).app A = φ.app (ψ.app A) := rfl

variable (φ : Hom M N)
end Hom
/-- The reduction `r` is equivariant for the maps `φ` of `M` and `ψ` of `N` to themselves:
`r (φ A) = ψ (r A)` for all subspaces `A` of all powers. In use `φ` and `ψ` are the maps by which
one symmetry acts on `M` and on `N`. -/
def Reduction.IsEquivariant {σ : O →+* S} {N : ValuedModule S} (r : M.Reduction σ N)
    (φ : M.Hom M) (ψ : N.Hom N) : Prop :=
  ∀ {ι : Type} [Fintype ι] (A : M.Sub ι), r.app (φ.app A) = ψ.app (r.app A)

end ValuedModule

end

/-!
## Definable subspaces and positive primitive formulas

This section names subspaces by matrices; steps 3 and 4 build and compare modules through these names.
Let `M` be a `RankModule` over a commutative ring `R`, with subspaces `U a` of `W`. A positive
primitive formula (`PPFormula`) is a pair of matrices `k`, `p` with a label `a j` for each column,
such that `[k; p]`, that is `k` stacked on `p`, is surjective. It defines `p (X ∩ ker k)` for the
box `X = ∏ j, U (a j)`; thus `k = (1 1)`, `p = (1 0)` define `U a ∩ U b`. Block matrices give
formulas for the two operations `t A + B` and `A ∩ t⁻¹ B` (`eval_mapSup`, `eval_infComap`).

A subspace of a power `W ^ ι` is *definable* from the `U a` (`IsDefinableFrom`) if the two
operations build it from them, `0` and the powers of `W`. Images, preimages, sums, intersections and
products of definable subspaces are definable. Main result (`PPFormula.exists_eval_eq`): over the
field of fractions of a domain, each definable subspace is defined by a formula over the domain, if
`0` and `W` are among the `U a`. The dimension of `p (X ∩ ker k)` is `dim [k; p] X - dim k X`
(`RankModule.dim_map_infKer`). So the dimensions of the *spans* `∑ j, v j • U (a j)`, the images of
boxes, determine those of all definable subspaces. `RankModule.GeneratedHom` and
`RankModule.LogVolume` use formulas.

Reference: pp formulas are closed under sums, meets, images and preimages: Prest, Purity, Spectra
and Localisation, 2009, §1.1 (pp conditions); Ziegler, Model theory of modules, 1984.
-/

section

namespace ValuedModule
variable {R : Type} [CommRing R] {M : RankModule R} {ι κ : Type} [Fintype ι] [Fintype κ]
/-- The subspaces *definable* from a set `𝒰` of subspaces of `W`: those that the operations
`t A + B` and `A ∩ t⁻¹ B` build from members of `𝒰`, zero subspaces and whole powers `W ^ ι`.
Examples are `U ∩ (U' + U'')` in `W` and `{(x, x + y) : x ∈ U, y ∈ U'}` in `W ^ 2`, for `U`, `U'`,
`U''` in `𝒰`. The set `𝒰` *generates* the rank module when these subspaces are dense. -/
inductive IsDefinableFrom (𝒰 : Set (M.Sub Unit)) : ∀ {ι : Type} [Fintype ι], M.Sub ι → Prop
  | of_mem {U} : U ∈ 𝒰 → IsDefinableFrom 𝒰 U
  | bot {ι : Type} [Fintype ι] : IsDefinableFrom 𝒰 (⊥ : M.Sub ι)
  | top {ι : Type} [Fintype ι] : IsDefinableFrom 𝒰 (⊤ : M.Sub ι)
  | mapSup {ι κ : Type} [Fintype ι] [Fintype κ] {A : M.Sub ι} {B : M.Sub κ} :
    IsDefinableFrom 𝒰 A → ∀ t, IsDefinableFrom 𝒰 B → IsDefinableFrom 𝒰 (A.mapSup t B)
  | infComap {ι κ : Type} [Fintype ι] [Fintype κ] {A : M.Sub ι} {B : M.Sub κ} :
    IsDefinableFrom 𝒰 A → ∀ t, IsDefinableFrom 𝒰 B → IsDefinableFrom 𝒰 (A.infComap t B)

namespace IsDefinableFrom
variable {𝒰 : Set (M.Sub Unit)} {A B : M.Sub ι}
theorem infKer (hA : IsDefinableFrom 𝒰 A) (t : Matrix κ ι R) : IsDefinableFrom 𝒰 (A.infKer t) := by sorry

theorem directSum {B : M.Sub κ} (hA : IsDefinableFrom 𝒰 A) (hB : IsDefinableFrom 𝒰 B) :
    IsDefinableFrom 𝒰 (A.directSum B) := by sorry

end IsDefinableFrom
end ValuedModule

end

/-!
## Dimension in a rank module

This section carries the known dimension formulas of linear algebra over to rank modules, for use in
all later steps. A rank module `M` over a commutative ring `R` is an `R`-module `W` with chosen
submodules of the powers `W ^ ι`, the subspaces `M.Sub ι`, each with a real dimension `dim` (another
name for the value `val`). They include `0` and `W ^ ι`, of dimension `|ι|`, and
`dim (t A + B) + dim (A ∩ t⁻¹ B) = dim A + dim B` for every matrix `t`. In the code `t A`, `t⁻¹ B`
and `A ∩ ker t` are `A.map t`, `B.comap t` and `A.infKer t`, and `Sub.pi e A` is `∏ j, A j`, with
its coordinates numbered by `e`.

Dimension is additive on products (`dim_pi`) and obeys rank–nullity,
`dim (t A) + dim (A ∩ ker t) = dim A` (`dim_map_add_dim_infKer`). A
reduction, like `A ↦ A ∩ Oⁿ` modulo a prime, keeps by definition only differences of values; between
rank modules it keeps dimensions (`Reduction.dim_app`). The last section treats maps of rank modules
(`ValuedModule.Hom`), reductions that commute with `t A + B` and `A ∩ t⁻¹ B`.
-/

section

open ValuedModule MetricLattice
variable {R : Type} [CommRing R] {M N : RankModule R} {ι κ μ J : Type}
  [Fintype ι] [Fintype κ] [Fintype μ] [Fintype J]
namespace RankModule
variable {A B : M.Sub ι}
/-- The dimension of a subspace of a rank module: its value, a real number, with `dim W = 1`. For
`W = ℤ / p ^ n` and length divided by `n`, the subspace `p W` has dimension `(n - 1) / n`. It
satisfies rank–nullity (`dim_map_add_dim_infKer`). -/
noncomputable abbrev dim (A : M.Sub ι) : ℝ := val A

end RankModule
open RankModule CompleteMetricLattice

end
