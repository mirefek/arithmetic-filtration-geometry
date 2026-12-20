import Lib.LinearAlgebra.MatrixOnTuples
import Lib.ValuedLattice.Basic

/-! Selected declarations from abc-lean, with longer proofs omitted. -/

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
