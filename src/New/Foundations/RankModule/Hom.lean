import New.Foundations.RankModule.Operations
import Lib.LinearAlgebra.Denominator.FractionField

/-! Selected declarations from abc-lean, with longer proofs omitted. -/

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
