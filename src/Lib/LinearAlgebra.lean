import Mathlib

/-!
# Finite linear algebra and relations
-/

/-!
## Meets, preimages and refinements of equivalence relations

This section collects elementary facts on partitions of a set, given as equivalence relations
(`Setoid`). Preimages of equivalence relations commute with arbitrary meets (`Setoid.comap_iInf`),
and `Setoid.refineFibers` subdivides each fibre of a map by a relation of its own.

These facts are used for partitions of a sample space (`New.Model.Gaussian.Profile.Basic`) and of
tensors (`Lib.AsymptoticSpectrum.Tensor.Image`).
-/

section

namespace Setoid
variable {α β : Type*} {ι : Sort*}
/-- The preimage of a meet of equivalence relations is the meet of their preimages. -/
theorem comap_iInf (f : α → β) (Y : ι → Setoid β) : (⨅ i, Y i).comap f = ⨅ i, (Y i).comap f := by sorry

end Setoid

end

/-!
## Matrices acting on tuples of elements of a module

This section lets a matrix of scalars act on tuples of vectors. For a commutative ring `R` and an
`R`-module `W`, a `κ × ι` matrix `t` over `R` defines the linear map `W ^ ι → W ^ κ` that sends `x`
to the tuple of the sums `∑ i, t k i • x i` (`Matrix.onTuples`), linearly in `t`. Products of
matrices act by composition (`Matrix.onTuples_mul`), the action commutes with linear maps of `W`
(`Matrix.onTuples_comp`), and block matrices act block by block. The *selection matrix* of a map `f`
of index sets is the matrix of zeros and ones that acts by `x ↦ x ∘ f` (`Matrix.selectionMatrix`).

The action is used in `New.Foundations.RankModule`, to state linear equations with
coefficients in `R` and unknowns in `W`.
-/

section

universe u
namespace Matrix
variable {R : Type} [CommRing R] {ι κ μ ν : Type}
/-- The linear map `W ^ ι → W ^ κ` defined by a matrix `t` of scalars, for any module `W`: the entry
`k` of the image of `x` is `∑ i, t k i • x i`. It is linear in `t` too. For `W = R` it is the
product of a matrix and a vector. -/
def onTuples {W : Type u} [AddCommGroup W] [Module R W] [Fintype ι] :
    Matrix κ ι R →ₗ[R] (ι → W) →ₗ[R] (κ → W) :=
  .mk₂ R (fun t x k => ∑ i, t k i • x i)
    (by simp [funext_iff, add_smul, Finset.sum_add_distrib])
    (by simp [funext_iff, mul_smul, Finset.smul_sum])
    (by simp [funext_iff, Finset.sum_add_distrib])
    (fun c => by simp [funext_iff, Finset.smul_sum, smul_comm c])

open Classical in
/-- The matrix that picks out the coordinates `f k`, so that it maps `x` to `x ∘ f`. Its row `k` has
a one in the column `f k` and zeros elsewhere. -/
noncomputable def selectionMatrix (R : Type) [CommRing R] (f : κ → ι) : Matrix κ ι R :=
  of fun k i => if i = f k then 1 else 0

variable {W : Type u} [AddCommGroup W] [Module R W] [Fintype ι] [Fintype κ]
theorem onTuples_apply (t : Matrix μ ι R) (x : ι → W) (k : μ) :
    t.onTuples x k = ∑ i, t k i • x i := rfl

attribute [local simp] onTuples_apply Matrix.one_apply
@[simp] theorem onTuples_one [DecidableEq ι] (x : ι → W) :
    (1 : Matrix ι ι R).onTuples x = x := by sorry

open scoped Classical
end Matrix

end

/-!
## Clearing denominators over a field of fractions

This section relates matrices over a commutative ring `O` to matrices over a field `K` that is an
`O`-algebra. The matrix `t.mapAlgebraMap K` is `t` with its entries mapped to `K`. If `K` is
the field of fractions of `O`, every matrix over `K` comes from a matrix over `O` after
multiplication by a nonzero scalar (`Matrix.exists_mapAlgebraMap_eq_smul`). The proof takes a
common denominator of the entries.

Users include `New.Foundations.Place.IntegralStructure` and `New.Foundations.RankModule.Hom`.
-/

section

open Matrix
noncomputable section
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {ι κ : Type}
/-- A matrix over `O` with its entries mapped to the `O`-algebra `K`, typically the field of
fractions. -/
abbrev Matrix.mapAlgebraMap (K : Type) [CommRing K] [Algebra O K] {ι κ : Type} (t : Matrix κ ι O) :
    Matrix κ ι K :=
  t.map (algebraMap O K)

variable [Fintype ι] [Fintype κ]

end
end
