import Mathlib
import Lib.LinearAlgebra

/-!
# Houses and masses of algebraic integers
-/

/-!
## The house of an algebraic number

This section collects the elementary inequalities for the house of an element `x` of a number field
`K`, the largest absolute value of a conjugate of `x`. The house is also the largest value of `x` at
an infinite place (`house_le_iff_forall_infinitePlace`), and it does not grow under embeddings of
number fields (`house_map_le`). It makes `𝓞 K` a normed ring (`House.normedCommRing`, a scoped
instance). The trace is a sum of conjugates, so `|Tr x| ≤ [K : ℚ] · house x`
(`abs_trace_le_finrank_mul_house`), which bounds discriminants. These facts are used to compare the
house with the height, and to bound the coefficients of polynomials and of lattice vectors over
`𝓞 K`.
-/

section

open Module
namespace NumberField
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] {B : ℝ}
namespace House
/-- The ring of integers with the house, the largest absolute value of a conjugate, as norm. -/
noncomputable scoped instance normedCommRing : NormedCommRing (𝓞 K) :=
  .induced _ _ ((canonicalEmbedding K).comp (algebraMap _ K))
    ((canonicalEmbedding_injective K).comp RingOfIntegers.coe_injective)

scoped instance : NormOneClass (𝓞 K) := by sorry

end House
end NumberField

end

/-!
## Scalars for tensors

The tensors of steps 1 and 2 (Seed, Geodesic functional) have algebraic integers as entries, and
step 2 also extends them to non-archimedean valued rings. This section defines one class for both kinds
of scalars, so that tensors are compared in one way over both. A `ValuedSeminormedRing` is a
ring with two sizes, a non-archimedean absolute value `abv` and a ring seminorm `‖·‖`. An array `S`
is compared with arrays `R j` by inequalities `abv (φ S) ≤ C * ‖φ‖ ^ δ * max (abv (φ (R j)))` for
all linear forms `φ`, where `‖φ‖ ≥ 1` bounds the sum of the seminorms of the coefficients
(`ImagesInHull` in `New.Seed.Tensor.Hull`).

* On the ring of integers `𝓞 K` of a number field, `abv` is trivial, so it only tells zero from
  nonzero (`forall_abv_lt_exp_iff`). The seminorm is the house, the largest absolute value of a
  conjugate; it gives the archimedean term of Liouville's inequality in step 2.
* On a valued ring, `abv` is the given valuation, which may vanish on a prime ideal. The seminorm
  is zero, so all linear forms are treated alike in a comparison.
-/

section

namespace Tensor
/-- A seminormed ring with a valuation, written as a non-archimedean absolute value. The two sizes
are unrelated. The two examples are a valued ring with the zero seminorm, and a ring of algebraic
integers with the trivial absolute value and the house as norm. The seminorm measures the linear
forms by which tensors are compared. -/
class ValuedSeminormedRing (K : Type) extends SeminormedCommRing K where
  /-- The non-archimedean absolute value of the scalars. -/
  abv (K) : Valuation K NNReal
  /-- The seminorm of `1` is at most one; it is zero on a valued ring. -/
  norm_one_le : ‖(1 : K)‖ ≤ 1

export ValuedSeminormedRing (abv)
open NumberField
variable {K : Type} [Field K] [NumberField K]
open Classical House in
/-- The ring of integers of a number field carries the trivial absolute value. The norm is the
house, the largest absolute value of a conjugate. -/
noncomputable scoped instance : ValuedSeminormedRing (𝓞 K) where
  __ := House.normedCommRing
  abv := 1
  norm_one_le := by sorry

end Tensor

end

/-!
## The mass of a tensor

This section bounds the arithmetic size of a tensor. The logarithm of this size plays the part of the
height in Liouville's inequality for functionals (step 2, Geodesic functional). The scalars `K`
carry a ring seminorm `‖·‖`, which is the house on a ring of algebraic integers and zero on a valued
ring. The *mass* of weights `μ` on a finite set is their ℓ¹-norm for this seminorm (`mass`); it
depends only on the class of a tensor (`TensorClass.mass`). The `n × n` identity matrix of algebraic
integers, given by `n` samples of weight `1`, has mass `n`.

The mass is submultiplicative: bounds `exp h` for it multiply under Kronecker products
(`mass_kron_le_exp`, `TensorClass.mass_sum_le_exp`; the sum `a + b` of two classes is the class of
the Kronecker product). Main result (`norm_dotProduct_le_exp`): on an image of a tensor under
`0`–`1` matrices, a linear form has a value of seminorm at most the product of the two bounds. The
bounds are used in `New.Seed.Tensor.Hull` and `New.Model.Geodesic.ValuedPoints.AdelicLogBounds`;
masses of rows of integral matrices are treated in `Lib.NumberField.House.RowNorm`.
-/

section

open Finset Real
namespace Tensor
variable {K : Type} [ValuedSeminormedRing K] {V W Ω Θ : Type} [Fintype Ω] [Fintype Θ]
  {μ : Ω → K} {ν : Θ → K}  {h h' : ℝ}
/-- The mass of the weights `μ`: the sum of their seminorms. -/
def mass {K : Type} [SeminormedAddGroup K] (μ : Ω → K) : ℝ := ∑ s, ‖μ s‖

end Tensor

end

/-!
## Masses of rows of matrices of algebraic integers

This section treats two archimedean measures of a matrix `a` over the ring of integers of a number
field `K`, with the house, the largest absolute value of a conjugate, as norm. The mass `|aⱼ|` of
the row `j` is the sum of the houses of its entries (`Tensor.mass`); it bounds the `ℓ¹` norm of the
row at every complex embedding. The Hadamard size of `a` is `∑ log (|aⱼ| + 1)`
(`Matrix.hadamardSize`), the logarithm of a bound for the houses of the maximal minors of
`[a | 1]`; it is the `ℓ¹` form, weaker than the `ℓ²` form, of Hadamard's determinant inequality.

The mass of a row is additive when matrices are placed side by side (`mass_fromCols`), and the rows
of a product are bounded by the triangle inequality (`mass_mul_le`). These measures are the
archimedean terms of the inequalities in `New.Model.Gaussian.ProductFormula` (row masses) and
`New.Model.Adelic`.
-/

section

open NumberField Finset Tensor
open scoped House
noncomputable section
namespace Matrix
variable {K ι κ ρ : Type} [Field K] [NumberField K] [Fintype ι] [Fintype κ] [Fintype ρ]
  (a : Matrix ρ κ (𝓞 K))
/-- The Hadamard size `∑ log (|aⱼ| + 1)` of `a`: the logarithm of the product of the masses of the
rows of `[a | 1]`. By Hadamard's determinant inequality this product bounds the houses of the
maximal minors of `[a | 1]`. -/
def hadamardSize : ℝ := ∑ j, Real.log (mass (a j) + 1)

omit [Fintype ρ]
end Matrix

end
end
