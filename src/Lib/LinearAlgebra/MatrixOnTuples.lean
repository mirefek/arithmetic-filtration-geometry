import Mathlib

/-! Selected declarations from abc-lean, with longer proofs omitted. -/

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
