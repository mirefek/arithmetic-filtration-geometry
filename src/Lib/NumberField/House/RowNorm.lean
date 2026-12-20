import Lib.AsymptoticSpectrum.Tensor.Mass
import Lib.NumberField.House.Bounds

/-! Selected declarations from abc-lean, with longer proofs omitted. -/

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
