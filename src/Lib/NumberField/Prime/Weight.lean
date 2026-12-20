import Lib.NumberField.Order

/-! Selected declarations from abc-lean, with longer proofs omitted. -/

open NumberField IsDedekindDomain
open scoped NNReal
noncomputable section
variable {K : Type} [Field K] [NumberField K]
namespace IsDedekindDomain.HeightOneSpectrum
variable (𝔭 : HeightOneSpectrum (𝓞 K))
/-- The normalised log norm `log N(𝔭) / [K : ℚ]` of a prime: the weight of the order at `𝔭` in the
product formula. -/
def normalizedLogNorm : ℝ := 𝔭.logNorm / Module.finrank ℚ K

end IsDedekindDomain.HeightOneSpectrum
