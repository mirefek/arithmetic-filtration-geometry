import Definitions.NumberField.Radical

/-! Selected declarations from abc-lean, with longer proofs omitted. -/

open Module Function Real
open NumberField IsDedekindDomain
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
namespace IsDedekindDomain.HeightOneSpectrum
variable (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
/-- The residue characteristic of `v`: the prime number `p` below `v`. -/
noncomputable def p : ℕ := ringChar (𝓞 K ⧸ v.asIdeal)

/-- The residue characteristic of a prime is a prime number. -/
instance fact_prime_p {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) : Fact v.p.Prime := by sorry

end IsDedekindDomain.HeightOneSpectrum
