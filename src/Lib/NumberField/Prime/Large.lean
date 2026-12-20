import Lib.Field.PrimeFieldClosure
import Lib.NumberField.Order
import Lib.NumberField.Prime.Weight

/-! Selected declarations from abc-lean, with longer proofs omitted. -/

open NumberField Polynomial
open scoped Nat
open IsDedekindDomain
noncomputable section
variable {F : Type} [Field F] [NumberField F]
namespace IsDedekindDomain.HeightOneSpectrum
variable (𝔭 : HeightOneSpectrum (𝓞 F))
/-- The residue of an integer at the prime `𝔭` over `p`, in the algebraic closure of `𝔽_p`. An
embedding of the residue field is fixed once and for all. -/
def toResidue : 𝓞 F →+* 𝔽̄_[𝔭.p] :=
  letI := ZMod.algebra (𝓞 F ⧸ 𝔭.asIdeal) 𝔭.p
  (IsAlgClosed.lift (R := ZMod 𝔭.p)).toRingHom.comp (Ideal.Quotient.mk 𝔭.asIdeal)

open Filter
end IsDedekindDomain.HeightOneSpectrum
