import Mathlib

/-! Selected declarations from abc-lean, with longer proofs omitted. -/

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
