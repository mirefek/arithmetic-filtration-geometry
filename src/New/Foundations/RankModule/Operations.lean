import New.Foundations.RankModule.Defs

/-! Selected declarations from abc-lean, with longer proofs omitted. -/

namespace ValuedModule.Sub
open Matrix
variable {R : Type} [CommRing R] {M : ValuedModule R} {ι κ μ J : Type}
  [Fintype ι] [Fintype κ] [Fintype μ] [Fintype J]
  {A A' : M.Sub ι} {B B' : M.Sub κ} {U V : M.Sub Unit} {t : Matrix κ ι R}
section Relative
/-- We have `t A + B ≤ B'` if and only if `t A ≤ B'` and `B ≤ B'`. -/
theorem mapSup_le_iff : A.mapSup t B ≤ B' ↔ t ∈ A.hom B' ∧ B ≤ B' := by sorry

/-- We have `B ≤ t A + B`. -/
theorem right_le_mapSup (A : M.Sub ι) (t : Matrix κ ι R) (B : M.Sub κ) : B ≤ A.mapSup t B := by sorry

/-- We have `A ∩ t⁻¹ B ≤ A`. -/
theorem infComap_le_left (A : M.Sub ι) (t : Matrix κ ι R) (B : M.Sub κ) : A.infComap t B ≤ A := by sorry

end Relative
variable [∀ ι [Fintype ι], BoundedOrder (M.Sub ι)]
end ValuedModule.Sub
