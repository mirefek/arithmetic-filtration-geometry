import New.Foundations.RankModule.Hom

/-! Selected declarations from abc-lean, with longer proofs omitted. -/

namespace ValuedModule
variable {R : Type} [CommRing R] {M : RankModule R} {ι κ : Type} [Fintype ι] [Fintype κ]
/-- The subspaces *definable* from a set `𝒰` of subspaces of `W`: those that the operations
`t A + B` and `A ∩ t⁻¹ B` build from members of `𝒰`, zero subspaces and whole powers `W ^ ι`.
Examples are `U ∩ (U' + U'')` in `W` and `{(x, x + y) : x ∈ U, y ∈ U'}` in `W ^ 2`, for `U`, `U'`,
`U''` in `𝒰`. The set `𝒰` *generates* the rank module when these subspaces are dense. -/
inductive IsDefinableFrom (𝒰 : Set (M.Sub Unit)) : ∀ {ι : Type} [Fintype ι], M.Sub ι → Prop
  | of_mem {U} : U ∈ 𝒰 → IsDefinableFrom 𝒰 U
  | bot {ι : Type} [Fintype ι] : IsDefinableFrom 𝒰 (⊥ : M.Sub ι)
  | top {ι : Type} [Fintype ι] : IsDefinableFrom 𝒰 (⊤ : M.Sub ι)
  | mapSup {ι κ : Type} [Fintype ι] [Fintype κ] {A : M.Sub ι} {B : M.Sub κ} :
    IsDefinableFrom 𝒰 A → ∀ t, IsDefinableFrom 𝒰 B → IsDefinableFrom 𝒰 (A.mapSup t B)
  | infComap {ι κ : Type} [Fintype ι] [Fintype κ] {A : M.Sub ι} {B : M.Sub κ} :
    IsDefinableFrom 𝒰 A → ∀ t, IsDefinableFrom 𝒰 B → IsDefinableFrom 𝒰 (A.infComap t B)

namespace IsDefinableFrom
variable {𝒰 : Set (M.Sub Unit)} {A B : M.Sub ι}
theorem infKer (hA : IsDefinableFrom 𝒰 A) (t : Matrix κ ι R) : IsDefinableFrom 𝒰 (A.infKer t) := by sorry

theorem directSum {B : M.Sub κ} (hA : IsDefinableFrom 𝒰 A) (hB : IsDefinableFrom 𝒰 B) :
    IsDefinableFrom 𝒰 (A.directSum B) := by sorry

end IsDefinableFrom
end ValuedModule
