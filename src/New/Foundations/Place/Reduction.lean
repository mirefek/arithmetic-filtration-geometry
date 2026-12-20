import Lib.CatZero.Associativity
import Lib.ValuedLattice.RealFiltration.Sum
import New.Foundations.Place.IntegralStructure
import New.Foundations.RankModule.Subquotient

/-! Selected declarations from abc-lean, with longer proofs omitted. -/

open Filter Topology ValuedModule RankModule MetricLattice RealFiltration
open Subquotient (coe_le_coe coe_mapSup mem_hom_iff)
open scoped ENNReal NNReal RealInnerProductSpace
namespace PlaceModule
variable {O K R k : Type} [CommRing O] [CommRing K] [Algebra O K] [CommRing R] [Algebra O R]
  [CommRing k] {ι κ : Type} [Fintype ι] [Fintype κ]
section Level
variable {P : PlaceModule R} (n : ℕ) [NeZero n]
variable (P) in
/-- The lattices between `π ^ n o ^ ι` and `o ^ ι`, in all arities, as a closed family that is
stable under `t X + Y` and `X ∩ t⁻¹ Y`. They stand for the submodules of `(o / π ^ n o) ^ ι`. -/
noncomputable def ballInterval : P.Subquotient n where
  carrier ι _ := Set.Icc (P.ball n ι) (P.ball 0 ι)
  isClosed _ _ := isClosed_Icc
  mapSup_infComap_mem t X hX Y hY := by
    -- The matrix `t` preserves the two balls.
    have image : X.mapSup t Y ≤ P.ball 0 _ :=
      Sub.mapSup_le_iff.2 ⟨mem_hom_of_le_ball hX.2 le_rfl t, hY.2⟩
    exact ⟨⟨hY.1.trans (Sub.right_le_mapSup ..), image⟩,
      ball_le_infComap t hX.1 hY.1, (Sub.infComap_le_left ..).trans hX.2⟩
  boundedOrder ι _ :=
    have : Fact (P.ball n ι ≤ P.ball 0 ι) := ⟨ball_antitone n.cast_nonneg⟩
    inferInstance
  val_top := by simp [val_ball]

variable (O P) in
/-- The rank module `o / π ^ n o` over `O`. Its subspaces are the lattices between `π ^ n o ^ ι` and
`o ^ ι`, and the dimension is the length (the log volume relative to `π ^ n o ^ ι`) divided by `n`,
so that the whole space has dimension one. -/
noncomputable def adicQuotient : RankModule O := (P.ballInterval n).rankModule (algebraMap O _)

variable {n}
variable (P) in
/-- The symmetries of `P` act on the submodules of `(o / π ^ n o) ^ ι`: they fix each
`π ^ s o ^ ι`, so they map the lattices between `π ^ n o ^ ι` and `o ^ ι` to such lattices. The
quotient is regarded as a module over `k` through `ℓ`. -/
noncomputable def quotientAction (ℓ : k →+* _) : P.symmetries →*
    ((P.ballInterval n).rankModule ℓ).Hom ((P.ballInterval n).rankModule ℓ) :=
  (P.ballInterval n).action ℓ P.symmetries.subtype fun g ι _ A mem => by
    simpa only [app_ball] using! g.1.isLax.monotone.mapsTo_Icc mem

variable (O P n ι) in
/-- The adic filtration `Ξ` of `(o / π ^ n o) ^ ι`: it gives a vector its `π`-adic depth less `n`.
Its step at an integer `k` with `-n ≤ k ≤ 0` is the ball `π ^ (n + k) o ^ ι`, the part that
`π ^ (-k)` kills. So its jumps are `-n, …, -1`, with graded pieces of dimension `|ι| / n`. The depth
`n - (-k).toNat`, a difference of natural numbers, is `n + k` moved into `[0, n]`.
The constant `n` cancels in the pairings made from `Ξ`; it is taken off so that a larger submodule
has a smaller total weight. -/
noncomputable def adicFiltration : RealFiltration ((P.adicQuotient O n).Sub ι) :=
  .ofInt (m := -n) (n := 1)
    (s := fun k => ⟨P.ball (n - (-k).toNat : ℕ) ι,
      ball_antitone (by omega), ball_antitone (by omega)⟩)
    (fun _ _ _ => coe_le_coe.1 (ball_antitone (by omega)))
    (Subtype.ext (congrArg (P.ball · ι) (by omega)))
    (Subtype.ext (congrArg (P.ball · ι) (by omega)))

end Level
namespace IntegralStructure
variable {M : RankModule K} {P : PlaceModule R} (L : P.IntegralStructure O M) {σ : O →+* k}
variable (n : ℕ) [NeZero n]
section Scalars
variable {ℓ : k →+* R ⧸ (P.ballInterval n).annihilator} (above : ℓ.comp σ = algebraMap O _)
/-- The reduction modulo `π ^ n` along a map `σ` from the ring of scalars `O` to a ring `k`. It
sends a subspace `S` to its integral points modulo `π ^ n` (the lattice `lat S n`, which imitates
`(S ∩ o ^ ι) + π ^ n o ^ ι`), read as a `k`-submodule of `(o / π ^ n o) ^ ι`. The ring map `ℓ` makes
`k` act on `o / π ^ n o`, in such a way that `σ a` acts like `a` for each `a` in `O` (`above`). For
`n = 1` and a residue field `k` this is the reduction of subspaces modulo a prime. -/
noncomputable def reductionAlong : M.Reduction σ ((P.ballInterval n).rankModule ℓ) :=
  let red {ι} [Fintype ι] (S : M.Sub ι) : ((P.ballInterval n).rankModule ℓ).Sub ι :=
    ⟨L.lattice S n, (L.isRay S).mem_Icc n⟩
  { app := red
    isLax := ⟨fun t S T maps => (mem_hom_iff (A := red S) (B := red T) congr(t.map $above)).2
      ((L.isLax_lattice n).mem_hom t maps)⟩
    val_sub S T := (Subquotient.val_sub (red S) (red T)).trans <| by
      simp [red, val_lattice, ← mul_sub, NeZero.ne] }

variable (t : Matrix κ ι O) (S : M.Sub ι)
end Scalars
/-- The reduction modulo `π ^ n`, `S ↦ Ŝ = lat S n` in `(o / π ^ n o) ^ ι`, a module over `O`. It
preserves dimensions. -/
noncomputable def reduction : M.Reduction (.id O) (P.adicQuotient O n) :=
  L.reductionAlong n rfl

end IntegralStructure
end PlaceModule
