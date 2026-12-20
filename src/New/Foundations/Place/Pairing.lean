import New.Foundations.Filtration.FiltrationPairing
import New.Foundations.Place.Reduction

/-! Selected declarations from abc-lean, with longer proofs omitted. -/

open Filter Topology Set MeasureTheory MetricLattice CatZeroCone RealFiltration
  ValuedModule RankModule FiltrationPairing
open scoped NNReal RealInnerProductSpace
namespace PlaceModule.IntegralStructure
variable {O K R ι κ : Type} [CommRing O] [CommRing K] [Algebra O K] [CommRing R] [Algebra O R]
    [Fintype ι] [Fintype κ]
  {M : RankModule K} {P : PlaceModule R} (L : P.IntegralStructure O M)
  (y x : RealFiltration (M.Sub ι))
section Level
/-- The *Rees filtration* of a filtration `x` records its Rees lattice
`E = ∑_k π ^ (-k) (x_k ∩ o ^ ι)` modulo `π ^ n`. It is a filtration of `(o / π ^ n o) ^ ι`: in the
model of a valued field its step at an integer `a` is the image of `π ^ (n + a) E ∩ o ^ ι`. It is
defined as the sum `Ξ ∔ x̂` of the adic filtration `Ξ` (images of the `π ^ k o ^ ι`) and the
reduction `x̂` (images of the `x_k ∩ o ^ ι`, given by `L.lattice`). The sum adds jumps, so its step
at `a` contains all `Ξ_k ∩ x̂_(a - k)`. In rank one, if `x` has the jump `c`, then `E = π ^ (-c) o`,
and `Ξ ∔ x̂` is `Ξ` with all jumps raised by `c`. Example: `n = 2`, and `x` has the jump `1` on the
line through `e₁` and `0` on the quotient of `K ^ 2`. Then `E = π⁻¹ o e₁ + o e₂`. The steps of `Ξ`
at `-2, -1, 0` are the images of `o ^ 2`, `π o ^ 2`, `0`, and those of `Ξ ∔ x̂` at `-2, -1, 0, 1`
are the images of `o ^ 2`, `o e₁ + π o e₂`, `π o e₁`, `0`. -/
noncomputable def reesFiltration (n : ℕ) [NeZero n] :
    RealFiltration ((P.adicQuotient O n).Sub ι) :=
  P.adicFiltration O ι n ∔ x.map (L.reduction n).subspaceHom

variable (n : ℕ+) {k : Type} [CommRing k] {σ : O →+* k}
  {ℓ : k →+* R ⧸ (P.ballInterval 1).annihilator} (above : ℓ.comp σ = algebraMap O _)
end Level
/-- **The pairing at a place** of two filtrations `y`, `x` by subspaces: `b (y, x)` is the limit of
`⟪ŷ, Ξ ∔ x̂⟫ - ⟪ŷ, Ξ⟫` as `n → ∞`. Here hats are reductions modulo `π ^ n`, `Ξ` is the adic
filtration, and `Ξ ∔ x̂` records the Rees lattice `E` of `x`. The terms are bounded by `‖x‖ ‖y‖`, so
a limit along an ultrafilter exists. The pairing has the factor `ν = 1`: it counts lengths.

In the model, let `x` have integer jumps in `[0, r]` and `y = 1_S`. The term is the sum over `c ≥ 1`
of `1 / n` times the difference of the lengths of the parts of `Ŝ` in the steps `c - n` of `Ξ ∔ x̂`
and of `Ξ`. For `r ≤ c ≤ n` this difference is the length of `(S ∩ π ^ c E) / (S ∩ π ^ c o ^ ι)`,
which does not depend on `c`, and the other `c` contribute `O(1 / n)`. So
`b (1_S, x) = val (S ∩ E) - val (S ∩ o ^ ι)`; for example `b (1_S, 1_T) = dim (S̄ ∩ T̄)`. -/
noncomputable def pairing : FiltrationPairing (M.Sub ι) 1 :=
  .ofTower (L.reduction · |>.subspaceHom) (P.adicFiltration O ι ·)

variable {x}
/-- The matrices `t` over `O` with `t (S ∩ E ^ ι) ≤ F ^ κ`, where `S` is a subspace of `W ^ ι`,
`E = ∑_k π ^ (-k) (x_k ∩ o)` is the Rees lattice of the filtration `x` of `W` and `F` is that of
`z`. Modulo `π ^ n` the lattices `E ^ ι` and `F ^ κ` are recorded by their Rees
filtrations (`reesFiltration`). So this asks, for all `n ≥ 1` and on the reduction of `S`, that `t`
map each step of the first filtration into the same step of the second. For example every matrix
does so if `x = z` (`mem_reesHom_self`). In the model this condition implies the inclusion, and for
`S = W ^ ι` and integer jumps it is equivalent to it. For other `S` it can be stronger, as small `n`
count too. -/
noncomputable def reesHom (S : M.Sub ι) (x z : M.Filtration) : Submodule O (Matrix κ ι O) :=
  ⨅ (n : ℕ+) (a : ℝ), ((L.reduction n).app S ⊓ (L.reesFiltration (x.pow ι) n).step a).hom
    ((L.reesFiltration (z.pow κ) n).step a)

end PlaceModule.IntegralStructure
