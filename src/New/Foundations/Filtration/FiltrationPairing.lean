import New.Foundations.Filtration.BusemannPairing
import Lib.CatZero.Ultralimit
import Lib.ValuedLattice.RealFiltration.Map

/-! Selected declarations from abc-lean, with longer proofs omitted. -/

open Filter Topology RealFiltration CatZeroCone.Ultralimit CatZeroCone
open scoped NNReal RealInnerProductSpace
/-- A real function `b (y, x)` of two filtrations (decreasing families `x_a ∈ L`, the steps) that
behaves like `ν` times the inner product. As a `BusemannPairing` it has `b (y, x) ≥ ν ⟪y, x⟫`,
`b (t y, x) = t b (y, x)` and an inequality in four points, which bounds
`b (y, x) - b (y', x) - b (y, x') + b (y', x')` by `ν d(y, y') d(x, x')`. Two more axioms tie it to
the steps and the order. It imitates a local height pairing of two flags. The example, with the
factor one, is the model in the head: `b (1_T, x)` is the degree change of `T` from the lattice `o`
to the lattice `Λ` of `x`, and `eq_lovasz` extends it to all `y`. Then
`b (1_T, 1_S) = dim (T̄ ∩ S̄)`, with bars for the reductions modulo `π`. With `q` residue classes,
the factor `ν = log q` makes the degree change `log [T ∩ Λ : T ∩ o]`, the gain in the Arakelov
degree of `T` when `Λ` replaces `o` at this place. -/
structure FiltrationPairing (L : Type*) [CompleteMetricLattice L] (ν : ℝ) extends
    BusemannPairing (RealFiltration L) ν where
  /-- Let `χ T = b (1_T, x)` be the degree change of `T`, where `1_T` has steps `⊤, T, ⊥` and jumps
  `0, 1`. If `y` has finitely many steps `⊤ = T_1 > ⋯ > T_r > T_(r + 1) = ⊥` and jumps
  `c_1 < ⋯ < c_r`, then `b (y, x) = ∑ c_i (χ T_i - χ T_(i + 1))`. This sum is the Lovász extension
  of `χ` at `y` (`RealFiltration.lovasz`). -/
  eq_lovasz : ∀ {y}, y.IsFinite → ∀ x, pair y x = y.lovasz fun T => pair (indicator T) x
  /-- If `x ≤ x'`, the difference `b (y, x') - b (y, x)` is monotone in `y`. In the example
  `Λ ⊆ Λ'`, and the length of `(T ∩ Λ') / (T ∩ Λ)` is monotone in `T`. -/
  monotone_sub : ∀ {x x'}, x ≤ x' → Monotone fun y => pair y x' - pair y x

namespace FiltrationPairing
variable {L : Type*} [CompleteMetricLattice L] {ν : ℝ} (P : FiltrationPairing L ν)
    (x y : RealFiltration L)
  (c : ℝ)
variable {L' : ℕ+ → Type*} [∀ n, CompleteMetricLattice (L' n)]
  (f : ∀ n, MetricLatticeHom L (L' n)) (Ξ : ∀ n, RealFiltration (L' n))
/-- **The pairing of a tower.** Let `f n` be monotone maps to order lattices `L' n` that preserve
the dimension `val` and `⊤`, and `Ξ n` filtrations of the `L' n`. This *tower* is only a sequence;
no maps between the `L' n` are asked for. The pairing of `y` and `x`, with the factor one, is the
limit over `n` of `⟪f y, Ξ ∔ f x⟫ - ⟪f y, Ξ⟫` along a nonprincipal ultrafilter; `f` acts step by
step, and `∔` is the sum of filtrations, which for flags adds the jumps in a common adapted basis.
The terms are bounded by `‖x‖ ‖y‖`, even if the base points `Ξ n` tend to infinity.

In the model `L' n` holds the submodules of `o / π ^ n o` with `val = length / n`, and `f n T` is
the image of `T ∩ o`. Up to a shift of all jumps by `-n`, which cancels in the difference, the
step of `Ξ n` at `k` is the image of `π ^ k o`, and that of `Ξ n ∔ f x` is the image of
`π ^ k Λ ∩ o`. For `y = 1_T` the term sums over `k` the difference of the `val` of `T` in these two
steps. For all but boundedly many of the `n` values of `k` this is `χ T / n`, so the limit is `χ T`.
In rank one, if `x` has the jump `a`, then `Ξ n ∔ f x` is `Ξ n` with all jumps raised by `a`, and
for `y = 1_V` each term is `a`, the length of `π ^ (-a) o` relative to `o`. A second example is
given by polynomials of degree less than `n`, with the order of vanishing at a point. -/
noncomputable def ofTower : FiltrationPairing L 1 :=
  let Q (n) := (BusemannPairing.ofPoint (Ξ n)).comap (isNormPreservingContraction_map (f n))
  let P := (BusemannPairing.ultralimit (hyperfilter ℕ+) Q).comap
    isConeEmbedding_ofConst.isNormPreservingContraction
  { toBusemannPairing := P
    eq_lovasz := by sorry
    monotone_sub := by sorry }

end FiltrationPairing
