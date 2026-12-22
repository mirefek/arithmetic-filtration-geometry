import Lib.CatZero
import Lib.CatZero.Ultralimit
import Lib.ValuedLattice.RealFiltration

/-!
# Pairings of filtrations
-/

/-!
## Busemann pairings

**The folder.** A real filtration is a flag with a real number, its *jump*, on each graded piece
(`Lib.ValuedLattice.RealFiltration.Basic`). This section and `Filtration.FiltrationPairing` (the main
file) treat local height pairings of two filtrations. `Split` treats gradings and has the glossary
of filtrations. `Events` (union bounds) and `QuotientVolume` (a local slope inequality) serve
step 8.

**This section.** Local terms of height pairings of filtrations (steps 4 to 8) are not bilinear, but
they satisfy Cauchy–Schwarz inequalities. This section states these as axioms;
`Filtration.FiltrationPairing` adds those special to filtrations. Example: let `S`, `T` be the lines
through `(1, 0)` and `(1, p ^ m)` in `ℚ_p ^ 2`, and `1_S` the flag with the jump `1` on `S` and `0`
on the quotient (see `Filtration.Split`). For `r ∈ ℕ` the flag `r • 1_S` enlarges `ℤ_p ^ 2` to
`p ^ (-r) ℤ_p ⊕ ℤ_p`, and the points of `T` in it grow by the length `b (1_T, r • 1_S) = min r m`,
while `⟪1_T, r • 1_S⟫ = r dim (T ∩ S) = 0`. The pairing at a place, of which this is a case, is
defined in `Place.Pairing`; a reader may start there and return for the axioms.

Let `X` be a CAT(0) cone (`CatZeroCone`): a complete metric space with an apex `0`, multiples
`t • x` for `t ≥ 0`, an inner product given by the law of cosines, and a sum `x ∔ y`, twice the
midpoint, with `⟪y, x ∔ x'⟫ ≥ ⟪y, x⟫ + ⟪y, x'⟫`. A base point `Ξ` plays the lattice `ℤ_p ^ 2`, and
`Ξ ∔ x` the enlarged one. A `BusemannPairing` with the factor `ν ≥ 0` is a function `b (y, x)` with
some inequalities of `ν (⟪y, Ξ ∔ x⟫ - ⟪y, Ξ⟫)`; the name is from `⟪y, ·⟫`, a multiple of a Busemann
function. Local pairings are limits in which `Ξ` goes to infinity (`ultralimit`). Main result
(`sub_sub_le`): `b (y, x) - b (y', x) - b (y, x') + b (y', x') ≤ ν d(y, y') d(x, x')`.

### Glossary

* `ofPoint`: the model pairing `⟪y, Ξ ∔ x⟫ - ⟪y, Ξ⟫`; for `Ξ = 0` it is the inner product.
* *mixed difference*: the number `b (y, x) - b (y', x) - b (y, x') + b (y', x')`.
* `defect`: `ν (‖x‖² + ‖x'‖²) / 2 - b (x, x')`, which lies between `0` and `ν d(x, x')² / 2`.
* `excess`: `b (y, x) - ν ⟪y, x⟫ ≥ 0`; it is `min r m` in the example.
-/

section

open Filter Topology
open scoped NNReal RealInnerProductSpace
namespace CatZeroCone
variable {X Y : Type*} [CatZeroCone X] [CatZeroCone Y] {ν : ℝ}
variable (X ν) in
/-- A Busemann pairing with the factor `ν` on a CAT(0) cone: a real function of two points that
satisfies some inequalities of `ν (⟪y, Ξ ∔ x⟫ - ⟪y, Ξ⟫)`, where `Ξ` is a base point and `∔` the sum
of the cone. Think of `x` as the point `x̃ = Ξ ∔ x` and of `y ≠ 0` as the function `⟪y, ·⟫`, which
is `-‖y‖` times the Busemann function `lim (d(·, t y / ‖y‖) - t)` of the ray through `y`. No base
point is part of the structure, so limits in which `Ξ` tends to infinity are still pairings. The
axioms are linear in `b` and `ν`, so they also pass to sums and nonnegative multiples.

Examples. In a Hilbert space the model is `ν ⟪y, x⟫`. On a tripod, three rays from `0` with unit
points `e₁, e₂, e₃`, one has `e₁ ∔ e₂ = 0` and `⟪e₃, e₂⟫ = -1`, while `b (e₃, e₂) = 1` for `Ξ = e₁`,
`ν = 1`. -/
structure BusemannPairing where
  /-- The pairing `b (y, x)`; in the model, `ν` times the increase of `⟪y, ·⟫` from `Ξ` to
  `x̃ = Ξ ∔ x`. -/
  pair : X → X → ℝ
  /-- The factor `ν` is not negative. -/
  weight_nonneg : 0 ≤ ν
  /-- The pairing is at least `ν ⟪y, x⟫`; in the model, the inner product is superadditive. -/
  inner_le : ∀ y x, ν * ⟪y, x⟫ ≤ pair y x
  /-- The pairing is positively homogeneous in `y`. -/
  smul_left : ∀ (t : ℝ≥0) y x, pair (t • y) x = t * pair y x
  /-- A form of the Cauchy–Schwarz inequality: in a Hilbert space, with `b = ν ⟪·, ·⟫`, it is
  `ν ‖(y - y') - (x - x')‖² ≥ 0`. Put `Δ = ν (‖x‖² + ‖x'‖²) / 2 - b (x, x')` (`defect`), there
  `ν ‖x - x'‖² / 2`. The axiom says that the mixed difference
  `b (y, x) - b (y', x) - b (y, x') + b (y', x')` is at most `ν d(y, y')² / 2 + Δ`.
  After scaling `y` and `y'` this means that `b (·, x) - b (·, x')` is `√(2 ν Δ)`-Lipschitz
  (`sub_sub_le_sqrt`). -/
  four_points : ∀ y y' x x', pair y x - pair y' x - (pair y x' - pair y' x') ≤
    ν * (dist y y' ^ 2 / 2) + (ν * ((‖x‖ ^ 2 + ‖x'‖ ^ 2) / 2) - pair x x')

namespace BusemannPairing
variable (P : BusemannPairing X ν) (y y' x w x' : X)
/-- The defect `ν (‖x‖² + ‖x'‖²) / 2 - b (x, x')`: by the law of cosines, half the squared distance
of `x` and `x'` with the pairing in place of `ν` times the inner product. It is not symmetric in
general, like a Bregman divergence. For the pairing of a base point `Ξ` it is at least
`d(Ξ ∔ x, Ξ ∔ x')² / 2`. A small defect means that `b (·, x)` and `b (·, x')` are close
(`sub_sub_le_sqrt`), although `x` and `x'` may be far apart. -/
noncomputable def defect : ℝ := ν * ((‖x‖ ^ 2 + ‖x'‖ ^ 2) / 2) - P.pair x x'

variable {w x x'}
/-- The model pairing `⟪y, Ξ ∔ x⟫ - ⟪y, Ξ⟫` of a base point `Ξ`, with the factor one. For `Ξ = 0` it
is the inner product. -/
noncomputable def ofPoint (Ξ : X) : BusemannPairing X 1 where
  pair y x := ⟪y, Ξ ∔ x⟫ - ⟪y, Ξ⟫
  weight_nonneg := by sorry
  inner_le y x := by sorry
  smul_left t y x := by sorry
  four_points y y' x x' := by sorry

/-- The pull-back `b (f y, f x)` along a 1-Lipschitz map `f` that preserves norms
(`IsNormPreservingContraction`), such as the reduction of filtrations modulo a prime. Such a map
commutes with multiples and does not lower inner products, which gives the axioms. -/
def comap {f : Y → X} (hf : IsNormPreservingContraction f) : BusemannPairing Y ν :=
  have weight_nonneg := P.weight_nonneg
  { pair y x := P.pair (f y) (f x)
    weight_nonneg
    inner_le y x := by sorry
    smul_left t y x := by sorry
    four_points y y' x x' := by sorry }

open Ultralimit
variable {I : Type*} {𝒰 : Ultrafilter I} {Z : I → Type*} [∀ i, CatZeroCone (Z i)]
  (Q : ∀ i, BusemannPairing (Z i) ν) {u v : ∀ i, Z i} {ξ η : Ultralimit 𝒰 Z}
/-- The pairings converge along the ultrafilter, to the same limit for all bounded families that
represent `η` and `ξ`. -/
private theorem tendsto_limUnder_pair (hv : Represents v η) (hu : Represents u ξ) :
    Tendsto (fun i => (Q i).pair (v i) (u i)) 𝒰
      (𝓝 (limUnder 𝒰 fun i => (Q i).pair (η.out i) (ξ.out i))) := by sorry

variable (𝒰) in
/-- **The ultralimit of pairings.** Pairings with one factor on cones `Z i` define a pairing on the
ultralimit of the cones: the limit along `𝒰` of the pairings of representing families. The axioms
pass to the limit, as all their terms converge. -/
noncomputable def ultralimit : BusemannPairing (Ultralimit 𝒰 Z) ν :=
  have pair (η ξ : Ultralimit 𝒰 Z) := tendsto_limUnder_pair Q η.represents_out ξ.represents_out
  have inner (η ξ : Ultralimit 𝒰 Z) := η.represents_out.tendsto_inner ξ.represents_out
  have norm_sq (ξ : Ultralimit 𝒰 Z) := ξ.represents_out.tendsto_norm.pow 2
  have dist_sq (ξ η : Ultralimit 𝒰 Z) := (ξ.represents_out.tendsto_dist η.represents_out).pow 2
  { pair η ξ := limUnder 𝒰 fun i => (Q i).pair (η.out i) (ξ.out i)
    weight_nonneg := by sorry
    inner_le η ξ := by sorry
    smul_left t η ξ := by sorry
    four_points η η' ξ ξ' := by sorry }

end BusemannPairing
end CatZeroCone

end

/-!
## Local height pairings of filtrations

This is the main file of the folder (*Basics* of the overview): heights of filtrations are sums over
places of local terms, and the file gives their rules and their construction. The model: `V` is a
vector space over a discretely valued field with uniformiser `π`, and `o ⊆ V` is a lattice (a
module). A flag `x` with integer jumps stands for the lattice `Λ = ∑ π ^ (-k) (o ∩ x_k)`, `k ∈ ℤ`;
if a basis `e_i` of `o` is adapted to `x`, with jumps `a_i`, the `π ^ (-a_i) e_i` span `Λ`. The
*degree change* `χ T` of a subspace `T` is the length of `T ∩ Λ` less that of `T ∩ o`, both modulo
`T ∩ Λ ∩ o`. The pairing `b (y, x)` sums jump times change of `χ` over the graded
pieces of `y`: for the jumps `c` on `V / T` and `c' > c` on `T` it is `c (χ V - χ T) + c' χ T`. It
is at least `⟪y, x⟫`.

A `FiltrationPairing` with the factor `ν ≥ 0` has the rules of `ν b`, for real jumps and with an
*order lattice* `L` with a real dimension in place of the subspaces. Main construction (`ofTower`):
a limit of inner products of reductions modulo `π ^ n`, with the factor one. It gives the pairing at
a prime (`Place.Pairing`; step 4 scales it by a normalised `log N𝔭`) and at a point of `ℙ¹`
(`Sections.LocalDegree`, steps 4 and 5). Main rule (`shift_right`): raising the jumps of `x` by
`c` adds `c ν` times `y.mean`, the sum of the jumps of `y` with multiplicity. Limits of filtrations
are paired by the limit of `b (y, q • x) / q` along scales `q` (`atScales`).
-/

section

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

end
