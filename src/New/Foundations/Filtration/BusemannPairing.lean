import Lib.CatZero.Basic
import Lib.CatZero.Ultralimit

/-! Selected declarations from abc-lean, with longer proofs omitted. -/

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
