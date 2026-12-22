import Mathlib

/-!
# Geometry of CAT(0) cones
-/

/-!
## CAT(0) cones

**The folder** belongs to the *Basics* of the overview. Steps 3 to 8 treat real filtrations like
random variables in `L²`. Filtrations can be scaled by `t ≥ 0`, added and paired, but there is no
subtraction, the sum is not associative and the pairing is only superadditive. The folder shows how
much of Hilbert space geometry survives, from axioms alone. Read `Basic` (the main file: axioms and
inequalities), `Associativity` (when sums associate), `Opposite` (substitutes for `-v`),
`Projection` and `Gradient` (nearest points, subcones, Riesz representation), `FiniteSum`,
`Embedding` (contractions, isometric embeddings and their adjoints) and `Ultralimit`. `Flat` can
wait until it is cited.

**This section** defines complete CAT(0) spaces that are Euclidean cones (`CatZeroCone`). Such a space
has an apex `0`, multiples `t • x` for `t ≥ 0`, an inner product given by the law of cosines, and a
sum `x ∔ y`, twice the midpoint of `x` and `y`. The example in use is that of filtrations
(`Lib.ValuedLattice.RealFiltration.Sum`): flags with a real number, the jump, on each graded piece.
Two flags in a finite-dimensional space have a common adapted basis; if the jumps in it are `aᵢ` and
`bᵢ`, then `⟪x, y⟫ = ∑ aᵢ bᵢ` and `x ∔ y` has the jumps `aᵢ + bᵢ`. Three flags need not have one.

The main axiom is `⟪z, x⟫ + ⟪z, y⟫ ≤ ⟪z, x ∔ y⟫` (`inner_add_inner_le`). Main results:
Reshetnyak's inequality, which is Cauchy–Schwarz for the formal differences `x - x'` and `y - y'`
(`inner_sub_sub_add_le_dist_mul_dist`); the CAT(0) comparison inequality for the geodesics
`a • x ∔ b • y`, `a + b = 1` (`dist_combination_sq_le`). The method is to *expand* a formal
expression by bilinearity. Thus `‖s - x - y‖²` expands to
`‖s‖² + ‖x‖² + ‖y‖² + 2⟪x, y⟫ - 2⟪s, x⟫ - 2⟪s, y⟫`, and this number is at least `d(s, x ∔ y)²`.

Reference: Bridson–Haefliger, Metric Spaces of Non-Positive Curvature, 1999, I.5.6, II.1, II.3.14;
Berg–Nikolaev, Quasilinearization and curvature of Aleksandrov spaces, 2008; Reshetnyak 1968.
-/

section

open Set Filter Topology NNReal RealInnerProductSpace
/-- The notation `x ∔ y` for the sum in a cone. -/
class ConeAdd (X : Type*) where
  /-- The sum `x ∔ y`. In a CAT(0) cone it is twice the midpoint of `x` and `y`. -/
  coneAdd : X → X → X

@[inherit_doc] scoped[CatZeroCone] infixl:65 " ∔ " => ConeAdd.coneAdd
open scoped CatZeroCone
/-- A *CAT(0) cone* is a Hadamard space (a complete CAT(0) space, that is, a complete metric space
in which any two points have a midpoint with the CN inequality of Bruhat and Tits) that is a
Euclidean cone with apex `0`. It is described here by its multiples `t • x` for `t ≥ 0`, its inner
product, and its sum `x ∔ y`, which is twice the midpoint `m` of `x` and `y`. The last two axioms
together say the same as the CN inequality `d(w, m)² ≤ (d(w, x)² + d(w, y)²) / 2 - d(x, y)² / 4`
(`dist_combination_sq_le`; conversely take `w = 0`, and `w = t z` with `t → ∞`). In a real Hilbert
space the sum is vector addition and both are equalities. The axioms below are the definition; the
converse is not proved in Lean.

A small example with curvature is the *tripod*, three rays glued at `0` with the path metric. Its
unit points have `⟪eᵢ, eⱼ⟫ = -1` and `eᵢ ∔ eⱼ = 0` for `i ≠ j`. So `⟪e₃, e₁⟫ + ⟪e₃, e₂⟫ = -2` is
less than `⟪e₃, e₁ ∔ e₂⟫ = 0`, and `(e₁ ∔ e₂) ∔ e₃ = e₃` differs from `e₁ ∔ (e₂ ∔ e₃) = e₁`. Up to
scale it is the cone of the filtrations of `𝔽₂²` with the jumps `a ≥ 0` on a line and `-a` on the
quotient. In general, the filtrations of a finite-dimensional space whose jumps have sum zero form
the Euclidean cone over its spherical Tits building. -/
class CatZeroCone (X : Type*) extends
    MetricSpace X, CompleteSpace X, Zero X, SMul ℝ≥0 X, Inner ℝ X, ConeAdd X where
  /-- The law of cosines at the apex: the inner product in terms of distances. -/
  inner_eq : ∀ x y : X, ⟪x, y⟫ = (dist x 0 ^ 2 + dist y 0 ^ 2 - dist x y ^ 2) / 2
  /-- The inner product is homogeneous for nonnegative scalars. The laws of an action follow. -/
  inner_smul_left : ∀ (a : ℝ≥0) (x y : X), ⟪a • x, y⟫ = a * ⟪x, y⟫
  /-- **The inner product with any point is superadditive.** The inequality can be strict, as on
  the tripod. For `‖z‖ = 1` the function `-⟪z, ·⟫` is the Busemann function `lim (d(·, t z) - t)` of
  the ray through `z`, and this is its convexity. -/
  inner_add_inner_le : ∀ z x y : X, ⟪z, x⟫ + ⟪z, y⟫ ≤ ⟪z, x ∔ y⟫
  /-- The sum is not longer than that of vectors; equality follows (`norm_coneAdd_sq`). -/
  inner_coneAdd_self_le : ∀ x y : X, ⟪x ∔ y, x ∔ y⟫ ≤ ⟪x, x⟫ + ⟪y, y⟫ + 2 * ⟪x, y⟫

attribute [instance 100] CatZeroCone.toMetricSpace CatZeroCone.toCompleteSpace CatZeroCone.toInner
namespace CatZeroCone
variable {X : Type*} [CatZeroCone X]
/-- The norm is the distance to the apex. -/
instance (priority := 100) toNorm : Norm X := ⟨fun x => dist x 0⟩

end CatZeroCone

end

/-!
## Associativity of the sum

This section finds when the sum `x ∔ y` (twice the midpoint) of a CAT(0) cone `X` behaves like vector
addition; the later steps need this whenever they regroup a sum of filtrations. Always
`⟪z, x⟫ + ⟪z, y⟫ ≤ ⟪z, x ∔ y⟫`. If equality holds, the pair `x, y` *splits* `z` (`Splits`). For
filtrations of a finite-dimensional space it means that one basis is adapted to `x`, `y` and `z`
(compare `IsFlat.exists_isDistributive`); it fails for nonzero points on the three rays of a tripod
(`CatZeroCone`).

Main result (`coneAdd_smul_coneAdd_coneAdd_smul`): if `x, y` split `z`, then
`(x ∔ s • z) ∔ (y ∔ t • z) = (x ∔ y) ∔ (s + t) • z`. It follows that `(x ∔ y) ∔ z = x ∔ (y ∔ z)`,
that the order of the three points does not matter, and that adding `z` preserves the distance
between `x` and `y`. Idea: `x ∔ y` is the only point `w` within `‖y‖` of `x` with
`⟪y, x⟫ + ‖y‖² ≤ ⟪y, w⟫` (`eq_coneAdd_of_dist_le`). The same idea gives the more general *shift law*
`eq_coneAdd_sum_smul`, which step 5 (Digits) applies to Harder–Narasimhan filtrations.
-/

section

open Set Filter Topology NNReal RealInnerProductSpace
namespace CatZeroCone
variable {X Y : Type*} [CatZeroCone X] [CatZeroCone Y]
section Splits
variable {x y z : X}
/-- The pair `x, y` *splits* `z` if the inner product with `z` is additive on it, as for vectors.
For filtrations of a finite-dimensional space this says that one basis is adapted to all three. Let
`S`, `T`, `U` be lines of a plane with `S ≠ T`, and let `1_S` have the jumps `1` on `S` and `0` on
the quotient. Then `1_S, 1_T` split `1_U` if `U` is `S` or `T`. For a third line they do not: both
jumps of `1_S ∔ 1_T` are `1`, so `⟪1_U, 1_S ∔ 1_T⟫ = 1`, while `⟪1_U, 1_S⟫ = ⟪1_U, 1_T⟫ = 0`. -/
abbrev Splits (x y z : X) : Prop := ⟪z, x ∔ y⟫ = ⟪z, x⟫ + ⟪z, y⟫

end Splits
end CatZeroCone

end

/-!
## Subcones and gradients on a CAT(0) cone

This section gives the substitute for the Riesz representation theorem in a CAT(0) cone `X`; it is how
nearest points and Harder–Narasimhan filtrations are characterised in steps 5 (Digits) and 6 (Lift).
A *gradient* of a real function `f` on a subset `K` is a point `b ∈ K` with `f z ≤ ⟪b, z⟫` for all
`z ∈ K` and `f b = ‖b‖²`. The word is from Alexandrov geometry, where `X` is a tangent cone and `f`
the differential of a concave function; so here the base point is the apex.

If `f - f'` is `δ`-Lipschitz, gradients of `f` and `f'` are within `δ` of each other
(`IsGradientOn.dist_le_of_lipschitz_sub`): evaluate the bound for each function at the gradient of
the other. So a gradient is unique. Main result (`IsSubcone.isGradientOn_gradientOn`): a continuous,
homogeneous and superadditive function with `f ≤ C ‖·‖` has a gradient on every *subcone* `K`, a
closed set that contains the apex and is stable under scaling and `∔` (`IsSubcone`). It is the point
of `K` where `‖·‖² - 2 f` is least.

Uses: the nearest point of an embedded cone is the gradient of `⟪x, ·⟫` (`Lib.CatZero.Embedding`),
and a gradient of `⟪x, ·⟫ - f` is the proximal point of `f` at `x`.
The Harder–Narasimhan filtration is the gradient (`gradientOn`) of the parabolic degree on the
filtrations of finite degree; it is shown to exist directly, in
`New.Foundations.Sections.HarderNarasimhan`.

Reference: Alexander, Kapovitch, Petrunin, Alexandrov geometry (arXiv 1903.08539), 2019, 11.4.1,
11.4.7; cf. Cornut, On Harder-Narasimhan filtrations and their compatibility with tensor products,
2018; Bačák, Old and new challenges in Hadamard spaces (arXiv 1807.01355), 2018, §3.5.
-/

section

open Set
open scoped NNReal RealInnerProductSpace
namespace CatZeroCone
variable {X : Type*} [CatZeroCone X] {K : Set X} {f f' : X → ℝ} {b b' : X}
/-- A *subcone* is a closed subset that contains the apex and is stable under nonnegative multiples
and `∔`. In a Hilbert space this is a nonempty closed convex cone. A subcone is again a CAT(0) cone
(`IsSubcone.catZeroCone`); an example is formed by the families of filtrations that depend only on
a given random variable. -/
structure IsSubcone (K : Set X) : Prop where
  isClosed : IsClosed K
  zero_mem : (0 : X) ∈ K
  smul_mem : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K
  coneAdd_mem : ∀ x ∈ K, ∀ y ∈ K, x ∔ y ∈ K

/-- A subcone is a CAT(0) cone, with the restricted distance, scaling, inner product and sum. -/
@[reducible] def IsSubcone.catZeroCone (h : IsSubcone K) : CatZeroCone K where
  toCompleteSpace := by sorry
  zero := ⟨0, h.zero_mem⟩
  smul c x := ⟨c • x.1, h.smul_mem c _ x.2⟩
  inner x y := ⟪x.1, y.1⟫
  coneAdd x y := ⟨x.1 ∔ y.1, h.coneAdd_mem _ x.2 _ y.2⟩
  inner_eq x y := by sorry
  inner_smul_left a x y := by sorry
  inner_add_inner_le z x y := by sorry
  inner_coneAdd_self_le x y := by sorry

/-- The point `b ∈ K` is the *gradient* of `f` on `K`: the function `⟪b, ·⟫` bounds `f` above on
`K`, with equality at `b`. For a continuous linear form on a Hilbert space, this is the vector given
by the Riesz representation theorem. For `f = ⟪x, ·⟫` on a closed convex cone `K` in a Hilbert space
it is the projection of `x` to `K`, and the bound can be strict: for `x = -1` and the half-line
`K = [0, ∞)` in `ℝ` the gradient is `0`. -/
structure IsGradientOn (K : Set X) (f : X → ℝ) (b : X) : Prop where
  /-- The gradient lies in `K`. -/
  mem : b ∈ K
  /-- The inner product with the gradient bounds `f` above on `K`. -/
  le_inner : ∀ z ∈ K, f z ≤ ⟪b, z⟫
  /-- The bound is attained at the gradient itself; the reverse inequality is `le_inner` at `b`. -/
  norm_sq_le : ‖b‖ ^ 2 ≤ f b

variable (K f) in
/-- The gradient of `f` on `K` if there is one (`IsGradientOn.gradientOn_eq`), and an arbitrary
point otherwise. -/
noncomputable def gradientOn : X := Classical.epsilon (IsGradientOn K f)

end CatZeroCone

end

/-!
## Embeddings of CAT(0) cones

This section supplies the nearest-point maps of steps 5 (Digits) and 6 (Lift): the analogue of
conditional expectation for filtrations (`New.Model.Gaussian.Model.ConditionalProjection`), fibres
of limits of filtrations on `ℙ¹` (`New.ModP.ParabolicBundle.LimitBundleFiltration`), and the lift to
a number field nearest to a limit of filtrations modulo large primes
(`New.Lift.FiltrationCone.CenteredPoints`). The model is a linear isometry of Hilbert spaces and its
adjoint. A *cone embedding* `j : Y → X` (`IsConeEmbedding`) is a map that preserves inner products.
It then preserves distances, nonnegative multiples and the sum `∔`, so its image is a closed
subcone (`IsSubcone`). These laws come from a wider class of maps, those that preserve norms and do
not increase distances (`IsNormPreservingContraction`).

Main result (`isGradientOn_nearest`): for `x ∈ X` there is a point `p = nearest x` of `Y` with
`⟪x, j y⟫ ≤ ⟪p, y⟫` for all `y` and equality at `y = p`. It is the gradient (`Lib.CatZero.Gradient`)
of `⟪x, j ·⟫`, a continuous, homogeneous and superadditive function that is at most `‖x‖ ‖·‖`. The
image `j p` is the point of `j Y` nearest to `x` (`dist_sq_add_le`), and `p` is homogeneous and
`1`-Lipschitz in `x`. For the inclusion of a closed subcone, `nearest` is the projection.
`Ultralimit` and `Lib.ValuedLattice.RealFiltration.Map` also read the file.

Reference: Cornut, On Harder-Narasimhan filtrations and their compatibility with tensor products,
2018, 2.4.4.
-/

section

open Set
open scoped NNReal RealInnerProductSpace
namespace CatZeroCone
variable {X Y Z : Type*} [CatZeroCone X] [CatZeroCone Y] [CatZeroCone Z]
/-- A 1-Lipschitz map of CAT(0) cones that preserves the distance to the apex. Such a map commutes
with scaling and does not decrease inner products. Examples are the norm, as a map to the half-line,
and the push-forward of filtrations along a monotone map of lattices that preserves dimension and
`⊤` (`RealFiltration.isNormPreservingContraction_map`). -/
structure IsNormPreservingContraction (f : X → Y) : Prop where
  /-- The map preserves the distance to the apex. -/
  map_norm x : ‖f x‖ = ‖x‖
  /-- The map does not increase distances. -/
  dist_le x y : dist (f x) (f y) ≤ dist x y

/-- A *cone embedding* is a map of CAT(0) cones that preserves inner products, and hence distances,
multiples and sums. An example is a linear isometry between Hilbert spaces. -/
structure IsConeEmbedding (j : Y → X) : Prop where
  /-- The map preserves inner products. -/
  map_inner y y' : ⟪j y, j y'⟫ = ⟪y, y'⟫

namespace IsConeEmbedding
variable {j : Y → X} (hj : IsConeEmbedding j) (c : ℝ≥0) (x : X) (y y' : Y)
include hj
/-- A cone embedding is `1`-Lipschitz and preserves norms (`IsNormPreservingContraction`); this
gives its laws for multiples and sums. -/
theorem isNormPreservingContraction :
    IsNormPreservingContraction j := by sorry

/-- The point of `Y` whose image under the cone embedding `j` is nearest to `x` (`dist_sq_add_le`),
that is, the gradient of `⟪x, j ·⟫`. For Hilbert spaces this is the adjoint of `j` applied to `x`. -/
noncomputable def nearest (_ : IsConeEmbedding j) (x : X) : Y := gradientOn univ (⟪x, j ·⟫)

end IsConeEmbedding
end CatZeroCone

end
