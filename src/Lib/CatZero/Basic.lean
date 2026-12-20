import Mathlib

/-! Selected declarations from abc-lean, with longer proofs omitted. -/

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
