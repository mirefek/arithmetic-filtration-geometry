import Lib.CatZero.Associativity
import Lib.CatZero.Basic

/-! Selected declarations from abc-lean, with longer proofs omitted. -/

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
