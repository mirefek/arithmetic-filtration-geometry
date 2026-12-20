import Lib.NumberField.House.Bounds

/-! Selected declarations from abc-lean, with longer proofs omitted. -/

namespace Tensor
/-- A seminormed ring with a valuation, written as a non-archimedean absolute value. The two sizes
are unrelated. The two examples are a valued ring with the zero seminorm, and a ring of algebraic
integers with the trivial absolute value and the house as norm. The seminorm measures the linear
forms by which tensors are compared. -/
class ValuedSeminormedRing (K : Type) extends SeminormedCommRing K where
  /-- The non-archimedean absolute value of the scalars. -/
  abv (K) : Valuation K NNReal
  /-- The seminorm of `1` is at most one; it is zero on a valued ring. -/
  norm_one_le : ‖(1 : K)‖ ≤ 1

export ValuedSeminormedRing (abv)
open NumberField
variable {K : Type} [Field K] [NumberField K]
open Classical House in
/-- The ring of integers of a number field carries the trivial absolute value. The norm is the
house, the largest absolute value of a conjugate. -/
noncomputable scoped instance : ValuedSeminormedRing (𝓞 K) where
  __ := House.normedCommRing
  abv := 1
  norm_one_le := by sorry

end Tensor
