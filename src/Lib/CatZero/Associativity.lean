import Lib.CatZero.Basic

/-! Selected declarations from abc-lean, with longer proofs omitted. -/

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
