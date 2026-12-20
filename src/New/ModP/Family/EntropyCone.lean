import New.Model.Gaussian.Model.ConditionalProjection
import Lib.CatZero.Associativity

/-! Selected declarations from abc-lean, with longer proofs omitted. -/

open Function Filter Discrete CatZeroCone
open scoped NNReal RealInnerProductSpace
namespace ModP
/-- An entropy cone: a CAT(0) cone with an isometric action of the local permutations (permutations
of the sample space on finitely many sites), a point for each partition profile, and a subcone of
centered points. The axioms are the properties of the filtrations of a Gaussian model mod `p` that
the calculus of families uses.

The profile `ofCoeffs ξ` of a finitely supported real vector `ξ` on the sites is the chain of
partitions of the sample space that, at the real level `t`, records the symbols at the sites `n`
with `t ≤ ξ n`. For the entries `2`, `1` at two sites it records all symbols for `t ≤ 0`, these two
for `0 < t ≤ 1`, the first for `1 < t ≤ 2`, and none above. Every profile is the image of one of
these under a local permutation. The profile `block c I` has the entries `c` on `I` and `0`
elsewhere. As `t` rises, `block 1 I` forgets the sites of `I` last, and `block (-1) I` forgets them
first; their points are `F(I)` and `F⁻(I)`.

The point `F(ξ)` imitates a Gaussian sum `∑ ξₙ Xₙ`, but no Hilbert space is an example. For
independent uniform bits `E`, `D` the pairs `(E + D, D)` and `(E, D)` determine each other, so that
`𝓘(E + D) ∔ 𝓘(D) = 𝓘(E) ∔ 𝓘(D)`, while `𝓘(E + D)` and `𝓘(E)` are orthogonal and not zero. Thus `∔`
does not cancel, and the order of families (`New.ModP.Family.Order`) is built on this failure. -/
class EntropyCone (X : Type*) [CatZeroCone X] extends MulAction LocalPerm X,
    IsIsometricSMul LocalPerm X, SMulCommClass LocalPerm ℝ≥0 X where
  /-- The point of a partition profile. -/
  point (X) : PartitionProfile → X
  /-- The points of profiles are moved by local permutations as the profiles are. -/
  smul_point (g : LocalPerm) x : g • point x = point (g • x)
  /-- Additivity in the coefficients: `F(ξ + η) = F(ξ) ∔ F(η)`. -/
  point_add ξ η : point (.ofCoeffs (ξ + η)) = point (.ofCoeffs ξ) ∔ point (.ofCoeffs η)
  /-- The unit of length: for the one site `(2, 0)`, whose symbol is a residue mod `2`, the squared
  norm of `F(I)` is the entropy `log 2` of this symbol. -/
  norm_point_sq : ‖point (.block 1 {(2, 0)})‖ ^ 2 = Real.log 2
  /-- The centered points: a closed subcone, invariant under local permutations, that contains the
  points of all profiles. -/
  centered (X) : Set X
  isSubcone_centered : IsSubcone centered
  smul_mem_centered (g : LocalPerm) : ∀ x ∈ centered, g • x ∈ centered
  point_mem_centered x : point x ∈ centered
  /-- The substitute for `⟪t, v⟫ + ⟪t, -v⟫ = 0`, which has no meaning without negatives. Say that
  `I` splits `t` if `⟪t, F(I)⟫ + ⟪t, F⁻(I)⟫ = ⟪t, F(I) ∔ F⁻(I)⟫` (`Splits`), which is `0`; in a
  Hilbert space this would always hold. A centered point is a limit of points that all large
  finite sets `I` split. The limit is there because "large" depends on the point: the centered
  points of a Gaussian model are by definition limits of explicitly built points, and large sets
  split each of these. It follows that `I` splits each centered point that depends only on the sites
  in `I` (see `Uniform.splits_oppositeInfo`). It is cited only in `OppositeInfo`, for the bound
  `DependsOnVar.neg_inner_info_le_inner_block`. Among other things this bound makes the inner
  product with `𝓘(Z)` additive on centered points that depend only on a uniform `Z`, like an
  integral. -/
  centered_subset_closure :
    centered ⊆ closure {t | ∀ᶠ I in atTop, Splits (point (.block 1 I)) (point (.block (-1) I)) t}
  /-- Centered points that depend on independent variables are orthogonal. -/
  inner_eq_zero {α β : Type} {Z : SampleSpace → α} {Z' : SampleSpace → β} : Independent Z Z' →
    ∀ x ∈ centered, ∀ y ∈ centered, DependsOnVar x Z → DependsOnVar y Z' → ⟪x, y⟫ = 0

open EntropyCone
variable {X : Type*} [CatZeroCone X] [EntropyCone X] {α : Type} {Z : SampleSpace → α} {x y : X}
variable (x) in
/-- The point `x` lies in the subcone of centered points, where independence gives orthogonality, as
it does for random variables of mean zero. The points `F(ξ)` are centered. A nonzero point that all
local permutations fix, like a constant in `L²`, is not: it is on a constant variable, which is
independent of itself. -/
class IsCentered : Prop where
  mem : x ∈ centered X

variable [hx : IsCentered x] [hy : IsCentered y]
end ModP
