import New.Model.Gaussian
import Lib.CatZero
import Lib.Probability

/-!
# Entropy cones and information points
-/

/-!
## Entropy cones

The folder `Family` opens the step *Digits* (step 5 of the overview), which cuts the filtration
`𝓘(E)` of a uniform residue `E` mod `pⁿ` into parts by base-`p` digit. What the step delivers: for
weights `a₀ ≥ a₁ ≥ ⋯` on the digits, functions of a real `μ` in an interval of ratio `p`, a
filtration `ζ(a)` with `⟪ζ(a), ζ(b)⟫ = ∑ ∫ aᵢ bᵢ dμ / μ`. The head of `SpectralMeasure.Main` has the
argument of the whole step in nine points; read it first.

Despite the namespace, no prime appears in the folder: it works from axioms that hold for the
filtrations of a Gaussian model mod `p` (`New.ModP.CenteredPoint.Main`) and for limits of
filtrations over a number field (`New.Lift.FiltrationCone.CenteredPoints`). A random variable `Z`
that reads finitely many sites becomes a point `𝓘(Z)` whose squared norm is the entropy of `Z`. A
*family* on a finite abelian group `Γ` gives a point for each uniform `Γ`-valued `E`; for a subgroup
`H`, the family `E ↦ 𝓘(E mod H)` stands for the group of the characters of `Γ` that are trivial on
`H`. The folder's main result, in `Steps`, identifies the self-absorbing families with filtrations
by *indicators*, which imitate such groups; this is how the parts of `𝓘(E)` are built.
Read `EntropyCone`, `Info`,
`OppositeInfo`, `Basic`, `Order`, `SubtractInfo`, `Lattice`, `Entropy`, `Indicator`, `Steps`. The
folders that follow are `ParabolicBundle`, `Plane`, `CenteredPoint`, `Saturation`, `Arc`,
`DigitProfile`, `SpectralMeasure` (with the theorem of the step, `ModP.exists_spectralMeasure`, in
`Main`) and `NearlyUniform`.

### This section

It states the axioms (`EntropyCone`). `X` is a CAT(0) cone, like a Hilbert space without negatives,
whose sum `x ∔ y` (twice the midpoint) need not be associative. The sample space is a product of
rings `ℤ/q`, one at each *site* `(q, l)`, where `l ∈ ℕ` numbers the copies. Its permutations that
involve finitely many sites (*local permutations*) act on `X`. A point is *on* `Z` (`DependsOnVar`)
if the local permutations that fix `Z` fix it; the nearest-point projection `P_Z` (`condProj`) to
such points imitates conditional expectation. The axioms give points `F(ξ)`, additive in a real
vector `ξ` on the sites, and a subcone of *centered* points, orthogonal if on independent variables.
Two consequences are enough to read on: `‖𝓘(Z)‖²` is the entropy of a `Z` on finitely many sites,
and centered points on independent variables behave as in an orthogonal direct sum.

A picture of part of the structure: for a subspace `S` let `1_S` be the filtration with the jump `1`
on `S` and `0` on the quotient, so that `⟪1_S, 1_T⟫ = dim (S ∩ T)`. For uniform bits `E`, `D` let
`𝓘(E)`, `𝓘(D)`, `𝓘(E + D)` be `1_S` for three lines in one plane, with `log 2` as the dimension of a
line. Any two are orthogonal, and the sum of any two is `1_S` for the plane, which plays `𝓘(E, D)`.
The picture does not show centering or the negative coefficients.

Main result (`condProj_pair_coneAdd`): `P_(Y, Y') (x ∔ y) = P_Y x ∔ P_Y' y` for centered `x`, `y` on
independent `Z`, `Z'` and functions `Y` of `Z`, `Y'` of `Z'`, as in an orthogonal direct sum.

### Notation

* `F(ξ)`, for a finitely supported real vector `ξ` on the sites, is `point X (.ofCoeffs ξ)`; in a
  Gaussian model it is the given filtration of `ξ`. For a finite set `I` of sites, `F(I)` is
  `point X (.block 1 I)`, the case where `ξ` is `1` on `I` and `0` elsewhere. With `-1` in place of
  `1` it is `F⁻(I)`.
* `𝓘(Z)`, for a random variable `Z`, is the information point `info X Z`; it is `F(I)` if `Z` is the
  pattern on `I`. The letter `𝓘` alone is the family `E ↦ 𝓘(E)`, written `1` in statements and `one`
  in names.

### Glossary

For look-up; the words from *family* on belong to later files of the folder.

* symbol, pattern: the value of an outcome at one site, and its restriction to a finite set of
  sites.
* partition profile (`PartitionProfile`): a chain of partitions of the sample space, one for each
  real level, made from a vector `ξ` as `EntropyCone` explains and moved by a local permutation. The
  digit profiles of later folders are another notion.
* centered point (`IsCentered`): a member of a given closed invariant subcone, orthogonal as above.
* obtuse, sees (in later comments): `x` is obtuse to `w` if `⟪x, w⟫ ≤ 0`; `w` sees `⟪x, w⟫` of `x`.
* information point `𝓘(Z)` (`info`): the point of a variable; `‖𝓘(Z)‖²` is the entropy of `Z`.
* opposite information point `𝓘⁻(Z)` (`oppositeInfo`): a substitute for `-𝓘(Z)`.
* family (`CenteredFamily`): an equivariant map `E ↦ x E` from uniform variables to centered points.
* pull-back `x ∘ f` (`comap`): `E ↦ x (f E)`, for `f` with fibres of equal size.
* push-forward `f_* x` (`map`): the family whose pull-back is nearest to `x`; its value is
  `P_(f E) (x E)`.
* independent sum `x ⊗ y` (`prod`): `(E, D) ↦ x E ∔ y D`, a family on the product.
* mass: `⟪x, 𝓘⟫`, additive in `x` (`inner_coneAdd_one`); the analogue of the integral.
* order `x ≤_f y` (`LeAlong`), `y` absorbs `f` in `x`: `x (E + f D) ∔ y D = x E ∔ y D`; `≤` is the
  case `f = id`, and `x ≤ x` can fail.
* self-absorbing (`IsSelfAbsorbing`): `x ≤ x`, and `x ≤ ϱ 𝓘` for some `ϱ`.
* meet and join along `g` (`meetAlong`, `joinAlong`): for `g = id` and self-absorbing families, the
  infimum `x ∧ y` and the supremum `x ∨ y`.
* indicator (`Indicator`): `e ≤ e ≤ 𝓘` and `⟪e, 𝓘⟫ = ‖e‖²`, such as `𝓘(E mod H)`. Indicators form a
  lattice, with images (`restrict`) and preimages (`preimage`) along homomorphisms.
* step (`step`): the greatest indicator `e` with `θ e ≤ x`, like the set `{x ≥ θ}` of a function. It
  is a family, not a step (subspace) of a value `x E`.
-/

section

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

end

/-!
## The information point of a random variable

This section attaches to a local random variable `Z` the point `𝓘(Z)`, whose inner products imitate
entropies; the step *Digits* cuts `𝓘(E)`, for `E` uniform mod `pⁿ`, by digit. `X` is an entropy cone
(`EntropyCone`), with sum `∔` and an action of the local permutations of the sample space. A
variable is *local* if it is a function of the pattern on a finite set `I` of sites, the restriction
of an outcome to `I`. The axioms give a point `F(I)`, that of the coefficients `1` on `I` and `0`
elsewhere (`block 1 I`). Then `𝓘(Z) = info X Z` is the point nearest to `F(I)` among those that
depend only on `Z`, for any `I` that determines `Z` (`info_eq_condProj`). For the pattern on `I` it
is `F(I)` (`info_pattern`), so `F I` and `info X (pattern I)` are the same point. Example: for `E`
uniform mod `p²`, `‖𝓘(E)‖² = 2 log p` and `⟪𝓘(E), 𝓘(E mod p)⟫ = ‖𝓘(E mod p)‖² = log p` (see
`Entropy`).

Main result: `𝓘(Z, Z') = 𝓘(Z) ∔ 𝓘(Z')` for independent `Z`, `Z'` (`info_pair`, `info_tuple`); move
the variables to disjoint sets of sites and project term by term. Passing from `Z` to a function
`Z'` of it moves the point by at most `√(‖𝓘(Z)‖² - ‖𝓘(Z')‖²)` (`dist_info_sq_le`), and for uniform
`Z` one has `⟪𝓘(Z), y⟫ ≥ 0` for centered `y` on finitely many sites (`inner_info_nonneg`).
-/

section

open Function Discrete CatZeroCone
open scoped NNReal RealInnerProductSpace
namespace ModP
open EntropyCone
variable {X : Type*} [CatZeroCone X] [EntropyCone X] {α β : Type} {Z : SampleSpace → α}
  {Z' : SampleSpace → β} {y : X} {I J : Finset Site} {g : LocalPerm}
local notation "F" I:max => point X (PartitionProfile.block 1 I)
variable (X Z) in
/-- The information point `𝓘(Z)` of a local variable `Z`: the point nearest to `F(I)` among those
that depend only on `Z`, for a finite set `I` of sites that determines `Z`; the choice of `I` does
not matter (`info_eq_condProj`). It imitates the conditional expectation of `F(I)` given `Z`. For
`Z` the pattern on `I` it is `F(I)`, and its squared norm is the entropy of `Z`
(`ModP.norm_info_sq`). -/
noncomputable def info : X :=
  condProj Z (F (Classical.epsilon fun I => Z.FactorsThrough (pattern I)))

/-- The information point `𝓘(Z)` is centered (`IsCentered`): it lies in the subcone where points on
independent variables are orthogonal, like random variables of mean zero. -/
instance : IsCentered (info X Z) := by sorry

end ModP

end

/-!
## The squared norm of the information point is the entropy

This section justifies the name *entropy cone* and fixes all masses in the step *Digits*. `X` is an
entropy cone, with sum `∔`, and a local variable `Z` (a function of finitely many sites) has the
point `𝓘(Z) = info X Z`. On a finite set `Γ`, `infoComp X κ` is the family `E ↦ 𝓘(κ E)`, and `1` or
`𝓘[Γ]` is the family `𝓘 : E ↦ 𝓘(E)`. The mass of a family `y` is `⟪y, 𝓘⟫`.

Main result (`norm_info_sq`): `‖𝓘(Z)‖²` is the entropy `H(Z)`, in natural logarithms. For `Z`
uniform on `N` values, `‖𝓘(Z)‖²` grows with `N`, and its values at `N` and `N'` add up to that at
`N N'`; it is `log 2` for `N = 2` by an axiom, so it is `log N` (`norm_one_sq`). Any other `Z` is
`κ E` for a uniform `E`, and is reached through the *tables* of `κ`, the maps of `Γ` to itself that
keep each point in its fibre (`Table`). For `N = |Γ|`, counting gives
`log |tables| = N (log N - H(Z))`; with fibres of sizes `2` and `1` there are `4` tables, and
`H(Z) = log 3 - (2/3) log 2`. The bound `‖𝓘(Z)‖² ≤ H(Z)` comes from the Efron–Stein inequality, and
the reverse bound from subtracting `𝓘(Z)` from itself; see the two sections. Hence changes of small
entropy move points little (`dist_info_pair_le`). `New.Lift` and `New.Zeta` read this section.
-/

section

open Function Finset Real Discrete CatZeroCone
open Fintype (card)
open scoped NNReal RealInnerProductSpace
namespace ModP
variable {X : Type*} [CatZeroCone X] [EntropyCone X] {α β γ Γ Δ : Type}
  [Fintype Γ] [Nonempty Γ] [Fintype Δ] [Nonempty Δ] {Z : SampleSpace → α} {Z' : SampleSpace → β}
/-- **The squared norm of the information point is the entropy**: `‖𝓘(Z)‖² = H(Z)` for every local
variable `Z`. -/
theorem norm_info_sq (hZ : DependsOnFinite Z) : ‖info X Z‖ ^ 2 = entropy Z := by sorry

/-- For local `Z`, `Z'` the distance of `𝓘(Z, Z')` and `𝓘(Z')` is at most `√H(Z)`. -/
theorem dist_info_pair_le (hZ : DependsOnFinite Z) (hZ' : DependsOnFinite Z') :
    dist (info X (pair Z Z')) (info X Z') ≤ √(entropy Z) := by sorry

/-- If two local variables determine each other given a local `V`, their information points are
within `2 √H(V)`. -/
theorem dist_info_le_of_iff {V : SampleSpace → γ} (hZ : DependsOnFinite Z)
    (hZ' : DependsOnFinite Z')
    (hV : DependsOnFinite V) (h : ∀ ω ω', V ω = V ω' → (Z ω = Z ω' ↔ Z' ω = Z' ω')) :
    dist (info X Z) (info X Z') ≤ 2 * √(entropy V) := by sorry

end ModP

end
