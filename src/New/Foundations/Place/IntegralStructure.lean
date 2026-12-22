import New.Foundations.RankModule.Filtration
import New.Foundations.Place
import Lib.CatZero
import Lib.ValuedLattice.RealFiltration
import New.Foundations.Filtration

/-!
# Integral structures, reduction and local pairings
-/

/-!
## Integral structures and the index of a matrix

In step 4 (adelic model) each subspace over a number field gets its integral points at a prime. This
file defines such an assignment, an *integral structure* `L`, and the *index*, which measures its
failure to commute with images and enters the term of a prime in the slope inequality. The model: a
subspace `S` of `ℚ ^ ι` has the lattices `lat S n = (S ∩ o ^ ι) + π ^ n o ^ ι`, with `o = ℤ_p`,
`π = p`. In general a ring `O` (here `ℤ`) maps to a ring `K` (here `ℚ`), the scalars of the
subspaces (`M`, a rank module), and to a ring `R` (here `ℤ_p`), the scalars of the lattices (`P`, a
place module). So a matrix `t` over `O` acts on both sides, as `t.mapAlgebraMap K` and
`t.mapAlgebraMap R`. In step 4, `K` is a number field, `O = 𝓞 K`, and `R` holds all algebraic
integers, so that `𝔽̄_p` acts on `o / π o`. Then `o` is no discrete valuation ring: picture a
valuation ring `V` of `K̄` above the prime, with `V / π ^ s V` of length `s`. The ring `V / π V` is
no field, but it contains `𝔽̄_p`.

One has `t (lat S n) + π ^ n o ^ κ ≤ lat (t S) n`, and the index of `t` on `S` modulo `π ^ n` is the
length of the quotient (`truncatedIndex`). Main results: it grows with `n` (`truncatedIndex_mono`),
its supremum is the index (`index`), and it bounds the error when conditions on `t S` or on
`S ∩ ker t` are counted on `S` (`conditions_map_sub_mem_Icc`, `conditions_infKer_sub_mem_Icc`).
`Place.Reduction` comes next.
-/

section

open ValuedModule RankModule MetricLattice Matrix
variable {O K R : Type} [CommRing O] [CommRing K] [Algebra O K] [CommRing R] [Algebra O R]
  {ι κ ρ : Type} [Fintype ι] [Fintype κ] [Fintype ρ]
namespace PlaceModule
variable (O) in
/-- Let `M` be a rank module over a ring `K` and `P` a place module over a ring `R`, both
`O`-algebras. An integral structure imitates `S ↦ S ∩ ℤ_(p) ^ ι` for subspaces `S` of `ℚ ^ ι`, read
modulo the powers of `p`. It is a `Reduction` of `M` to the generic fibre of `P`. Here that word
only names the following three fields; the map itself plays the passage from `ℚ` to `ℚ_p`.
* `app`: each subspace `S` has a ray (`IsRay`) of lattices `lat S n`.
* `isLax`: a matrix over `O` that maps `S` into `T` maps `lat S n` into `lat T n`.
* `val_sub`: differences of dimensions are preserved, so the ray of `S` has the rank `dim S`. -/
structure IntegralStructure (P : PlaceModule R) (M : RankModule K) extends
  M.Reduction (algebraMap O R) P.genericFibre

namespace IntegralStructure
variable {P : PlaceModule R} {M : RankModule K} (L : P.IntegralStructure O M)
/-- The lattice `lat S n`, the member at depth `n` of the ray of `S`. It plays
`(S ∩ o ^ ι) + π ^ n o ^ ι`. -/
def lattice (S : M.Sub ι) : ℕ → P.Sub ι := (L.app S).1

theorem isRay (S : M.Sub ι) : IsRay (L.lattice S) := by sorry

/-- The ray of `S` has the rank `dim S`: the log volume of `lat S n` is `n (dim S - |ι|)`. -/
theorem val_lattice (S : M.Sub ι) (n : ℕ) : val (L.lattice S n) = n * (dim S - Fintype.card ι) := by sorry

/-- A matrix over `O` that maps one subspace into another does the same to their lattices. -/
theorem isLax_lattice (n : ℕ) : IsLax (algebraMap O R) (L.lattice · n) := by sorry

section Index
variable (t : Matrix κ ι O) (S : M.Sub ι)
/-- The index modulo `π ^ n` of the matrix `t` on `S`:
`val (lat (t S) n) - val (t (lat S n) + B_n)`, with `B_n = π ^ n o ^ κ`. It imitates the length of
`lat (t S) / t (lat S)` modulo `π ^ n`. For `t = (a)`, `a ≠ 0`, on the line `S = K` it is the
minimum of `n` and the order of `a`. -/
noncomputable def truncatedIndex (n : ℕ) : ℝ :=
  val (L.lattice (S.map (t.mapAlgebraMap K)) n) - val
    ((L.lattice S n).mapSup (t.mapAlgebraMap R) (P.ball n κ))

/-- The index of the matrix `t` on `S`, the supremum over `n` of the indices modulo `π ^ n`. It
imitates the length of `lat (t S) / t (lat S)`, so it is the logarithm of a group index, in the unit
in which `o / π o` has length one. For `t = (a)`, `a ≠ 0`, on `S = K` it is the order of `a`.

In finite rank the indices modulo `π ^ n` are bounded. With real dimensions they are means over
infinitely many lines, and the axioms give no bound. If there is none, `⨆` has the junk value `0`,
so the theorems on `index` assume `HasFiniteIndex`. Step 4 deduces the bound from its height on
subspaces (`AdelicModel.Presentation.hasFiniteIndex`). -/
noncomputable def index : ℝ := ⨆ n, L.truncatedIndex t S n

local notation:max "Y[" m "]" =>
  Sub.infComap (lattice L S m) (Matrix.mapAlgebraMap R t) (ball P (m : ℕ) κ)
local notation:max "Z[" m "]" => lattice L (Sub.infKer S (Matrix.mapAlgebraMap K t)) m
variable {n k : ℕ}
end Index
end IntegralStructure
end PlaceModule

end

/-!
## Reduction modulo powers of the uniformiser

This section reduces subspaces modulo `π ^ n`. The case `n = 1` gives the reduction of the adelic model
at a prime (step 4, `Model.Adelic.Reduction`), and the limit `n → ∞` gives the local height pairing
(`Place.Pairing`). As in `Place.IntegralStructure`, `M` holds the subspaces (over a ring `K`), `P`
the lattices (over a ring `R`), `O` maps to `K` and `R`, and `L` gives the lattices `lat S n`, like
`(S ∩ o ^ ι) + B_n` with `B_n = π ^ n o ^ ι`. Think of `O = ℤ`, `K = ℚ`, `R = o = ℤ_p`, `π = p`. For
`n ≥ 1` the lattices between `B_n` and `B_0`, with length divided by `n` as dimension, form a rank
module `o / π ^ n o` (`adicQuotient`), and `S ↦ Ŝ = lat S n` keeps dimensions (`reductionAlong`).

Main result (`mul_dist_map_eq_truncatedIndex`): reduction commutes with the image under a matrix
`t`, and so with the kernel (`Reduction.dist_app_infComap`), up to `i / n` dimensions, where `i` is
the index of `t` modulo `π ^ n` (`truncatedIndex`). Example: for `t = (p)` on `S = ℚ` one has `t S =
S`, but `t Ŝ = p ℤ / p ^ n ℤ`, and `i = 1`. A bounded index is thus negligible as `n → ∞`. The
sections on the adic filtration (`adicFiltration`) and the graded module (`graded`) prepare
`Place.Pairing` and can be skipped until then.
-/

section

open Filter Topology ValuedModule RankModule MetricLattice RealFiltration
open Subquotient (coe_le_coe coe_mapSup mem_hom_iff)
open scoped ENNReal NNReal RealInnerProductSpace
namespace PlaceModule
variable {O K R k : Type} [CommRing O] [CommRing K] [Algebra O K] [CommRing R] [Algebra O R]
  [CommRing k] {ι κ : Type} [Fintype ι] [Fintype κ]
section Level
variable {P : PlaceModule R} (n : ℕ) [NeZero n]
variable (P) in
/-- The lattices between `π ^ n o ^ ι` and `o ^ ι`, in all arities, as a closed family that is
stable under `t X + Y` and `X ∩ t⁻¹ Y`. They stand for the submodules of `(o / π ^ n o) ^ ι`. -/
noncomputable def ballInterval : P.Subquotient n where
  carrier ι _ := Set.Icc (P.ball n ι) (P.ball 0 ι)
  isClosed _ _ := isClosed_Icc
  mapSup_infComap_mem t X hX Y hY := by
    -- The matrix `t` preserves the two balls.
    have image : X.mapSup t Y ≤ P.ball 0 _ :=
      Sub.mapSup_le_iff.2 ⟨mem_hom_of_le_ball hX.2 le_rfl t, hY.2⟩
    exact ⟨⟨hY.1.trans (Sub.right_le_mapSup ..), image⟩,
      ball_le_infComap t hX.1 hY.1, (Sub.infComap_le_left ..).trans hX.2⟩
  boundedOrder ι _ :=
    have : Fact (P.ball n ι ≤ P.ball 0 ι) := ⟨ball_antitone n.cast_nonneg⟩
    inferInstance
  val_top := by simp [val_ball]

variable (O P) in
/-- The rank module `o / π ^ n o` over `O`. Its subspaces are the lattices between `π ^ n o ^ ι` and
`o ^ ι`, and the dimension is the length (the log volume relative to `π ^ n o ^ ι`) divided by `n`,
so that the whole space has dimension one. -/
noncomputable def adicQuotient : RankModule O := (P.ballInterval n).rankModule (algebraMap O _)

variable {n}
variable (P) in
/-- The symmetries of `P` act on the submodules of `(o / π ^ n o) ^ ι`: they fix each
`π ^ s o ^ ι`, so they map the lattices between `π ^ n o ^ ι` and `o ^ ι` to such lattices. The
quotient is regarded as a module over `k` through `ℓ`. -/
noncomputable def quotientAction (ℓ : k →+* _) : P.symmetries →*
    ((P.ballInterval n).rankModule ℓ).Hom ((P.ballInterval n).rankModule ℓ) :=
  (P.ballInterval n).action ℓ P.symmetries.subtype fun g ι _ A mem => by
    simpa only [app_ball] using! g.1.isLax.monotone.mapsTo_Icc mem

variable (O P n ι) in
/-- The adic filtration `Ξ` of `(o / π ^ n o) ^ ι`: it gives a vector its `π`-adic depth less `n`.
Its step at an integer `k` with `-n ≤ k ≤ 0` is the ball `π ^ (n + k) o ^ ι`, the part that
`π ^ (-k)` kills. So its jumps are `-n, …, -1`, with graded pieces of dimension `|ι| / n`. The depth
`n - (-k).toNat`, a difference of natural numbers, is `n + k` moved into `[0, n]`.
The constant `n` cancels in the pairings made from `Ξ`; it is taken off so that a larger submodule
has a smaller total weight. -/
noncomputable def adicFiltration : RealFiltration ((P.adicQuotient O n).Sub ι) :=
  .ofInt (m := -n) (n := 1)
    (s := fun k => ⟨P.ball (n - (-k).toNat : ℕ) ι,
      ball_antitone (by omega), ball_antitone (by omega)⟩)
    (fun _ _ _ => coe_le_coe.1 (ball_antitone (by omega)))
    (Subtype.ext (congrArg (P.ball · ι) (by omega)))
    (Subtype.ext (congrArg (P.ball · ι) (by omega)))

end Level
namespace IntegralStructure
variable {M : RankModule K} {P : PlaceModule R} (L : P.IntegralStructure O M) {σ : O →+* k}
variable (n : ℕ) [NeZero n]
section Scalars
variable {ℓ : k →+* R ⧸ (P.ballInterval n).annihilator} (above : ℓ.comp σ = algebraMap O _)
/-- The reduction modulo `π ^ n` along a map `σ` from the ring of scalars `O` to a ring `k`. It
sends a subspace `S` to its integral points modulo `π ^ n` (the lattice `lat S n`, which imitates
`(S ∩ o ^ ι) + π ^ n o ^ ι`), read as a `k`-submodule of `(o / π ^ n o) ^ ι`. The ring map `ℓ` makes
`k` act on `o / π ^ n o`, in such a way that `σ a` acts like `a` for each `a` in `O` (`above`). For
`n = 1` and a residue field `k` this is the reduction of subspaces modulo a prime. -/
noncomputable def reductionAlong : M.Reduction σ ((P.ballInterval n).rankModule ℓ) :=
  let red {ι} [Fintype ι] (S : M.Sub ι) : ((P.ballInterval n).rankModule ℓ).Sub ι :=
    ⟨L.lattice S n, (L.isRay S).mem_Icc n⟩
  { app := red
    isLax := ⟨fun t S T maps => (mem_hom_iff (A := red S) (B := red T) congr(t.map $above)).2
      ((L.isLax_lattice n).mem_hom t maps)⟩
    val_sub S T := (Subquotient.val_sub (red S) (red T)).trans <| by
      simp [red, val_lattice, ← mul_sub, NeZero.ne] }

variable (t : Matrix κ ι O) (S : M.Sub ι)
end Scalars
/-- The reduction modulo `π ^ n`, `S ↦ Ŝ = lat S n` in `(o / π ^ n o) ^ ι`, a module over `O`. It
preserves dimensions. -/
noncomputable def reduction : M.Reduction (.id O) (P.adicQuotient O n) :=
  L.reductionAlong n rfl

end IntegralStructure
end PlaceModule

end

/-!
## The pairing of two filtrations at a place

This is the main file of the folder (*Basics* of the overview). It defines the local term `b (y, x)`
at one place of a height pairing of two filtrations. The model: `K` is a discretely valued field
with ring `o` and uniformiser `π`, and `x` has the steps `x_a ⊆ K ^ ι`. If a basis `e_i` of `o ^ ι`
is adapted to `x`, with integer jumps `a_i`, the *Rees lattice* is
`E = ⨁ π ^ (-a_i) o e_i = ∑_k π ^ (-k) (x_k ∩ o ^ ι)`. The *degree change* of a subspace `S` is the
length `val (S ∩ E) - val (S ∩ o ^ ι)`, and `b (y, x)` integrates it over the steps of `y`. In the
file only the lattices `lat S n` of an `IntegralStructure` exist, so `b` is a limit of inner
products modulo `π ^ n` (`pairing`). Hats are reductions modulo `π ^ n`, bars modulo `π`.

Main results: `b (y, x) ≤ ⟪ȳ, x̄⟫` (`pairing_le_inner_reduction`; step 6,
`Lift.FiltrationCone.LocalPairing`); and the local term of the slope inequality of step 4
(`pair_indicator_add_index_le`), which imitates `(S ∩ E) + (T ∩ E) ⊆ (S + T) ∩ E`. In the simplest
case, with `χ` the degree change, it reads `χ S + χ T ≤ χ (S ∩ T) + χ (S + T) + i`, where `i` is the
length of `lat (S + T) / (lat S + lat T)`. Step 4 sums this over the primes with the weights `log N𝔭
/ [K : ℚ]`; the indices are part of the degree there, and the sum is the finite part of
`AdelicModel.slope_inequality`. The theorem is for a filtration `x` of a rank module `W`, taken in
each coordinate of `W ^ ι`, and allows a matrix that maps one such Rees lattice into another
(`reesHom`). The indices are assumed to be finite, as they are in the model. In finite rank the part
that does not involve the index is known (Cornut 2018, 5.2.12–14).
-/

section

open Filter Topology Set MeasureTheory MetricLattice CatZeroCone RealFiltration
  ValuedModule RankModule FiltrationPairing
open scoped NNReal RealInnerProductSpace
namespace PlaceModule.IntegralStructure
variable {O K R ι κ : Type} [CommRing O] [CommRing K] [Algebra O K] [CommRing R] [Algebra O R]
    [Fintype ι] [Fintype κ]
  {M : RankModule K} {P : PlaceModule R} (L : P.IntegralStructure O M)
  (y x : RealFiltration (M.Sub ι))
section Level
/-- The *Rees filtration* of a filtration `x` records its Rees lattice
`E = ∑_k π ^ (-k) (x_k ∩ o ^ ι)` modulo `π ^ n`. It is a filtration of `(o / π ^ n o) ^ ι`: in the
model of a valued field its step at an integer `a` is the image of `π ^ (n + a) E ∩ o ^ ι`. It is
defined as the sum `Ξ ∔ x̂` of the adic filtration `Ξ` (images of the `π ^ k o ^ ι`) and the
reduction `x̂` (images of the `x_k ∩ o ^ ι`, given by `L.lattice`). The sum adds jumps, so its step
at `a` contains all `Ξ_k ∩ x̂_(a - k)`. In rank one, if `x` has the jump `c`, then `E = π ^ (-c) o`,
and `Ξ ∔ x̂` is `Ξ` with all jumps raised by `c`. Example: `n = 2`, and `x` has the jump `1` on the
line through `e₁` and `0` on the quotient of `K ^ 2`. Then `E = π⁻¹ o e₁ + o e₂`. The steps of `Ξ`
at `-2, -1, 0` are the images of `o ^ 2`, `π o ^ 2`, `0`, and those of `Ξ ∔ x̂` at `-2, -1, 0, 1`
are the images of `o ^ 2`, `o e₁ + π o e₂`, `π o e₁`, `0`. -/
noncomputable def reesFiltration (n : ℕ) [NeZero n] :
    RealFiltration ((P.adicQuotient O n).Sub ι) :=
  P.adicFiltration O ι n ∔ x.map (L.reduction n).subspaceHom

variable (n : ℕ+) {k : Type} [CommRing k] {σ : O →+* k}
  {ℓ : k →+* R ⧸ (P.ballInterval 1).annihilator} (above : ℓ.comp σ = algebraMap O _)
end Level
/-- **The pairing at a place** of two filtrations `y`, `x` by subspaces: `b (y, x)` is the limit of
`⟪ŷ, Ξ ∔ x̂⟫ - ⟪ŷ, Ξ⟫` as `n → ∞`. Here hats are reductions modulo `π ^ n`, `Ξ` is the adic
filtration, and `Ξ ∔ x̂` records the Rees lattice `E` of `x`. The terms are bounded by `‖x‖ ‖y‖`, so
a limit along an ultrafilter exists. The pairing has the factor `ν = 1`: it counts lengths.

In the model, let `x` have integer jumps in `[0, r]` and `y = 1_S`. The term is the sum over `c ≥ 1`
of `1 / n` times the difference of the lengths of the parts of `Ŝ` in the steps `c - n` of `Ξ ∔ x̂`
and of `Ξ`. For `r ≤ c ≤ n` this difference is the length of `(S ∩ π ^ c E) / (S ∩ π ^ c o ^ ι)`,
which does not depend on `c`, and the other `c` contribute `O(1 / n)`. So
`b (1_S, x) = val (S ∩ E) - val (S ∩ o ^ ι)`; for example `b (1_S, 1_T) = dim (S̄ ∩ T̄)`. -/
noncomputable def pairing : FiltrationPairing (M.Sub ι) 1 :=
  .ofTower (L.reduction · |>.subspaceHom) (P.adicFiltration O ι ·)

variable {x}
/-- The matrices `t` over `O` with `t (S ∩ E ^ ι) ≤ F ^ κ`, where `S` is a subspace of `W ^ ι`,
`E = ∑_k π ^ (-k) (x_k ∩ o)` is the Rees lattice of the filtration `x` of `W` and `F` is that of
`z`. Modulo `π ^ n` the lattices `E ^ ι` and `F ^ κ` are recorded by their Rees
filtrations (`reesFiltration`). So this asks, for all `n ≥ 1` and on the reduction of `S`, that `t`
map each step of the first filtration into the same step of the second. For example every matrix
does so if `x = z` (`mem_reesHom_self`). In the model this condition implies the inclusion, and for
`S = W ^ ι` and integer jumps it is equivalent to it. For other `S` it can be stronger, as small `n`
count too. -/
noncomputable def reesHom (S : M.Sub ι) (x z : M.Filtration) : Submodule O (Matrix κ ι O) :=
  ⨅ (n : ℕ+) (a : ℝ), ((L.reduction n).app S ⊓ (L.reesFiltration (x.pow ι) n).step a).hom
    ((L.reesFiltration (z.pow κ) n).step a)

end PlaceModule.IntegralStructure

end
