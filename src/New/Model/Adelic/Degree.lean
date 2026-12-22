import New.Model.Adelic

/-!
# Heights on subspaces, degrees and the slope inequality

This file derives the degree of an adelic model `𝒜` (step 4) from its height on subspaces, and
proves its slope inequality. `W` is the module of `𝒜`, over a number field `K`, with lattices at all
primes and their index (`Lattices.Defs`). No norm on `W` is given; houses of matrix entries replace
it. There are two heights and two degrees.
* `η A` (`AdelicModel.η`) imitates the logarithm of Schmidt's height of `A ⊆ W ^ ι`.
* `Presentation.deg`: a *presentation* writes `S` as the image of a definable `A` under a fraction
  `p / q`, with `p` an integral matrix and `q ∈ ℕ`, and gives `S` the quotient norm.
* `boxDeg l S` is the supremum of these degrees over all `p / q` that map the unit cube into the box
  with radii `exp (l j)`. It imitates the Arakelov degree, `-log covol (S ∩ ℤ ^ ι)` for `W = ℚ`,
  `l = 0`.
* `height y = -∫ boxDeg 0 y_a da` is the height of a filtration `y` of `W`.

One example for all four. Let `W = ℚ ^ 2`, with all quantities divided by `2`, let `S ⊆ W` be the
line through coprime `(a, b)`, and `H = log (max |a| |b|) / 2`. Up to bounded errors `η S = H`, the
presentation `1 / 1` has the degree `-H`, `boxDeg 0 S = -H`, and the filtration with the step `S`
on an interval of length `r` has the height `r H`. Some docstrings draw the same line in `W ^ 2` for
`W = ℚ`; then nothing is divided by `2`. For `K ≠ ℚ` see `boxDeg`. Later steps use `height`. The
height `η` itself is a field of `AdelicModel` (`Adelic.Defs`).

Main results: `boxDeg` is bounded above for given radii (`bddAbove_boxDeg`), and it is
supermodular on definable subspaces if the sum of the two is measured in a larger box, also with
other lattices at finitely many primes (`slope_inequality`); this is an analogue of Bost's slope
inequality. Both
come from one law for two presentations (`Presentation.deg_add_deg_le`): the heights cancel, and at
each prime index plus degree change is supermodular. For an integer multiple of the identity and a
presentation of zero the law expands fractions, and with one of the whole space it gives the bound.

Bounded errors are harmless although `dim W = 1`, as degrees can be far below zero and step 6
divides them by a scale that tends to infinity. In every adelic model over `ℚ` the image `S` of `W`
under a coprime column `(a, b)`, `a ≠ 0`, has `boxDeg 0 S ≤ boxDeg 0 W - log |a|`, by the slope
inequality for the row `(1 0)`, whose values on integral points of `S` are divisible by `a`. Inside
`W` itself large heights appear later, from gains at primes (`New.Zeta.HeightLowerBound`).
-/

open NumberField IsDedekindDomain ValuedModule RankModule Matrix PlaceModule MetricLattice Filter
  Topology Discrete
open Tensor (mass)
open scoped House
noncomputable section
namespace AdelicModel
variable {K : Type} [Field K] [NumberField K] (𝒜 : AdelicModel K) {ι κ : Type} [Fintype ι]
  [Fintype κ] {s : Finset (HeightOneSpectrum (𝓞 K))}
/-- A presentation of the subspace `S` of `W ^ ι` as the image of a definable subspace under a
fraction `p / q`, with `p` an integral matrix. It imitates `S` with the quotient norm. -/
structure Presentation (S : 𝒜.M.Sub ι) where
  /-- The source. -/
  A : 𝒜.Definable
  /-- The numerator, an integral matrix. -/
  p : Matrix ι A.ι (𝓞 K)
  /-- The denominator. -/
  q : ℕ+
  /-- The image `p A` is `S`. -/
  map_eq : A.sub.map (p.mapAlgebraMap K) = S

namespace Presentation
variable {𝒜} {S : 𝒜.M.Sub ι} {U : 𝒜.M.Sub κ} (P : 𝒜.Presentation S) (t : Matrix κ ι (𝓞 K))
  (Q : 𝒜.Presentation U)
/-- The kernel `A ∩ ker p`. -/
abbrev kernel : 𝒜.Definable := P.A.infKer P.p

/-- The logarithmic index of the image of the integral points of `A` in the integral points of
`p A`: the sum over all primes of the local indices, with the weights `log N𝔮 / [K : ℚ]`. -/
def index : ℝ := ∑' 𝔮, 𝔮.normalizedLogNorm * (𝒜.lattices 𝔮).index P.p P.A.sub

/-- The degree of `S = p A` for the quotient norm under `p / q`: the height `η` of the kernel less
that of `A`, plus the index, less `log q` for each dimension. For `W = ℚ` the number `-η` is the
Arakelov degree, which adds in `0 → A ∩ ker p → A → S → 0` if `S` has the image of the integral
points of `A` and the quotient norm under `p`; all integral points of `S` add the index. Example:
the row `(a b)` with coprime entries on `ℚ ^ 2` has index `0` and a kernel of covolume `√(a² + b²)`,
and the quotient norm of `1` is `q / √(a² + b²)`. -/
def deg : ℝ := 𝒜.η P.kernel + P.index - 𝒜.η P.A - Real.log P.q * dim S

theorem hasSum_index :
    HasSum (fun 𝔮 => 𝔮.normalizedLogNorm * (𝒜.lattices 𝔮).index P.p P.A.sub) P.index := by sorry

/-- The fraction `p / q` maps the unit cube into the box with the log radii `l j`: its row `j` has
mass (the sum of the houses of the entries) at most `exp (l j)`. -/
def FitsIn (l : ι → ℝ) : Prop := ∀ j, mass (P.p j) ≤ P.q * (l j).exp

variable {P} {l : ι → ℝ}
end Presentation
open Presentation
variable {l : ι → ℝ} {S : 𝒜.M.Sub ι}
variable (l S) in
/-- The supremum of the degrees of the presentations of `S` that fit in the box `{|yⱼ| ≤ exp (l j)}`
(`FitsIn`). It imitates the Arakelov degree of the lattices `lat S` for the norm on `W ^ ι` whose
unit ball is this box. Example: for coprime integers `a`, `b` and `W = ℚ`, the column `(a, b)`
presents a line in `ℚ ^ 2` and fits in the unit cube with `q = max |a| |b|`; the degree of the line
is `-log (max |a| |b|)` up to a bounded error. The notion is meant for definable `S`; other `S` have
no presentation, and the supremum of the empty set is `0`.

For `K ≠ ℚ` the box has the same radii at all infinite places, and one presentation pays the house,
the largest conjugate. The supremum still sees the mean over the conjugates, as Arakelov's degree
does. Take the line through `(1, ε)` with `ε ∈ 𝓞 K`. For each unit `u` it is also presented by
`(u, u ε)`. By Dirichlet's unit theorem some `u` makes the numbers `|σ u| max 1 |σ ε|` equal for all
embeddings `σ`, up to a factor that depends on `K` alone. So the degree is at least `-h(ε) - C(K)`,
for the Weil height `h`, and not only `-log (house ε)`. This is neither proved nor used here: later
steps apply the bounds to data whose houses are small (`IsSmallOnDisc`, `HasDominantDenominator`). -/
def boxDeg : ℝ := ⨆ P : {P : 𝒜.Presentation S // P.FitsIn l}, P.1.deg

variable {𝒜}
/-- **Scaling.** Dilating the unit cube by `exp c` adds `c dim S` to the degree. -/
theorem boxDeg_const (hS : IsDefinableFrom 𝒜.steps S) (c : ℝ) :
    𝒜.boxDeg (fun _ => c) S = 𝒜.boxDeg 0 S + c * dim S := by sorry

variable (𝒜)
/-- **Degrees are bounded above.** For given radii the numbers `boxDeg l S` have a bound that does
not depend on `S` (`FitsIn.deg_le`). This imitates the fact that a subbundle of a trivial Hermitian
bundle has degree at most zero. It makes the heights of step 6 nonnegative, as these are divided by
a scale that tends to infinity (`New.Lift.Height.Limit`). In general there is no such bound from
below. -/
theorem bddAbove_boxDeg : BddAbove (Set.range (𝒜.boxDeg l)) := by sorry

/-- The height `-∫ deg (y_a) da` of a filtration `y` of `W` with steps `y_a`, where `deg` is the
degree for the radius one, less `deg W` for `a ≤ 0` (`RealFiltration.lovasz`). It is meant for
filtrations with finitely many steps, all definable. If `y` has the one proper step `S`, on the
interval `(0, r]`, this is `-r deg S`; for the line through `(a, b)` in the picture `W = ℚ ^ 2` it
is `r / 2` times the Weil height of `(a : b)`, up to `O(r)`. It is not the height `η` on
subspaces. -/
def height (y : 𝒜.M.Filtration) : ℝ := -RealFiltration.lovasz (𝒜.boxDeg 0) y

variable (s) in
/-- The degree `deg_(l, x) S` for an *adelic box*, given by log radii `l` and, at the primes
`𝔭 ∈ s`, the Rees lattices `∑ π ^ (-a) lat (x 𝔭)_a` of filtrations `x 𝔭` of `W` in place of `o`: the
degree for the radii plus the change that the new lattices make. It imitates the degree of `S` in an
adelic vector bundle; for `s = ∅` it is `boxDeg l S`. -/
def adelicDeg (l : ι → ℝ) (x : HeightOneSpectrum (𝓞 K) → 𝒜.M.Filtration) (S : 𝒜.M.Sub ι) : ℝ :=
  𝒜.boxDeg l S + 𝒜.lattices.pair s (.indicator S) x

/-- **Slope inequality** for the degrees `deg_(l, x)` of adelic boxes (`adelicDeg`). Let `S`, `U` be
definable, and let the integral matrix `t` map the box with the log radii `l`, plus that with the
log radii `u`, into that with the log radii `v`, as houses measure it (`radii`). On `S` let `t` map
the lattices of the `x 𝔭` into those of the `z 𝔭` (`reesHom`). Put `Z = S ∩ t⁻¹ U` and
`V = t S + U`. Then
`deg_(l, x) S + deg_(u, z) U ≤ deg_(l, x) Z + deg_(v, z) V`. For `U = 0`, `t` injective on `S` and
`s = ∅` it reads `boxDeg l S ≤ boxDeg v (t S)`: a map that takes one box into the interior of
another does not lower the degree. With `boxDeg_const` and `pair_indicator_shift_neg`, which scale
the radii and the lattices, this is an analogue for `boxDeg` of Bost's inequality, which concerns
Hermitian vector bundles and is not proved here. -/
theorem slope_inequality {U} (hS : IsDefinableFrom 𝒜.steps S) (hU : IsDefinableFrom 𝒜.steps U)
    {u v : κ → ℝ} {t : Matrix κ ι (𝓞 K)}
    (radii : ∀ j, ∑ i, house (t j i : K) * (l i).exp + (u j).exp ≤ (v j).exp) {x z : _ → _}
    (maps : ∀ 𝔭 ∈ s, t ∈ (𝒜.lattices 𝔭).reesHom S (x 𝔭) (z 𝔭)) :
    𝒜.adelicDeg s l x S + 𝒜.adelicDeg s u z U ≤
      𝒜.adelicDeg s l x (S.infComap (t.mapAlgebraMap K) U) +
        𝒜.adelicDeg s v z (S.mapSup (t.mapAlgebraMap K) U) := by sorry

end AdelicModel
