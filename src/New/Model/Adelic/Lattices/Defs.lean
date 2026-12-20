import Lib.NumberField.Prime.Weight
import New.Foundations.Place.Pairing
import New.Model.Gaussian.Model.Laws

/-! Selected declarations from abc-lean, with longer proofs omitted. -/

open NumberField IsDedekindDomain ValuedModule RankModule PlaceModule Matrix Finset
  Discrete.PartitionProfile
noncomputable section
variable {K : Type} [Field K] [NumberField K] {G : GaussianModel K}
/-- Lattices at the prime `𝔭`, the analogue of an integral model of `W` at `𝔭`. The picture is
`W = K ^ N` with `lat S n = S ∩ o ^ ι + π ^ n o ^ ι`, where `o` is the `N`-th power of a valuation
ring of `K̄` above `𝔭` and `ord_𝔭 π = 1`. The axioms are `π ^ n o ^ ι ≤ lat S n ≤ o ^ ι`,
`val (lat S n) = n (dim S - |ι|)`, compatibility in `n`, and `t (lat S n) ≤ lat T n` for integral
`t` with `t S ≤ T` (`IntegralStructure`). The lattices live in a `PlaceModule` over all algebraic
integers: a module with chosen submodules, their log volume `val` (the length relative to `o ^ ι`),
a base lattice `o` and operators `π ^ s` for integers `s`. All this commutes with the symmetries of
the Gaussian model `G`, whose module is `W`. -/
structure LocalLattices (G : GaussianModel K) (𝔭 : HeightOneSpectrum (𝓞 K))
    extends place : PlaceModule (𝓞 (AlgebraicClosure K)), place.IntegralStructure (𝓞 K) G.M where
  /-- The ideal `𝔭 ^ e` kills `o / π ^ e o`, that is, `𝔭 ^ e o ≤ π ^ e o`. -/
  pow_le_annihilator (e : ℕ) :
    𝔭.asIdeal ^ e ≤ (place.ballInterval e).annihilator.comap (algebraMap (𝓞 K) _)
  /-- The action of the symmetries on the lattices. -/
  placeAction : Symmetry →* place.symmetries
  /-- The map `S ↦ lat S n` commutes with the two actions. A sequence of lattices `lat S n` counts
  as a subspace of the `genericFibre`, as a subspace over the completion is the limit of such
  lattices. -/
  isEquivariant (g : Symmetry) :
    toIntegralStructure.IsEquivariant (G.action g) (place.rayAction (placeAction g))

/-- A choice of lattices at each prime of the number field. -/
abbrev GlobalLattices (G : GaussianModel K) := ∀ 𝔭, LocalLattices G 𝔭

namespace GlobalLattices
variable (L : GlobalLattices G) {ι κ : Type} [Fintype ι] [Fintype κ]
/-- The global index of the integral matrix `t` on `S`, read modulo `π ^ n` at the primes of the
finite set `s`: the sum `∑ w_𝔭 i_𝔭`, where `i_𝔭` (`truncatedIndex t S n`) is the length of
`lat (t S) n` modulo `t (lat S n) + π ^ n o ^ κ`. It imitates `log [lat (t S) : t (lat S)]`. For
`t = (a)`, `a ≠ 0`, and `S = W` the picture has `i_𝔭 = min (ord_𝔭 a) n`. -/
def index (s : Finset (HeightOneSpectrum (𝓞 K))) (n : ℕ) (t : Matrix κ ι (𝓞 K))
    (S : G.M.Sub ι) : ℝ :=
  ∑ 𝔭 ∈ s, 𝔭.normalizedLogNorm * (L 𝔭).truncatedIndex t S n

variable {t : Matrix κ ι (𝓞 K)} {S : G.M.Sub ι}
variable (s : Finset (HeightOneSpectrum (𝓞 K))) (y : RealFiltration (G.M.Sub ι))
  (x : HeightOneSpectrum (𝓞 K) → G.M.Filtration)
/-- The sum `∑ w_𝔭 b_𝔭 (y, (x 𝔭) ^ ι)` of the local pairings over the primes of a finite set `s`.
Let the Rees lattice `Λ = ∑ π ^ (-a) lat (x 𝔭)_a` of a filtration `x 𝔭` of `W` take the place of
`o`. For `y = 1_S`, with the jump `1` on `S ⊆ W ^ ι` and `0` on the quotient, `b_𝔭` is the length of
`S ∩ Λ ^ ι` relative to `lat S`, and the sum is the change in the degree of `S`. If `x 𝔭` has the
single jump `a`, then `Λ = π ^ (-a) o` and the length is `a dim S`. In general these changes are
integrated over the steps of `y`, and the sum is the fall in the height of `y`. Example: in
`W = K ^ 2`, lengths divided by `2`, let `y` have the jump `1` on the line through `(1, 0)` and `x`
the jump `e ≥ 0` on that through `(1, c)`, with `0` on the quotients. Then
`b_𝔭 (y, x) = min e (ord_𝔭 c) / 2` for an integer `c ≠ 0`: the pairing measures how close two flags
are at `𝔭`. -/
def pair : ℝ := ∑ 𝔭 ∈ s, 𝔭.normalizedLogNorm * (L 𝔭).pairing.pair y ((x 𝔭).pow ι)

end GlobalLattices
