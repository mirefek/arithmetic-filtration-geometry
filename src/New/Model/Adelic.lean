import Lib.NumberField.Primes
import New.Foundations.Place.IntegralStructure
import New.Model.Gaussian
import Lib.NumberField.House

/-!
# Adelic models, lattices and special fibres
-/

/-!
## Lattices at the primes of a number field and the global index

This is the first file of step 4 (*Adelic model*); the plan and the glossary of the folder are in
the head of `Adelic.Main`. In `Lattices` read `Defs`, `BuiltFrom`, `StepLattice`, `Hadamard`.

This section defines the finite part of the slope inequality. `K` is a number field, and `W` is a
`K`-module whose subspaces `S ⊆ W ^ ι` have a real dimension with rank–nullity and `dim W = 1` (the
rank module of a Gaussian model `G`). The picture is `W = K ^ N` with dimensions and lengths divided
by `N`; at a prime `𝔭` with uniformiser `π`, `o` is the lattice of integral points of `W`, and
`lat S` is `S ∩ o ^ ι`. The weight of `𝔭` is `w_𝔭 = log N𝔭 / [K : ℚ]`. There are three definitions.
* `LocalLattices`, `GlobalLattices`: lattices `lat S n` in the role of `lat S + π ^ n o ^ ι`.
* `index`: the weighted length of `lat (t S) / t (lat S)` modulo `π ^ n`, for an integral matrix
  `t`.
* `pair`: the change in the degree of `S`, or of the steps of a filtration, if the Rees lattice
  `∑ π ^ (-a) lat x_a` of a filtration `x` of `W` replaces `o` in each coordinate.
-/

section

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

end
end

/-!
## Prices for building subspaces

This section lists the inequalities that a height on subspaces must obey, the first move towards the
degree of the adelic model (step 4). For `S ⊆ ℚ ^ κ`, Schmidt's height `H(S) ≥ 1` is the covolume of
`S ∩ ℤ ^ κ`. If integral forms `pⱼ` map `S ∩ ℤ ^ κ` onto a lattice of index `i` in its saturation,
then `H(S ∩ ker p) ≤ H(S) ∏ (|pⱼ| + 1) / i` by Hadamard's inequality. Here `K` is a number field,
`W` is the module of a Gaussian model `G`, a subspace `S ⊆ W ^ κ` has lattices `lat S` at all primes
(`Lattices.Defs`), `|pⱼ|` sums the houses of the coefficients, and `∑ log (|pⱼ| + 1)` is the *size*
of `p`.

The height is a function on the definable subspaces of all powers of `W` (`Definable`), those
obtained from the steps of the Gaussian model by direct sums, images and kernels. From one such
subspace another is *built* (`Builds`) by adding steps as summands, imposing equations and selecting
coordinates; each move has a price, by which it may raise a logarithmic height. The steps include
`0` and `W`, and prices add up along chains of moves. Main results: prices persist beside a summand
(`directSum`), and local permutations keep them (`smul`). `Lattices.Hadamard` proves, for the
lattices of `Lattices.StepLattice`, that zero is not built from zero at a negative price, and
`Degree.Existence` derives the height from this.
-/

section

open NumberField IsDedekindDomain ValuedModule RankModule PlaceModule Matrix Finset Filter
  MetricLattice Discrete
open scoped House
noncomputable section
variable {K : Type} [Field K] {ι κ ρ : Type} [Fintype ι] [Fintype κ] [Fintype ρ]
/-- A definable subspace of some finite power `W ^ ι`, bundled with `ι` so that a height is one
function. -/
structure GaussianModel.Definable (G : GaussianModel K) where
  /-- The set of coordinates. -/
  {ι : Type}
  [fintype : Fintype ι]
  /-- The subspace of `W ^ ι`. -/
  sub : G.M.Sub ι
  mem : IsDefinableFrom G.steps sub

namespace GaussianModel.Definable
attribute [instance] fintype
variable {G : GaussianModel K} (A B : G.Definable) (g : LocalPerm)
/-- The direct sum `A ⊕ B`. -/
abbrev directSum : G.Definable := ⟨_, A.mem.directSum B.mem⟩

/-- The solutions in `A` of the integral equations `p x = 0`. -/
abbrev infKer (p : Matrix κ A.ι (𝓞 K)) : G.Definable :=
  ⟨_, A.mem.infKer (p.mapAlgebraMap K)⟩

/-- The group of local permutations, those of the sample space that involve finitely many sites,
acts on definable subspaces through the symmetries of `G`; the set of coordinates is kept. -/
instance : MulAction LocalPerm G.Definable where
  smul g A := ⟨_, G.isDefinableFrom_smul g A.mem⟩
  one_smul A := by sorry
  mul_smul g h A := by sorry

end GaussianModel.Definable
variable [NumberField K]

end
end

/-!
## Adelic models

This section defines adelic models, the goal of step 4 and the setting of the height inequalities of
steps 6 to 8: filtrations modulo `p` are lifted to such a model, and its degree bounds their
heights.

A Gaussian model over a field (`GaussianModel`) is a module `W` whose subspaces have a real
dimension, `dim W = 1`, with a filtration `F(x)` for each profile `x` (`PartitionProfile`). The
sample space is a product of finite sets, indexed by *sites* `n`; real *coefficients* `ξₙ`, almost
all zero, give a profile that plays a Gaussian variable `X = ∑ ξₙ Xₙ`, and local permutations
(`LocalPerm`, which involve finitely many sites) move it. The member `F(x)_b`, a *step*, plays the
event `{X ≥ b}`, and dimension plays probability. The definable subspaces are obtained from steps by
direct sums, images and kernels. An adelic model over a number field `K` (`AdelicModel`) adds
lattices at every prime and a height `η` on the definable subspaces, from which a degree `deg S` of
`S ⊆ W` and a height `-∫ deg y_a da` of filtrations `y` are derived (`AdelicModel.boxDeg 0`,
`AdelicModel.height`, in `Degree.SlopeInequality`). Existence is proved in `Adelic.Main`, whose head
has the plan of the folder. Later steps use four facts. Their bounded errors are harmless although
`dim W = 1`: step 6 takes sequences `y k` of filtrations and divides jumps and degrees by `k!`.
* `deg` is bounded above (`bddAbove_boxDeg`), so in the limit heights of filtrations are not
  negative, like heights of points.
* `deg U + deg V ≤ deg (U + V) + deg (U ∩ V) + 1` for definable `U`, `V`, also with local terms: the
  case of the row `r = (1)` with `l = 0`, `b = 0` of `slope_inequality_row` (`Adelic.LocalPairing`).
* The height of a filtration interpolated on `ℙ¹` is bounded (`Pencil.Capacity`, `Pencil.Law`).
* Modulo a prime the `F(x)` form a Gaussian model over `𝔽̄_p` (`Adelic.Reduction`).
-/

section

open NumberField IsDedekindDomain ValuedModule RankModule Discrete
noncomputable section
variable (K : Type) [Field K] [NumberField K]
/-- A Gaussian model over a number field, with thin tails, equivariant lattices at every prime and
an invariant height on the definable subspaces. It imitates a Hermitian vector bundle over `𝓞 K`
with its Arakelov degree, but no archimedean norm on `W` is part of the data; houses of matrix
entries replace it (`boxDeg`). For `W = K ^ N`, with all quantities divided by `N`, the lattices
would be the `S ∩ 𝓞_𝔭 ^ N` and `η` the logarithm of Schmidt's height; a line through coprime
`(a, b)` in `ℚ ^ 2` has degree `-log (max |a| |b|) / 2` up to a constant. The theorem is that such
data exist on a module that carries the filtrations `F(x)`.

The height that `Degree.Existence` constructs is not negative and at most `log 2` on each step
`F(x)_b` (the price of a step in `Builds`). No field keeps these bounds, as nothing later needs
them. Step 6 divides degrees by `k! → ∞`, so a fixed filtration with definable steps, such as
`F(x)`, has height zero in the limit whatever the finite values of `η` are
(`lipschitzHeight_point`), and so have its conditional projections `𝓘(Z)`, the points of random
variables `Z` (`lipschitzHeight_info`). Upper bounds for heights start there and move by the slope
inequality and `capacity_bound`. Large heights come from matrices whose entries grow with `k`. -/
structure AdelicModel extends GaussianModel K where
  /-- The steps generate the model: the definable subspaces are dense among all subspaces, for the
  distance `dim (S + T) - dim (S ∩ T)`. Properties of steps then extend by continuity. -/
  dense ι [Fintype ι] : Dense {A : M.Sub ι | IsDefinableFrom toGaussianModel.steps A}
  /-- The tails are thin: moving the jumps of `F(x)` outside `[-r, r]` to the nearer end moves
  `F(x)` by an exponentially small distance. The constants are not sharp; they come from Chernoff's
  bound (`GaussianLogVolume.dist_truncate_sq_le`). Step 6(b) uses it to replace filtrations by ones
  with bounded jumps, as the pencil laws need (`dist_info_truncate_le`). -/
  dist_truncate_sq_le x (r : NNReal) : dist (filtration x) ((filtration x).truncate r) ^ 2 ≤
    Real.exp (2 ^ 17 * ‖filtration x‖ ^ 2 + 5 - r)
  /-- The lattices at the primes. -/
  lattices : GlobalLattices toGaussianModel
  /-- Let `ξ`, `η` be finitely supported families of real coefficients (this `η` is not the height),
  and let `V ζ c = lat F(ζ)_c 1` be the lattice of a step modulo `π`. Then
  `V ξ a ∩ V η b ≤ V (ξ + η) (a + b) ≤ V ξ a + V η b`; `Set.uIcc V V'` is the interval from `V ⊓ V'`
  to `V ⊔ V'`. For events, `X ≥ a` and `Y ≥ b` give `X + Y ≥ a + b`, which in turn forces `X ≥ a` or
  `Y ≥ b`. The two inclusions characterise the sum of two filtrations, so the reduction modulo a
  prime is again additive in the coefficients (`AdelicModel.fibre`). -/
  lattice_step_mem_uIcc : ∀ 𝔭 ξ η a b,
    letI V ζ c := (lattices 𝔭).lattice ((filtration (.ofCoeffs ζ)).step c) 1
    V (ξ + η) (a + b) ∈ Set.uIcc (V ξ a) (V η b)
  /-- The height of a definable subspace `A ⊆ W ^ ι`. It imitates the logarithm of Schmidt's height:
  for `W = ℚ` the picture is the log covolume of `A ∩ ℤ ^ ι`. Only the three laws below are kept,
  none on renaming or selecting coordinates, as degrees use `η` only in the differences
  `η (A ∩ ker p) - η A` within one `W ^ ι` (`Presentation.deg`). An element of `Definable`
  (`Lattices.BuiltFrom`) is such an `A` bundled with `ι`; `A.directSum B` is `A ⊕ B`, and
  `A.infKer p` is `A ∩ ker p`. -/
  η : toGaussianModel.Definable → ℝ
  /-- The height adds over direct sums. -/
  η_add : ∀ A B, η (A.directSum B) = η A + η B
  /-- The equations `p x = 0` raise the height by at most the size of `p` less its index, read
  modulo `π ^ n` at the primes of any finite set `s` (`GlobalLattices.index`). This law excludes
  `η = 0`. Over `ℚ` let `A ⊆ W ^ 2` be the image of `W` under a coprime column `(a, b)`, `a ≠ 0`.
  The row `(1 0)` has size `log 2` and kernel zero on `A`, and its values on integral points are
  divisible by `a`. So `η A` is at least the height of `0 ⊆ W ^ 2` plus `log |a| - log 2`. -/
  η_infKer_add_le : ∀ (A : toGaussianModel.Definable) {κ} [Fintype κ] (p : Matrix κ A.ι (𝓞 K)) s n,
    η (A.infKer p) + lattices.index s n p A.sub ≤ η A + p.hadamardSize
  /-- The height is invariant under local permutations. Invariance comes from averaging over the
  finite groups of local permutations on finitely many sites; it is not claimed for rotations, and
  later steps do not need it. Step 6 uses it to show that conditional projections do not raise
  heights (`lipschitzHeight_condProj_le`). -/
  η_smul : ∀ (g : LocalPerm) A, η (g • A) = η A

end
end

/-!
## Reduction of an adelic model at a prime

This section reduces an adelic model `A` (`AdelicModel`) over a number field `K` modulo a prime `𝔭`
above `p`, as `S ↦ (S ∩ o ^ ι) mod 𝔭` reduces subspaces. Digits are read by filtrations modulo `p`
(step 5), and step 6 lifts them along this reduction: a *lift* of a filtration modulo a prime is a
filtration over `K` that reduces to it.

Here `W = A.M`, `F(ξ)` is the filtration of a family `ξ` of coefficients, `o` is the lattice of
integral points of `W` at `𝔭` and `ord_𝔭 π = 1`. The quotient `o / π o` is a rank module: its
subspaces are the lattices between `π o ^ ι` and `o ^ ι` (`ballInterval 1`), with the length as
dimension. All algebraic integers act on the lattices, so the algebraic closure `k` of `𝔽_p` acts on
`o / π o`. For `W = K ^ N` take `o = V ^ N` with a valuation ring `V` of `K̄` above `𝔭`, and give
`V / π ^ s V` the length `s`. The ring `V / π V` is not a field but contains `k`, and reductions of
subspaces of `W` behave as in `k ^ N`.

Main result (`AdelicModel.fibre`): for each prime `v = 𝔭`, with its residue map to `k`,
the reduced filtrations form a Gaussian model over `k`, the *special fibre*. The main axiom is
`F(ξ + η) = F(ξ) ∔ F(η)`, where `∔` adds the jumps in a basis adapted to both filtrations. The sum
is the only filtration `z` with `F(ξ)_a ∩ F(η)_b ≤ z_(a + b) ≤ F(ξ)_a + F(η)_b`, and an adelic model
has these inclusions modulo `π` (`lattice_step_mem_uIcc`). The other axioms hold as reduction keeps
dimensions and symmetries. Reduction commutes with a matrix up to its index (`dist_reductionAt_map`,
for `New.Lift.Adelic.GoodReduction`). On filtrations it acts step by step and respects the given
filtrations and the symmetries (`map_filtration`, `map_symmetry_smul`).
-/

section

open NumberField IsDedekindDomain ValuedModule RankModule PlaceModule IntegralStructure Discrete
variable {K : Type} [Field K] [NumberField K] (A : AdelicModel K) (v : HeightOneSpectrum (𝓞 K))
/-- The scalars for the reduction: the algebraic closure `k` of `𝔽_p` acts on `o / π o`. Let `r` be
the residue map `v.toResidue` to `k` at the prime `v = 𝔭`, and take lattices at `𝔭`, over the ring
`O'` of all algebraic integers and with base lattice `o`. Let `I ⊆ O'` be the annihilator of
`o / π o` (the lattices between `π o` and `o` are `ballInterval 1`). Then the natural map
`𝓞 K → O' / I` is `ℓ ∘ r` for a ring map `ℓ : k → O' / I`. The reason is that `I` contains `𝔭`, and
monic polynomials have roots in `O' / I`. -/
theorem LocalLattices.exists_ringHom_comp_eq_algebraMap
    (L : LocalLattices A.toGaussianModel v) :
    ∃ ℓ : _ →+* _ ⧸ (L.place.ballInterval 1).annihilator, ℓ.comp v.toResidue = algebraMap .. := by sorry

namespace AdelicModel
local notation "r" => reductionAlong (LocalLattices.toIntegralStructure (A.lattices v)) 1
  (Exists.choose_spec (LocalLattices.exists_ringHom_comp_eq_algebraMap A v _))
/-- **The special fibre** of an adelic model at a prime `v` of `K` over `p`, a Gaussian model over
the algebraic closure `k` of `𝔽_p`. Its rank module is `o / π o` at the prime `v`, and the
filtration of a profile `x` is that of `A` with each step `S` reduced to `(S ∩ o) mod π`
(`IntegralStructure.lattice S 1`). The action of `k` on `o / π o` is chosen by
`exists_ringHom_comp_eq_algebraMap`; on residues of `𝓞 K` there is no choice. -/
noncomputable def fibre : GaussianModel 𝔽̄_[v.p] where
  M := _
  action := (quotientAction _ _).comp (A.lattices v).placeAction
  filtration x := (A.filtration x).map (r).subspaceHom
  filtration_smul := by sorry
  filtration_nnreal_smul := by sorry
  filtration_ofCoeffs_add := by sorry
  norm_sq_eq := by sorry

/-- The reduction `S ↦ (S ∩ o ^ ι) mod π` of the subspaces of an adelic model to its special fibre
at `v`. It preserves dimensions. -/
noncomputable def reductionAt : A.M.Reduction v.toResidue (A.fibre v).M := r

/-- Reduction commutes with an integral matrix `t` up to its index. The image under `t` of the
reduction of `S` lies in the reduction of `t S`, so their distance is the difference of the
dimensions. It equals `truncatedIndex t S 1`, the length of `lat (t S) 1` modulo
`t (lat S 1) + π o ^ κ`. For `t = (a)` with `0 ≠ a ∈ 𝔭` and `S = W` both sides are `1`. -/
theorem dist_reductionAt_map {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 K)) (S) :
    dist ((A.reductionAt v).app (S.map (t.mapAlgebraMap K)))
      (((A.reductionAt v).app S).map (t.map v.toResidue)) =
        (A.lattices v).truncatedIndex t S 1 := by sorry

/-- **Given filtrations reduce to given filtrations**: `red F_A(x) = F_(A.fibre v)(x)`, where `red`
reduces a filtration step by step (`Reduction.subspaceHom`). The index `x` is a partition profile
(`PartitionProfile`, not a digit profile of the part `ModP`): coefficients on finitely many sites,
moved by a permutation of the sample space that changes finitely many coordinates. Example: the
coefficient `1` at one site with two symbols is a uniform bit. -/
theorem map_filtration (x : PartitionProfile) :
    (A.filtration x).map (A.reductionAt v).subspaceHom = (A.fibre v).filtration x := rfl

/-- **Reduction of filtrations commutes with symmetries.** They are generated by the *local
permutations* (permutations of the sample space that change finitely many coordinates) and
the *rotations* `X ↦ c₀ X + c₁ X'`, where `c₀, c₁ ≥ 0`, `c₀² + c₁² = 1` and `X'` is an independent
copy of the Gaussian variable `X` (`PartitionProfile.Symmetry`). They act on subspaces of `W`, so on
filtrations step by step. -/
theorem map_symmetry_smul (g : PartitionProfile.Symmetry) (y : A.M.Filtration) :
    (g • y).map (A.reductionAt v).subspaceHom = g • y.map (A.reductionAt v).subspaceHom := by sorry

end AdelicModel

end
