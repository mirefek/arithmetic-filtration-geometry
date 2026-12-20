import New.Foundations.RankModule.Filtration
import New.Foundations.Place.GenericFibre

/-! Selected declarations from abc-lean, with longer proofs omitted. -/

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
