import New.Foundations.RankModule.Definable

/-! Selected declarations from abc-lean, with longer proofs omitted. -/

open ValuedModule MetricLattice
variable {R : Type} [CommRing R] {M N : RankModule R} {ι κ μ J : Type}
  [Fintype ι] [Fintype κ] [Fintype μ] [Fintype J]
namespace RankModule
variable {A B : M.Sub ι}
/-- The dimension of a subspace of a rank module: its value, a real number, with `dim W = 1`. For
`W = ℤ / p ^ n` and length divided by `n`, the subspace `p W` has dimension `(n - 1) / n`. It
satisfies rank–nullity (`dim_map_add_dim_infKer`). -/
noncomputable abbrev dim (A : M.Sub ι) : ℝ := val A

end RankModule
open RankModule CompleteMetricLattice
