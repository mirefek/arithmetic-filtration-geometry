import Lib.Combinatorics.Setoid
import Lib.Probability.Independent

/-! Selected declarations from abc-lean, with longer proofs omitted. -/

open Finset
open scoped NNReal
noncomputable section
namespace Discrete
variable {I : Finset Site} {g : LocalPerm} {ξ : Site →₀ ℝ} {t : ℝ} {ω ω' : SampleSpace}
/-- The partition by the sites in `s`: two outcomes are equivalent if they have the same symbols at
all sites of `s`. It is the analogue of the σ-algebra that these coordinates generate. A larger `s`
gives a finer partition. -/
def sitePartition (s : Set Site) : Setoid SampleSpace := Setoid.ker s.domRestrict

/-- A profile: a family of partitions of the sample space, indexed by a real level `t`, the images
of the `sitePartition {n | t ≤ ξ n}` under a local permutation `g`, for finitely supported
coefficients `ξ`. It imitates a decreasing filtration of a vector space. The log of the number of
classes of patterns plays the dimension: it drops by `log q` as `t` passes `ξ n`. This is not the
filtration `F(x)`: the level `t` is compared with coefficients, the index `b` of `F(x)_b` with
values of `X`, and no formula gives `F(x)_t` from the partition at `t`. In the construction a level
becomes a position on an edge in the plane (`Rank.MatrixLayout`). Example: `g = 1`, `ξ m = 1`,
`ξ n = -1` and `ξ = 0` elsewhere. The partition knows all symbols for `t ≤ -1`, all but that at `n`
for `-1 < t ≤ 0`, only that at `m` for `0 < t ≤ 1`, and none for `t > 1`. Example: the sites
`(p, i)`, `i < k`, hold the digits of a residue modulo `p ^ k` and have coefficients `a₀ ≥ a₁ ≥ ⋯`.
At a level `t > 0` the residue is known modulo `p ^ #{i | t ≤ aᵢ}`. -/
@[ext] structure PartitionProfile where
  /-- The partition at the level `t`: the outcomes that can no longer be told apart. -/
  partitionAt : ℝ → Setoid SampleSpace
  /-- The partitions come from a pair `(g, ξ)`. -/
  exists_coeffs : ∃ (g : LocalPerm) (ξ : Site →₀ ℝ),
    partitionAt = fun t => (sitePartition {n | t ≤ ξ n}).comap g⁻¹.1

instance : CoeFun PartitionProfile fun _ => ℝ → Setoid SampleSpace := ⟨PartitionProfile.partitionAt⟩

namespace PartitionProfile
/-- The profile of the coefficients `ξ`: at the level `t` two outcomes are equivalent if they agree
at all sites `n` with `t ≤ ξ n`. Every profile is the image of one of these under a local
permutation (`exists_eq`). -/
def ofCoeffs (ξ : Site →₀ ℝ) : PartitionProfile := ⟨(sitePartition {n | · ≤ ξ n}), 1, ξ, rfl⟩

/-- A local permutation transports the partition at each level: the classes for `g • x` are the
images under `g` of those for `x`. So if `g` exchanges the symbols at two sites, it exchanges their
coefficients. -/
instance : MulAction LocalPerm PartitionProfile where
  smul g x := ⟨fun t => (x t).comap g⁻¹.1,
    have ⟨k, ξ, known⟩ := x.exists_coeffs
    ⟨g * k, ξ, known ▸ rfl⟩⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The profile with the coefficient `c` at the sites of `I` and `0` elsewhere: the pattern on `I`
is known at the levels `t ≤ c`, the other symbols at the levels `t ≤ 0`. It names `c ∑ n ∈ I, X n`.
Example: `block 1 I` is the partition by the pattern on `I` at the levels in `(0, 1]`, and its
variance `∑ log q` is the entropy of that pattern. -/
abbrev block (c : ℝ) (I : Finset Site) : PartitionProfile := ofCoeffs (.indicator I fun _ _ => c)

/-- The common refinement of the partitions for `ξ` at all levels `s` with `t ≤ c s` is the
partition for `c ξ` at the level `t`. -/
theorem iInf_dilate (c : ℝ≥0) (ξ : Site →₀ ℝ) (t : ℝ) :
    ⨅ (s) (_ : t ≤ c * s), sitePartition {n | s ≤ ξ n} = sitePartition {n | t ≤ (c • ξ) n} := by sorry

/-- Dilation of the level by `c ≥ 0`: the partition at `t` is the common refinement of those at the
levels `s` with `t ≤ c s`. It multiplies the coefficients by `c`; this form also covers `c = 0`. -/
instance : SMul ℝ≥0 PartitionProfile where
  smul c x := ⟨fun t => ⨅ (s) (_ : t ≤ c * s), x s, x.exists_coeffs.imp fun g ⟨ξ, known⟩ =>
    ⟨c • ξ, by simp only [known, ← iInf_dilate, Setoid.comap_iInf]⟩⟩

end PartitionProfile
end Discrete
