import Lib.LinearAlgebra
import Lib.Probability

/-!
# Partition profiles and their symmetries
-/

/-!
## Partition profiles

This section begins step 3 of the overview (Gaussian model, main theorem in `Gaussian.Main`). The
folder `Profile` supplies the index set of the Gaussian process that this step imitates in linear
algebra: profiles label the rows and columns of matrices, and a Gaussian model has one filtration
`F(x)` for each profile `x`. Read `Basic` (profiles, local permutations, dilations), then `Copies`
(independent copies and rotations, with the main theorem `eventually_smul_eq_copy`), then
`Frame` (linear coordinates).

The sample space is the product of the rings `ZMod q` over the sites `n = (q, l)`, with `q ≥ 1` any
integer and `l ∈ ℕ` (`Lib.Probability.SampleSpace`); the symbols are uniform and independent. Give
each site a real coefficient `ξ n`, zero for almost all `n`. At the level `t ∈ ℝ` call two outcomes
equivalent if they agree at all sites with `t ≤ ξ n`. A `PartitionProfile` is the image of this
family of partitions under a local permutation. The level `t` is a threshold for coefficients, not
the index `b` of the filtration `F(x)`. A profile names `X = ∑ ξ n X n`, for independent centred
Gaussians `X n` of variance `log q`, the entropy of the symbol (`siteVariance`). No such variable is
constructed; the name records laws proved later. A Gaussian rank gives the `1 × 1` matrix `1` with
the column profile `x` the value `E exp X` (`Rank.Defs`), `F(x)_b` has laws of the event `{X ≥ b}`,
and `F` is additive in `ξ`, so that among the `F(η)` the filtration `F(-ξ)` serves as `-F(ξ)`
(`Model.Basic`, `splits_map_neg`).

Why partitions, and not just the vectors `ξ`? Step 5 attaches to each random variable `Z` that reads
finitely many sites a filtration modulo `p` that depends only on the partition by the values of `Z`
and has the entropy of `Z` as squared norm (`ModP.norm_info_sq`). For bits `a`, `b` at two sites the
local permutation `(a, b) ↦ (a, a + b)` takes the partition by `b` to that by `a + b`, so these must
be treated alike. Independent Gaussian variables at the sites cannot be permuted so (see
`GaussianModel`).

Local permutations act on profiles, and `ℝ≥0` acts by dilating the level, which multiplies `ξ`
(`ofCoeffs_smul`); the actions commute (`localPerm_nnreal_smul_comm`).

### Glossary

* symbol, pattern: the coordinate of an outcome at a site; its restriction to a finite set `I` of
  sites (`pattern I`). `sitePartition s`: outcomes are equivalent if they agree on `s`. Partitions
  are ordered as in `Setoid`, so `⨅` is the common refinement. A partition *knows* a function of the
  outcome if the function is constant on its classes.
* local permutation (`LocalPerm`): a permutation `g` of the outcomes that, for some finite `I`,
  permutes the patterns on `I` and keeps all other symbols (`localPermsOn I`). Outcomes are
  equivalent for `g • x` if their images under `g⁻¹` are so for `x`, and `g • Z = Z ∘ g⁻¹` for a
  random variable `Z`.
* `DependsOnFinite Z`: `Z` depends on finitely many sites. `Uniform Z`: moreover it takes all values
  of its type with equal probability. `Independent Z Z'`: `Z` and `Z'` are functions of the two
  members of a uniform pair.
* coefficients (`ofCoeffs`): the finitely supported function `ξ`, and its profile for `g = 1`.
* profile (`PartitionProfile`): the family of partitions above, coarser at higher levels.
* block (`block`): the profile with the coefficient `c` on a finite set of sites and `0` elsewhere.
* copy, rotation, symmetry (file `Copies`): `c₀ x ⊕ c₁ x` is `c₀ x` on the sites with even `l` and
  `c₁ x` on those with odd `l`; a rotation is a map `x ↦ c₀ x ⊕ c₁ x` with `c₀, c₁ ≥ 0` and
  `c₀² + c₁² = 1`.
* label, shift, frame (file `Frame`): a label `(x, β)` names `X + β`, with a real shift `β`. A frame
  is the set of the labels with one `g`; it has the linear coordinates `(ξ, β)`.
-/

section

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

end
end

/-!
## Copies and rotations of profiles

This section belongs to step 3 of the overview (Gaussian model). It builds the monoid `Symmetry`, under
which convex log volumes are invariant and models equivariant; a Gaussian rank is invariant under
local permutations, and a rotation takes it to another one. A profile `x = g • ofCoeffs ξ`
(`Profile.Basic`) names a centred Gaussian variable `X = ∑ ξ n X n`, summed over the sites
`n = (q, l)`; call `l` the index of the site. The sites with even and with odd index are two copies
of all sites. For `c₀, c₁ ≥ 0` with `c₀² + c₁² = 1` (`UnitPair`) the *rotation* `rotation c` takes
`x` to the profile `c₀ x ⊕ c₁ x` (`rotate`) that is `c₀ x` on the first copy and `c₁ x` on
the second; it names `c₀ X + c₁ X'` for an independent copy `X'`. Rotations and local permutations
generate `Symmetry`.

Main idea: an injection `e` of the indices agrees on a finite set `D` of sites with a local
permutation `g` (`relabelOn e D`). For large `D` a profile `x` compares patterns on `D` and treats
all other sites alike, so `g • x` is `x` moved along `e` (`eventually_relabelOn_smul`). "Limit"
below means this equality for all large `D`; no topology is involved. So invariance under local
permutations passes to the copies `x ⊕ 0` and `0 ⊕ x`
(`eventually_smul_eq_copy`). A local permutation exchanges the two copies
(`exists_smul_copy_eq_copy_rev`), which `Model.Rotation` uses to show that copies are orthogonal.
And on finitely many given profiles any two rotations commute up to a local permutation
(`exists_smul_rotate_rotate`), so rotations of ranks commute (`Rank.Defs`). Steps 5 and 6 use this
fact on random variables: independent ones can be moved to different copies
(`Independent.exists_smul_eq_comp_restrictCopy`).

The `a`-th copy, `a = 0, 1`: of an index, `indexCopy a l = 2 l + a`; of a site, `siteCopy a`; of a
variable `Z`, `Z ∘ restrictCopy a`, which reads `Z` on these sites; of a profile, `Symmetry.copy a`.
-/

section

open Finset Filter Function
open scoped NNReal
noncomputable section
namespace Discrete
variable (e : ℕ ↪ ℕ) (a : Fin 2) {J D : Finset Site}
/-- The embedding `(q, l) ↦ (q, e l)` of the sites into themselves. -/
def relabelSite : Site ↪ Site := .prodMap (.refl _) e

/-- The outcome whose symbol at the site `(q, l)` is that of `ω` at `(q, e l)`. -/
def relabel (ω : SampleSpace) : SampleSpace := fun n => ω (relabelSite e n)

/-- The map `l ↦ 2 l + a` of the indices of sites, for `a = 0, 1`. -/
def indexCopy : ℕ ↪ ℕ := ⟨(2 * · + a), fun _ => by grind⟩

/-- The outcome formed by the symbols of `ω` on the `a`-th copy of the sites: the `a`-th projection
of the sample space, seen as its own square. -/
abbrev restrictCopy : SampleSpace → SampleSpace := relabel (indexCopy a)

/-- A point `(c₀, c₁) = (c 0, c 1)` of the unit circle with both coordinates `≥ 0`, the parameter of
a rotation. -/
structure UnitPair where
  /-- The two coordinates. -/
  toFun : Fin 2 → ℝ≥0
  /-- The point lies on the unit circle. -/
  sq_add_sq : toFun 0 ^ 2 + toFun 1 ^ 2 = 1

instance : CoeFun UnitPair fun _ => Fin 2 → ℝ≥0 := ⟨UnitPair.toFun⟩

variable (c : UnitPair)
namespace PartitionProfile
/-- The profile `c₀ x ⊕ c₁ x` that is `c a • x` on the `a`-th copy of the sites: two outcomes are
equivalent at the level `t` if for both `a` their restrictions to the `a`-th copy are equivalent for
`c a • x`. It names `c₀ X + c₁ X'`, where `X` is the variable of `x` and `X'` an independent copy;
as `c₀² + c₁² = 1`, this has the law of `X`. Example: the coefficient `1` at the site `(q, 0)`
becomes `c₀` at `(q, 0)` and `c₁` at `(q, 1)`. -/
def rotate (x : PartitionProfile) : PartitionProfile where
  partitionAt t := ⨅ a, ((c a • x) t).comap (restrictCopy a)
  exists_coeffs := by sorry

/-- The symmetries of profiles: the monoid of maps that the local permutations and the rotations
generate. It is not a group, since a copy is not surjective. Convex log volumes are invariant under
symmetries, and symmetries act on lattices and models. -/
def Symmetry : Type := Submonoid.closure (M := Function.End PartitionProfile)
  (.range (MulAction.toEndHom (M := LocalPerm)) ∪ .range rotate)

deriving Monoid
instance : MulAction Symmetry PartitionProfile := Submonoid.mulAction _

/-- A local permutation as a symmetry. -/
def Symmetry.ofLocalPerm : LocalPerm →* Symmetry :=
  MulAction.toEndHom.codRestrict _ fun g => Submonoid.subset_closure (.inl ⟨g, rfl⟩)

namespace Symmetry
variable {X : Type*} [MulAction Symmetry X]
/-- An action of `Symmetry` restricts along `ofLocalPerm` to one of the local permutations. On
profiles this is, by definition, the action of `Profile.Basic`. -/
instance (priority := low) : MulAction LocalPerm X := .compHom X ofLocalPerm

end Symmetry
/-- The rotation `x ↦ c₀ x ⊕ c₁ x` (`rotate`) as a symmetry. -/
def Symmetry.rotation : Symmetry := ⟨rotate c, Submonoid.subset_closure (.inr ⟨c, rfl⟩)⟩

open Symmetry (rotation)
/-- The `a`-th copy: it takes `x` to the profile that is `x` on the `a`-th copy of the sites and
zero on the other, the rotation by `(1, 0)` or `(0, 1)`. This stands for a variable with the law
of `x`, and copies on different sides stand for independent ones. -/
abbrev Symmetry.copy : Symmetry := .rotation ⟨Pi.single a 1, by fin_cases a <;> simp⟩

open Symmetry (copy)
end PartitionProfile
end Discrete

end
end
