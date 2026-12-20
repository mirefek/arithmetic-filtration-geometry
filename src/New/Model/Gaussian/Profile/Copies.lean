import New.Model.Gaussian.Profile.Basic

/-! Selected declarations from abc-lean, with longer proofs omitted. -/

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
