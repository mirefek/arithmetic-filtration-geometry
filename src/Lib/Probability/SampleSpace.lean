import Mathlib

/-! Selected declarations from abc-lean, with longer proofs omitted. -/

open Function Filter
namespace Discrete
/-- A site is an index `(q, l)` of the product `SampleSpace`. It carries a residue modulo `q`, and
the number `l` distinguishes infinitely many independent copies. -/
abbrev Site : Type := ℕ+ × ℕ

/-- The symbols at the site `(q, l)`, that is, the values of the coordinate there: the residues
modulo `q`. -/
abbrev Symbol (n : Site) : Type := ZMod n.1

/-- The sample space: an outcome is a choice of a symbol at every site. -/
abbrev SampleSpace : Type := ∀ n : Site, Symbol n

/-- A pattern on a finite set of sites is a choice of a symbol at each of them. -/
abbrev Pattern (I : Finset Site) : Type := ∀ n : I, Symbol n

/-- The pattern of an outcome on `I`: its restriction to these sites. -/
def pattern (I : Finset Site) (ω : SampleSpace) : Pattern I := fun n => ω n

variable {α β : Type*}
/-- A random variable *depends on finitely many coordinates*, or is a cylinder function, if
the pattern on some finite set of sites determines its value. -/
def DependsOnFinite (X : SampleSpace → α) : Prop := ∃ I, X.FactorsThrough (pattern I)

/-- Two random variables regarded as one, with values in the product. -/
abbrev pair {Ω : Type*} (X : Ω → α) (Y : Ω → β) : Ω → α × β := fun ω => (X ω, Y ω)

variable {X X' : SampleSpace → α} {Y : SampleSpace → β} {I J : Finset Site}
/-- The outcome with a given pattern on `I` and the symbol zero at all other sites. -/
def ofPattern (I : Finset Site) : Pattern I → SampleSpace := updateFinset (0 : SampleSpace) I

/-- A permutation `e` of the patterns on `I` acts on outcomes: apply `e` to the pattern on `I` and
keep the other symbols. An outcome is the pair of these two parts, and `e` acts on the first. -/
def extendPerm (I : Finset Site) : Equiv.Perm (Pattern I) →* Equiv.Perm SampleSpace :=
  (Equiv.piEquivPiSubtypeProd (· ∈ I) Symbol).symm.permCongrHom.toMonoidHom.comp <|
    .mk' (·.prodCongr 1) fun _ _ => rfl

/-- The permutations of the sample space that permute the patterns on `I` and leave the other
symbols unchanged: a copy of the symmetric group of these patterns. An example is the exchange of
the symbols at two sites `(q, l)` and `(q, l')` of `I`. -/
def localPermsOn (I : Finset Site) : Subgroup (Equiv.Perm SampleSpace) := (extendPerm I).range

/-- The group of local permutations: those that lie in `localPermsOn I` for all large finite sets
`I` of sites. Adding the symbol at `(2, 0)` to those at all other sites `(2, l)` is not an example:
it changes infinitely many symbols. -/
def localPerms : Subgroup (Equiv.Perm SampleSpace) where
  carrier := {g | ∀ᶠ I in atTop, g ∈ localPermsOn I}
  one_mem' := by sorry
  mul_mem' hg hk := by sorry
  inv_mem' hg := by sorry

/-- The group of local permutations, as a type. -/
abbrev LocalPerm : Type := localPerms

variable {g : LocalPerm}
/-- Local permutations act on random variables: `g • X` is `X ∘ g⁻¹`. -/
instance : MulAction LocalPerm (SampleSpace → α) := arrowAction

end Discrete
