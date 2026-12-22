import Mathlib

/-!
# Discrete probability and Shannon entropy
-/

/-!
## The sample space and its local permutations

This folder is discrete probability by counting, for the steps Gaussian model, Digits and Lift (3, 5
and 6), which attach filtrations to random variables. This section gives one sample space that always
has room for further independent variables. Read next `Balanced` and `Independent`, which has the
main theorem: two uniform variables of one type differ by a local permutation. `Resampling`,
`Shear`, `LatticeBox` and `SmallCarry` treat special variables; `Uniform` and `Quantile` stand
apart.

`SampleSpace` is the product of the rings `ZMod q`, each `q ≥ 1` occurring countably often. An index
`(q, l)` is a *site*, a coordinate is a *symbol*, and the symbols on a finite set of sites form a
*pattern*; the sites `(2, 0)` and `(3, 0)` carry six patterns, which count as equally likely. A
variable *depends on finitely many coordinates* (`DependsOnFinite`) if it is a function of a
pattern, that is, a cylinder function. A *local permutation* (`LocalPerm`) permutes the patterns on
a finite set of sites and changes no other symbol. These are the measure-preserving changes of
variable that move a variable to fresh sites, and the filtrations are equivariant for them. Those on
a given finite set of sites form a finite group (`localPermsOn`), over which step 4 averages.
-/

section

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

end

/-!
## Balanced maps: maps with fibres of equal size

A balanced map takes the uniform distribution to the uniform distribution; `Independent` defines
uniform random variables by this notion. The steps Gaussian model and Digits (3 and 5) attach to
variables filtrations that are equivariant under permutations of the sample space. So they need two
variables with the same law to differ by a permutation, and bijections replace measures.

A map `f : α → β` is balanced (`Discrete.IsBalanced`) if, for some bijection of `α` with a product
`β × γ`, it is the first projection. For finite sets this says that all fibres have the same size.
Examples are bijections, projections of a product onto some coordinates, and surjective group
homomorphisms such as `ZMod 6 → ZMod 3`. No map from three points to two is balanced.

Main results, for a finite nonempty source: two balanced maps `α → β` differ by a permutation of `α`
(`IsBalanced.exists_perm`), and if `f` and `g ∘ f` are balanced, so is `g` (`IsBalanced.of_comp`).
-/

section

open Function
namespace Discrete
variable {α β γ δ : Type} {f f' : α → β}
/-- A map `f : α → β` is balanced if it is the first coordinate of a bijection of `α` with a product
`β × γ`. For finite sets this says that all fibres of `f` have the same size, so that `f` takes the
uniform distribution to the uniform distribution. -/
def IsBalanced (f : α → β) : Prop := ∃ (γ : Type) (r : α → γ), Bijective fun a => (f a, r a)

end Discrete

end

/-!
## Uniform and independent variables

This section defines uniform and independent random variables by counting; entropy and the steps Digits
and Lift (5 and 6) rest on it. A variable is a function on `SampleSpace`, a product of rings
`ZMod q` indexed by *sites*. A *pattern* gives the coordinates at finitely many sites, and a
variable is *local* if it is a function of a pattern. It is `Uniform` if this function has fibres of
equal size. Two variables are `Independent` if they are functions of the two members of a uniform
pair.

A local permutation `g` permutes the patterns on finitely many sites, and moves `X` to `X ∘ g⁻¹`.
Main result (`Uniform.exists_smul_eq`): two uniform variables of one type differ by such a move. So
a variable independent of `Z` can be moved off any finite set of sites while `Z` stays fixed
(`Independent.exists_fixing_factorsThrough`).

The rules for independence come from bijections of a uniform pair. In a group, a uniform variable
independent of `Y` stays so when a function of `Y` is added (the one-time pad,
`Uniform.add_comp_and_independent`). So a uniform digit can be put on top of another
(`Uniform.add_of_uniform_mk`). Step 6 uses this, and `Uniform.exists_mk_eq`, for residues of random
integers.
-/

section

open Function Filter
namespace Discrete
variable {α β γ δ σ τ : Type} {I J : Finset Site}
/-- A random variable is uniform if it is a balanced function of the pattern on a finite set of
sites, that is, a function whose fibres all have the same size. It then takes every value of its
type with the same probability. -/
def Uniform (E : SampleSpace → α) : Prop := ∃ I π, IsBalanced π ∧ E = π ∘ pattern I

variable {E E₁ E₂ : SampleSpace → α} {E' : SampleSpace → β}
variable {Z : SampleSpace → α} {Z' : SampleSpace → β} {Y : SampleSpace → γ} {Y' : SampleSpace → δ}
/-- Two random variables are independent if they are functions of the two members of a uniform pair.
Then both are local and their joint law is the product of their laws. The converse holds too, but is
not proved here: if both are functions of a pattern with `N` values, and `Z = a` and `Z' = b` hold
for `n` and `n'` of these, then after adding a site with `N` symbols both hold for `n n'` patterns,
which can be arranged as a rectangle in an `N × N` square. -/
def Independent (Z : SampleSpace → α) (Z' : SampleSpace → β) : Prop :=
  ∃ (γ δ : Type) (E : SampleSpace → γ) (E' : SampleSpace → δ) (f : γ → α) (f' : δ → β),
    Uniform (pair E E') ∧ Z = f ∘ E ∧ Z' = f' ∘ E'

end Discrete

end

/-!
## The uniform law on a finite set

This section is general background: elementary probability on a finite set `s` with the uniform law. A
random variable is any function `X` on `s`, an event is a predicate, and its probability `s.prob E`
is the proportion of the points that satisfy it. The mean `𝔼 ω ∈ s` is Mathlib's `Finset.expect`; it
is `0` for empty `s`. To condition on `X` is to replace `s` by a fibre of `X` (`fibre`). A local
variable on `SampleSpace` (`Lib.Probability.SampleSpace`) is a function on a finite set of patterns,
and `Lib.Entropy.Basic` applies these notions to it there.

The main facts are the law of total expectation (`expect_expect_fibre`), the independence of the two
factors of a product (`prob_product_and`) and Markov's inequality (`mul_prob_le_expect`) with
its reverse (`one_lt_mul_prob_nonneg`). The file is used in `Lib.Entropy.Uniform`,
`Lib.Probability.Quantile` and `New.Corollaries.SumProduct`.
-/

section

open Real
open scoped BigOperators
namespace Finset
variable {Ω Ω' α β : Type*} (s : Finset Ω)
open Classical in
/-- The probability of the event `E` for the uniform law on `s`: the proportion of the points of `s`
that satisfy `E`. It is `0` if `s` is empty. -/
noncomputable def prob (E : Ω → Prop) : ℝ := #{ω ∈ s | E ω} / #s

variable {s} {X : Ω → α} {Y : Ω → β} {E F : Ω → Prop}
end Finset

end

/-!
## Entropy for the uniform law on a finite set

The folder `Lib.Entropy` has the elementary information theory of the proof. This section treats
entropy on a finite set `s` with the uniform law. `Basic` carries it to the sample space of steps 5
and 7 of the overview; `MethodOfTypes` is independent of both.

Write `s.prob E` for the proportion of the points of `s` that satisfy `E` (`0` if `s` is empty), and
`s.fibre Y ω` for the set of points of `s` where `Y` has the same value as at `ω`. The entropy
`H(X)` is the mean of the surprisal `-log P(X = X ω)`, and `H(X | Y)` is the mean of the surprisal
within the fibres of `Y`. An event is read as a variable with two values. By Gibbs' inequality
(`gibbs_inequality`, from Jensen's inequality for `exp`), `H(X)` is at most the mean of `ℓ (X)`
plus `log ∑ exp (-ℓ a)`. On the fibres of `Y` it bounds `H(X | Y)` (`condEntropy_le_expect`). This
gives `H(X | Y) ≤ H(X)` (`condEntropy_le_entropy`) and a bound like Fano's inequality. From `Y` one
either gives up (the event `T`) or guesses whether an event `E` holds. If every guess is right
outside an event `D`, then `H(E | Y) ≤ P(T) + 1 / r + P(D) log r` for all `r ≥ 1`
(`condEntropy_le_prob_add_of_guess`). The sum–product theorem uses this in
`New.Corollaries.SumProduct.EntropyBounds`.

Reference: Cover, Thomas, Elements of Information Theory, 2nd ed., 2006, ch. 2.
-/

section

open Real
open scoped BigOperators
namespace Finset
variable {Ω α β : Type*} (s : Finset Ω)
/-- The surprisal `-log P(X = a)` of the value `a`. -/
noncomputable def surprisal (X : Ω → α) (a : α) : ℝ := -log (s.prob (X · = a))

/-- The entropy `H(X)` for the uniform law on `s`. -/
protected noncomputable def entropy (X : Ω → α) : ℝ := 𝔼 ω ∈ s, s.surprisal X (X ω)

variable {s} {X : Ω → α} {Y : Ω → β} {E : Ω → Prop} {ω : Ω}
end Finset

end

/-!
## Shannon entropy

This section defines the Shannon entropy `H(X) = -∑ P(X = a) log P(X = a)` and proves its basic
inequalities. In step 5 of the overview the filtration of a random variable has `H` as its squared
norm, and step 7 estimates heights by entropies. All variables live on one space, `SampleSpace`
(`Lib.Probability.SampleSpace`), a countable product of rings `ℤ / q` with independent uniform
coordinates; so there is always room for further independent variables. A *pattern* `w : Pattern I`
is a tuple of values for the coordinates in a finite set `I`. A variable is *local*
(`DependsOnFinite`) if it is a function of a pattern, and `Uniform` if it also takes all values in a
finite set equally often. So every local variable is a function `κ ∘ T` of a uniform `T`, and
`Discrete.entropy` of it is `Finset.entropy` of `κ` (`Uniform.entropy_comp`); no measure is needed.

A function of a local variable `X` has at most the entropy of `X` (`entropy_le_of_factorsThrough`),
and `H(X, Y) ≤ H(X) + H(Y)` (`entropy_pair_le`), with equality for independent variables on a
product (`entropy_prodMap`). Gibbs' inequality (`Finset.gibbs_inequality`) bounds the entropy of
integer vectors by their mean absolute value (`entropy_le_of_expect_abs_le`) or their mean square
(`entropy_le_of_expect_sq_le`).

Reference: Cover, Thomas, Elements of Information Theory, 2nd ed., 2006, ch. 2.
-/

section

open Function Filter Real Finset
open scoped BigOperators
namespace Discrete
variable {Γ Δ α β : Type} [Fintype Γ] [Fintype Δ]
/-- The Shannon entropy `H(X) = -∑ P(X = a) log P(X = a)` of a random variable `X` on `SampleSpace`,
a countable product of finite rings with independent uniform coordinates. The outcome
`ofPattern I w` has the pattern `w` on the finite set `I` and is zero elsewhere. In this way
`X` becomes a variable on the finite set of the patterns on `I`, and `H(X)` is the limit of its
entropy as `I` grows. If `X` depends on only finitely many coordinates, the limit exists: the
entropy is constant as soon as `I` contains them. Where there is no limit, the value is
unspecified. -/
noncomputable def entropy (X : SampleSpace → α) : ℝ :=
  limUnder atTop fun I => univ.entropy (X ∘ ofPattern I)

variable {X : SampleSpace → α} {Y : SampleSpace → β} {T : SampleSpace → Γ}
attribute [irreducible] entropy
end Discrete

end
