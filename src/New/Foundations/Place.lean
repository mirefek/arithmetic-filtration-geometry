import New.Foundations.RankModule
import New.Foundations.RankModule.Filtration

/-!
# Place modules and their generic fibres
-/

/-!
## Place modules: lattices over a valued field, axiomatically

**The folder** (*Basics* of the overview) gives the finite places of an Arakelov theory for modules
with a real dimension. Classically, over a valued field `K` with ring `o` and uniformiser `π`, a
subspace `V ⊆ K ^ ι` comes first and is measured by the lattice `V ∩ o ^ ι`. Here the lattices come
first, and a subspace is a compatible sequence of lattices modulo `π ^ n`. This is used twice. Step
3 (Gaussian model) knows only log volumes of lattices and gets its subspaces in this way; there `π`
is a formal variable, as in a ring of power series. Step 4 (adelic model) has a place module for
each prime, with `π` of order one at that prime, and matches its subspaces with such sequences. Read
`Basic`, `Ray`, `GenericFibre` (subspaces from lattices), `IntegralStructure`, `Reduction` (lattices
from subspaces), then `Pairing` (the main file).

**This section** gives the axioms. Keep in mind `O = ℤ`, `W = K = ℚ_p`, `o = ℤ_p`, `π = p` and the
lattices `S ⊆ K ^ ι` (`ι` finite), of *log volume* `val S = log_p [S : o ^ ι]`, the length relative
to `o ^ ι`.

A `PlaceModule` over a ring `O` has chosen submodules `P.Sub ι` of the powers of an
`O`-module `W`, again called lattices, and a base lattice `o ⊆ W`. The log volume is strictly
increasing and obeys `val (t S + T) + val (S ∩ t⁻¹ T) = val S + val T` for matrices `t` over `O`;
the distance is `val (S + T) - val (S ∩ T)`. The main tool is the *layer*, which recovers
`V ∩ o ^ ι` modulo `π ^ n` from a deeper approximation of `V`. Main results, for `Place.Ray`: layers
are respected by matrices (`isLax_layer`), compose (`layer_layer`) and have known log volumes
(`val_layer`).

In Lean `S.mapSup t T` is `t S + T`, `S.infComap t T` is `S ∩ t⁻¹ T`, `t ∈ S.hom T` says `t S ≤ T`,
`(P.twist s).app S` is `π ^ s S`, and `g.1.app S` is `g S` for a symmetry `g`.

### Glossary

* *place module* (`PlaceModule`): lattices with a log volume, a base lattice `o` and powers `π ^ s`.
* *twist* (`twist`): the homothety `S ↦ π ^ s S`.
* *ball* (`ball`): `B_φ = π ^ φ o ^ ι`; the integer `φ` is its *depth*. The lattice `S` *modulo*
  `π ^ φ` is `S + B_φ`.
* *layer* (`layer`): the points of a lattice that are divisible by `π ^ s`, divided by it and read
  modulo `π ^ n`.
* *number of conditions* (`Sub.conditions`): the length of `u X` modulo `D`.
* *lax* (`IsLax`): said of a map `f` on lattices such that `t S ≤ T` implies `t (f S) ≤ f T`.
-/

section

open Filter Topology Set ValuedModule MetricLattice
/-- A place module over `O` imitates the lattices in the powers of a valued field with valuation
ring `o` and uniformiser `π`. It is a complete valued module (chosen submodules of the powers of a
module, with a strictly increasing modular function `val`) whose submodules are called lattices and
whose `val` is called the log volume, with a base lattice `o` and the powers `π ^ s`, `s ∈ ℤ`. The
log volume is a real length, in the unit in which `o / π o` has length one; the factor `log N𝔭`
enters in step 4. The valuation need not be discrete: a valuation ring `V` of `ℚ̄` above `p`, with
`π = p` and `V / a V` of the length `ord_p a`, is the picture in step 4 for the ground field `ℚ`. -/
structure PlaceModule (O : Type) [CommRing O] extends ValuedModule O where
  /-- Cauchy sequences of lattices converge, for the distance `val (S + T) - val (S ∩ T)`. -/
  [completeSpace : ∀ ι [Fintype ι], CompleteSpace (toValuedModule.Sub ι)]
  /-- The base lattice `o` in the first power (`ι = Unit`), which plays the valuation ring. -/
  base : toValuedModule.Sub Unit
  /-- The powers `π ^ s` of the uniformiser. No element `π` is given: `twist s` is the map
  `S ↦ π ^ s S` of valued modules, with `π ^ 0 = 1` and `π ^ (s + t) = π ^ s π ^ t` (`AddChar`). -/
  twist : AddChar ℤ (toValuedModule.Hom toValuedModule)
  /-- The lattice `π o` lies in `o`. -/
  twist_base_le : (twist 1).app base ≤ base
  /-- The lattice `(π ^ s o) ^ ι` has the log volume `-s |ι|`. -/
  val_base_pow : ∀ (s : ℤ) ι [Fintype ι],
    val (((twist s).app base).pow ι) = -(s * Fintype.card ι)

attribute [instance] PlaceModule.completeSpace
namespace PlaceModule
variable {O : Type} [CommRing O] (P : PlaceModule O) {ι κ : Type} [Fintype ι] [Fintype κ]
/-- The ball `B_φ = (π ^ φ o) ^ ι = π ^ φ o ^ ι` of depth `φ`, which imitates the ball of radius
`|π| ^ φ` for the sup norm. A lattice `S` is read modulo `π ^ φ` as `S + B_φ`. -/
noncomputable def ball (φ : ℤ) (ι : Type) [Fintype ι] : P.Sub ι := ((P.twist φ).app P.base).pow ι

variable {P} {φ : ℤ}
/-- The ball `π ^ φ o ^ ι` has log volume `-φ |ι|`. -/
theorem val_ball (φ : ℤ) : val (P.ball φ ι) = -(φ * Fintype.card ι) := by sorry

/-- Deeper balls are smaller: apply `π ^ φ` to `π o ≤ o`. -/
theorem ball_antitone : Antitone fun φ => P.ball φ ι := by sorry

/-- A matrix over `O` maps the ball of depth `φ` into the ball of depth `φ`. So it maps smaller
lattices into larger ones. -/
theorem mem_hom_of_le_ball {X Y} (hX : X ≤ P.ball φ ι) (hY : P.ball φ κ ≤ Y) (g : Matrix κ ι O) :
    g ∈ X.hom Y := by sorry

/-- If `X` and `Y` contain the balls of depth `φ`, so does `X ∩ t⁻¹ Y`. -/
theorem ball_le_infComap (t : Matrix κ ι O) {X Y} (hX : P.ball φ ι ≤ X) (hY : P.ball φ κ ≤ Y) :
    P.ball φ ι ≤ X.infComap t Y := by sorry

section Layer
variable (s n : ℕ) (X : P.Sub ι)
/-- The layer `(π ^ (-s) X ∩ o ^ ι) + B_n` of a lattice `X` between the depths `s` and `s + n`, of
*thickness* `n`: the points of `X` that are divisible by `π ^ s`, divided by it and read modulo
`π ^ n`. In base `π` it takes the points whose first `s` digits vanish and moves the next `n` digits
to the front, so it lies between `B_n` and `B_0`. For `X = π ^ a o` it is `π ^ e o` with
`e = min (max (a - s) 0) n`.

Layers saturate. The lattice `X = o (π, π) + π³ o²` approximates the line `V = K (1, 1)`, but
through a vector that is not primitive. Its layer for `s = 1`, `n = 2` is `o (1, 1) + π² o²`, which
is `(V ∩ o²) + B_2`. -/
noncomputable def layer : P.Sub ι := P.ball 0 ι ⊓ (P.twist (-s)).app X ⊔ P.ball n ι

end Layer
variable (P) in
/-- The symmetries of a place module: the maps of the underlying valued module to itself that fix
`o` and commute with the powers of `π`. They imitate the isometric automorphisms of a valued
field. -/
def symmetries : Submonoid (P.toValuedModule.Hom P.toValuedModule) where
  carrier := {g | g.app P.base = P.base ∧ ∀ s, Commute g (P.twist s)}
  one_mem' := by sorry
  mul_mem' hg hg' := by sorry

variable (g : P.symmetries)
/-- A symmetry of a place module fixes the balls. -/
theorem app_ball (φ : ℤ) : g.1.app (P.ball φ ι) = P.ball φ ι := by sorry

/-- A symmetry of a place module commutes with layers. -/
theorem app_layer (s n : ℕ) (S : P.Sub ι) : g.1.app (layer s n S) = layer s n (g.1.app S) := by sorry

end PlaceModule

end

/-!
## Rays of lattices

At a place only lattices are given (`Place.Basic`). This section defines the families of lattices that
stand for subspaces; `Place.GenericFibre` makes a rank module of them. Let `P` be a place module
(lattices with a log volume `val`, a base lattice `o`, powers `π ^ s`). A subspace `V` of `K ^ ι` is
seen through the lattices `A n = (V ∩ o ^ ι) + π ^ n o ^ ι`, `n ∈ ℕ`, of log volume
`n (dim V - |ι|)`. Each `A n` is a layer of all deeper ones (`layer`: divide by a power of `π`, keep
the integral points, reduce modulo `π ^ n`). A *depth shift* (`depthShift`, one for each pair
`k, l ∈ ℕ`) replaces the members of a family by layers of deeper ones, and a *ray* (`IsRay`) is a
family that all depth shifts fix.

For rays `A`, `B` and a matrix `t`, the families `t (A n) + B n` and `A n ∩ t⁻¹ (B n)` need not be
rays. Depth shifts enlarge the first and shrink the second, so they converge to rays
(`isRay_limitRay`), called `t A + B` and `A ∩ t⁻¹ B`. Main results: these are the least ray above
the first family and the greatest ray below the second (`mem_hom_limitRay_iff`), and their log
volumes grow at the same rates as those of the families (`IsRay.tendsto_val_mapSup_div`,
`IsRay.tendsto_val_infComap_div`). Convergence is depth by depth. In this section `B` is a ray, and
balls are written `π ^ n o ^ ι`.
-/

section

open Filter Topology Set ValuedModule MetricLattice
variable {O : Type} [CommRing O] {ι κ : Type} [Fintype ι] [Fintype κ]
namespace PlaceModule
variable {P : PlaceModule O} {A X : ℕ → P.Sub ι} {B X' : ℕ → P.Sub κ} {t : Matrix κ ι O}
  {s m n : ℕ}
/-- The depth shift by `(k, l)` of a family `X` of lattices: its member at the depth `n` is the
layer of `X (k + n + l)` between the depths `k` and `k + n`. Of the `k + n + l` digits in base `π`
it drops the first `k` and the last `l`. For example, take the map `t = π ^ a` on a line.
* The index `k` saturates. The images `X n = π ^ a o + π ^ n o` are shifted, for `k ≥ a`, to the
  constant family `o`, which stands for the image of `t`, the whole line.
* The index `l` keeps only the points that lift to deeper members. The solutions
  `X n = π ^ (n - a) o ∩ o` of `t x ≡ 0` modulo `π ^ n` are shifted, for `l ≥ a`, to the family
  `π ^ n o`, which stands for the kernel of `t`, the zero subspace. -/
noncomputable def depthShift (q : ℕ × ℕ) (X : ℕ → P.Sub ι) (n : ℕ) : P.Sub ι :=
  layer q.1 n (X (q.1 + n + q.2))

/-- A ray: a family of lattices that all depth shifts fix. It imitates `(V ∩ o ^ ι) + π ^ n o ^ ι`
for a subspace `V`; if `V` is proper, this is a geodesic ray in the building of `GL` from `o ^ ι`
towards `V`. For the line `V = K (1, 1)` it is `o (1, 1) + π ^ n o²`. -/
def IsRay (A : ℕ → P.Sub ι) : Prop := ∀ q, depthShift q A = A

/-- The balls `π ^ n o ^ ι` form a ray, that of the zero subspace. -/
theorem isRay_ball : IsRay (P.ball · ι) := by sorry

/-- The constant family `o ^ ι` is a ray, that of the whole space. -/
theorem isRay_const : IsRay fun _ => P.ball 0 ι := by sorry

variable (X) in
/-- The limit, depth by depth and if it exists, of the depth shifts of a family by `(k, l)` as
`k, l → ∞`. For the reductions modulo `π ^ n` of a submodule of `o ^ ι` it imitates the integral
points of the span; for the solutions of linear equations modulo `π ^ n`, those that lift to exact
solutions. Both cases are worked out on a line at `depthShift`. -/
noncomputable def limitRay : ℕ → P.Sub ι := limUnder atTop (depthShift · X)

section Limit
variable (h : (∀ q, X ≤ depthShift q X) ∨ ∀ q, depthShift q X ≤ X)
include h
/-- If all depth shifts enlarge a family, or all shrink it, their limit is a ray. -/
theorem isRay_limitRay : IsRay (limitRay X) := by sorry

end Limit
namespace IsRay
variable (h : IsRay A)
include h
/-- The member of a ray at the depth `n` is each layer of thickness `n` of a deeper member. -/
theorem layer_eq (le : s + n ≤ m) : layer s n (A m) = A n := by sorry

/-- The member of a ray at the depth `n` lies between `π ^ n o ^ ι` and `o ^ ι`. -/
theorem mem_Icc (n : ℕ) : A n ∈ Icc (P.ball n ι) (P.ball 0 ι) := by sorry

variable (hB : IsRay B) (t)
include hB
local notation "image" => fun n => Sub.mapSup (A n) t (B n)
local notation "preimage" => fun n => Sub.infComap (A n) t (B n)
/-- Depth shifts enlarge the family `t (A n) + B n`. -/
theorem mapSup_le_depthShift (q) : image ≤ depthShift q image := by sorry

/-- Depth shifts shrink the family `A n ∩ t⁻¹ (B n)`. -/
theorem depthShift_le_infComap (q) : depthShift q preimage ≤ preimage := by sorry

end IsRay
end PlaceModule

end

/-!
## The generic fibre of a place module

This section recovers subspaces, with their dimensions, from axiomatic lattices. In step 3 it supplies
the subspaces of the Gaussian model (`Model.Gaussian.Model.Steps`), and in step 4 the subspaces over
the completion at a prime (`Place.IntegralStructure`). Let `P` be a place module over a ring `O`,
modelled on the lattices in `K ^ ι` for a valued field `K` with valuation ring `o`. A *ray*
(`IsRay`) is a family of lattices `A n` (in Lean `A.1 n`) like `(V ∩ o ^ ι) + π ^ n o ^ ι` for a
subspace `V` over the completion of `K`; the line `K (1, 1)` gives `o (1, 1) + π ^ n o²`. The log
volume of `A n` is `n (r - |ι|)` for a real number `r`, the *rank* of `A`. In Lean `val (A.1 n)` is
that log volume, while `val A` and `dim A` are both the rank.

Main result: the rays form a rank module (`RankModule`: a complete system of subspaces with a real
dimension and rank–nullity), the *generic fibre* (`genericFibre`). Its scalars are still `O`. The
rays `t A + B` and `A ∩ t⁻¹ B` are limits of depth shifts (`Place.Ray`). Their ranks are growth
rates of log volumes, so rank–nullity follows from the modular law of lattices, and dimensions of
images are growth rates of counts (`tendsto_conditions_div`). Symmetries act on rays (`rayAction`).
The name is unrelated to `ParabolicBundle.GenericFibre`, over `ℙ¹`.
-/

section

open Filter Topology ValuedModule RankModule MetricLattice
noncomputable section
namespace PlaceModule
variable {O : Type} [CommRing O] {P : PlaceModule O} {ι κ : Type} [Fintype ι] [Fintype κ]
variable (P) in
/-- The rays (`IsRay`: families like `(V ∩ o ^ ι) + π ^ n o ^ ι` for a subspace `V`) as a valued
module. It is `genericFibre` without its least and greatest subspaces, and `P.rayModule.Sub ι` is by
definition `P.genericFibre.Sub ι`. A matrix maps the ray `A` into the ray `B` if it maps `A n` into
`B n` for all `n`. The value is the rank `val (A 1) + |ι|`, the dimension modulo `π`. The rays
`t A + B` and `A ∩ t⁻¹ B` are the least ray above the family `t (A n) + B n` and the greatest ray
below the family `A n ∩ t⁻¹ (B n)` (`limitRay`, `mem_hom_limitRay_iff`).

The main axioms of a `ValuedModule` to check: a matrix `s` maps `t A + B` into a ray `Y` if and
only if `s t` maps `A` and `s` maps `B` into `Y` (`mem_mapSup`), dually for `A ∩ t⁻¹ B`
(`mem_infComap`), rank–nullity (`modular`), and rays `A ≤ B` of the same rank are equal
(`eq_of_val_le`). -/
def rayModule : ValuedModule O where
  Obj ι _ := {A : ℕ → P.Sub ι // IsRay A}
  hom A B := ⨅ n, (A.1 n).hom (B.1 n)
  mapSup A t B := ⟨_, isRay_limitRay (.inl (A.2.mapSup_le_depthShift t B.2))⟩
  infComap A t B := ⟨_, isRay_limitRay (.inr (A.2.depthShift_le_infComap t B.2))⟩
  val {ι} _ A := val (A.1 1) + Fintype.card ι
  nonempty _ _ := by sorry
  one_mem := by sorry
  mul_mem hs ht := by sorry
  mem_mapSup {_ _ _ _ _ _ A B Y s t} := by sorry
  mem_infComap {_ _ _ _ _ _ A B X s t} := by sorry
  modular A t B := by sorry
  eq_of_val_le {_ _ _ A B} le ge := by sorry

variable {A A' : P.rayModule.Sub ι} {t : Matrix κ ι O} {B : P.rayModule.Sub κ}
variable (A t B)
/-- Cauchy sequences of rays converge, for the distance `rank (A + A') - rank (A ∩ A')`. -/
instance : CompleteSpace (P.rayModule.Sub ι) := by sorry

variable (P) in
/-- **The generic fibre** of a place module: the rank module whose subspaces are the rays and whose
dimension is the rank. It imitates the passage from `o` to its field of fractions `K`, a subspace
`V` of `K ^ ι` being given by the lattices `(V ∩ o ^ ι) + π ^ n o ^ ι`; for a discrete valuation
such families are the subspaces over the completion of `K`. The scalars remain `O`, as only matrices
over `O` act on lattices. The ray of the balls `π ^ n o ^ ι` is the zero subspace, and the constant
family `o ^ ι` is the whole space. -/
def genericFibre : RankModule O where
  toValuedModule := P.rayModule
  boundedOrder ι _ :=
    { bot := ⟨_, isRay_ball⟩
      top := ⟨_, isRay_const⟩
      bot_le A := by sorry
      le_top A := by sorry }
  valuation_bot ι _ := by sorry
  val_top ι _ := by sorry

variable (P) in
/-- The symmetries of a place module act on its generic fibre, by `(g A) n = g (A n)`. This is a
ray because `g` commutes with layers, and `g` commutes with `A ∩ t⁻¹ B` on rays by passage to the
limit. -/
def rayAction : P.symmetries →* P.genericFibre.Hom P.genericFibre where
  toFun g :=
    { app A := ⟨fun n => g.1.app (A.1 n), fun _ => funext fun n => by
        rw [depthShift, ← app_layer, A.2.layer_eq le_self_add]⟩
      app_infComap A t B := by sorry
      val_sub A B := by sorry }
  map_one' := by sorry
  map_mul' _ _ := by sorry

end PlaceModule

end
end
