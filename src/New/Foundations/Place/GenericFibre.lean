import New.Foundations.Place.Ray
import New.Foundations.RankModule.Filtration

/-! Selected declarations from abc-lean, with longer proofs omitted. -/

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
