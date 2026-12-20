import New.Foundations.RankModule.Definable

/-! Selected declarations from abc-lean, with longer proofs omitted. -/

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
