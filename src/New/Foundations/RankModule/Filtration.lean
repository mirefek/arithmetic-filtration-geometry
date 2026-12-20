import New.Foundations.RankModule.Dimension
import Lib.ValuedLattice.RealFiltration.Map

/-! Selected declarations from abc-lean, with longer proofs omitted. -/

open ValuedModule
open scoped NNReal RealInnerProductSpace CatZeroCone
variable {R : Type} [CommRing R] {M : RankModule R} {ι : Type} [Fintype ι]
namespace RankModule
variable (M) in
/-- The filtrations of `W`: decreasing left-continuous families `x_a` (`a` real) of subspaces of `W`
with finite second moment. If `dim x_a` is read as `P(X ≥ a)`, this is `E X² < ∞`: the function
`|a| * tail` is integrable, the tail being `1 - dim x_a` for `a ≤ 0` and `dim x_a` for `a > 0`. So
`x_a` tends to `W` at `-∞` and to `0` at `+∞`. A *jump* is a number at which the steps drop, a value
of `X`. For example, the indicator of a subspace `S` has `x_a = W` for `a ≤ 0`, `x_a = S` for
`0 < a ≤ 1` and `x_a = 0` for `a > 1`, with jumps at `0` and `1`. -/
abbrev Filtration : Type 1 := RealFiltration (M.Sub Unit)

namespace Filtration
open MeasureTheory MetricLattice RealFiltration
section Pi
variable {J κ : Type} [Fintype J] [Fintype κ] (e : (Σ _ : J, κ) ≃ ι)
  (y y' : J → RealFiltration (M.Sub κ))
/-- The direct sum of filtrations `y j` of `W ^ κ`: the filtration of `W ^ ι` whose step at `a` is
the product of the steps of the `y j` at `a`, where `e` splits the coordinates into blocks `κ`. -/
noncomputable def pi : RealFiltration (M.Sub ι) where
  step a := Sub.pi e fun j => (y j).step a
  antitone_step _ _ le := by sorry
  continuousWithinAt_step a := by sorry
  integrable_mul := by sorry

end Pi
/-- The direct sum of filtrations `y i` of `W`, a filtration of `W ^ ι`. -/
noncomputable abbrev box (y : ι → M.Filtration) : RealFiltration (M.Sub ι) := pi (.sigmaPUnit ι) y

/-- The power `x ^ ι` of a filtration of `W`, the direct sum of copies of `x`: the filtration of
`W ^ ι` whose step at `a` is `(x.step a) ^ ι`. -/
noncomputable abbrev pow (x : M.Filtration) (ι : Type) [Fintype ι] : RealFiltration (M.Sub ι) :=
  box fun _ => x

end Filtration
end RankModule
namespace ValuedModule.Reduction
variable {O S : Type} [CommRing O] [CommRing S] [Algebra O R] {σ : O →+* S} {N : RankModule S}
  (r : M.Reduction σ N) (x : M.Filtration)
/-- A reduction as a map of metric lattices (`MetricLatticeHom`) on the subspaces of `W ^ ι`: it is
monotone and preserves the whole space and the dimension. So it acts on filtrations step by step,
as `x.map r.subspaceHom`, and keeps multiples, norms and means. -/
noncomputable def subspaceHom : MetricLatticeHom (M.Sub ι) (N.Sub ι) where
  toOrderHom := ⟨_, r.isLax.monotone⟩
  val_map := by sorry
  map_top' := by sorry

end ValuedModule.Reduction
