import New.Model.Gaussian.Model.Basic
import New.Model.Gaussian.Model.ConditionalProjection
import Lib.CatZero.Associativity
import Lib.ValuedLattice.RealFiltration.Map

/-! Selected declarations from abc-lean, with longer proofs omitted. -/

open Discrete Discrete.PartitionProfile ValuedModule RealFiltration
open scoped NNReal
noncomputable section
variable {K : Type} [Field K]
namespace GaussianModel
variable (G : GaussianModel K) {ι : Type} [Fintype ι]
/-- The symmetries act on the subspaces `G.M.Sub ι` of `W^ι`, for the module `W = G.M` of the model,
by the field `G.action`. -/
instance : MulAction Symmetry (G.M.Sub ι) where
  smul g := (G.action g).app
  one_smul A := by sorry
  mul_smul g h A := by sorry

/-- The symmetries act on filtrations step by step. This is a push-forward (`RealFiltration.map`),
so the lemmas on that apply. The symbol `•` has two uses: `g • x` is this action, and `t • x`
multiplies the jumps by `t ≥ 0`. -/
instance : MulAction Symmetry G.M.Filtration where
  smul g x := x.map (G.action g).subspaceHom
  one_smul x := by sorry
  mul_smul g h x := by sorry

variable {G} in
/-- A local permutation takes definable subspaces to definable subspaces. -/
theorem isDefinableFrom_smul {S : G.M.Sub ι} (g : LocalPerm)
    (hS : IsDefinableFrom G.steps S) : IsDefinableFrom G.steps (g • S) := by sorry

end GaussianModel
