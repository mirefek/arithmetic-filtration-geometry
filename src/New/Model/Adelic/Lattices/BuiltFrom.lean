import Lib.NumberField.House.RowNorm
import New.Model.Adelic.Lattices.Defs

/-! Selected declarations from abc-lean, with longer proofs omitted. -/

open NumberField IsDedekindDomain ValuedModule RankModule PlaceModule Matrix Finset Filter
  MetricLattice Discrete
open scoped House
noncomputable section
variable {K : Type} [Field K] {ι κ ρ : Type} [Fintype ι] [Fintype κ] [Fintype ρ]
/-- A definable subspace of some finite power `W ^ ι`, bundled with `ι` so that a height is one
function. -/
structure GaussianModel.Definable (G : GaussianModel K) where
  /-- The set of coordinates. -/
  {ι : Type}
  [fintype : Fintype ι]
  /-- The subspace of `W ^ ι`. -/
  sub : G.M.Sub ι
  mem : IsDefinableFrom G.steps sub

namespace GaussianModel.Definable
attribute [instance] fintype
variable {G : GaussianModel K} (A B : G.Definable) (g : LocalPerm)
/-- The direct sum `A ⊕ B`. -/
abbrev directSum : G.Definable := ⟨_, A.mem.directSum B.mem⟩

/-- The solutions in `A` of the integral equations `p x = 0`. -/
abbrev infKer (p : Matrix κ A.ι (𝓞 K)) : G.Definable :=
  ⟨_, A.mem.infKer (p.mapAlgebraMap K)⟩

/-- The group of local permutations, those of the sample space that involve finitely many sites,
acts on definable subspaces through the symmetries of `G`; the set of coordinates is kept. -/
instance : MulAction LocalPerm G.Definable where
  smul g A := ⟨_, G.isDefinableFrom_smul g A.mem⟩
  one_smul A := by sorry
  mul_smul g h A := by sorry

end GaussianModel.Definable
variable [NumberField K]
