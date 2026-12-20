import New.Model.Adelic.Defs
import New.Model.Adelic.Reduction
import New.Model.Adelic.Degree.SlopeInequality
import New.ModP.Family.Entropy

/-!
# Arithmetic filtration geometry

The corresponding structure in the readable rewriting `abc-lean` is
`AdelicModel K`. The imported files are taken from that rewriting, including
its original documentation and the definitions of the special fibre, degrees,
and information points. The longer existence construction is omitted below.
-/

variable (K : Type) [Field K] [NumberField K]

/-- **The adelic model.** Every number field has an adelic model: a Gaussian model that is generated
by its steps, with thin tails, equivariant lattices at all primes that keep the filtrations
additive modulo `π`, and a height on the definable subspaces that adds over direct sums, rises by at
most the size of `p` less its index when equations `p x = 0` are imposed, and is invariant under
local permutations. It is the analogue of a Hermitian vector bundle over `𝓞 K` with its Arakelov
degree. -/
theorem AdelicModel.nonempty : Nonempty (AdelicModel K) := by
  sorry
