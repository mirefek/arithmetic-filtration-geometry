# Arithmetic filtration geometry

This is a standalone reading project for the arithmetic filtration geometry
in Alpöge's proofs (published at
<https://math.mit.edu/~drew/alpoge-anon-claude/>).

The previous edition extracted `ArithmeticFiltrationGeometry` from Project 10.
Andrew Sutherland's readable edition calls it `ArithmeticGaussianGeometry`.
This edition follows the refactored [abc-lean](https://github.com/lsernau/abc-lean)
at revision `6b1a33c`, where the corresponding structure is **`AdelicModel K`**.
It extends `GaussianModel K` over a number field and includes height data
on definable subspaces. Its special fibre is derived from the local lattices.

This edition extracts the definitions of the model, its special fibre, degrees
and the entropy of information points, together with the principal theorem
statements. It follows the original source module hierarchy and docstrings.
The extraction uses elaborated dependencies to remove unrelated declarations
and proof-only developments. Longer proofs and longer proof fields in data
definitions are marked with `sorry`. Short proofs needed for the definitions
remain. The original docstrings also refer to theorems and developments in
the full abc-lean project.

The root [ArithmeticFiltrationGeometry.lean](ArithmeticFiltrationGeometry.lean)
also states `AdelicModel.nonempty` with its construction omitted. Results in
this reading edition may depend on omitted proofs.

## Read the mathematics

- [Adelic/Defs.lean](src/New/Model/Adelic/Defs.lean) defines the model and explains
  the analogy with Hermitian vector bundles and Arakelov degree.
- [Gaussian/Model/Basic.lean](src/New/Model/Gaussian/Model/Basic.lean) defines
  its Gaussian model, including the symmetry action and the filtration of
  partition profiles.
- [RankModule/Premodule.lean](src/New/Foundations/RankModule/Premodule.lean)
  and [RankModule/Defs.lean](src/New/Foundations/RankModule/Defs.lean)
  develop the underlying linear algebra with a real-valued dimension.
- [Adelic/Lattices/Defs.lean](src/New/Model/Adelic/Lattices/Defs.lean)
  provides local lattices, the global index and local pairings.
- [Adelic/Reduction.lean](src/New/Model/Adelic/Reduction.lean) constructs the
  Gaussian special fibre over the algebraic closure of a prime field.
- [Degree/SlopeInequality.lean](src/New/Model/Adelic/Degree/SlopeInequality.lean)
  explains the classical analogy in a concrete example and develops degrees,
  the slope inequality and filtration heights.
- [ModP/Family/Entropy.lean](src/New/ModP/Family/Entropy.lean) relates the
  squared norm of an information point to Shannon entropy.

## Analogy with classical arithmetic geometry

| Classical arithmetic geometry | abc-lean |
| --- | --- |
| Vector space over a number field | `RankModule K` underlying `GaussianModel K` |
| Dimension | Real-valued dimension, normalized to 1 at the unit coordinate |
| Local integral lattice at a prime | `LocalLattices G 𝔭` |
| Family of local lattices | `GlobalLattices G` |
| Archimedean norm estimates | Hadamard-type matrix inequalities |
| Logarithmic height of a subspace | `AdelicModel.η` |
| Arakelov degree | `boxDeg`, `adelicDeg` |
| Reduction modulo a prime | `AdelicModel.fibre` |

This table summarizes the explanations in
[Adelic/Defs.lean](src/New/Model/Adelic/Defs.lean),
[Lattices/Defs.lean](src/New/Model/Adelic/Lattices/Defs.lean) and
[Degree/SlopeInequality.lean](src/New/Model/Adelic/Degree/SlopeInequality.lean).

## Dependency graphs

- [Interactive graph](docs/dependency-graph.html)
- [Structure dependencies](docs/structure-dependencies.svg)
- [Structure inheritance](docs/structure-inheritance.svg)
- [All definitions, with redundant edges hidden](docs/definition-dependencies-reduced.svg)
- [All definition dependencies](docs/definition-dependencies.svg)

Arrows point from dependencies to their users. Red dashed arrows indicate
structure extension. Select a declaration to see its docstring, Lean source,
dependencies and dependents.

The graphs use Lean’s compiled declaration types, definition bodies and resolved
source references. They cover the definitions retained in this compact edition.

## Build and explore

The only direct dependency is Mathlib. The original source revision of
abc-lean uses Lean 4.36.0. The project now uses Lean **4.38.0-rc2** and
Mathlib revision `5318d0d18f53ecc81b2eb95f2ee316198d1e29e5`, which uses
the same Lean toolchain. The dependency revisions are recorded in
[lake-manifest.json](lake-manifest.json).
The project builds with this toolchain. Warnings for intentionally omitted
proofs are expected.

```sh
export LEAN_NUM_THREADS=6
lake exe cache get
lake build
```

With the project built, the following commands show some central declarations.

```lean
import ArithmeticFiltrationGeometry

#print AdelicModel
#check GaussianModel
#check LocalLattices
#check GlobalLattices.index
#check AdelicModel.fibre
#check AdelicModel.boxDeg
#check AdelicModel.height
#check AdelicModel.nonempty
#check ModP.norm_info_sq
```

The graph generator requires Python 3 and Node.js. After a successful build, run
`python3 tools/graph/generate.py` from the repository. The option
`--source-only` regenerates the source-reference diagrams before compilation.

See [NOTICE](NOTICE), [ATTRIBUTION.md](ATTRIBUTION.md) and [LICENSE](LICENSE)
for attribution and licensing.
