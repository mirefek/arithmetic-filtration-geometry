# Arithmetic filtration geometry

This is an attempt to localize a central definition in Alpöge's proofs (published
at [https://math.mit.edu/~drew/alpoge-anon-claude/]) in a simple repo.
This analysis is coming from `project-10`, although the same structure is present across all projects.
The naming is a little different since my Sol named the definitions a little differently from Andrew Sutherland's Claude,
in his version, the name is `ArithmeticGaussianGeometry`.

Start with the [structure and its fields](ArithmeticFiltrationGeometry/Geometry.lean#L35)
and the [short applications](ArithmeticFiltrationGeometry.lean). This standalone Lean
library extracts the definition from Project 10 at revision `66d5bb1`. Its only direct
dependency is Mathlib. The independent readable edition calls the same structure
`ArithmeticProofFramework.ArithmeticGaussianGeometry`.

**Proof status.** This is a reading edition. Each omitted proof is marked with
`sorry`, including the construction of the binary input model, the passage to
an arithmetic geometry, and the existence of a degree theory. Some definitions
use classical choice applied to existence statements. A successful build checks
the statements and the included proof steps. Use `#print axioms` to see whether
a particular result depends on an omission.

**Comparison with Project 10.** The standalone library contains all 142 source
declarations identified by following the structure's dependencies through
types, constructors and definition bodies, excluding theorem proofs. Including
the related material, 326 shared declarations were checked against the compiled
original. All their elaborated types matched, including the constructor types
that encode structure fields. The 145 definition bodies in this comparison
matched after erasing proof terms and ignoring binder names and metadata.

## Build and explore

With Elan installed, run the following in this directory. The toolchain and
manifest pin Lean 4.34.1 and the Mathlib revision used by Project 10.

```sh
export LEAN_NUM_THREADS=6
lake exe cache get
lake build
```

The cache command is only needed on a fresh checkout. Open this directory as
the Lean workspace. In a separate Lean file, try the following.

```lean
import ArithmeticFiltrationGeometry

open ArithmeticProofFramework

#print ArithmeticFiltrationGeometry
#check GaussianFiltrationModel.chain
#check ArithmeticFiltrationGeometry.reduceSubobject_mapIntegerMatrix_comparison
#check ResidueGeometry.distToZero_sq_eq_entropy
#check ArithmeticFiltrationGeometry.distToZero_sq_reduce_eq_entropy
#check ArithmeticFiltrationGeometry.weighted_residue_image_defect_lt_top
#print axioms exists_geometry_with_degree
```

## From a random variable to a filtration

Take a variable `Z` depending on finitely many coordinates of a product of
uniform finite alphabets. The fibers of `Z` form a partition. The map `F` of
a Gaussian model sends the associated step family to a filtration `x` of
subobjects. At two thresholds `a, b` the dimension of `x.step a ⊓ y.step b`
gives the joint upper-tail mass of the pair. The squared distance between
filtrations is the integral of the squared difference under this joint law.

For this `x`, the law is centered Gaussian with variance `H(Z)`. In particular
`distToZero x ^ 2 = H(Z)`, with entropy measured in nats. If `Z` determines
`Y`, the squared distance between their images is `H(Z) − H(Y)`. Independent
variables have zero metric pairing. See [Entropy](ArithmeticFiltrationGeometry/Entropy.lean)
for the hypotheses and the triangle inequality through the joint variable.

## What the arithmetic structure adds

An `ArithmeticFiltrationGeometry` extends `GaussianFiltrationModel ℚ`. It
requires density of the generated subobjects and a product law for disjoint
supports. At every prime `p` it supplies two maps out of the rational model.

* **Localization** sends a subobject into a completed integer model.
  Multiplication by a nonzero integer acts there by a shift given by its
  p-adic valuation. A lift of filtrations takes values in a metric lattice.
* **Reduction** sends a subobject to a Gaussian model over an algebraic
  closure of the field with `p` elements. It preserves dimensions and takes
  each admissible partition step to its residue counterpart. Consequently
  the filtration of `Z` still has squared distance `H(Z)` from zero after
  reduction. The root module shows the Lean proof in two steps.

For an integer matrix `t` and rational subobject `S`, applying `t` after
localization gives a subobject of the localization of `t(S)`. Their relative
dimension is the local map defect. The analogous defect after reduction
is bounded by the local one. This comparison is the last field of the
structure.

[Degree](ArithmeticFiltrationGeometry/Degree.lean) describes additional
data on a geometry. For generated `S`, the degree theory gives finiteness of
the sum of local map defects weighted by `log p`. The last theorem in the
root module deduces finiteness of the corresponding sum for reduction.
The proof uses extended nonnegative reals so that infinity remains visible.

## Where to find the definitions

| Module | Main definitions |
| --- | --- |
| [Filtrations](ArithmeticFiltrationGeometry/Filtrations.lean) | Valued lattices, filtration steps, joint law, metric, scaling and centering |
| [Subobjects](ArithmeticFiltrationGeometry/Subobjects.lean) | Admissible submodules, matrix images and preimages, generated subobjects, relative and total dimension |
| [Partitions](ArithmeticFiltrationGeometry/Partitions.lean) | Product alphabets, admissibility, entropy profiles, matrix weights, coordinate renamings |
| [GaussianModel](ArithmeticFiltrationGeometry/GaussianModel.lean) | Binary input model, Gaussian laws, actions, generating steps |
| [LocalModel](ArithmeticFiltrationGeometry/LocalModel.lean) | Shifted lattices, completed integer model, filtration lift and ray pairing |
| [Geometry](ArithmeticFiltrationGeometry/Geometry.lean) | Arithmetic structure, reduction of filtrations, local and weighted defects |
| [Entropy](ArithmeticFiltrationGeometry/Entropy.lean) | Finite-coordinate variables, Gaussian variance, distances and independence |
| [Degree](ArithmeticFiltrationGeometry/Degree.lean) | Degree theory, defect inequalities, reduction and metric comparisons |

See [NOTICE](NOTICE) for attribution and [LICENSE](LICENSE) for the Apache 2.0 license.
