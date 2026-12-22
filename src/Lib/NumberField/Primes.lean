import Mathlib

/-!
# Primes of a number field
-/

/-!
## The radical in a number field

Let `K` be a number field. The radical in the `abc` conjecture is a product of norms `N v` of primes
`v` of `K`, each taken once. This section defines its logarithm, divided by `[K : ℚ]` like the
absolute logarithmic height `NumberField.absLogHeight₁`: for a set of primes (`truncatedCount`), and
for the equation `x + (1 - x) = 1` (`logRadical`).
-/

section

open Module Real NumberField IsDedekindDomain
variable {K : Type*} [Field K] [NumberField K]
/-- The logarithm `log N v` of the absolute norm of a prime `v` of a number field. The norm is the
number of elements of the residue field. -/
noncomputable def IsDedekindDomain.HeightOneSpectrum.logNorm (v : HeightOneSpectrum (𝓞 K)) : ℝ :=
  log (Ideal.absNorm v.asIdeal)

end

/-!
## Frobenius on the algebraic closure of a prime field

The algebraic closure `𝔽̄_p` of `𝔽_p` is written `𝔽̄_[p]`. Each element lies in a finite field
`𝔽_{p ^ f}`, so it is fixed by `x ↦ x ^ p ^ f`. Since `f` divides `n!` for large `n`, each point
of the projective line over `𝔽̄_p` is fixed by `x ↦ x ^ p ^ n!` for all large `n`
(`OnePoint.eventually_map_pow_factorial_eq_self`). This is used for Harder–Narasimhan filtrations
of parabolic bundles, to pull back by powers of Frobenius that fix the marked points.
-/

section

open Filter IntermediateField
notation "𝔽̄_[" p "]" => AlgebraicClosure (ZMod p)

end

/-!
## Orders at primes and averages over the primes of a number field

This section has the basic facts on the primes `v` of a number field `K`, and the sums over primes from
which heights and radicals are built. We write `N v` for the norm, `p` for the residue
characteristic, `e` and `f` for the ramification index and inertia degree, and `L` for a finite
extension of `K`.

The average over the primes `primeAverage b = (∑ b v · log N v) / [K : ℚ]` is the normalised degree
of the divisor `∑ b v · v`. For the divisor of `x` it is `log |N x| / [K : ℚ]` (`primeAverage_ord`).
It is unchanged by pull-back to `L` (`primeAverage_under`), since `N (v 𝓞_L) = N v ^ [L : K]`. The
truncated count of a finite set of primes (`truncatedCount`) is the case where each has coefficient
one, and `logRadical` is the logarithm of the radical in the abc conjecture, divided by `[K : ℚ]`.
`Lib.NumberField.Place.Average` adds the infinite places.

Reference: Neukirch, Algebraic Number Theory, 1999; for truncated counts, Vojta, Diophantine
approximation and Nevanlinna theory, 2011, §22, Definition 22.4.
-/

section

open Module Function Real
open NumberField IsDedekindDomain
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
namespace IsDedekindDomain.HeightOneSpectrum
variable (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
/-- The residue characteristic of `v`: the prime number `p` below `v`. -/
noncomputable def p : ℕ := ringChar (𝓞 K ⧸ v.asIdeal)

/-- The residue characteristic of a prime is a prime number. -/
instance fact_prime_p {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) : Fact v.p.Prime := by sorry

end IsDedekindDomain.HeightOneSpectrum

end

/-!
## Weights of primes and the product formula

This section states the product formula for the integers of a number field `K`, normalised by the
degree. A nonzero prime `𝔭` of `K` has the weight `log N(𝔭) / [K : ℚ]` (`normalizedLogNorm`). The
orders of a nonzero integer `a` at the primes, with these weights, add up to `log |N(a)| / [K : ℚ]`,
the mean of `log |σ a|` over the complex embeddings `σ` (`normalizedLogAbsNorm_eq_sum_of_subset`),
and over any finite set of primes to at most that number (`sum_normalizedLogNorm_mul_divisor_le`).

The weights are used for sums over primes in `Lib.LFunction.Artin.PrimeSums`, and in `New.Model` to
add up local indices and ranks. For the latter, the orders of an integer are collected in its
`divisor`, a finitely supported function with nonnegative real values.
-/

section

open NumberField IsDedekindDomain
open scoped NNReal
noncomputable section
variable {K : Type} [Field K] [NumberField K]
namespace IsDedekindDomain.HeightOneSpectrum
variable (𝔭 : HeightOneSpectrum (𝓞 K))
/-- The normalised log norm `log N(𝔭) / [K : ℚ]` of a prime: the weight of the order at `𝔭` in the
product formula. -/
def normalizedLogNorm : ℝ := 𝔭.logNorm / Module.finrank ℚ K

end IsDedekindDomain.HeightOneSpectrum

end
end

/-!
## Large primes of degree one

This section shows that a number field `F` has unramified primes of degree one over arbitrarily large
rational primes `p` (`PadicIntPoint.exists_lt_p`). Such a prime, with its ring map `𝓞 F → ℤ_[p]`, is
called a `ℤ_p`-point (`PadicIntPoint`).

The values of a nonconstant integer polynomial have infinitely many prime factors (Schur). If the
polynomial is separable, its root modulo a large such prime is simple and lifts by Hensel's lemma;
apply this to the minimal polynomial of a generator of `F`. The folders `New.Lift`,
`New.WittVanishing` and `New.Zeta` use these results to choose an auxiliary prime.

For each prime `𝔭` over `p` fix a ring map `𝓞 F → 𝔽̄_p` with kernel `𝔭`
(`HeightOneSpectrum.toResidue`). Distinct integers of `F` stay distinct modulo all but finitely many
primes (`HeightOneSpectrum.eventually_eq_of_toResidue_eq`).

Reference: Schur, Über die Existenz unendlich vieler Primzahlen in einigen speziellen arithmetischen
Progressionen, 1912; Hensel's lemma.
-/

section

open NumberField Polynomial
open scoped Nat
open IsDedekindDomain
noncomputable section
variable {F : Type} [Field F] [NumberField F]
namespace IsDedekindDomain.HeightOneSpectrum
variable (𝔭 : HeightOneSpectrum (𝓞 F))
/-- The residue of an integer at the prime `𝔭` over `p`, in the algebraic closure of `𝔽_p`. An
embedding of the residue field is fixed once and for all. -/
def toResidue : 𝓞 F →+* 𝔽̄_[𝔭.p] :=
  letI := ZMod.algebra (𝓞 F ⧸ 𝔭.asIdeal) 𝔭.p
  (IsAlgClosed.lift (R := ZMod 𝔭.p)).toRingHom.comp (Ideal.Quotient.mk 𝔭.asIdeal)

open Filter
end IsDedekindDomain.HeightOneSpectrum

end
end
