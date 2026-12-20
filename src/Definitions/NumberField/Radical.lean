import Mathlib

/-! Selected declarations from abc-lean, with longer proofs omitted. -/

open Module Real NumberField IsDedekindDomain
variable {K : Type*} [Field K] [NumberField K]
/-- The logarithm `log N v` of the absolute norm of a prime `v` of a number field. The norm is the
number of elements of the residue field. -/
noncomputable def IsDedekindDomain.HeightOneSpectrum.logNorm (v : HeightOneSpectrum (𝓞 K)) : ℝ :=
  log (Ideal.absNorm v.asIdeal)
