import Mathlib

/-! Selected declarations from abc-lean, with longer proofs omitted. -/

open Matrix
noncomputable section
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {ι κ : Type}
/-- A matrix over `O` with its entries mapped to the `O`-algebra `K`, typically the field of
fractions. -/
abbrev Matrix.mapAlgebraMap (K : Type) [CommRing K] [Algebra O K] {ι κ : Type} (t : Matrix κ ι O) :
    Matrix κ ι K :=
  t.map (algebraMap O K)

variable [Fintype ι] [Fintype κ]
