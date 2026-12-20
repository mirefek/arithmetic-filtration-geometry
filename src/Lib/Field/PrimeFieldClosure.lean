import Mathlib

/-! Selected declarations from abc-lean, with longer proofs omitted. -/

open Filter IntermediateField
notation "𝔽̄_[" p "]" => AlgebraicClosure (ZMod p)
