import Mathlib

/-! Selected declarations from abc-lean, with longer proofs omitted. -/

namespace Setoid
variable {α β : Type*} {ι : Sort*}
/-- The preimage of a meet of equivalence relations is the meet of their preimages. -/
theorem comap_iInf (f : α → β) (Y : ι → Setoid β) : (⨅ i, Y i).comap f = ⨅ i, (Y i).comap f := by sorry

end Setoid
