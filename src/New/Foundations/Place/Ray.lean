import New.Foundations.Place.Basic

/-! Selected declarations from abc-lean, with longer proofs omitted. -/

open Filter Topology Set ValuedModule MetricLattice
variable {O : Type} [CommRing O] {ι κ : Type} [Fintype ι] [Fintype κ]
namespace PlaceModule
variable {P : PlaceModule O} {A X : ℕ → P.Sub ι} {B X' : ℕ → P.Sub κ} {t : Matrix κ ι O}
  {s m n : ℕ}
/-- The depth shift by `(k, l)` of a family `X` of lattices: its member at the depth `n` is the
layer of `X (k + n + l)` between the depths `k` and `k + n`. Of the `k + n + l` digits in base `π`
it drops the first `k` and the last `l`. For example, take the map `t = π ^ a` on a line.
* The index `k` saturates. The images `X n = π ^ a o + π ^ n o` are shifted, for `k ≥ a`, to the
  constant family `o`, which stands for the image of `t`, the whole line.
* The index `l` keeps only the points that lift to deeper members. The solutions
  `X n = π ^ (n - a) o ∩ o` of `t x ≡ 0` modulo `π ^ n` are shifted, for `l ≥ a`, to the family
  `π ^ n o`, which stands for the kernel of `t`, the zero subspace. -/
noncomputable def depthShift (q : ℕ × ℕ) (X : ℕ → P.Sub ι) (n : ℕ) : P.Sub ι :=
  layer q.1 n (X (q.1 + n + q.2))

/-- A ray: a family of lattices that all depth shifts fix. It imitates `(V ∩ o ^ ι) + π ^ n o ^ ι`
for a subspace `V`; if `V` is proper, this is a geodesic ray in the building of `GL` from `o ^ ι`
towards `V`. For the line `V = K (1, 1)` it is `o (1, 1) + π ^ n o²`. -/
def IsRay (A : ℕ → P.Sub ι) : Prop := ∀ q, depthShift q A = A

/-- The balls `π ^ n o ^ ι` form a ray, that of the zero subspace. -/
theorem isRay_ball : IsRay (P.ball · ι) := by sorry

/-- The constant family `o ^ ι` is a ray, that of the whole space. -/
theorem isRay_const : IsRay fun _ => P.ball 0 ι := by sorry

variable (X) in
/-- The limit, depth by depth and if it exists, of the depth shifts of a family by `(k, l)` as
`k, l → ∞`. For the reductions modulo `π ^ n` of a submodule of `o ^ ι` it imitates the integral
points of the span; for the solutions of linear equations modulo `π ^ n`, those that lift to exact
solutions. Both cases are worked out on a line at `depthShift`. -/
noncomputable def limitRay : ℕ → P.Sub ι := limUnder atTop (depthShift · X)

section Limit
variable (h : (∀ q, X ≤ depthShift q X) ∨ ∀ q, depthShift q X ≤ X)
include h
/-- If all depth shifts enlarge a family, or all shrink it, their limit is a ray. -/
theorem isRay_limitRay : IsRay (limitRay X) := by sorry

end Limit
namespace IsRay
variable (h : IsRay A)
include h
/-- The member of a ray at the depth `n` is each layer of thickness `n` of a deeper member. -/
theorem layer_eq (le : s + n ≤ m) : layer s n (A m) = A n := by sorry

/-- The member of a ray at the depth `n` lies between `π ^ n o ^ ι` and `o ^ ι`. -/
theorem mem_Icc (n : ℕ) : A n ∈ Icc (P.ball n ι) (P.ball 0 ι) := by sorry

variable (hB : IsRay B) (t)
include hB
local notation "image" => fun n => Sub.mapSup (A n) t (B n)
local notation "preimage" => fun n => Sub.infComap (A n) t (B n)
/-- Depth shifts enlarge the family `t (A n) + B n`. -/
theorem mapSup_le_depthShift (q) : image ≤ depthShift q image := by sorry

/-- Depth shifts shrink the family `A n ∩ t⁻¹ (B n)`. -/
theorem depthShift_le_infComap (q) : depthShift q preimage ≤ preimage := by sorry

end IsRay
end PlaceModule
