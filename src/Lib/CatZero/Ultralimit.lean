import Lib.CatZero

/-!
# Ultralimits of CAT(0) cones

This file constructs the limits in which steps 5 (Digits) and 6 (Lift) work: filtrations with real
jumps are rescaled limits of filtrations with integer jumps, and the filtration cone over a number
field is compared with its reductions modulo larger and larger primes. In such limits bounded errors
vanish after division by large scales (`Represents.inv_smul_of_dist_smul_le`).

Let `X i` be CAT(0) cones (`CatZeroCone`) and `𝒰` an ultrafilter on the indices. The points of
`Ultralimit 𝒰 X` are the families of bounded norm, identified when their distance tends to zero
along `𝒰`: the metric ultralimit of the `X i`, pointed at their apexes. Bounded families, the
metric, maps, completeness and the closed sets below use no more than distances and the base
points. `Represents x ξ` says that `x` is such a family with class `ξ`. Main result (the last
instance of the section "The cone"): the ultralimit is again a CAT(0) cone. Completeness holds as
near points have uniformly near representatives (`Represents.exists_forall_dist_lt`), and the other
axioms are equalities and weak inequalities, which pass to the limit. So do uniformly Lipschitz maps
that preserve the apex ("Maps") and isometric actions that commute with scaling ("Isometric
actions"). Ultralimits of families of sets are closed, if some function of the index tends to
infinity along `𝒰` ("Limits of sets"), and a cone embeds in its ultrapower ("Constant
families"). For cones of filtrations see `Lib.ValuedLattice.RealFiltration.LimitMap`.

Reference: Alexander, Kapovitch, Petrunin, *Alexandrov geometry* (arXiv 1903.08539, preliminary
version 1), 2019, 3.3, 3.6, 8.1.6; Bridson–Haefliger, *Metric Spaces of Non-Positive Curvature*,
1999, I.5.
-/

open Filter Topology
open scoped NNReal RealInnerProductSpace
namespace CatZeroCone
variable {I : Type*} (𝒰 : Ultrafilter I) (X Y : I → Type*) [∀ i, CatZeroCone (X i)]
    [∀ i, CatZeroCone (Y i)]
/-- The families of points `x i : X i` that are bounded along `𝒰`: one constant bounds `‖x i‖` for
`𝒰`-almost all `i`. They form a pseudometric space, in which the distance is the limit along `𝒰` of
the distances in the `X i`. -/
def BoundedFamily : Type _ := {x : ∀ i, X i // IsBoundedUnder (· ≤ ·) 𝒰 (‖x ·‖)}

variable {𝒰 X Y}
theorem isBoundedUnder_norm_zero : IsBoundedUnder (· ≤ ·) 𝒰 fun i => ‖(0 : X i)‖ := by sorry

/-- The distance of two bounded families is the limit along `𝒰` of the distances of their terms. -/
noncomputable instance : PseudoMetricSpace (BoundedFamily 𝒰 X) where
  dist x y := limUnder (𝒰 : Filter I) fun i => dist (x.1 i) (y.1 i)
  dist_self x := by sorry
  dist_comm x y := by sorry
  dist_triangle x y z := by sorry

variable (𝒰 X) in
/-- The ultralimit of the CAT(0) cones `X i` along `𝒰`, based at their apexes: the bounded families,
two of them being identified if their distance tends to zero along `𝒰`. For a constant family of
cones it is called the ultrapower. -/
def Ultralimit : Type _ := SeparationQuotient (BoundedFamily 𝒰 X)

namespace Ultralimit
noncomputable instance : MetricSpace (Ultralimit 𝒰 X) :=
  inferInstanceAs (MetricSpace (SeparationQuotient (BoundedFamily 𝒰 X)))

noncomputable instance : Zero (Ultralimit 𝒰 X) :=
  ⟨SeparationQuotient.mk (X := BoundedFamily 𝒰 X) ⟨_, isBoundedUnder_norm_zero⟩⟩

open Classical in
variable (𝒰) in
/-- The class of a family: the point of the ultralimit that it defines if it is bounded along `𝒰`.
The value at other families is never used. -/
noncomputable def ofFamily (x : ∀ i, X i) : Ultralimit 𝒰 X :=
  if h : IsBoundedUnder (· ≤ ·) 𝒰 (‖x ·‖) then SeparationQuotient.mk (X := BoundedFamily 𝒰 X) ⟨x, h⟩
  else 0

/-- The family `x` represents the point `ξ` of the ultralimit: it is bounded along `𝒰` and its class
is `ξ`. This takes the place of the convergence of `x` to `ξ`. -/
structure Represents (x : ∀ i, X i) (ξ : Ultralimit 𝒰 X) : Prop where
  bounded : IsBoundedUnder (· ≤ ·) 𝒰 (‖x ·‖)
  ofFamily_eq : ofFamily 𝒰 x = ξ

/-- A chosen bounded family that represents the point `ξ` of the ultralimit. -/
noncomputable def out (ξ : Ultralimit 𝒰 X) : ∀ i, X i := (Quotient.out ξ).1

theorem represents_out (ξ : Ultralimit 𝒰 X) : Represents ξ.out ξ := by sorry

variable {x y : ∀ i, X i} {ξ η : Ultralimit 𝒰 X}
namespace Represents
variable (hx : Represents x ξ)
include hx
/-- The distance of two points of the ultralimit is the limit along `𝒰` of the distances of any
representatives. -/
theorem tendsto_dist (hy : Represents y η) :
    Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 (dist ξ η)) := by sorry

end Represents
/-- The map of ultralimits induced by maps `f i : X i → Y i`, applied termwise to a chosen
representative. The choice does not matter if the `f i` have a common Lipschitz constant and
preserve the apex (`Represents.map`). -/
noncomputable def map (f : ∀ i, X i → Y i) (ξ : Ultralimit 𝒰 X) : Ultralimit 𝒰 Y :=
  ofFamily 𝒰 fun i => f i (ξ.out i)

/-- Scalars, and the isometries of the section "Isometric actions", act termwise. -/
noncomputable instance {G : Type*} [∀ i, SMul G (X i)] : SMul G (Ultralimit 𝒰 X) :=
  ⟨fun g => map fun _ a => g • a⟩

/-- The inner product of the ultralimit is defined from distances by the law of cosines; it is the
limit of the inner products (`Represents.tendsto_inner`). -/
noncomputable instance : Inner ℝ (Ultralimit 𝒰 X) :=
  ⟨fun ξ η => (dist ξ 0 ^ 2 + dist η 0 ^ 2 - dist ξ η ^ 2) / 2⟩

/-- The inner product of two points of the ultralimit is the limit along `𝒰` of the inner products
of any representatives. -/
theorem Represents.tendsto_inner (hx : Represents x ξ) (hy : Represents y η) :
    Tendsto (fun i => ⟪x i, y i⟫) 𝒰 (𝓝 ⟪ξ, η⟫) := by sorry

/-- An ultralimit of CAT(0) cones is complete. -/
instance : CompleteSpace (Ultralimit 𝒰 X) := by sorry

noncomputable instance : ConeAdd (Ultralimit 𝒰 X) :=
  ⟨fun ξ η => ofFamily 𝒰 fun i => ξ.out i ∔ η.out i⟩

/-- The termwise sum of representatives of `ξ` and `η` represents `ξ ∔ η`. -/
theorem Represents.coneAdd (hx : Represents x ξ) (hy : Represents y η) :
    Represents (fun i => x i ∔ y i) (ξ ∔ η) := by sorry

/-- **An ultralimit of CAT(0) cones is a CAT(0) cone**; multiples and sums are taken termwise. -/
noncomputable instance : CatZeroCone (Ultralimit 𝒰 X) :=
  have out (ξ : Ultralimit 𝒰 X) := ξ.represents_out
  have inner (ξ η) := (out ξ).tendsto_inner (out η)
  have sum (ξ η) := (out ξ).coneAdd (out η)
  { inner_eq _ _ := rfl
    inner_smul_left a ξ η := by sorry
    inner_add_inner_le ζ ξ η := by sorry
    inner_coneAdd_self_le ξ η := by sorry }

theorem Represents.tendsto_norm (hx : Represents x ξ) : Tendsto (fun i => ‖x i‖) 𝒰 (𝓝 ‖ξ‖) := by sorry

section Const
variable {Z : Type*} [CatZeroCone Z] (a : Z)
variable (𝒰) in
/-- The class of the constant family with value `a`. This embeds a cone in its ultrapower. -/
noncomputable def ofConst : Ultralimit 𝒰 fun _ => Z := ofFamily 𝒰 fun _ => a

/-- The map from a cone to its ultrapower given by constant families is a cone embedding: it
preserves inner products, hence distances, multiples and sums. -/
theorem isConeEmbedding_ofConst : IsConeEmbedding (ofConst 𝒰 : Z → _) := by sorry

end Const
end Ultralimit
end CatZeroCone
