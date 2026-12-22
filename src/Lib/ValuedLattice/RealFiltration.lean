import Lib.ValuedLattice
import Lib.CatZero

/-!
# Real filtrations of metric lattices
-/

/-!
## Real filtrations of a complete metric lattice

From step 3 of the overview (Gaussian model) on, random variables define filtrations of a module,
and the proof computes with them. This folder shows that filtrations behave like square-integrable
random variables: they have a mean, a distance, an inner product and a sum. Read this section, then
`Lovasz` (the inner product), `Metric`, `Sum` (the main theorem: filtrations form a CAT(0) cone),
`Inner`, `IntegerJumps` (integer jumps) and `Map`; then, as needed, `Rescale`, and for
ultralimits `LimitMap` and `LimitLattice`.

The elements of `L` behave like subspaces, with the dimension `val` and the total dimension
`val ⊤`; `relVal S T = val S - val (S ⊓ T)` is the dimension of `S` modulo `T`. A *filtration* `x`
(`RealFiltration`) is a decreasing left-continuous family of *steps* `x_a ∈ L`, `a ∈ ℝ`, with finite
second moment, like the events `{X ≥ a}`. Its *jumps* are the indices `a` at which it drops, like
the values of `X`. The zero filtration has `0_a = ⊤` for `a ≤ 0` and `0_a = ⊥` for `a > 0`; the
`tail` of `x` at `a` is the distance from `x_a` to `0_a`. The file defines `indicator`, the Lovász
extension `lovasz χ x = ∫ (χ x_a - χ 0_a) da`, the `mean` (the case `χ = val`), `shift`, `const`
and `truncate`. Main result: with stepwise joins and meets, and the mean as dimension, filtrations
form a valued lattice, and the mean is strictly increasing (`eq_of_le_of_mean_le`).

Reference: for lattices of finite length, Cornut, *On Harder-Narasimhan filtrations and their
compatibility with tensor products*, 2018 (arXiv 1703.08047), 2.2.1, 2.2.3, 2.2.9, 2.2.10.
-/

section

open Filter Topology Set MeasureTheory MetricLattice CompleteMetricLattice
open scoped NNReal
variable {L : Type*} [CompleteMetricLattice L] {s : ℝ → L}
namespace MetricLattice
/-- The *tail* of a family `s` at `a`: the distance from `s a` to `⊤` for `a ≤ 0` and to `⊥` for
`a > 0`. If `s a` is the event `{X ≥ a}`, it is `P(X < a)` for `a ≤ 0` and `P(X ≥ a)` for
`a > 0`. -/
noncomputable def tail (s : ℝ → L) (a : ℝ) : ℝ := dist (s a) (if a ≤ 0 then ⊤ else ⊥)

end MetricLattice
variable (L) in
/-- A filtration of `L` indexed by `ℝ`: a decreasing left-continuous family of steps `x_a` from `⊤`
to `⊥` with finite second moment, like the events `{X ≥ a}` of a square-integrable random variable.
For subspaces of a finite-dimensional space it is a flag with a real number, the *jump*, on each
graded piece. Example: the steps are a plane for `a ≤ 2`, a line for `2 < a ≤ 5` and `0` for
`a > 5`; the jumps are `2` and `5`, and the mean is `7`. In general the steps may decrease
continuously, as for a random variable with a density. -/
structure RealFiltration where
  /-- The step `x_a` at the real number `a`, like the event `{X ≥ a}`. -/
  step : ℝ → L
  /-- The steps `x_a` decrease as `a` increases. -/
  antitone_step : Antitone step
  /-- The steps are left-continuous. -/
  continuousWithinAt_step : ∀ a, ContinuousWithinAt step (Iio a) a
  /-- The second moment is finite: if the steps are the events `{X ≥ a}`, twice the integral is
  `E X²`. This forces the limits `⊤` and `⊥`. -/
  integrable_mul : Integrable fun a => |a| * tail step a

/-- A decreasing family has a finite second moment if it lies between the meet and the join of two
filtrations. -/
theorem Antitone.integrable_mul_of_mem_uIcc (anti : Antitone s) (x y : RealFiltration L)
    (between : ∀ a, s a ∈ uIcc (x.step a) (y.step a)) : Integrable fun a => |a| * tail s a := by sorry

namespace RealFiltration
/-- The filtration with step `s ⌈a⌉` at `a`, for a decreasing family `s` indexed by `ℤ` that takes
the values `⊤` and `⊥`. -/
noncomputable def ofInt {s : ℤ → L} (anti : Antitone s) {m n : ℤ} (top : s m = ⊤) (bot : s n = ⊥) :
    RealFiltration L where
  step a := s ⌈a⌉
  antitone_step := by sorry
  continuousWithinAt_step a := by sorry
  integrable_mul := by sorry

/-- The filtration with the steps `f x_a`, for a monotone `1`-Lipschitz map `f` that preserves `⊤`
and `⊥`. Push-forward (`map`), restriction to a subspace (`restrict`) and `rescale` are of this
form. -/
def mapLipschitz {L' : Type*} [CompleteMetricLattice L'] (x : RealFiltration L)
    (f : BoundedOrderHom L L') (lipschitz : LipschitzWith 1 f) : RealFiltration L' where
  step := f ∘ x.step
  antitone_step := by sorry
  continuousWithinAt_step a := by sorry
  integrable_mul := by sorry

theorem step_injective : Function.Injective (step : RealFiltration L → ℝ → L) := by sorry

/-- The join is formed step by step, and imitates `max X Y`. -/
instance : Max (RealFiltration L) where
  max x y :=
    have anti := x.antitone_step.sup y.antitone_step
    ⟨_, anti, fun a => (x.continuousWithinAt_step a).sup (y.continuousWithinAt_step a),
      anti.integrable_mul_of_mem_uIcc x y (by simp [uIcc])⟩

/-- The meet is formed step by step, and imitates `min X Y`. -/
instance : Min (RealFiltration L) where
  min x y :=
    have anti := x.antitone_step.inf y.antitone_step
    ⟨_, anti, fun a => (x.continuousWithinAt_step a).inf (y.continuousWithinAt_step a),
      anti.integrable_mul_of_mem_uIcc x y (by simp [uIcc])⟩

/-- The order is that of the steps: `x ≤ y` if `x_a ≤ y_a` for all `a`. It imitates `X ≤ Y`. -/
noncomputable instance : PartialOrder (RealFiltration L) := .lift step step_injective

/-- With the stepwise order, join and meet, filtrations form a lattice. -/
noncomputable instance : Lattice (RealFiltration L) :=
  step_injective.lattice step .rfl .rfl (fun _ _ => rfl) fun _ _ => rfl

/-- The indicator `1_S`: the filtration with step `⊤` for `a ≤ 0`, `S` for `0 < a ≤ 1` and `⊥` for
`a > 1`, like the indicator function of an event. -/
noncomputable def indicator (S : L) : RealFiltration L :=
  ofInt (s := fun k => if k ≤ 0 then ⊤ else if k ≤ 1 then S else ⊥) (m := 0) (n := 2)
    (fun k l le => by grind [le_top, bot_le]) rfl rfl

/-- The filtration with a single jump at `0`. -/
noncomputable instance : Zero (RealFiltration L) := ⟨indicator ⊥⟩

/-- The Lovász extension, or Choquet integral, `∫ (χ x_a - χ 0_a) da`. It extends a function `χ` on
`L` with `χ ⊥ = 0` to filtrations: its value at the indicator of `S` is `χ S` (`lovasz_indicator`).
It imitates the layer-cake formula `E X = ∫ (P(X ≥ a) - P(0 ≥ a)) da`. The value is `0` if the
integrand is not integrable; for Lipschitz `χ` it is (`integrable_sub_of_lipschitzWith`). -/
noncomputable def lovasz (χ : L → ℝ) (x : RealFiltration L) : ℝ :=
  ∫ a, χ (x.step a) - χ (step 0 a)

/-- The *shift* of `x` by `c`, like `X + c`: all jumps move up by `c`, so the step at `a` is
`x_{a - c}`. -/
def shift (x : RealFiltration L) (c : ℝ) : RealFiltration L :=
  have anti : Antitone (x.step <| · - c) := fun _ _ h => x.antitone_step (sub_le_sub_right h c)
  { step a := x.step (a - c)
    antitone_step := by sorry
    continuousWithinAt_step a := by sorry
    integrable_mul := by sorry }

/-- The constant filtration `c`, with step `⊤` for `a ≤ c` and `⊥` for `a > c`, like a constant
random variable. -/
noncomputable def const (c : ℝ) : RealFiltration L := shift 0 c

/-- Scaling by `t` multiplies the positions of the jumps by `t`. -/
noncomputable instance : SMul ℝ≥0 (RealFiltration L) where
  smul t x := if ht : t = 0 then 0 else
    have pos : (0 : ℝ) < t := by positivity
    { step a := x.step (a / t)
      antitone_step _ _ h := by sorry
      continuousWithinAt_step a := by sorry
      integrable_mul := by sorry }

variable {x y : RealFiltration L} {R : ℝ} {𝒟 : Set L}
/-- A filtration is finite if it has finitely many distinct steps, like a simple function. -/
def IsFinite (x : RealFiltration L) : Prop := (range x.step).Finite

/-- The truncation of `x` to `[-R, R]`: jumps outside this interval are moved to its nearer end, as
in `max (min (X, R), -R)` for a random variable `X`. -/
noncomputable def truncate (x : RealFiltration L) (R : ℝ≥0) : RealFiltration L :=
  x ⊓ const R ⊔ const (-R)

end RealFiltration

end

/-!
## The Lovász extension and the inner product of filtrations

This section extends functions from subspaces to filtrations, and so defines the inner product of
filtrations. (The height of a filtration in step 4 of the overview is minus the extension of the
degree.) Here `L` is a complete metric lattice, with the dimension `val`, and a filtration `x` is a
decreasing family of steps `x_a ∈ L`, like the events `{X ≥ a}` of a random variable; `0_a` is `⊤`
for `a ≤ 0` and `⊥` for `a > 0`. The *Lovász extension* `lovasz χ x` of `χ : L → ℝ` is the integral
`∫ (χ x_a - χ 0_a) da`.

The inner product `⟪x, y⟫` is the extension of `val (S ⊓ T)` in both variables. For two flags with
the jumps `aᵢ`, `bᵢ` in a common adapted basis it is `∑ aᵢ bᵢ`, and for the indicators `1_S`, `1_T`
it is `val (S ⊓ T)`. Main result: `⟪x, y⟫` is the extension at `x` of `S ↦ ⟪1_S, y⟫`
(`inner_eq_lovasz`). The law of cosines is proved in `RealFiltration.Metric`.

Reference: for lattices of finite length, Cornut, *On Harder-Narasimhan filtrations and their
compatibility with tensor products*, 2018 (arXiv 1703.08047), 2.2.10, 2.3.1, 2.3.6; Lovász 1983;
Hoeffding 1940.
-/

section

open Filter Topology Set MeasureTheory MetricLattice CompleteMetricLattice
open scoped NNReal RealInnerProductSpace
namespace RealFiltration
variable {L : Type*} [CompleteMetricLattice L] {x y : RealFiltration L} {χ ψ : L → ℝ}
variable (x y) (S : L)
/-- The inner product of two filtrations is the Lovász extension of `val (S ⊓ T)` in both variables,
the integral over `(a, b)` of
`val (x_a ⊓ y_b) - val (x_a ⊓ 0_b) - val (0_a ⊓ y_b) + val (0_a ⊓ 0_b)`. It imitates Hoeffding's
formula for `E XY`. -/
@[irreducible] noncomputable instance : Inner ℝ (RealFiltration L) :=
  ⟨fun x y => lovasz (fun S => lovasz (fun T => val (S ⊓ T)) y) x⟩

unseal instInnerReal
end RealFiltration

end

/-!
## The distance between filtrations

This section makes the filtrations of a complete metric lattice `L` a complete metric space, in
imitation of `L²`. It is the metric of the CAT(0) cone of filtrations (`RealFiltration.Sum`), in
which the proof takes its limits. A filtration `x` is a decreasing left-continuous family of steps
`x_a ∈ L`, `a ∈ ℝ`, with finite second moment, like the events `{X ≥ a}` of a random variable. Its
*tail* at `a` is the dimension of `x_a` if `a > 0` and its codimension if `a ≤ 0`. The dimension of
`S` modulo `T` is `relVal S T`.

For two flags with the jumps `aᵢ`, `bᵢ` in a common adapted basis, `d(x, y)² = ∑ (aᵢ - bᵢ)²`. To do
without a basis, note that for numbers `X`, `Y` the `(a, b)` with `Y < b < a ≤ X` or `X < a ≤ b ≤ Y`
fill a triangle of area `(X - Y)² / 2`. So `d(x, y)²` is defined as twice the integral over `ℝ²` of
`relVal x_a y_b` for `b < a` and of `relVal y_b x_a` otherwise (`levelGap`). The main results are
the law of cosines for the inner product of `RealFiltration.Lovasz` (`inner_def`), the
instances `MetricSpace` and `IsSortingLattice` (joins and meets contract), and `CompleteSpace`, at
the end. The triangle inequality holds because `‖x + y - z‖²`, multiplied out formally, is the
integral of the defect in the triangle inequality of `L` (`tripleGap`). Completeness follows
from monotone convergence. The file opens with the rules of `IsSortingLattice` for the exponent `2`,
which also serve for ultralimits.

Reference: for lattices of finite length, Cornut, *On Harder-Narasimhan filtrations and their
compatibility with tensor products*, 2018 (arXiv 1703.08047), 2.3.1, 2.3.7, Prop. 2.
-/

section

open Filter Topology Set MeasureTheory MetricLattice CompleteMetricLattice
open scoped NNReal RealInnerProductSpace
open IsSortingLattice
variable {L : Type*} [CompleteMetricLattice L] {s : ℝ → L}
namespace RealFiltration
variable (x y z : RealFiltration L)
/-- The integrand of half the squared distance of `x` and `y`. At `q = (a, b)` it is the dimension
of `x_a` modulo `y_b` if `b < a`, and of `y_b` modulo `x_a` otherwise. If `x_a` and `y_b` are the
events `{X ≥ a}` and `{Y ≥ b}` for random variables `X` and `Y`, it is the probability that
`Y < b < a ≤ X` or `X < a ≤ b ≤ Y`; these `(a, b)` fill a triangle of area `(X - Y) ^ 2 / 2`. -/
noncomputable def levelGap (q : ℝ × ℝ) : ℝ :=
  if q.2 < q.1 then relVal (x.step q.1) (y.step q.2) else relVal (y.step q.2) (x.step q.1)

/-- The distance of two filtrations is the square root of twice the integral of `levelGap` over the
plane. It imitates the `L²` distance of random variables. -/
@[irreducible] noncomputable instance : Dist (RealFiltration L) :=
  ⟨fun x y => √(2 * ∫ q, levelGap x y q)⟩

unseal instDist
/-- The distance of filtrations obeys the triangle inequality. -/
noncomputable instance : PseudoMetricSpace (RealFiltration L) where
  dist_self := by sorry
  dist_comm := by sorry
  dist_triangle x y z := by sorry

/-- Replacing pairs of filtrations by their meets and joins does not increase the sum of the squared
distances between two pairs. This is the integral of the same inequality for the dimensions of steps
modulo steps. -/
instance : IsSortingLattice (RealFiltration L) 2 := by sorry

/-- **Filtrations form a metric space.** -/
noncomputable instance : MetricSpace (RealFiltration L) where
  eq_of_dist_eq_zero {x y} zero := by sorry

/-- **The metric space of filtrations is complete.** -/
instance : CompleteSpace (RealFiltration L) := by sorry

end RealFiltration

end

/-!
## The sum of two filtrations

This is the main file of the folder: filtrations have a sum `∔` and form a CAT(0) cone, in which the
proof computes from step 3 of the overview on, much as in a Hilbert space. A filtration `x` of a
complete metric lattice `L` is a decreasing left-continuous family of steps `x_a ∈ L` with finite
second moment, like the events `{X ≥ a}` of a random variable. Joins, meets and order are stepwise,
like `max`, `min` and `≤`; `x.shift c` is like `X + c`, and `const c` like a constant. In a lattice,
`uIcc S T` is the interval `[S ⊓ T, S ⊔ T]`.

For two flags, `∔` adds the jumps in a common adapted basis. In general `x ∔ y` is the only
filtration `z` with `x_a ⊓ y_b ≤ z_{a + b} ≤ x_a ⊔ y_b` (`eq_coneAdd_of_step_mem_uIcc`), and means
add (`mean_coneAdd`). The main result is the instance `CatZeroCone`. The idea is that of least
squares: the expression `‖x + y - z‖²`, multiplied out formally (`normSqAddSub`), is nonnegative and
vanishes at `z = x ∔ y`. Varying `x` and `y` to first order gives the mean of the sum and an upper
bound for its norm. The inequality `⟪w, x⟫ + ⟪w, y⟫ ≤ ⟪w, x ∔ y⟫` is one between means if `w` is an
indicator `1_S`: those of the filtrations induced on `S` (`restrict`); equality gives a distributive
law for steps (`inf_step_coneAdd_le`). In general integrate over the steps of `w`.

Reference: for lattices of finite length, Cornut, *On Harder-Narasimhan filtrations and their
compatibility with tensor products*, 2018 (arXiv 1703.08047), 2.2.3, 2.2.9, 2.3.5, 2.3.7.
-/

section

open Filter Topology Set MeasureTheory MetricLattice CompleteMetricLattice
open scoped NNReal RealInnerProductSpace CatZeroCone
variable {L : Type*} [CompleteMetricLattice L]
namespace RealFiltration
variable {x y z x' y' : RealFiltration L}
/-- The sum `x ∔ y` is the filtration whose step at `c` is the meet of the `x_a ⊔ y_b` with
`a + b = c`. It is not associative in general. -/
@[irreducible] noncomputable instance : ConeAdd (RealFiltration L) where
  coneAdd x y :=
    have anti : Antitone fun c => ⨅ a, x.step a ⊔ y.step (c - a) :=
      fun _ _ le => iInf_mono fun a => sup_le_sup_left ((y.shift a).antitone_step le) _
    { step c := ⨅ a, x.step a ⊔ y.step (c - a)
      antitone_step := by sorry
      continuousWithinAt_step c := by sorry
      integrable_mul := by sorry }

unseal instConeAdd
/-- **Filtrations form a CAT(0) cone.** The inner product obeys the law of cosines, is positively
homogeneous and superadditive on sums, and `‖x ∔ y‖²` is at most the expansion of `‖x + y‖²`. -/
noncomputable instance : CatZeroCone (RealFiltration L) where
  inner_eq := by sorry
  inner_smul_left t x y := by sorry
  inner_add_inner_le := by sorry
  inner_coneAdd_self_le := by sorry

end RealFiltration

end

/-!
## Push-forward of filtrations

This section applies a map of lattices to a filtration, step by step. The proof reduces filtrations
modulo a prime in this way (steps 4 and 6 of the overview). Let `f : MetricLatticeHom L L'` be a
monotone map of complete metric lattices that preserves the dimension `val` and `⊤`; it need not
preserve joins or meets. The *push-forward* `x.map f` has the steps `f x_a`. It preserves means and
norms and is 1-Lipschitz (`isNormPreservingContraction_map`), because `f` does not increase the
dimension of one element modulo another. If `f` also preserves meets, the push-forward preserves
inner products, distances and the sum `∔` (`isConeEmbedding_map`).

The extension of scalars of subspaces preserves meets. The reduction `S ↦ (S ∩ ℤⁿ) mod p` of
subspaces of `ℚⁿ` does not, and can lower distances: the lines through `(1, 0)` and `(1, p)` have
the same reduction.

Reference: for lattices of finite length, Cornut, *On Harder-Narasimhan filtrations and their
compatibility with tensor products*, 2018 (arXiv 1703.08047), 2.2.5, 2.3.2.
-/

section

open Filter Topology Set MeasureTheory MetricLattice CompleteMetricLattice CatZeroCone
open scoped NNReal RealInnerProductSpace
variable {L L' : Type*} [CompleteMetricLattice L] [CompleteMetricLattice L']
namespace RealFiltration
variable (f : MetricLatticeHom L L') (x y : RealFiltration L)
/-- The push-forward of `x`, with the steps `f (x_a)`, along a monotone map `f` that preserves the
dimension `val` and `⊤`. -/
noncomputable def map : RealFiltration L' :=
  x.mapLipschitz f.toBoundedOrderHom f.lipschitzWith

variable {x}
variable (x)
/-- **The push-forward is a contraction**: it preserves norms and is 1-Lipschitz. -/
theorem isNormPreservingContraction_map :
    IsNormPreservingContraction (map f) := by sorry

end RealFiltration

end
