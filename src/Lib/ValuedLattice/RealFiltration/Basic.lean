import Lib.ValuedLattice.Basic

/-! Selected declarations from abc-lean, with longer proofs omitted. -/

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
