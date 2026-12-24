import MoT.Pf.S18_N5c

/-!
# 18.N18.5, claim R: the statement about the lines in the charts of the slit

`LineLengthNull γ` is the input from which `GateNullChart γ` follows by changes of chart and of field (`S18_N5Rc`).
Definitions only. `gateVisits` is in `S18_N5c`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT.Sfc MoT.Anc

namespace MoT.Pf.S18_N5

/-- `f` maps the half plane conformally onto the complement of the arc of `a` up to the time `q`, continuously up to the
real line and to infinity, and no point has infinitely many preimages on the real line. -/
structure SlitChart (a : Passage) (q : ℝ) (f : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ f IGBlueprint.H
  inj : InjOn f IGBlueprint.H
  image : f '' IGBlueprint.H = IGBlueprint.H \ a.pos '' Ioc 0 q
  cont : ContinuousOn f {z | 0 ≤ z.im}
  top : Tendsto f (cocompact ℂ ⊓ 𝓟 {z | 0 ≤ z.im}) (cocompact ℂ)
  fib : ∀ w : ℂ, {y : ℝ | f y = w}.Finite

/-- **Claim R.** -/
def LineLengthNull (γ : ℝ) : Prop :=
  ∀ (e : Side) (g : GatePair), g.ordered (γ ^ 2) e → ∃ (T : HField → ℕ → ℝ) (f : HField → ℕ → ℂ → ℂ),
    (∀ᵐ H ∂g.steps.law,
      (∀ n : ℕ, T H n ∈ Ioo (0 : ℝ) 1 → MapsTo (g.first (γ ^ 2) H).pos (Ioc 0 (T H n)) IGBlueprint.H →
        SlitChart (g.first (γ ^ 2) H) (T H n) (f H n)) ∧
      ∀ s ∈ Ioo (0 : ℝ) 1, MapsTo (g.first (γ ^ 2) H).pos (Ioc 0 s) IGBlueprint.H →
        ∃ n : ℕ, s < T H n ∧ T H n < 1 ∧ MapsTo (g.first (γ ^ 2) H).pos (Ioc 0 (T H n)) IGBlueprint.H) ∧
    ∀ (n : ℕ) (m : ℂ → ℂ),
      DifferentiableOn ℂ m IGBlueprint.H → InjOn m IGBlueprint.H → MapsTo m IGBlueprint.H IGBlueprint.H →
      ContinuousOn m (IGBlueprint.H ∪ (fun x : ℝ => (x : ℂ)) '' Ioo (-1) 1) → (∀ y ∈ Ioo (-1 : ℝ) 1, (m y).im = 0) →
      ∀ (z : ℂ) (r : ℝ), 0 < r →
        ∀ᵐ H ∂g.steps.law,
          T H n ∈ Ioo (0 : ℝ) 1 → MapsTo (g.first (γ ^ 2) H).pos (Ioc 0 (T H n)) IGBlueprint.H →
          MapsTo (f H n ∘ m) IGBlueprint.H (Metric.ball z r) →
          ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (Z : Ω → Fld (ballW z r)), GFF P Z (fun _ => 0) →
            ∀ᵐ ω ∂P, qLenOn γ (Ioo (-1) 1) (chg γ hWin (f H n ∘ m) (Z ω))
              {y | y ∈ Ioo (-1 : ℝ) 1 ∧ ∃ s ∈ gateVisits (g.first (γ ^ 2) H) (g.second (γ ^ 2) H),
                s < T H n ∧ f H n (m y) = (g.first (γ ^ 2) H).pos s} = 0

end MoT.Pf.S18_N5
