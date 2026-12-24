import MoT.S35J1E
import MoT.S35J1F

/-!
# Piece 35.J1: the code of the figure

`code_law : type_of% @Sk35.n35_J1`. The code of the figure is measurable; its paths are right continuous with left limits, zero at zero,
without a jump at a fixed time, below every level towards `-∞`; the two sides are independent; the law is invariant under each fixed
signed shift. It is proved on the space of the law of the figure (part E) and carried to every other space.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S35J1

open MoT.Sk35

variable {γ : ℝ}

/-! ## The statement on the space of the law -/

theorem fig_indep (hγ : Zip.Range γ) : IndepFun (fun q : Fig γ => q.code .left) (fun q => q.code .right) (figLaw γ) :=
  indep_code (indep_pairs hγ)

theorem fig_shift (hγ : Zip.Range γ) (u : ℝ) :
    IdentDistrib (fun q : Fig γ => q.code.shift u) (fun q => q.code) (figLaw γ) (figLaw γ) := by
  have := prob_fig hγ
  have hs := (fig_indep hγ).comp (measurable_shift u) (measurable_shift u)
  have h1 := (IdentDistrib.prodMk (ident_code ((side_facts hγ .left).law u)) (ident_code ((side_facts hγ .right).law u)) hs
    (fig_indep hγ)).comp measurable_pairCode
  have e1 : (fun q : Fig γ => q.code.shift u) = pairCode ∘ fun q => ((q.code .left).shift u, (q.code .right).shift u) := by
    funext q e; cases e <;> rfl
  have e2 : (fun q : Fig γ => q.code) = pairCode ∘ fun q => (q.code .left, q.code .right) := by
    funext q e; cases e <;> rfl
  rw [e1, e2]
  exact h1

/-! ## The piece -/

/-- **35.J1. The code of the figure**, for the two sides together: it is measurable; its paths are right continuous with left limits, zero at
zero, without a jump at a fixed time, below every level towards `-∞`; the two sides are independent; its law is invariant under each fixed
signed shift. -/
theorem code_law : ∀ {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve} {F : (e : Side) → Ω → For.Forest γ e.opp} (hγ : Zip.Range γ) (H : Zip.Full γ P h c F),
    AEMeasurable (fun ω => (figOf h c F ω).code) P ∧
    (∀ᵐ ω ∂P, ∀ e, ((figOf h c F ω).code e).path 0 = 0 ∧ IsCadlag ((figOf h c F ω).code e).path ∧
      ∀ r m : ℝ, ∃ v < r, ((figOf h c F ω).code e).path v < m) ∧
    (∀ t : ℝ, ∀ᵐ ω ∂P, ∀ e, Lev.jump ((figOf h c F ω).code e).path t = 0) ∧
    IndepFun (fun ω => (figOf h c F ω).code .left) (fun ω => (figOf h c F ω).code .right) P ∧
    ∀ u : ℝ, IdentDistrib (fun ω => (figOf h c F ω).code.shift u) (fun ω => (figOf h c F ω).code) P P := by
  intro γ Ω _ P h c F hγ H
  have := H.prob
  have := prob_fig hγ
  have hl : HasLawOn P (figOf h c F) (figLaw γ) := H.law
  have hs := fun e => side_facts hγ e
  have hm : ∀ {Z : Type} [MeasurableSpace Z] {g : Fig γ → Z}, AEMeasurable g (figLaw γ) → AEMeasurable (fun ω => g (figOf h c F ω)) P :=
    fun hg => by rw [← hl.2] at hg; exact hg.comp_aemeasurable hl.1
  have hc : AEMeasurable (fun q : Fig γ => q.code) (figLaw γ) := (fig_shift hγ 0).aemeasurable_snd
  have hce : ∀ e, AEMeasurable (fun q : Fig γ => q.code e) (figLaw γ) := fun e => (measurable_pi_apply e).comp_aemeasurable hc
  refine ⟨hm hc, Zip.HasLawOn.ae hl (ae_all_iff.2 fun e => (hs e).path), fun t => Zip.HasLawOn.ae hl (ae_all_iff.2 fun e => (hs e).jump t),
    ?_, fun u => ?_⟩
  · have h1 := fig_indep hγ
    rw [indepFun_iff_map_prod_eq_prod_map_map (hce _) (hce _)] at h1
    rw [indepFun_iff_map_prod_eq_prod_map_map (hm (hce .left)) (hm (hce .right))]
    exact (map_comp hl ((hce _).prodMk (hce _))).trans (h1.trans (congrArg₂ Measure.prod (map_comp hl (hce _)).symm (map_comp hl (hce _)).symm))
  · have h1 := fig_shift hγ u
    exact ⟨hm h1.aemeasurable_fst, hm hc, (map_comp hl h1.aemeasurable_fst).trans (h1.map_eq.trans (map_comp hl hc).symm)⟩

end MoT.S35J1
