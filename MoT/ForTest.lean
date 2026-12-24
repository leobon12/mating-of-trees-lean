import IGBlueprint.Lib.N12_1FinEnd
import MoT.ForCut

/-!
# Tests of the words, 1: measurability, the jumps, the line alone, the laws of the curves
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.For

variable {γ : ℝ} {s : Side}

/-! ## The maps which define the surfaces are measurable, so the laws of the surfaces are not point masses -/

theorem measurable_only (s : Side) : Measurable (only s : Forest γ s → Forests γ) := by
  refine measurable_pi_iff.2 fun t => ?_
  by_cases h : t = s
  · subst h
    simpa only [only, Function.update_self] using measurable_some
  · simpa only [only, Function.update_of_ne h] using measurable_const

theorem measurable_lineSurf : Measurable (lineSurf : Forest γ s → FSurf γ) :=
  FSurf.measurable_mk.comp (measurable_const.prodMk (measurable_only s))

theorem measurable_forested : Measurable (forested : Chain (Bead γ) × Forest γ s → FSurf γ) :=
  FSurf.measurable_mk.comp (measurable_fst.prodMk ((measurable_only s).comp measurable_snd))

theorem measurable_doubly : Measurable (doubly : Chain (Bead γ) × Forest γ .left × Forest γ .right → FSurf γ) := by
  refine FSurf.measurable_mk.comp (measurable_fst.prodMk (measurable_pi_iff.2 fun t => ?_))
  cases t
  · exact measurable_some.comp (measurable_fst.comp measurable_snd)
  · exact measurable_some.comp (measurable_snd.comp measurable_snd)

/-! ## The jumps -/

theorem cStable_pos {p : ℝ} (hp : 1 < p ∧ p < 2) : 0 < Lev.cStable p :=
  div_pos (mul_pos (by linarith) (by linarith)) (Real.Gamma_pos_of_pos (by linarith))

/-! ## `SameRec` -/

theorem SameRec.symm {R R' : Rec γ} (h : SameRec γ R R') : SameRec γ R' R := by
  obtain ⟨r, r', h1, h2, h3⟩ := h
  exact ⟨r', r, h2, h1, h3.symm⟩

/-! ## The laws of the curves are probability measures, so `asProb` changes nothing -/

theorem dual_gt {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : 4 < dual (γ ^ 2) := by
  have h : 0 < γ ^ 2 := by have := hγ.1; positivity
  rw [dual, lt_div_iff₀ h]; nlinarith [hγ.1, hγ.2]

theorem crit_gt {γ ρ : ℝ} (hγ : γ ∈ Ioo 0 2) (h : crit (dual (γ ^ 2)) ≤ ρ) : -2 < ρ := by
  have := dual_gt hγ
  unfold crit at h; linarith

theorem isProb_chord {γ ρ₁ ρ₂ : ℝ} (hγ : γ ∈ Ioo 0 2) (h₁ : crit (dual (γ ^ 2)) ≤ ρ₁) (h₂ : crit (dual (γ ^ 2)) ≤ ρ₂) :
    IsProbabilityMeasure (adjLaw (dual (γ ^ 2)) ρ₁ ρ₂) :=
  Lib.StageLaw.isProbabilityMeasure_chordal (by linarith [dual_gt hγ]) (Lib.N7_1.legal_adj (crit_gt hγ h₁) (crit_gt hγ h₂)).1

theorem asProb_chord {γ ρ₁ ρ₂ : ℝ} (hγ : γ ∈ Ioo 0 2) (h₁ : crit (dual (γ ^ 2)) ≤ ρ₁) (h₂ : crit (dual (γ ^ 2)) ≤ ρ₂) :
    asProb (oneCurve (adjLaw (dual (γ ^ 2)) ρ₁ ρ₂)) = oneCurve (adjLaw (dual (γ ^ 2)) ρ₁ ρ₂) := by
  have := isProb_chord hγ h₁ h₂
  have : IsProbabilityMeasure (oneCurve (adjLaw (dual (γ ^ 2)) ρ₁ ρ₂)) := by unfold oneCurve; infer_instance
  exact asProb_eq _

theorem asProb_inwardCrit {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    Measurable (fun c : Curve => c.map exchange) ∧ asProb (oneCurve (inwardCrit γ)) = oneCurve (inwardCrit γ) := by
  have := isProb_chord hγ le_rfl le_rfl
  have : IsProbabilityMeasure (oneCurve (inwardCrit γ)) := by
    unfold oneCurve inwardCrit inChart critical; infer_instance
  exact ⟨Lib.N12_1Fin.measurable_exch, asProb_eq _⟩

theorem isProb_cone {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : midW γ ≤ W) : IsProbabilityMeasure (counterCone γ W) := by
  have h : 0 < γ ^ 2 := by have := hγ.1; positivity
  have h4 : γ ^ 2 < 4 := by nlinarith [hγ.1, hγ.2]
  have hW0 : 0 < W := lt_of_lt_of_le (by unfold midW; linarith) hW
  have hρ : -2 < 4 * W / γ ^ 2 - 2 := by have : 0 < 4 * W / γ ^ 2 := by positivity
                                         linarith
  have := (Lib.N73_1Fin.wp_law (ρ := 4 * W / γ ^ 2 - 2) 0 (by linarith [dual_gt hγ] : 0 < dual (γ ^ 2)) hρ).1
  unfold counterCone oneCurve wpTrace; infer_instance

end MoT.For
