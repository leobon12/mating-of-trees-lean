import MoT.Num.N14_RB
import MoT.Num.N14_RE
import MoT.Num.N14Def
import MoT.S03F1C
import MoT.S03F1

/-! # Inside the half disc the field pinned at `R'` has the law of the field pinned at `R` plus a constant (for `N14_R`) -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
open IGBlueprint MoT.S03F1
open QuantumZipper (foldedCircle)

namespace MoT.N14

theorem integrable_pinKer {R M : ℝ} (hR : 0 < R) {φ : ℂ → ℝ} (hc : Continuous φ) (hs : HasCompactSupport φ)
    (hM : ∀ z, |φ z| ≤ M) {S : ℝ} (hS : ∀ z, S < ‖z‖ → φ z = 0) :
    Integrable (fun p : ℂ × ℂ => pinKer kerH (foldedCircle 0 R) p.1 p.2 * φ p.1 * φ p.2) (volume.prod volume) := by
  have h1 := integrable_kerC (φ := φ) (ψ := φ) hc.measurable hc.measurable hM hM hS hS
  have h2' := integrable_kerC (φ := φ) (ψ := fun w => φ (star w)) hc.measurable (hc.comp continuous_star).measurable
    hM (fun z => hM (star z)) hS (fun z hz => hS (star z) (by rwa [norm_star]))
  have hmp : MeasurePreserving (Prod.map (id : ℂ → ℂ) (star : ℂ → ℂ)) (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).prod Complex.conjLIE.measurePreserving
  have h2 : Integrable (fun p : ℂ × ℂ => kerC p.1 (star p.2) * φ p.1 * φ p.2) (volume.prod volume) := by
    have := (hmp.integrable_comp h2'.aestronglyMeasurable).2 h2'
    refine this.congr (ae_of_all _ fun p => ?_)
    simp [Prod.map]
  have h3 : Integrable (fun p : ℂ × ℂ =>
      (2 * (Real.posLog (‖p.1‖ / R) + Real.posLog (‖p.2‖ / R)) + 2 * Real.log R) * φ p.1 * φ p.2)
      (volume.prod volume) := by
    have hp : Continuous fun z : ℂ => Real.posLog (‖z‖ / R) :=
      Real.continuous_posLog.comp (continuous_norm.div_const R)
    have hcont : Continuous fun p : ℂ × ℂ =>
        (2 * (Real.posLog (‖p.1‖ / R) + Real.posLog (‖p.2‖ / R)) + 2 * Real.log R) * φ p.1 * φ p.2 :=
      (((continuous_const.mul ((hp.comp continuous_fst).add (hp.comp continuous_snd))).add continuous_const).mul
        (hc.comp continuous_fst)).mul (hc.comp continuous_snd)
    refine hcont.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.intro (hs.isCompact.prod hs.isCompact) fun p hp => ?_
    rcases not_and_or.1 (mem_prod.not.1 hp) with h | h
    · simp [image_eq_zero_of_notMem_tsupport h]
    · simp [image_eq_zero_of_notMem_tsupport h]
  refine ((h1.add h2).add h3).congr (ae_of_all _ fun p => ?_)
  simp only [Pi.add_apply]
  rw [pinKer_foldedCircle hR]
  unfold kerH kerC
  ring

theorem fieldR_restrict_change {R R' : ℝ} (hR : 0 < R) (hRR' : R ≤ R') {V : Window} (hV : V ≤ hWin)
    (hVR : points V ⊆ Metric.ball 0 R) (k : Fld V) (hk : ∀ φ : Test V, k φ = ∫ z, φ z) :
    (fieldR R').map (restrictField V) =
      (((fieldR R).map (restrictField V)).prod (gaussianReal 0 (2 * Real.log (R' / R)).toNNReal)).map
        fun p => p.1 + p.2 • k := by
  have hR' : 0 < R' := hR.trans_le hRR'
  have h1 := isGaussField_pin Flat.half (isPin_foldedCircle hR)
  have h2 := isGaussField_pin Flat.half (isPin_foldedCircle hR')
  have hmeas : Measurable fun p : Fld V × ℝ => p.1 + p.2 • k := by
    refine IGBlueprint.Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_
    have he : Measurable fun h : Fld V => h φ := (IGBlueprint.Lib.N2_3R.measurable_fld_iff.1 measurable_id) φ
    exact (he.comp measurable_fst).add (measurable_snd.mul_const (k φ))
  have hφ : ∀ φ : Test V, Integrable fun z => φ z := fun φ =>
    φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have hG : ∀ φ : Test V, Integrable (fun p : ℂ × ℂ => pinKer kerH (foldedCircle 0 R) p.1 p.2 * φ p.1 * φ p.2)
      (volume.prod volume) := by
    intro φ
    obtain ⟨M, hM⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.contDiff.continuous
    refine integrable_pinKer hR φ.contDiff.continuous φ.hasCompactSupport (M := M) (S := R)
      (fun z => by simpa using hM z) fun z hz => ?_
    refine image_eq_zero_of_notMem_tsupport fun h => ?_
    have := hVR (φ.tsupport_subset h)
    rw [mem_ball_zero_iff] at this
    exact absurd hz (not_lt.2 this.le)
  have ha := isGaussField_add_const (isGaussField_restrict hV h1) (2 * Real.log (R' / R)).toNNReal k hk hmeas hφ hG
  refine isGaussField_unique (isGaussField_restrict hV h2) (isGaussField_congr ha fun z hz w hw => ?_)
  have hn : ∀ x ∈ points V, ‖x‖ ≤ R := fun x hx => by
    have := hVR hx
    rw [mem_ball_zero_iff] at this
    exact this.le
  rw [pinKer_foldedCircle_change hR hRR' (hn z hz) (hn w hw),
    Real.coe_toNNReal _ (mul_nonneg zero_le_two (Real.log_nonneg ((one_le_div hR).2 hRR')))]

end MoT.N14
