import MoT.S06O2S
import IGBlueprint.Lib.N29_2ChartPullback

/-!
# O2, part T: random `(F, p, c)`, independent of the field
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06O2

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

section
variable {E : Type} [MeasurableSpace E] {U : Window}

theorem measurable_deriv_strip {F : E → ℂ → ℂ} (hd : ∀ e, DifferentiableOn ℂ (F e) (points quantumStrip))
    (hF : ∀ z ∈ points quantumStrip, Measurable fun e => F e z) {z : ℂ} (hz : z ∈ points quantumStrip) :
    Measurable fun e => deriv (F e) z := by
  let S := points quantumStrip
  have hS : S ∈ 𝓝 z := quantumStrip.isOpen.mem_nhds hz
  have hb : ∀ w, Measurable fun e => S.indicator (F e) w := fun w => by
    by_cases hw : w ∈ S
    · simpa only [indicator_of_mem hw] using hF w hw
    · simpa only [indicator_of_notMem hw] using measurable_const
  obtain ⟨d, hdm, hdv⟩ := Lib.N4_6FieldRandom.exists_measurable_deriv_at (G := fun e => S.indicator (F e)) hb z
  have h1 : ∀ e, HasDerivAt (S.indicator (F e)) (deriv (F e) z) z := fun e =>
    (((hd e).differentiableAt hS).hasDerivAt).congr_of_eventuallyEq (eventually_of_mem hS fun w hw => indicator_of_mem hw _)
  have : (fun e => deriv (F e) z) = d := by
    funext e; rw [hdv e (h1 e).differentiableAt, (h1 e).deriv]
  rw [this]; exact hdm

/-- All deterministic terms except the constant. -/
def drift (γ : ℝ) (F : ℂ → ℂ) (m : ℕ) (p : ℕ → ℂ) (c : ℕ → ℝ) (z : ℂ) : ℝ :=
  corr γ F z + ∑ j ∈ Finset.range m, c j * Real.log ‖F z - p j‖

theorem logB_drift {F : ℂ → ℂ} (hF : Conf F quantumStrip U) (hC : F '' stripArea ≠ univ) (m : ℕ) (p : ℕ → ℂ)
    (hp : ∀ j < m, p j ∉ F '' stripArea) (c : ℕ → ℝ) : LogB fun z => ∑ j ∈ Finset.range m, c j * Real.log ‖F z - p j‖ :=
  logB_sum m fun j hj => (logB_log hF hC (hp j hj)).mul (c j)

theorem compFld_eq_pull {F : ℂ → ℂ} (hF : Conf F quantumStrip U) (hC : F '' stripArea ≠ univ) (γ : ℝ) (m : ℕ) (p : ℕ → ℂ)
    (hp : ∀ j < m, p j ∉ F '' stripArea) (c : ℕ → ℝ) (A : ℝ) (G : Fld U) :
    compFld γ F m p c A G = pullAdd quantumStrip F (drift γ F m p c) G + regular quantumStrip fun _ => A := by
  obtain ⟨T, h1, -⟩ := push_rule hF
  have hs := (logB_drift hF hC m p hp c).1
  have hc := (logB_corr hF hC γ).1
  refine fld_ext fun φ => ?_
  show pullAdd quantumStrip F (corr γ F) G φ +
    regular quantumStrip (fun z => (∑ j ∈ Finset.range m, c j * Real.log ‖F z - p j‖) + A) φ =
    pullAdd quantumStrip F (drift γ F m p c) G φ + regular quantumStrip (fun _ => A) φ
  rw [h1 _ hc, h1 (drift γ F m p c) (hc.add hs), regular_eval (m := fun z => (∑ j ∈ Finset.range m, c j * Real.log ‖F z - p j‖) + A) (hs.add continuousOn_const),
    regular_eval continuousOn_const]
  have e1 : ∫ z, drift γ F m p c z * φ z = (∫ z, corr γ F z * φ z) +
      ∫ z, (∑ j ∈ Finset.range m, c j * Real.log ‖F z - p j‖) * φ z := by
    rw [← integral_add (int_cont_mul hc φ) (int_cont_mul hs φ)]
    exact integral_congr_ae (ae_of_all _ fun z => by unfold drift; ring)
  have e2 : ∫ z, ((∑ j ∈ Finset.range m, c j * Real.log ‖F z - p j‖) + A) * φ z =
      (∫ z, (∑ j ∈ Finset.range m, c j * Real.log ‖F z - p j‖) * φ z) + ∫ z, A * φ z := by
    rw [← integral_add (int_cont_mul hs φ) (int_cont_mul continuousOn_const φ)]
    exact integral_congr_ae (ae_of_all _ fun z => by ring)
  rw [e1, e2]; ring

theorem isFree_map {K : ℂ → ℂ → ℝ} {G : Ω → Fld U} (hG : S03F1.IsFree U K P G) : S03F1.IsFree U K (P.map G) id := by
  have := hG.prob
  refine ⟨inferInstance, aemeasurable_id, fun φ hφ => ?_⟩
  rw [← hG.char φ hφ]
  exact integral_map hG.meas (S03F1.continuous_cis.measurable.comp (S03F1.measurable_eval φ)).aestronglyMeasurable

theorem ae_modeGood_random' {K : ℂ → ℂ → ℝ} (hM : S03F1.Model U K) {G : Ω → Fld U}
    (hG : S03F1.IsFree U K P G) (γ : ℝ) {ξ : Ω → E} (hξ : AEMeasurable ξ P)
    (hind : IndepFun ξ G P) {F : E → ℂ → ℂ} {m : E → ℕ} {p : E → ℕ → ℂ} {c : E → ℕ → ℝ}
    (hFm : ∀ z ∈ stripArea, Measurable fun e => F e z) (hm : Measurable m)
    (hpm : ∀ j, Measurable fun e => p e j) (hcm : ∀ j, Measurable fun e => c e j)
    (hF : ∀ e, Conf (F e) quantumStrip U) (hC : ∀ e, F e '' stripArea ≠ univ)
    (hp : ∀ e, ∀ j < m e, p e j ∉ F e '' stripArea) :
    ∀ᵐ ω ∂P, ∀ A : ℝ, ModeGood (compFld γ (F (ξ ω)) (m (ξ ω)) (p (ξ ω)) (c (ξ ω)) A (G ω)) := by
  have := hG.prob
  have hFm' : ∀ z ∈ points quantumStrip, Measurable fun e => F e z := fun z hz => hFm z (points_strip ▸ hz)
  let g : E → ℂ → ℝ := fun e => drift γ (F e) (m e) (p e) (c e)
  have hgm : ∀ z ∈ points quantumStrip, Measurable fun e => g e z := fun z hz => by
    have h1 : Measurable fun q : ℕ × E => ∑ j ∈ Finset.range q.1, c q.2 j * Real.log ‖F q.2 z - p q.2 j‖ :=
      measurable_from_prod_countable_right fun n => by
        show Measurable fun e => ∑ j ∈ Finset.range n, c e j * Real.log ‖F e z - p e j‖
        exact Finset.measurable_sum _ fun j _ => (hcm j).mul (Real.measurable_log.comp ((hFm' z hz).sub (hpm j)).norm)
    exact (measurable_const.mul (Real.measurable_log.comp
      (measurable_deriv_strip (fun e => (hF e).diff) hFm' hz).norm)).add (h1.comp (hm.prodMk measurable_id))
  have hgc : ∀ e, ContinuousOn (g e) (points quantumStrip) := fun e =>
    (logB_corr (hF e) (hC e) γ).1.add (logB_drift (hF e) (hC e) (m e) (p e) (hp e) (c e)).1
  have hjoint := Lib.N29_2.measurable_pullAdd_chartFamily F g (fun e => (hF e).diff) (fun e => (hF e).inj)
    (fun e => (hF e).maps) hFm' hgc hgm
  let S : Set (E × Fld U) := {q | ModeGood (pullAdd quantumStrip (F q.1) (g q.1) q.2)}
  have hS : MeasurableSet S := (hjoint.comp measurable_swap) measurableSet_modeGood'
  have h1 : ∀ e, ∀ᵐ h ∂P.map G, (e, h) ∈ S := fun e => by
    filter_upwards [ae_modeGood' hM (isFree_map hG) γ (hF e) (hC e) (m e) (p e) (hp e) (c e)] with h hh
    have h2 := (hh 0).add (logB_const (0 : ℝ)).modeGood
    have h3 := hh 0
    rw [compFld_eq_pull (hF e) (hC e) γ (m e) (p e) (hp e) (c e)] at h3
    have h4 : regular quantumStrip (fun _ => (0 : ℝ)) = 0 := fld_ext fun φ => by
      rw [regular_eval continuousOn_const]; simp
    rw [h4, add_zero] at h3
    exact h3
  have h2 : ∀ᵐ q ∂(P.map ξ).prod (P.map G), q ∈ S := by
    rw [ae_iff]
    exact (Measure.measure_prod_null (s := Sᶜ) hS.compl).2 (ae_of_all _ fun e => ae_iff.1 (h1 e))
  rw [← (indepFun_iff_map_prod_eq_prod_map_map hξ hG.meas).1 hind] at h2
  filter_upwards [ae_of_ae_map (hξ.prodMk hG.meas) h2] with ω hω A
  rw [compFld_eq_pull (hF _) (hC _) γ _ _ (hp _)]
  exact ModeGood.add hω (logB_const A).modeGood

end

end MoT.S06O2
