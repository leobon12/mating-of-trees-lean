import MoT.S11ZCC
import MoT.S11ZCD

/-!
# The zoom at a point of the plane (Lemma 11.1 in the interior, with the area as gauge)

`zoom_plane` has word for word the type of `Anc.anc_11_text_zoom_plane`. Parts: `S11ZCA` the first radius at which an area is attained; `S11ZCB` the zoom
is Borel and local; `S11ZCC` the model and the cone on one sample space; `S11ZCD` densities and the random height. Here: the zoom of the model
(`model_zoom`), of a law with a density (`law_zoom`), and the statement.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper.TV (tvDist tvDist_triangle)
open scoped NNReal ENNReal Real Classical

namespace MoT.S11ZC

open Anc

variable {γ : ℝ}

instance (θ : ℝ) : IsProbabilityMeasure (modelC θ) := by unfold modelC; infer_instance

/-- The event on which the cone has too little area near the root. -/
def bad (γ d δ b : ℝ) : Set (TwoSided × PlaneField) := {p | ar γ (lzC γ d p) δ ≤ ENNReal.ofReal (Real.exp (-γ * b))}

theorem tendsto_level (hγ : γ ∈ Ioo 0 2) : Tendsto (fun b : ℝ => ENNReal.ofReal (Real.exp (-γ * b))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun b : ℝ => -γ * b) atTop atBot := tendsto_id.const_mul_atTop_of_neg (by linarith [hγ.1])
  have := ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp h1)
  rwa [ENNReal.ofReal_zero] at this

theorem tendsto_bad (hγ : γ ∈ Ioo 0 2) {d : ℝ} (hd : 0 < d) {δ : ℝ} (hδ : 0 < δ) : Tendsto (fun b => SmC (bad γ d δ b)) atTop (𝓝 0) := by
  have hf : Measurable fun p => ar γ (lzC γ d p) δ := by
    have h1 : Measurable fun h : PlaneField => ar γ h δ := by simpa only [size_univ] using measurable_disc γ univ δ
    exact h1.comp (measurable_lzC γ d)
  have h := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := SmC) atTop (A := ∅) (As := bad γ d δ)
    MeasurableSet.empty (fun b => measurableSet_le hf measurable_const) (by
      filter_upwards [ae_good_lz hγ hd] with p hp
      have h2 : (0 : ℝ) < δ / 2 := by linarith
      have h3 : 0 < ar γ (lzC γ d p) δ := zero_le.trans_lt (hp.grow.mono h2 hδ (by linarith))
      filter_upwards [(tendsto_level hγ).eventually (gt_mem_nhds h3)] with b hb
      exact ⟨fun h => absurd hb (not_lt.2 h), fun h => absurd h (notMem_empty p)⟩)
  rwa [measure_empty] at h

/-- Under the model the zoom can be read on radius `δ`, with probability tending to one. -/
theorem model_readable (hγ : γ ∈ Ioo 0 2) {θ : ℝ} (hθ : θ < Q γ) {r R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hδr : δ ≤ r) :
    Tendsto (fun b => modelC θ (readable γ r R δ b)ᶜ) atTop (𝓝 0) := by
  have hM := modC_law θ
  have hκ : 0 < min (1 / 2) (min δ (δ / R)) := lt_min (by norm_num) (lt_min hδ (div_pos hδ hR))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (tendsto_bad hγ (sub_pos.2 hθ) hκ) (fun b => zero_le) fun b => ?_
  have hS : MeasurableSet (readable γ r R δ b)ᶜ := (S11ZG.measurable_near r).comap_le _ (readable_event hδr)
  show modelC θ (readable γ r R δ b)ᶜ ≤ _
  rw [← hM.2, Measure.map_apply_of_aemeasurable hM.1 hS]
  refine measure_mono_ae ?_
  filter_upwards [ae_couple hγ hθ] with p hp (h1 : modC θ p ∉ readable γ r R δ b)
  by_contra hn
  obtain ⟨c, -, hc, hs, -⟩ := zoom_near hγ hp.2.1 hp.1 hp.2.2 hκ ((min_le_left _ _).trans_lt (by norm_num)) (not_le.1 hn)
  have k1 := (min_le_right (1 / 2 : ℝ) (min δ (δ / R))).trans (min_le_left _ _)
  have k2 := (min_le_right (1 / 2 : ℝ) (min δ (δ / R))).trans (min_le_right _ _)
  refine h1 ⟨(hs δ k1).trans (hs r (k1.trans hδr)).symm, ?_⟩
  rw [hs r (k1.trans hδr)]
  exact (le_div_iff₀ hR).1 (hc.le.trans k2)

/-- **The zoom of the model** tends in total variation to the cone, in the chart in which the unit disk has area one. -/
theorem model_zoom (hγ : γ ∈ Ioo 0 2) {θ : ℝ} (hθ : θ < Q γ) {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    Tendsto (fun b => tvDist ((modelC θ).map fun h => near R (zoomC γ r b h)) ((unitCone γ (4 + γ ^ 2 - 2 * γ * θ)).map (near R))) atTop (𝓝 0) := by
  have hd : 0 < Q γ - θ := sub_pos.2 hθ
  have hM := modC_law θ
  have hδ : 0 < min (1 / 2) (min r R⁻¹) := lt_min (by norm_num) (lt_min hr (inv_pos.2 hR))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (tendsto_bad hγ hd hδ) (fun b => zero_le) fun b => ?_
  have hn : Measurable (near R : PlaneField → Fld (ballWin ⊤ R)) := S11ZG.measurable_near R
  have hZ := measurable_read γ r R b
  have hU : Measurable fun p => unitChartC γ (shift (lzC γ (Q γ - θ) p) b) :=
    (measurable_unitC γ).comp ((S04L4.measurable_shift b).comp (measurable_lzC γ _))
  show tvDist ((modelC θ).map fun h => near R (zoomC γ r b h)) ((unitCone γ (4 + γ ^ 2 - 2 * γ * θ)).map (near R)) ≤ _
  rw [← hM.2, AEMeasurable.map_map_of_aemeasurable hZ.aemeasurable hM.1, ← wt_eq hγ θ, ← unit_law hγ hd b, Measure.map_map hn hU]
  refine QuantumZipper.D3Plus.tvDist_map_le_of_ae_eq_off (hZ.comp_aemeasurable hM.1) (hn.comp hU).aemeasurable _ ?_
  filter_upwards [ae_couple hγ hθ] with p hp hb
  obtain ⟨c, -, -, -, h⟩ := zoom_near hγ hp.2.1 hp.1 hp.2.2 hδ ((min_le_left _ _).trans_lt (by norm_num)) (not_le.1 hb)
  refine h r R ((min_le_right _ _).trans (min_le_left _ _)) ?_ hR
  calc R * min (1 / 2) (min r R⁻¹) ≤ R * R⁻¹ := mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) hR.le
    _ = 1 := mul_inv_cancel₀ hR.ne'

/-- The zoom of a law which has a density near the root. -/
theorem law_zoom (hγ : γ ∈ Ioo 0 2) {θ : ℝ} (hθ : θ < Q γ) {r R : ℝ} (hr : 0 < r) (hR : 0 < R) {N : Measure PlaneField} [IsProbabilityMeasure N]
    (hac : N.map (near r) ≪ (modelC θ).map (near r)) :
    Tendsto (fun b => tvDist (N.map fun h => near R (zoomC γ r b h)) ((unitCone γ (4 + γ ^ 2 - 2 * γ * θ)).map (near R))) atTop (𝓝 0) := by
  have hI : IsProbabilityMeasure (unitCone γ (4 + γ ^ 2 - 2 * γ * θ)) := by unfold unitCone; infer_instance
  have k := (compare (γ := γ) (R := R) hr hac fun δ hδ hδr => model_readable hγ hθ hR hδ hδr).add (model_zoom hγ hθ hr hR)
  rw [add_zero] at k
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds k (fun _ => zero_le) fun b => tvDist_triangle

/-- **11.1 at a point of the plane**, word for word `Anc.anc_11_text_zoom_plane`. Text `13-roots.tex` 10 to 102, used in `23-clock.tex`. -/
theorem zoom_plane {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → PlaneField} (hm : AEMeasurable h P)
    {θ : ℝ} (hθ : θ < Q γ) {r : ℝ} (hr : 0 < r)
    (hac : P.map (fun ω => near r (h ω)) ≪ (modelC θ).map (near r)) :
    AEMeasurable (fun q : Ω × ℝ => zoomC γ r q.2 (h q.1)) (P.prod volume) ∧
    (∀ b, AEMeasurable (fun ω => zoomC γ r b (h ω)) P) ∧
    ∀ R > 0,
      Tendsto (fun b => tvDist (P.map fun ω => near R (zoomC γ r b (h ω)))
        ((unitCone γ (4 + γ ^ 2 - 2 * γ * θ)).map (near R))) atTop (𝓝 0) ∧
      Tendsto (fun N : ℝ => tvDist
        ((P.prod (heightLaw N)).map fun q => (q.2, near R (zoomC γ r q.2 (h q.1))))
        ((heightLaw N).prod ((unitCone γ (4 + γ ^ 2 - 2 * γ * θ)).map (near R)))) atTop (𝓝 0) := by
  have hI : IsProbabilityMeasure (unitCone γ (4 + γ ^ 2 - 2 * γ * θ)) := by unfold unitCone; infer_instance
  have hN : IsProbabilityMeasure (P.map h) := inferInstance
  have h1 : (P.map h).map (near r) ≪ (modelC θ).map (near r) := by
    rw [AEMeasurable.map_map_of_aemeasurable (S11ZG.measurable_near r).aemeasurable hm]; exact hac
  refine ⟨?_, fun b => (measurable_zoom1 γ r b).comp_aemeasurable hm, fun R hR => ⟨?_, ?_⟩⟩
  · have h2 : AEMeasurable (fun q : Ω × ℝ => (q.2, h q.1)) (P.prod volume) :=
      measurable_snd.aemeasurable.prodMk (hm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
    exact Measurable.comp_aemeasurable (g := fun q : ℝ × PlaneField => zoomC γ r q.1 q.2) (f := fun q : Ω × ℝ => (q.2, h q.1)) (measurable_zoomC γ r) h2
  · refine (law_zoom hγ hθ hr hR h1).congr fun b => ?_
    rw [AEMeasurable.map_map_of_aemeasurable (measurable_read γ r R b).aemeasurable hm]; rfl
  · have hG : Measurable fun q : PlaneField × ℝ => near R (zoomC γ r q.2 q.1) :=
      (S11ZG.measurable_near R).comp (Measurable.comp (g := fun q : ℝ × PlaneField => zoomC γ r q.1 q.2) (f := fun q : PlaneField × ℝ => (q.2, q.1))
        (measurable_zoomC γ r) measurable_swap)
    refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
    obtain ⟨B, hB⟩ := eventually_atTop.1 (ENNReal.tendsto_nhds_zero.1 (law_zoom hγ hθ hr hR h1) ε hε)
    filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop B] with N hN0 hNB
    have := height_prob hN0
    have h3 := tv_mix (N := P.map h) (H := heightLaw N) (U := (unitCone γ (4 + γ ^ 2 - 2 * γ * θ)).map (near R)) hG
      ((height_ge N).mono fun b hb => hB b (hNB.trans hb))
    have h4 : AEMeasurable (fun q : Ω × ℝ => (h q.1, q.2)) (P.prod (heightLaw N)) :=
      (hm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk measurable_snd.aemeasurable
    have h5 : (P.prod (heightLaw N)).map (fun q : Ω × ℝ => (h q.1, q.2)) = (P.map h).prod (heightLaw N) := by
      have e : (fun q : Ω × ℝ => (h q.1, q.2)) =ᵐ[P.prod (heightLaw N)] Prod.map (hm.mk h) id :=
        (Measure.quasiMeasurePreserving_fst.ae hm.ae_eq_mk).mono fun q hq => Prod.ext hq rfl
      rw [Measure.map_congr e, ← Measure.map_prod_map _ _ hm.measurable_mk measurable_id, Measure.map_id, ← Measure.map_congr hm.ae_eq_mk]
    rw [← h5, AEMeasurable.map_map_of_aemeasurable (measurable_snd.prodMk hG).aemeasurable h4] at h3
    exact h3

end MoT.S11ZC
