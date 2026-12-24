import MoT.Pf.S24_N14b

/-!
# 24.N14 (a): the data `D`, `B`, `Y`
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped NNReal ENNReal Real Classical BoundedContinuousFunction

namespace MoT.Pf.S24_N14

theorem zeros_ae : ∀ᵐ p ∂fieldSample hWin latH, p.1.1 0 = 0 ∧ p.1.2.1 0 0 = 0 := by
  have h0 : ∀ᵐ b ∂wiener, b (0 : ℝ≥0) = 0 := isWiener_wiener.toIsPreBrownianReal.eval_zero_ae_eq_zero
  have h1 : ∀ᵐ q ∂twoSided, q.1 0 = 0 ∧ q.2.1 0 0 = 0 := by
    have hpi : ∀ᵐ b ∂(Measure.pi fun _ : Fin 3 => wiener), b 0 0 = 0 :=
      (measurePreserving_eval (fun _ : Fin 3 => wiener) 0).quasiMeasurePreserving.ae h0
    unfold twoSided
    exact (Measure.quasiMeasurePreserving_fst.ae h0).and
      (Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae hpi))
  unfold fieldSample
  exact Measure.quasiMeasurePreserving_fst.ae h1

/-- **(a)** and the independence. -/
theorem n14a (γ : ℝ) (hγ : γ ∈ Ioo √2 2) (hr : type_of% @MoT.Anc.anc_3_text_radial) (hs : H_split) (ht : H_trans)
    (hg : H_good) (he : H_edge γ) :
    ∃ (D : TwoSided × HField → ℝ) (B : TwoSided × HField → HalfPath) (Y : TwoSided × HField → HField),
      Measurable D ∧ Measurable B ∧ Measurable Y ∧
      (∀ᵐ p ∂fieldSample hWin latH, restrictField halfDisk (atTag γ p) = restrictField halfDisk (Y p)
        + regular halfDisk fun z => D p + √2 * B p (-Real.log ‖z‖).toNNReal - γ * Real.log ‖z‖ + eps γ z) ∧
      (fieldSample hWin latH).map B = wiener ∧ (fieldSample hWin latH).map Y = gaussField hWin latH ∧
      AEMeasurable (x0 γ) (fieldSample hWin latH) ∧ AEMeasurable (yOut γ) (fieldSample hWin latH) ∧
      IndepFun B (fun p => (D p, x0 γ p, yOut γ p, Y p)) (fieldSample hWin latH) ∧
      (∀ t : ℝ, Integrable (fun p => Real.exp (t * D p)) (fieldSample hWin latH)) := by
  have h2 : (0 : ℝ) < γ := lt_trans (by positivity) hγ.1
  have hγ0 : γ ∈ Ioo (0 : ℝ) 2 := ⟨h2, hγ.2⟩
  have hc : 0 < c γ := by
    have h3 : 2 < γ ^ 2 := by
      have := mul_self_lt_mul_self (Real.sqrt_nonneg 2) hγ.1
      rw [Real.mul_self_sqrt zero_le_two] at this
      rwa [sq]
    have : c γ = (γ ^ 2 - 2) / γ := by
      unfold c
      field_simp
    rw [this]
    exact div_pos (by linarith) h2
  set P := fieldSample hWin latH with hP
  obtain ⟨cc, Ψ, v, hcc, hΨ, hTm, hTlaw, hclaw, hcΨ⟩ := ht
  obtain ⟨Φ, hΦ, hΦlaw, hΦae⟩ := hs
  have hG : AEMeasurable G P := hr.1.1
  have hGlaw : P.map G = pinned := hr.1.2
  have hTm' : AEMeasurable (shifted cc) (P.map G) := by rwa [hGlaw]
  have hTG : AEMeasurable (fun p => shifted cc (G p)) P := hTm'.comp_aemeasurable hG
  have hTGlaw : P.map (fun p => shifted cc (G p)) = pinned := by
    have h := AEMeasurable.map_map_of_aemeasurable (g := shifted cc) (f := G) (μ := P) (by rwa [hGlaw]) hG
    rw [hGlaw, hTlaw] at h
    exact h.symm
  have hQ : AEMeasurable (fun p => Φ (shifted cc (G p))) P := hΦ.comp_aemeasurable hTG
  have hccG : AEMeasurable (fun p => cc (G p)) P := hcc.comp_aemeasurable hG
  set Q := hQ.mk _ with hQdef
  have hQm : Measurable Q := hQ.measurable_mk
  have hQlaw : P.map Q = (wiener.prod wiener).prod (gaussField hWin latH) := by
    rw [← Measure.map_congr hQ.ae_eq_mk, ← hΦlaw, ← hTGlaw, AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable hTG]
    rfl
  set D : TwoSided × HField → ℝ := fun p => b γ + hccG.mk _ p with hD
  set B : TwoSided × HField → HalfPath := fun p => (Q p).1.2 with hB
  set Y : TwoSided × HField → HField := fun p => (Q p).2 with hY
  have hDm : Measurable D := hccG.measurable_mk.const_add _
  have hBm : Measurable B := (measurable_snd.comp measurable_fst).comp hQm
  have hYm : Measurable Y := measurable_snd.comp hQm
  -- almost sure facts
  have hsplit : ∀ᵐ p ∂P, shifted cc (G p) = (Φ (shifted cc (G p))).2
      + regular hWin (radial (Φ (shifted cc (G p))).1) := by
    refine ae_of_ae_map (p := fun h => h = (Φ h).2 + regular hWin (radial (Φ h).1)) hTG ?_
    rw [hTGlaw]
    exact hΦae
  have hcae : ∀ᵐ p ∂P, cc (G p) = Ψ (restrictField extWin (shifted cc (G p))) := by
    refine ae_of_ae_map (p := fun h => cc h = Ψ (restrictField extWin (shifted cc h))) hG ?_
    rw [hGlaw]
    exact hcΨ
  have hwz : ∀ᵐ p ∂P, (Q p).1.1 0 = 0 ∧ (Q p).1.2 0 = 0 := by
    have h0 : ∀ᵐ b ∂wiener, b (0 : ℝ≥0) = 0 := isWiener_wiener.toIsPreBrownianReal.eval_zero_ae_eq_zero
    have h1 : ∀ᵐ q ∂(wiener.prod wiener).prod (gaussField hWin latH), q.1.1 0 = 0 ∧ q.1.2 0 = 0 :=
      Measure.quasiMeasurePreserving_fst.ae
        ((Measure.quasiMeasurePreserving_fst.ae h0).and (Measure.quasiMeasurePreserving_snd.ae h0))
    rw [← hQlaw] at h1
    exact ae_of_ae_map hQm.aemeasurable h1
  have hall : ∀ᵐ p ∂P, (p.1.1 0 = 0 ∧ p.1.2.1 0 0 = 0) ∧ (B p 0 = 0 ∧ (Q p).1.1 0 = 0) ∧
      shifted cc (G p) = Y p + regular hWin (radial (Q p).1) ∧
      cc (G p) = Ψ (restrictField extWin (shifted cc (G p))) ∧ D p = b γ + cc (G p) ∧ Good γ (h0 γ p) := by
    have hgood : ∀ᵐ p ∂P, Good γ (h0 γ p) := hg γ hγ0 (c γ) hc 1 zero_le_one 0
    filter_upwards [zeros_ae, hwz, hsplit, hQ.ae_eq_mk, hcae, hccG.ae_eq_mk, hgood] with p hz hw hsp hQe hce hcm hgo
    have hQp : Φ (shifted cc (G p)) = Q p := hQe
    refine ⟨hz, ⟨hw.2, hw.1⟩, ?_, hce, ?_, hgo⟩
    · rw [hQp] at hsp
      exact hsp
    · show b γ + hccG.mk _ p = b γ + cc (G p)
      rw [← hcm]
  -- the functions of the outer motion and the lateral field
  set M := Mf γ Ψ with hM
  set N : HalfPath × HField → ℝ × ℝ × ℝ≥0∞ × HField := fun q =>
    (b γ + Cm Ψ q, (edgeLen γ Je (M q) (Iio 0)).toReal, edgeLen γ Je (M q) Oy, q.2) with hN
  have hMm : Measurable M := meas_Mf γ hΨ
  have hE : Measurable fun q => edgeLen γ Je (M q) := (he extW Je Je_flat).comp hMm
  have hOy : MeasurableSet Oy :=
    ((isOpen_lt continuous_const continuous_id).inter
      (isOpen_lt continuous_const (continuous_id.sub continuous_const).abs)).measurableSet
  have hNm : Measurable N := by
    refine ((meas_Cm hΨ).const_add _).prodMk (Measurable.prodMk ?_ (Measurable.prodMk ?_ measurable_snd))
    · exact ((Measure.measurable_coe measurableSet_Iio).comp hE).ennreal_toReal
    · exact (Measure.measurable_coe hOy).comp hE
  have hNae : ∀ᵐ p ∂P, (D p, x0 γ p, yOut γ p, Y p) = N ((Q p).1.1, (Q p).2) := by
    filter_upwards [hall] with p ⟨hz, ⟨hw2, hw1⟩, hsp, hce, hDp, hgo⟩
    obtain ⟨hC, hR⟩ := outside γ hz.1 hz.2 hw1 hw2 hsp hce
    have hD1 : D p = b γ + Cm Ψ ((Q p).1.1, (Q p).2) := by
      rw [hDp, hC]
    have hx : x0 γ p = (edgeLen γ Je (M ((Q p).1.1, (Q p).2)) (Iio 0)).toReal := by
      rw [x0_eq γ hgo, hR]
    have hy : yOut γ p = edgeLen γ Je (M ((Q p).1.1, (Q p).2)) Oy := by
      rw [yOut_eq γ hgo, hR]
    show (D p, x0 γ p, yOut γ p, Y p) = (b γ + Cm Ψ ((Q p).1.1, (Q p).2), _, _, (Q p).2)
    rw [hD1, hx, hy]
  have hxm : AEMeasurable (x0 γ) P := by
    refine ⟨fun p => (N ((Q p).1.1, (Q p).2)).2.1, ?_, hNae.mono fun p hp => (Prod.ext_iff.1 (Prod.ext_iff.1 hp).2).1⟩
    exact measurable_fst.comp (measurable_snd.comp (hNm.comp
      (((measurable_fst.comp measurable_fst).comp hQm).prodMk (measurable_snd.comp hQm))))
  have hym : AEMeasurable (yOut γ) P := by
    refine ⟨fun p => (N ((Q p).1.1, (Q p).2)).2.2.1, ?_,
      hNae.mono fun p hp => (Prod.ext_iff.1 (Prod.ext_iff.1 (Prod.ext_iff.1 hp).2).2).1⟩
    exact measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (hNm.comp
      (((measurable_fst.comp measurable_fst).comp hQm).prodMk (measurable_snd.comp hQm)))))
  -- the laws
  have hR : MeasurePreserving (fun q : (HalfPath × HalfPath) × HField => (q.1.2, (q.1.1, q.2)))
      ((wiener.prod wiener).prod (gaussField hWin latH)) (wiener.prod (wiener.prod (gaussField hWin latH))) :=
    (measurePreserving_prodAssoc wiener wiener (gaussField hWin latH)).comp
      ((Measure.measurePreserving_swap (μ := wiener) (ν := wiener)).prod
        (MeasurePreserving.id (gaussField hWin latH)))
  have hRlaw : P.map (fun p => (B p, ((Q p).1.1, (Q p).2))) = wiener.prod (wiener.prod (gaussField hWin latH)) := by
    have h := (Measure.map_map hR.measurable hQm (μ := P)).symm
    rw [hQlaw, hR.map_eq] at h
    exact h
  have hRm : Measurable fun p => (B p, ((Q p).1.1, (Q p).2)) := hR.measurable.comp hQm
  have hBlaw : P.map B = wiener := by
    have h := Measure.map_map (μ := P) measurable_fst hRm
    rw [hRlaw, Measure.map_fst_prod, measure_univ, one_smul] at h
    exact h.symm
  have hWlaw : P.map (fun p => ((Q p).1.1, (Q p).2)) = wiener.prod (gaussField hWin latH) := by
    have h := Measure.map_map (μ := P) measurable_snd hRm
    rw [hRlaw, Measure.map_snd_prod, measure_univ, one_smul] at h
    exact h.symm
  have hWm : Measurable fun p => ((Q p).1.1, (Q p).2) := measurable_snd.comp hRm
  have hYlaw : P.map Y = gaussField hWin latH := by
    have h := Measure.map_map (μ := P) measurable_snd hWm
    rw [hWlaw, Measure.map_snd_prod, measure_univ, one_smul] at h
    exact h.symm
  have hind : IndepFun B (fun p => N ((Q p).1.1, (Q p).2)) P := by
    have hNW : Measurable fun p => N ((Q p).1.1, (Q p).2) := hNm.comp hWm
    rw [indepFun_iff_map_prod_eq_prod_map_map hBm.aemeasurable hNW.aemeasurable]
    have h1 : P.map (fun p => (B p, N ((Q p).1.1, (Q p).2)))
        = (P.map fun p => (B p, ((Q p).1.1, (Q p).2))).map (Prod.map id N) := by
      rw [Measure.map_map (measurable_id.prodMap hNm) hRm]
      rfl
    have h2 : P.map (fun p => N ((Q p).1.1, (Q p).2)) = (wiener.prod (gaussField hWin latH)).map N := by
      rw [← hWlaw, Measure.map_map hNm hWm]
      rfl
    rw [h1, hRlaw, ← Measure.map_prod_map _ _ measurable_id hNm, Measure.map_id, hBlaw, h2]
  refine ⟨D, B, Y, hDm, hBm, hYm, ?_, hBlaw, hYlaw, hxm, hym, ?_, fun t => ?_⟩
  · filter_upwards [hall] with p ⟨hz, ⟨hw2, hw1⟩, hsp, hce, hDp, hgo⟩
    have h := inside γ h2.ne' hz.1 hz.2 (cc := cc) (w := (Q p).1) (Y := Y p) hw1 hw2 hsp
    rw [h, hDp]
  · exact hind.congr (ae_eq_refl _) (hNae.mono fun p hp => hp.symm)
  · have hlaw : P.map (fun p => cc (G p)) = gaussianReal 0 v := by
      have h := AEMeasurable.map_map_of_aemeasurable (g := cc) (f := G) (μ := P) hcc.aemeasurable hG
      rw [hGlaw, hclaw] at h
      exact h.symm
    have h1 : Integrable (fun x => Real.exp (t * x)) (P.map fun p => cc (G p)) := by
      rw [hlaw]
      exact integrable_exp_mul_gaussianReal t
    have h3 := (h1.comp_aemeasurable hccG).const_mul (Real.exp (t * b γ))
    refine h3.congr (hccG.ae_eq_mk.mono fun p hp => ?_)
    show Real.exp (t * b γ) * Real.exp (t * cc (G p)) = Real.exp (t * (b γ + hccG.mk _ p))
    rw [← hp, mul_add, Real.exp_add]

end MoT.Pf.S24_N14
