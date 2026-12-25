import IGBlueprint.S20
import IGBlueprint.Seeds
import IGBlueprint.Lib.N24_5H
import IGBlueprint.Lib.N34_4RoomLines
import IGBlueprint.Lib.PlaneTurn
import IGBlueprint.Lib.N20_1Z
import IGBlueprint.Lib.N20_0Kernel
import IGBlueprint.Lib.N20_0Density
import IGBlueprint.Lib.N23_1CutGeometry
import IGBlueprint.Lib.N23_1FinGen
import IGBlueprint.Lib.N28_2AccessHits
import IGBlueprint.Lib.N29_7BankRead
import IGBlueprint.Lib.N80_1Gap

/-! # 23.6 (the rays), the covering: at a fresh time the gap is not degenerate

`X t` lies in `[0, 2π]` for every `t`. Suppose `X t` is `0` or `2π`, and continue the ray from a rational time `q`
shortly before `t`. In a short window of the continued radial path, a time at which the driver meets the force point is a
time at which the tip lies on the unit circle (the force point is read at the last earlier tip on the circle). That
circle is mapped back into the path up to the time `q`, so `η t` is a point of the path before time `q`, or `0`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.OneRad IGBlueprint.Lib.OneLaw
open IGBlueprint.Lib.RadTransfer IGBlueprint.Lib.N20_1R IGBlueprint.Lib.N23_1 IGBlueprint.Lib.N23_1Fin
open IGBlueprint.Lib.N28_2 IGBlueprint.Lib.N28_1TipCode RadSew

namespace MoT.N23.Piece

/-- The gap of a continued ray, read from its driver and its force angle. -/
private def fgap (r : Radial) (t : ℝ≥0) : ℝ := r.V 0 t + 2 * π - r.W t

/-- The distance of the gap from the two degenerate values. -/
private def edge (x : ℝ) : ℝ := min |x| |x - 2 * π|

private theorem continuous_edge : Continuous edge :=
  continuous_abs.min (continuous_abs.comp (continuous_id.sub continuous_const))

/-- A measurable form of: in every short window, the tip is on the circle when the gap is degenerate. -/
private def good : Set Radial :=
  {r | ∀ T : ℚ, 0 < (T : ℝ) → (T : ℝ) < 1 → Real.cot (1 / 8) * T ≤ 1 / 4 →
    (∀ a : ℚ, (a : ℝ) ∈ Icc (0 : ℝ) T → |r.W (a : ℝ).toNNReal - r.W 0| ≤ 1 / 4) →
    ∀ m : ℕ, ∃ k : ℕ, ∀ t : ℚ, (t : ℝ) ∈ Icc (0 : ℝ) ((T : ℝ) / 2) →
      edge (fgap r (t : ℝ).toNNReal) < 1 / ((k : ℝ) + 1) →
      1 - 1 / ((m : ℝ) + 1) ≤ ‖tipCode r.W (t : ℝ).toNNReal‖}

private theorem good_meas : MeasurableSet good := by
  have hw : ∀ t, Measurable fun r : Radial => r.W t := fun t =>
    (measurable_pi_apply t).comp N20_1R.measurable_W
  have hv : ∀ t, Measurable fun r : Radial => r.V 0 t := fun t =>
    (measurable_pi_apply t).comp ((measurable_pi_apply 0).comp N20_1Z.measurable_V)
  have hg : ∀ t, Measurable fun r : Radial => edge (fgap r t) := fun t =>
    continuous_edge.measurable.comp (((hv t).add_const _).sub (hw t))
  have htip : ∀ t, Measurable fun r : Radial => ‖tipCode r.W t‖ := fun t =>
    (((ContinuousMap.measurable_iff_eval.1 measurable_tipCode) t).comp N20_1R.measurable_W).norm
  apply measurableSet_setOfPred.2
  refine Measurable.forall fun T => ?_
  refine Measurable.imp measurable_const (Measurable.imp measurable_const (Measurable.imp measurable_const ?_))
  refine Measurable.imp (Measurable.forall fun a => Measurable.imp measurable_const ?_) ?_
  · exact measurableSet_setOfPred.1 (measurableSet_le
      (continuous_abs.measurable.comp ((hw _).sub (hw 0))) measurable_const)
  refine Measurable.forall fun m => Measurable.exists fun k => Measurable.forall fun t => ?_
  refine Measurable.imp measurable_const (Measurable.imp ?_ ?_)
  · exact measurableSet_setOfPred.1 (measurableSet_lt (hg _) measurable_const)
  · exact measurableSet_setOfPred.1 (measurableSet_le measurable_const (htip _))

/-- In a window in which the driver moves little, a degenerate gap means a tip on the circle. -/
private theorem window_circle {W g : Angle} (hfull : RationalWindowFull W g) (hA : AllGen W) {T : ℝ}
    (hT : 0 < T) (hT1 : T < 1) (hTc : Real.cot (1 / 8) * T ≤ 1 / 4)
    (hosc : ∀ a ∈ Icc (0 : ℝ) T, |W a.toNNReal - W 0| ≤ 1 / 4)
    (t : ℝ≥0) (ht : (t : ℝ) < T) (hg : g t = 0 ∨ g t = 2 * π) : radialTip W t ∈ circle := by
  have hW : Continuous W := hA.cont
  have hsW : RadSew.shiftW W 0 = W := funext fun r => by simp [RadSew.shiftW]
  have hsg : RadSew.shiftW g 0 = g := funext fun r => by simp [RadSew.shiftW]
  have hc : Continuous (radialTip W) := hsW ▸ hA.tip 0
  have hg0 : diskGenerated W 0 := hsW ▸ hA.gen 0 0
  have hloc := hfull.local hW 0 le_rfl
  have hs : (((0 : ℚ) : ℝ)).toNNReal = 0 := by simp
  dsimp only at hloc
  rw [hs] at hloc
  obtain ⟨pole, y, _, _, _, hread, _⟩ := hloc T hT hT1 hTc (fun a ha => by
    rw [zero_add]
    exact hosc a ha)
  rw [hsW, hsg] at hread
  have hmem : ∀ a : ℝ, cis a ∈ circle := fun a => mem_sphere_zero_iff_norm.2 (norm_cis a)
  have hcis : ∀ a : ℝ, cis (a + g t) = cis a := by
    intro a
    rcases hg with h | h
    · rw [h, add_zero]
    · rw [h]
      unfold cis
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hcpt : IsCompact (Iic t ∩ radialTip W ⁻¹' circle) := by
    have h0 : IsCompact (Iic t) := by
      rw [← Icc_bot]
      exact isCompact_Icc
    exact h0.inter_right (Metric.isClosed_sphere.preimage hc)
  have h0 : (0 : ℝ≥0) ∈ Iic t ∩ radialTip W ⁻¹' circle :=
    ⟨show (0 : ℝ≥0) ≤ t from zero_le, show radialTip W 0 ∈ circle from (radialTip_at_zero hg0).symm ▸ hmem _⟩
  obtain ⟨τ, hτ, hlast⟩ := hcpt.exists_isGreatest ⟨0, h0⟩
  have h := hread t τ ht hτ.1 hτ.2 (fun r hr hrc => hlast ⟨hr, hrc⟩)
  rw [hcis] at h
  show radialInv W t (cis (W t)) ∈ circle
  rw [h]
  split_ifs
  · exact hmem _
  · exact hτ.2

/-- The continued ray of a one-force radial law is in the set. -/
private theorem good_full (k w v : ℝ) (hk : flowing k) (hx : w - v ∈ Ioo 0 (2 * π)) :
    ∀ᵐ r ∂radial k 0 (CircleWord.reciprocal w v (2 - k)), r ∈ good := by
  have hρ : -2 < 2 - k := by have := hk.2; linarith
  have hx' : v + 2 * π - w ∈ Icc 0 (2 * π) := ⟨by have := hx.2; linarith, by have := hx.1; linarith⟩
  rw [IGBlueprint.Lib.N20_0.reciprocal_radial_eq_map k (2 - k) 0 w v hρ hx']
  set x := v + 2 * π - w with hxdef
  let e : Radial ≃ᵐ Radial :=
    { toFun := Sh (-(2 * π))
      invFun := Sh (2 * π)
      left_inv := fun r => by
        have h := Sh_Sh (-(2 * π)) r
        rwa [neg_neg] at h
      right_inv := fun r => Sh_Sh (2 * π) r
      measurable_toFun := measurable_Sh _
      measurable_invFun := measurable_Sh _ }
  change ∀ᵐ r ∂(OneRadial k (2 - k) 0 w x).map e, r ∈ good
  rw [e.measurableEmbedding.ae_map_iff]
  filter_upwards [ae_radial_window_geometry_full (μ := 0) (w := w) hk hρ hx',
    ae_allGen (μ := 0) (w := w) hk.1 hρ hx', ae_forceEq (μ := 0) (w := w) hk.1 hρ hx'] with r hwin hA hF
  have e1 : ∀ (r : Radial) (s : ℝ≥0),
      RadSew.shiftW r.oneGap s = fun t => r.V 0 (s + t) - r.W (s + t) := fun _ _ => rfl
  have e2 : ∀ (r : Radial) (s : ℝ≥0), r.W s + r.oneGap s = r.V 0 s :=
    fun _ _ => add_sub_cancel _ _
  have hfull : RationalWindowFull r.W r.oneGap := by
    simp only [RationalWindowFull, e1, e2]
    exact hwin
  have hW : (e r).W = r.W := rfl
  have hgap : ∀ t, fgap (e r) t = r.V 0 t - r.W t := fun t => by
    change (r.V 0 t + -(2 * π)) + 2 * π - r.W t = r.V 0 t - r.W t
    ring
  have hcg : Continuous fun a : ℝ => r.V 0 a.toNNReal - r.W a.toNNReal :=
    hF.cont.comp continuous_real_toNNReal
  have hsW : RadSew.shiftW r.W 0 = r.W := funext fun a => by simp [RadSew.shiftW]
  have hc : Continuous (radialTip r.W) := hsW ▸ hA.tip 0
  have hgen : ∀ t, diskGenerated r.W t := fun t => by
    have h := hA.gen 0 t
    rwa [hsW] at h
  have hcode : (tipCode r.W : ℝ≥0 → ℂ) = radialTip r.W := tipCode_eq hA.cont hc hgen
  intro T hT hT1 hTc hosc m
  rw [hW]
  have hoscR : ∀ a ∈ Icc (0 : ℝ) T, |r.W a.toNNReal - r.W 0| ≤ 1 / 4 := by
    have hcl : IsClosed {a : ℝ | |r.W a.toNNReal - r.W 0| ≤ 1 / 4} :=
      isClosed_le (continuous_abs.comp ((hA.cont.comp continuous_real_toNNReal).sub continuous_const))
        continuous_const
    have h1 : Ioo (0 : ℝ) T ⊆ closure (Ioo (0 : ℝ) T ∩ range (fun a : ℚ => (a : ℝ))) :=
      Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo
    have h2 : Ioo (0 : ℝ) T ∩ range (fun a : ℚ => (a : ℝ)) ⊆ {a : ℝ | |r.W a.toNNReal - r.W 0| ≤ 1 / 4} := by
      rintro _ ⟨ha, a, rfl⟩
      exact hosc a ⟨ha.1.le, ha.2.le⟩
    intro a ha
    have h3 : Icc (0 : ℝ) T ⊆ {a : ℝ | |r.W a.toNNReal - r.W 0| ≤ 1 / 4} := by
      rw [← closure_Ioo hT.ne]
      exact closure_minimal (h1.trans (closure_minimal h2 hcl)) hcl
    exact h3 ha
  by_contra hno
  have hbad : ∀ n : ℕ, ∃ t : ℚ, (t : ℝ) ∈ Icc (0 : ℝ) ((T : ℝ) / 2) ∧
      edge (r.V 0 (t : ℝ).toNNReal - r.W (t : ℝ).toNNReal) < 1 / ((n : ℝ) + 1) ∧
      ‖radialTip r.W (t : ℝ).toNNReal‖ < 1 - 1 / ((m : ℝ) + 1) := by
    intro n
    by_contra h
    refine hno ⟨n, fun t ht he => ?_⟩
    rw [hgap] at he
    rw [hcode]
    exact not_lt.1 fun hlt => h ⟨t, ht, he, hlt⟩
  choose t ht hedge htip using hbad
  obtain ⟨τ, hτ, φ, hφ, hlim⟩ :=
    (isCompact_Icc : IsCompact (Icc (0 : ℝ) ((T : ℝ) / 2))).tendsto_subseq ht
  have h1 : Tendsto (fun n => edge (r.V 0 (t (φ n) : ℝ).toNNReal - r.W (t (φ n) : ℝ).toNNReal)) atTop
      (𝓝 (edge (r.V 0 τ.toNNReal - r.W τ.toNNReal))) :=
    ((continuous_edge.comp hcg).tendsto τ).comp hlim
  have h2 : Tendsto (fun n => edge (r.V 0 (t (φ n) : ℝ).toNNReal - r.W (t (φ n) : ℝ).toNNReal)) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => le_min (abs_nonneg _) (abs_nonneg _)) (fun n => ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
    exact (hedge (φ n)).le
  have h3 : edge (r.V 0 τ.toNNReal - r.W τ.toNNReal) = 0 := tendsto_nhds_unique h1 h2
  have h4 : r.oneGap τ.toNNReal = 0 ∨ r.oneGap τ.toNNReal = 2 * π := by
    change r.V 0 τ.toNNReal - r.W τ.toNNReal = 0 ∨ r.V 0 τ.toNNReal - r.W τ.toNNReal = 2 * π
    unfold edge at h3
    rcases min_choice |r.V 0 τ.toNNReal - r.W τ.toNNReal| |r.V 0 τ.toNNReal - r.W τ.toNNReal - 2 * π| with h | h
    · rw [h] at h3
      exact Or.inl (abs_eq_zero.1 h3)
    · rw [h] at h3
      exact Or.inr (sub_eq_zero.1 (abs_eq_zero.1 h3))
  have h5 : (τ.toNNReal : ℝ) < T := by
    rw [Real.coe_toNNReal τ hτ.1]
    linarith [hτ.2]
  have h6 := window_circle hfull hA hT hT1 hTc hoscR τ.toNNReal h5 h4
  have h7 : ‖radialTip r.W τ.toNNReal‖ = 1 := mem_sphere_zero_iff_norm.1 h6
  have h8 : ‖radialTip r.W τ.toNNReal‖ ≤ 1 - 1 / ((m : ℝ) + 1) := by
    refine le_of_tendsto (((hc.comp continuous_real_toNNReal).norm.tendsto τ).comp hlim) ?_
    exact Eventually.of_forall fun n => (htip (φ n)).le
  have h9 : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  linarith

/-- What holds for almost every continued radial path holds for the ray continued from the rational times. -/
private theorem restart (k : ℝ) (hk : flowing k) (G : Set Radial) (hGm : MeasurableSet G)
    (hG : ∀ w v : ℝ, w - v ∈ Ioo 0 (2 * π) → ∀ᵐ r ∂radial k 0 (CircleWord.reciprocal w v (2 - k)), r ∈ G) :
    ∀ᵐ e ∂(Seed.flow k 0 0).rayLaw, (e.generated ∧ Continuous e.X) ∧
      ∀ q : ℚ, e.X q ∈ Ioo 0 (2 * π) ∧ e.inward q ∈ G := by
  obtain ⟨hflow, -, -⟩ := IGBlueprint.Lib.N34_4.band_parameters k hk.1 hk.2
  have hgood : (Seed.flow k 0 0).good := IGBlueprint.Lib.PlaneTurn.flow_good hflow
  have hlaw := IGBlueprint.Lib.N24_5.planeLaw_rayLaw hgood
  have hρ : (Seed.flow k 0 0).ρ = 2 - k := by simp [Seed.flow]
  have hμ : -(Seed.flow k 0 0).μ = 0 := by simp [Seed.μ, Seed.flow]
  have hXq : ∀ q : ℚ, ∀ᵐ e ∂(Seed.flow k 0 0).rayLaw, e.X q ∈ Ioo 0 (2 * π) := by
    intro q
    have h := (hlaw.2.2 (q : ℝ)).2.1
    have hq : (Seed.flow k 0 0).q = k := by simp [Seed.flow]
    have hρ' : -2 < (Seed.flow k 0 0).ρ := by rw [hρ]; have := hk.2; linarith
    have h1 := IGBlueprint.Lib.N20_0.gapLaw_probability (μ := (Seed.flow k 0 0).μ)
      (hq ▸ hk.1 : 0 < (Seed.flow k 0 0).q) hρ'
    let := h1.1
    have h2 : ∀ᵐ x ∂gapLaw (Seed.flow k 0 0).q (Seed.flow k 0 0).ρ (Seed.flow k 0 0).μ,
        x ∈ Ioo 0 (2 * π) := mem_ae_iff.2 h1.2
    have h3 := (Measure.quasiMeasurePreserving_snd (μ := uniformPhase)).ae h2
    rw [← h.2] at h3
    exact ae_of_ae_map h.1 h3
  have hGq : ∀ q : ℚ, ∀ᵐ e ∂(Seed.flow k 0 0).rayLaw, e.X q ∈ Ioo 0 (2 * π) → e.inward q ∈ G := by
    intro q
    obtain ⟨hF, hI, -, -, hrect⟩ := (hlaw.2.2 (q : ℝ)).2.2
    have h := hrect {y | (y.2.1 (q : ℝ)).2.1 ∈ Ioo 0 (2 * π)} Gᶜ
      ((measurable_fst.comp (measurable_snd.comp ((measurable_pi_apply (q : ℝ)).comp
        (measurable_fst.comp measurable_snd)))) measurableSet_Ioo) hGm.compl
    have hA : MeasurableSet {y : ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord | (y.2.1 (q : ℝ)).2.1 ∈ Ioo 0 (2 * π)} :=
      (measurable_fst.comp (measurable_snd.comp ((measurable_pi_apply (q : ℝ)).comp
        (measurable_fst.comp measurable_snd)))) measurableSet_Ioo
    have h0 := h.trans (lintegral_eq_zero_of_ae_eq_zero (by
      filter_upwards [ae_restrict_mem₀ (hF.nullMeasurable hA)] with a ha
      have hX : a.X q ∈ Ioo 0 (2 * π) := by simpa [PlaneRay.record, PlaneRay.past] using ha
      have h1 := hG (a.w q) (a.v q) (by simpa [PlaneRay.v] using hX)
      show radial k (-(Seed.flow k 0 0).μ)
        (CircleWord.reciprocal (a.w q) (a.v q) (Seed.flow k 0 0).ρ) Gᶜ = 0
      rw [hμ, hρ]
      exact h1))
    rw [ae_iff]
    refine measure_mono_null (fun a ha => ?_) h0
    obtain ⟨hX, hn⟩ := Classical.not_imp.1 ha
    refine ⟨?_, hn⟩
    simpa [PlaneRay.record, PlaneRay.past] using hX
  filter_upwards [hlaw.2.1, ae_all_iff.2 hXq, ae_all_iff.2 hGq] with e h1 h2 h3
  exact ⟨⟨h1.1, h1.2.1⟩, fun q => ⟨h2 q, h3 q (h2 q)⟩⟩

theorem cover_collision (k : ℝ) (hk : flowing k) :
    ∀ᵐ e ∂(Seed.flow k 0 0).rayLaw, ∀ t : ℝ,
      (∀ N ∈ 𝓝 t, e.η t ∉ closure (e.η '' (Iic t \ N))) → e.X t ∈ Ioo 0 (2 * Real.pi) := by
  filter_upwards [restart k hk good good_meas (fun w v h => good_full k w v hk h)] with e he t ht
  obtain ⟨⟨hgen, hXc⟩, hq⟩ := he
  have hX : e.X t ∈ Icc 0 (2 * π) := ((hgen t).2.2.2 t le_rfl).1
  by_contra hne
  have hcol : e.X t = 0 ∨ e.X t = 2 * π := by
    by_contra h
    rw [not_or] at h
    exact hne ⟨lt_of_le_of_ne hX.1 (Ne.symm h.1), lt_of_le_of_ne hX.2 h.2⟩
  have hUc : Continuous e.U := continuous_iff_continuousAt.2 fun x =>
    (hgen (x + 1)).2.1.continuousAt (Iic_mem_nhds (lt_add_one x))
  -- a short window before `t`
  obtain ⟨δ, hδ, hosc⟩ := Metric.continuousAt_iff.1 (hUc.continuousAt (x := t)) (1 / 8) (by norm_num)
  have hC : (0 : ℝ) ≤ Real.cot (1 / 8) := by
    rw [Real.cot_eq_cos_div_sin]
    have h3 := Real.pi_gt_three
    exact div_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)
      (Real.sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith))
  have hb : 0 < min (min (δ / 2) (1 / 2)) (1 / (4 * (Real.cot (1 / 8) + 1))) := by
    refine lt_min (lt_min (by linarith) (by norm_num)) ?_
    positivity
  obtain ⟨T, hT, hTb⟩ := exists_rat_btwn hb
  have hTδ : (T : ℝ) < δ := hTb.trans_le ((min_le_left _ _).trans (min_le_left _ _)) |>.trans (by linarith)
  have hT1 : (T : ℝ) < 1 := hTb.trans_le ((min_le_left _ _).trans (min_le_right _ _)) |>.trans (by norm_num)
  have hTc : Real.cot (1 / 8) * T ≤ 1 / 4 := by
    have h1 : (T : ℝ) ≤ 1 / (4 * (Real.cot (1 / 8) + 1)) := hTb.le.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t - (T : ℝ) / 2 < t by linarith)
  set r := e.inward q with hr
  have hrW : ∀ a : ℝ≥0, r.W a = e.w q - (e.U (q + a) - e.U q) := fun _ => rfl
  have hrgap : ∀ a : ℝ≥0, fgap r a = 2 * π - e.X (q + a) := fun a => by
    change (r.W a - e.X (q + a)) + 2 * π - r.W a = 2 * π - e.X (q + a)
    ring
  have hroscR : ∀ a : ℚ, (a : ℝ) ∈ Icc (0 : ℝ) T → |r.W (a : ℝ).toNNReal - r.W 0| ≤ 1 / 4 := by
    intro a ha
    rw [hrW, hrW, Real.coe_toNNReal _ ha.1, NNReal.coe_zero, add_zero]
    have h1 := hosc (x := (q : ℝ) + a) (by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ha.1, ha.2])
    have h2 := hosc (x := (q : ℝ)) (by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    rw [Real.dist_eq, abs_lt] at h1 h2
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  -- the tip of the continued ray at time `t - q` is on the circle
  set s : ℝ≥0 := (t - q).toNNReal with hs
  have hsR : (s : ℝ) = t - q := Real.coe_toNNReal _ (by linarith)
  have hqs : (q : ℝ) + s = t := by rw [hsR]; ring
  have hsteps : ∀ a : ℝ≥0, ContinuousOn r.tip {u : ℝ≥0 | (q : ℝ) + u ≤ q + a} ∧ e.step q a := by
    intro a
    have h := (hgen ((q : ℝ) + a)).2.2.2 q (le_add_of_nonneg_right a.coe_nonneg)
    exact ⟨h.2.2.1, h.2.2.2 a le_rfl⟩
  have hrc : Continuous (radialTip r.W) := continuous_iff_continuousAt.2 fun x => by
    refine (hsteps (x + 1)).1.continuousAt ?_
    refine Filter.mem_of_superset (Iic_mem_nhds (lt_add_one x)) fun u hu => ?_
    exact add_le_add le_rfl (NNReal.coe_le_coe.2 hu)
  have hrgen : ∀ a, diskGenerated r.W a := fun a => (hsteps a).2.1
  have hWc : Continuous r.W := by
    have h : Continuous fun a : ℝ≥0 => e.w q - (e.U (q + a) - e.U q) :=
      continuous_const.sub ((hUc.comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const)
    exact h
  have hcode : (tipCode r.W : ℝ≥0 → ℂ) = radialTip r.W := tipCode_eq hWc hrc hrgen
  have hcirc : ‖radialTip r.W s‖ = 1 := by
    refine le_antisymm ?_ ?_
    · obtain ⟨hc, -, hbij, -, -, hU⟩ := hrgen s
      have hcl : closure D = Metric.closedBall (0 : ℂ) 1 := closure_ball (0 : ℂ) one_ne_zero
      have hcis : cis (r.W s) ∈ closure D := by
        rw [hcl, Metric.mem_closedBall, dist_zero_right, norm_cis]
      have h1 : radialInv r.W s (cis (r.W s)) ∈ closure (radialInv r.W s '' D) :=
        hc.image_closure (mem_image_of_mem _ hcis)
      have hsub : radialInv r.W s '' D ⊆ D := by
        rw [hbij.image_eq, hU]
        exact (connectedComponentIn_subset _ _).trans sdiff_subset
      have h2 := closure_mono hsub h1
      rw [hcl, Metric.mem_closedBall, dist_zero_right] at h2
      exact h2
    · by_contra hlt
      rw [not_le] at hlt
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show (0 : ℝ) < 1 - ‖radialTip r.W s‖ by linarith)
      have hqgood : r ∈ good := (hq q).2
      obtain ⟨n, hn⟩ := hqgood T hT hT1 hTc hroscR m
      let O : Set ℝ := Ioo (0 : ℝ) ((T : ℝ) / 2) ∩
        {x | edge (2 * π - e.X (q + x)) < 1 / ((n : ℝ) + 1)} ∩
        {x | ‖radialTip r.W x.toNNReal‖ < 1 - 1 / ((m : ℝ) + 1)}
      have hO : IsOpen O := by
        refine (isOpen_Ioo.inter (isOpen_lt ?_ continuous_const)).inter (isOpen_lt ?_ continuous_const)
        · exact continuous_edge.comp (continuous_const.sub (hXc.comp (continuous_const.add continuous_id)))
        · exact (hrc.comp continuous_real_toNNReal).norm
      have hsO : (s : ℝ) ∈ O := by
        refine ⟨⟨⟨by rw [hsR]; linarith, by rw [hsR]; linarith⟩, ?_⟩, ?_⟩
        · show edge (2 * π - e.X (q + s)) < 1 / ((n : ℝ) + 1)
          rw [hqs]
          have h0 : edge (2 * π - e.X t) = 0 := by
            unfold edge
            rcases hcol with h | h
            · rw [h, sub_zero, sub_self, abs_zero, min_eq_right (abs_nonneg _)]
            · rw [h, sub_self, abs_zero, min_eq_left (abs_nonneg _)]
          rw [h0]
          positivity
        · show ‖radialTip r.W (s : ℝ).toNNReal‖ < 1 - 1 / ((m : ℝ) + 1)
          rw [Real.toNNReal_coe]
          linarith
      obtain ⟨a, haO⟩ := Rat.denseRange_cast.exists_mem_open hO ⟨_, hsO⟩
      obtain ⟨⟨ha, hae⟩, hat⟩ := haO
      have h1 := hn a ⟨ha.1.le, ha.2.le⟩ (by
        rw [hrgap, Real.coe_toNNReal _ ha.1.le]
        exact hae)
      rw [hcode] at h1
      exact absurd hat (not_lt.2 h1)
  -- the circle is mapped back into the path before time `q`
  have hstep := (hsteps s).2.2.1
  change e.inv q (pt (radialTip r.W s)) = pt (e.η (q + s)) at hstep
  rw [hqs] at hstep
  obtain ⟨z, hz, hzeq⟩ := IGBlueprint.Lib.N29_7.Bank.inv_circle hgen (q : ℝ) hcirc
  have hzt : z = e.η t := OnePoint.coe_injective (hzeq.symm.trans hstep)
  have hfar : ∀ u : ℝ, u ≤ q → u ∈ Iic t \ Metric.ball t ((t - q) / 2) := by
    intro u hu
    refine ⟨show u ≤ t by linarith, fun hmem => ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hmem
    linarith [hmem.1]
  refine ht (Metric.ball t ((t - q) / 2)) (Metric.ball_mem_nhds _ (by linarith)) ?_
  rw [← hzt]
  rcases hz with hz | ⟨u, hu, huz⟩
  · rw [hz]
    refine mem_closure_of_tendsto (hgen t).1 ?_
    filter_upwards [eventually_le_atBot (q : ℝ)] with u hu
    exact mem_image_of_mem _ (hfar u hu)
  · exact subset_closure ⟨u, hfar u hu, huz⟩

end MoT.N23.Piece

