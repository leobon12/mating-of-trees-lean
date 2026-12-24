import MoT.S24N5AA
import MoT.S24N5AE
import MoT.S24J
import MoT.S24N5BA
import MoT.S02C10B

/-!
# 24.N5a, part F: the limit law on one reference space

The reference measure `Mt` on (time, path): for `t ≤ v` the zero path, for `t > v` the law `f_u`, then the killed motion for `v - u`. `limit_law`: under
the excursion to `A(0,l)` the lifetime and the path on `[u,v]` (if `v` is before the end) have the density `Lt` with respect to `Mt`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev MoT.S02C9
open scoped NNReal ENNReal Real

namespace MoT.S24N5A

open MoT.S02C10B MoT.Sec2 MoT.Pf.S02_C3 MoT.Pf.S02_C2i

instance : SFinite leb := S24N5B.sFinite_leb

/-- Finite measures on `[0,∞)` which live on `(v,∞)` are determined by the tails after `a > v`. -/
lemma ext_tail {v : ℝ≥0} {m m' : Measure ℝ≥0} [IsFiniteMeasure m] (h0 : m (Iic v) = 0) (h0' : m' (Iic v) = 0)
    (h : ∀ a, v < a → m (Ioi a) = m' (Ioi a)) : m = m' := by
  let e : ℕ → ℝ≥0 := fun n => v + 1 / ((n : ℝ≥0) + 1)
  have he : ∀ n, v < e n := fun n => lt_add_of_pos_right _ (by positivity)
  have hanti : Antitone e := fun m n hmn => add_le_add le_rfl (one_div_le_one_div_of_le (by positivity) (by gcongr))
  have hlim : Tendsto e atTop (𝓝 v) := by
    have := (tendsto_const_nhds (x := v)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
    rwa [add_zero] at this
  have hU : Ioi v = ⋃ n, Ioi (e n) := by
    ext x
    simp only [mem_iUnion, mem_Ioi]
    exact ⟨fun hx => (hlim.eventually (gt_mem_nhds hx)).exists, fun ⟨n, hn⟩ => (he n).trans hn⟩
  have m1 : Monotone fun n => Ioi (e n) := fun m n hmn => Ioi_subset_Ioi (hanti hmn)
  have hv : m (Ioi v) = m' (Ioi v) := by
    rw [hU, m1.measure_iUnion, m1.measure_iUnion]
    exact iSup_congr fun n => h _ (he n)
  have hlow : ∀ (μ : Measure ℝ≥0), μ (Iic v) = 0 → ∀ a ≤ v, μ (Ioi a) = μ (Ioi v) := fun μ hμ a ha => by
    refine le_antisymm ?_ (measure_mono (Ioi_subset_Ioi ha))
    calc μ (Ioi a) ≤ μ (Iic v ∪ Ioi v) := measure_mono (by rw [Iic_union_Ioi]; exact subset_univ _)
      _ ≤ μ (Iic v) + μ (Ioi v) := measure_union_le _ _
      _ = μ (Ioi v) := by rw [hμ, zero_add]
  have huniv : ∀ (μ : Measure ℝ≥0), μ (Iic v) = 0 → μ univ = μ (Ioi v) := fun μ hμ => by
    refine le_antisymm ?_ (measure_mono (subset_univ _))
    calc μ univ = μ (Iic v ∪ Ioi v) := by rw [Iic_union_Ioi]
      _ ≤ μ (Iic v) + μ (Ioi v) := measure_union_le _ _
      _ = μ (Ioi v) := by rw [hμ, zero_add]
  refine ext_of_generate_finite (range Ioi) (by rw [← borel_eq_generateFrom_Ioi]; exact BorelSpace.measurable_eq) isPiSystem_Ioi ?_ ?_
  · rintro _ ⟨a, rfl⟩
    rcases le_or_gt a v with ha | ha
    · rw [hlow m h0 a ha, hlow m' h0' a ha, hv]
    · exact h a ha
  · rw [huniv m h0, huniv m' h0', hv]

/-- Shift of the time. -/
lemma lint_shift {a c : ℝ≥0} {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ t in Ioi a, g ((t : ℝ) - c) ∂leb = ∫⁻ s in Ioi ((a : ℝ) - c), g s := by
  have hm : Measurable ((Ioi a).indicator (fun T : ℝ≥0 => g ((T : ℝ) - c))) :=
    Measurable.indicator (hg.comp (measurable_coe_nnreal_real.sub_const _)) measurableSet_Ioi
  rw [← lintegral_indicator measurableSet_Ioi, leb, lintegral_map hm measurable_real_toNNReal, ← lintegral_indicator measurableSet_Ici,
    ← lintegral_indicator measurableSet_Ioi, ← lintegral_sub_right_eq_self (fun t => (Ioi ((a : ℝ) - c)).indicator g t) (c : ℝ)]
  refine lintegral_congr fun x => ?_
  by_cases h0 : (a : ℝ) < x
  · have hx : 0 ≤ x := a.2.trans h0.le
    rw [indicator_of_mem (show x ∈ Ici (0 : ℝ) from hx), indicator_of_mem (show x - c ∈ Ioi ((a : ℝ) - c) from sub_lt_sub_right h0 _),
      indicator_of_mem (show x.toNNReal ∈ Ioi a from (Real.lt_toNNReal_iff_coe_lt).2 h0), Real.coe_toNNReal x hx]
  · rw [indicator_of_notMem (show x - c ∉ Ioi ((a : ℝ) - c) from fun h => h0 (by have : (a : ℝ) - c < x - c := h; linarith))]
    by_cases hx : x ∈ Ici (0 : ℝ)
    · rw [indicator_of_mem hx, indicator_of_notMem (show x.toNNReal ∉ Ioi a from fun h => h0 (Real.lt_toNNReal_iff_coe_lt.1 h))]
    · rw [indicator_of_notMem hx]

variable {θ : ℝ}

/-- The last point of the motion has a density: null sets do not matter. -/
lemma pathM_ae (hθ : θ ∈ Ioo 0 π) (s : ℝ≥0) {t : ℝ≥0} (ht : 0 < t) {q : ℂ → Prop}
    (h : ∀ᵐ y ∂(volume : Measure ℂ).restrict (Lev.sector θ), q y) : ∀ᵐ w ∂pathM θ s t, q (w t) := by
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have hF : Measurable fun w : PathC => N.indicator (1 : ℂ → ℝ≥0∞) (w t) := (measurable_one.indicator hNm).comp (measurable_evalC t)
  have h1 : ∫⁻ w, N.indicator 1 (w t) ∂pathM θ s t = 0 := by
    refine (lintegral_pathM hθ s t hF).symm.trans ?_
    refine (setLIntegral_congr_fun (g := fun _ => 0) (isOpen_sec hθ).measurableSet fun y hy => ?_).trans lintegral_zero
    refine mul_eq_zero_of_right _ ((killedInt_one hθ hy ht (measurable_one.indicator hNm)).trans ?_)
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with z hz
    simp [hz]
  rw [lintegral_eq_zero_iff hF] at h1
  filter_upwards [h1] with w hw
  by_contra hq
  have : w t ∈ N := hN hq
  simp [this] at hw

/-- The reference measure on (time, path). -/
def Mt (θ : ℝ) (u v : ℝ≥0) : Measure (ℝ≥0 × PathC) :=
  (leb.restrict (Iic v)).prod (Measure.dirac 0) + (leb.restrict (Ioi v)).prod (pathM θ u (v - u))

/-- The limit density. -/
def Lt (θ : ℝ) (u v : ℝ≥0) (ξ : ℂ) (q : ℝ≥0 × PathC) : ℝ≥0∞ :=
  if v < q.1 then ENNReal.ofReal (1 / 2 * sideDeriv θ ((q.1 : ℝ) - v) (q.2 (v - u)) ξ) * (ENNReal.ofReal (exitVertex (π / θ) ‖ξ‖))⁻¹
  else ENNReal.ofReal (Sk24.lifeDens (π / θ) ‖ξ‖ q.1)

lemma measurable_lifeDens (p r : ℝ) : Measurable (Sk24.lifeDens p r) := by unfold Sk24.lifeDens; fun_prop

lemma measurable_sideW (θ : ℝ) (v a : ℝ≥0) (ξ : ℂ) :
    Measurable fun q : ℝ≥0 × PathC => ENNReal.ofReal (1 / 2 * sideDeriv θ ((q.1 : ℝ) - v) (q.2 a) ξ) :=
  (((measurable_side θ ξ).comp (((measurable_coe_nnreal_real.comp measurable_fst).sub_const _).prodMk
    ((measurable_evalC a).comp measurable_snd))).const_mul _).ennreal_ofReal

lemma measurable_Lt (θ : ℝ) (u v : ℝ≥0) (ξ : ℂ) : Measurable (Lt θ u v ξ) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_fst) ((measurable_sideW θ v (v - u) ξ).mul_const _)
    ((measurable_lifeDens _ _).comp (measurable_coe_nnreal_real.comp measurable_fst)).ennreal_ofReal

/-- What is seen of a path `e` with lifetime `T` through the window `[u,v]`. -/
def lastW (u v : ℝ≥0) (e : ℝ≥0 → ℂ) (T : ℝ≥0) : PathC := if v < T then window e u (v - u) else 0

variable {σ ρ : ℝ} {l : ℝ} {μ : Measure Mk} {u v : ℝ≥0}

/-- The path on `[u,v]` on survival to `a > v`. -/
theorem tail (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (hl : 0 < l) (h : IsConeExc σ ρ (0, l) μ) (hG : GaussInt (angle ρ) (whiten σ ρ (0, l)))
    (hu : 0 < u) (huv : u < v) {a : ℝ≥0} (ha : v < a) {Φ : PathC → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ q, {q : Mk | a < q.2}.indicator (fun q => Φ (window (fun r => whiten σ ρ (q.1 r)) u (v - u))) q ∂μ =
      ∫⁻ w, Φ w * ∫⁻ t in Ioi a, ENNReal.ofReal (1 / 2 * sideDeriv (angle ρ) ((t : ℝ) - v) (w (v - u)) (whiten σ ρ (0, l))) *
        (ENNReal.ofReal (exitVertex (expo ρ) ‖whiten σ ρ (0, l)‖))⁻¹ ∂leb ∂pathM (angle ρ) u (v - u) := by
  have hθ := Pf.S02_C0.angle_mem hρ
  obtain ⟨hr, hξ⟩ := S24J.whiten_ray hσ hρ hl
  set ξ := whiten σ ρ (0, l) with hξd
  have hξ0 : ξ ≠ 0 := norm_pos_iff.1 hr
  have harg : ξ.arg = angle ρ := by
    rw [hξ, Complex.exp_mul_I]
    exact Complex.arg_mul_cos_add_sin_mul_I hr ⟨by linarith [hθ.1, Real.pi_pos], hθ.2.le⟩
  have hj : 0 < exitVertex (expo ρ) ‖ξ‖ := by
    have : 0 < expo ρ := Pf.S02_C1.expo_pos hθ
    unfold exitVertex; positivity
  set J := (ENNReal.ofReal (exitVertex (expo ρ) ‖ξ‖))⁻¹ with hJ
  have hJt : J ≠ ⊤ := ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hj).ne'
  have hab : u + (a - u) = a := add_tsub_cancel_of_le (huv.trans ha).le
  have hsum : a - u = (v - u) + (a - v) := by rw [add_comm]; exact (tsub_add_tsub_cancel ha.le huv.le).symm
  have hb : 0 < a - v := tsub_pos_of_lt ha
  have hvu : 0 < v - u := tsub_pos_of_lt huv
  have hM := h.markov u (a - u) hu (fun x => Φ (stopC (v - u) x)) (hΦ.comp (measurable_stopC _))
  rw [hab] at hM
  have e1 : ∀ q : Mk, stopC (v - u) (window (fun r => whiten σ ρ (q.1 r)) u (a - u)) = window (fun r => whiten σ ρ (q.1 r)) u (v - u) := fun q => by
    have hc : Continuous fun r => whiten σ ρ (q.1 r) := (Pf.S02_C0.continuous_whiten σ ρ).comp q.1.continuous
    ext r
    change window (fun r => whiten σ ρ (q.1 r)) u (a - u) (min r (v - u)) = _
    rw [S24N5B.window_apply hc, S24N5B.window_apply hc, min_assoc, min_eq_left (tsub_le_tsub_right ha.le u)]
  simp only [e1, ← hξd] at hM
  rw [hM]
  have hJm := measurable_exit (expo ρ) ξ
  have hGm : Measurable fun x : PathC × ℂ => Φ x.1 * ENNReal.ofReal (exitDens (expo ρ) ξ x.2) :=
    (hΦ.comp measurable_fst).mul (hJm.comp measurable_snd).ennreal_ofReal
  have e2 : ∀ y, killedInt (angle ρ) (a - u) y (fun x => Φ (stopC (v - u) x) * ENNReal.ofReal (exitDens (expo ρ) ξ (x (a - u)))) =
      killedInt (angle ρ) (v - u) y fun x => ∫⁻ z in Lev.sector (angle ρ), ENNReal.ofReal (coneKernel (angle ρ) (a - v : ℝ≥0) (x (v - u)) z) *
        (Φ x * ENNReal.ofReal (exitDens (expo ρ) ξ z)) := fun y => by
    rw [hsum]
    exact killedInt_markov hθ y (v - u) hb hGm
  have hKm : Measurable fun x : PathC => ∫⁻ z in Lev.sector (angle ρ), ENNReal.ofReal (coneKernel (angle ρ) (a - v : ℝ≥0) (x (v - u)) z) *
        (Φ x * ENNReal.ofReal (exitDens (expo ρ) ξ z)) := measurable_kerInt _ hGm _
  have e3 : ∀ y, ENNReal.ofReal (entrance (expo ρ) u y / exitVertex (expo ρ) ‖ξ‖) * killedInt (angle ρ) (a - u) y
      (fun x => Φ (stopC (v - u) x) * ENNReal.ofReal (exitDens (expo ρ) ξ (x (a - u)))) =
      ENNReal.ofReal (entrance (expo ρ) u y) * killedInt (angle ρ) (v - u) y (fun x => ∫⁻ z in Lev.sector (angle ρ),
        ENNReal.ofReal (coneKernel (angle ρ) (a - v : ℝ≥0) (x (v - u)) z) * (Φ x * ENNReal.ofReal (exitDens (expo ρ) ξ z))) * J := fun y => by
    rw [e2, ENNReal.ofReal_div_of_pos hj, div_eq_mul_inv, mul_right_comm]
  simp only [e3]
  rw [lintegral_mul_const' _ _ hJt]
  refine (congrArg (· * J) (lintegral_pathM hθ u (v - u) hKm)).trans ?_
  rw [← lintegral_mul_const' _ _ hJt]
  have hav : ((a - v : ℝ≥0) : ℝ) = (a : ℝ) - v := NNReal.coe_sub ha.le
  refine lintegral_congr_ae ?_
  filter_upwards [pathM_ae hθ u hvu (ident hθ hξ0 harg hG (NNReal.coe_pos.2 hb))] with w hw
  have e4 : ∀ z, ENNReal.ofReal (coneKernel (angle ρ) (a - v : ℝ≥0) (w (v - u)) z) * (Φ w * ENNReal.ofReal (exitDens (expo ρ) ξ z)) =
      Φ w * (ENNReal.ofReal (coneKernel (angle ρ) (a - v : ℝ≥0) (w (v - u)) z) * ENNReal.ofReal (exitDens (expo ρ) ξ z)) := fun z => mul_left_comm _ _ _
  have hsm : Measurable fun s : ℝ => ENNReal.ofReal (1 / 2 * sideDeriv (angle ρ) s (w (v - u)) ξ) :=
    (((measurable_side (angle ρ) ξ).comp (measurable_id.prodMk measurable_const)).const_mul _).ennreal_ofReal
  simp only [e4]
  have hkm : Measurable fun z => ENNReal.ofReal (coneKernel (angle ρ) (a - v : ℝ≥0) (w (v - u)) z) * ENNReal.ofReal (exitDens (expo ρ) ξ z) :=
    (((measurable_ker (angle ρ) (a - v : ℝ≥0)).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal).mul hJm.ennreal_ofReal
  rw [lintegral_const_mul _ hkm, lintegral_mul_const' _ _ hJt, mul_assoc]
  refine congrArg (Φ w * ·) (congrArg (· * J) ?_)
  refine Eq.trans hw ?_
  rw [hav]
  exact (lint_shift hsm).symm

/-- Integrals against the reference measure. -/
lemma lint_Mt (θ : ℝ) (hu : 0 < u) (hθ : θ ∈ Ioo 0 π) {F : ℝ≥0 × PathC → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ q, F q ∂Mt θ u v = ∫⁻ t in Iic v, F (t, 0) ∂leb + ∫⁻ t in Ioi v, ∫⁻ w, F (t, w) ∂pathM θ u (v - u) ∂leb := by
  have := isFinite_pathM hθ hu (v - u)
  rw [Mt, lintegral_add_measure, lintegral_prod _ hF.aemeasurable, lintegral_prod _ hF.aemeasurable]
  congr 1
  refine lintegral_congr fun t => ?_
  exact lintegral_dirac' _ (hF.comp (measurable_const.prodMk measurable_id))

/-- The law of the lifetime. -/
lemma life_law (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (hl : 0 < l) (h : IsConeExc σ ρ (0, l) μ) :
    μ.map Prod.snd = leb.withDensity fun t => ENNReal.ofReal (Sk24.lifeDens (expo ρ) ‖whiten σ ρ (0, l)‖ t) := by
  have := h.prob
  have hm := (measurable_lifeDens (expo ρ) ‖whiten σ ρ (0, l)‖).ennreal_ofReal
  refine ext_tail (v := 0) ?_ ?_ fun a _ => ?_
  · rw [Measure.map_apply measurable_snd measurableSet_Iic]
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [h.life] with q hq
    exact not_le.2 hq
  · refine withDensity_absolutelyContinuous _ _ ?_
    rw [Pf.S02_B3.leb_Iic]; rfl
  · rw [Measure.map_apply measurable_snd measurableSet_Ioi, withDensity_apply _ measurableSet_Ioi]
    refine (S24J.life_of_isConeExc hσ hρ hl h a).trans ?_
    have := lint_shift (a := a) (c := 0) hm
    simpa using this.symm

lemma lastW_eq (q : Mk) : lastW u v (fun r => whiten σ ρ (q.1 r)) q.2 = if v < q.2 then win σ ρ u (v - u) q else 0 := by
  rw [lastW, window_eq]

lemma measurable_lastW : Measurable fun q : Mk => (q.2, lastW u v (fun r => whiten σ ρ (q.1 r)) q.2) := by
  simp only [lastW_eq]
  exact measurable_snd.prodMk (Measurable.ite (measurableSet_long' v) continuous_win.measurable measurable_const)

/-- **The limit law**: lifetime and path on `[u,v]`. -/
theorem limit_law (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (hl : 0 < l) (h : IsConeExc σ ρ (0, l) μ) (hG : GaussInt (angle ρ) (whiten σ ρ (0, l)))
    (hu : 0 < u) (huv : u < v) :
    μ.map (fun q => (q.2, lastW u v (fun r => whiten σ ρ (q.1 r)) q.2)) = (Mt (angle ρ) u v).withDensity (Lt (angle ρ) u v (whiten σ ρ (0, l))) := by
  have hθ := Pf.S02_C0.angle_mem hρ
  have := h.prob
  have := isFinite_pathM hθ hu (v - u)
  set ξ := whiten σ ρ (0, l) with hξd
  have hmL := measurable_Lt (angle ρ) u v ξ
  refine Measure.ext_prod fun {A B} hA hB => ?_
  have hAB := hA.prod hB
  rw [Measure.map_apply measurable_lastW hAB, withDensity_apply _ hAB, ← lintegral_indicator hAB, lint_Mt _ hu hθ (hmL.indicator hAB),
    ← measure_inter_add_sdiff _ (measurableSet_long' v), add_comm]
  congr 1
  · -- the time is at most `v`
    have e1 : ((fun q : Mk => (q.2, lastW u v (fun r => whiten σ ρ (q.1 r)) q.2)) ⁻¹' A ×ˢ B) \ {q : Mk | v < q.2} =
        Prod.snd ⁻¹' (A ∩ Iic v ∩ {_t | (0 : PathC) ∈ B}) := by
      ext q
      simp only [Set.mem_sdiff, mem_preimage, mem_prod, mem_ofPred_eq, not_lt, mem_inter_iff, mem_Iic]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        rw [lastW_eq, ite_eq_right (not_lt.2 h3)] at h2
        exact ⟨⟨h1, h3⟩, h2⟩
      · rintro ⟨⟨h1, h3⟩, h2⟩
        rw [lastW_eq, ite_eq_right (not_lt.2 h3)]
        exact ⟨⟨h1, h2⟩, h3⟩
    have hS : MeasurableSet (A ∩ Iic v ∩ {_t : ℝ≥0 | (0 : PathC) ∈ B}) := (hA.inter measurableSet_Iic).inter (MeasurableSet.const _)
    rw [e1, ← Measure.map_apply measurable_snd hS, life_law hσ hρ hl h, withDensity_apply _ hS, ← lintegral_indicator hS,
      ← lintegral_indicator measurableSet_Iic]
    refine lintegral_congr fun t => ?_
    by_cases ht : t ∈ Iic v
    · by_cases h1 : t ∈ A <;> by_cases h2 : (0 : PathC) ∈ B
      all_goals simp only [indicator, mem_inter_iff, mem_prod, h1, h2, ht, mem_ofPred_eq, true_and, and_true, and_false, false_and, ite_true, ite_false, Lt,
        not_lt.2 (mem_Iic.1 ht)]
      rfl
    · simp only [indicator, mem_inter_iff, ht, and_false, false_and, ite_false]
  · -- the time is after `v`
    set B' : Set Mk := {q : Mk | v < q.2} ∩ win σ ρ u (v - u) ⁻¹' B with hB'
    have mB' : MeasurableSet B' := (measurableSet_long' v).inter (continuous_win.measurable hB)
    set D : ℝ≥0 → ℝ≥0∞ := fun t => ∫⁻ w in B, Lt (angle ρ) u v ξ (t, w) ∂pathM (angle ρ) u (v - u) with hD
    have mD : Measurable D := hmL.lintegral_prod_right'
    have key : (μ.restrict B').map Prod.snd = (leb.restrict (Ioi v)).withDensity D := by
      refine ext_tail (v := v) ?_ ?_ fun a ha => ?_
      · rw [Measure.map_apply measurable_snd measurableSet_Iic, Measure.restrict_apply (measurable_snd measurableSet_Iic)]
        convert measure_empty (μ := μ)
        ext q
        simp only [hB', mem_inter_iff, mem_preimage, mem_Iic, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact fun h => absurd h.2.1 (not_lt.2 h.1)
      · refine withDensity_absolutelyContinuous _ _ ?_
        rw [Measure.restrict_apply measurableSet_Iic, Iic_inter_Ioi, Ioc_self, measure_empty]
      · have ht := tail (Φ := B.indicator 1) hσ hρ hl h hG hu huv ha (measurable_one.indicator hB)
        rw [Measure.map_apply measurable_snd measurableSet_Ioi, Measure.restrict_apply (measurable_snd measurableSet_Ioi),
          withDensity_apply _ measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.2 (Ioi_subset_Ioi ha.le),
          ← lintegral_indicator_one ((measurable_snd measurableSet_Ioi).inter mB')]
        refine Eq.trans (lintegral_congr fun q => ?_) (ht.trans ?_)
        · have e0 : window (fun r => whiten σ ρ (q.1 r)) u (v - u) = win σ ρ u (v - u) q := window_eq q
          rw [show {q : Mk | a < q.2}.indicator (fun q => B.indicator (1 : PathC → ℝ≥0∞) (window (fun r => whiten σ ρ (q.1 r)) u (v - u))) q =
            {q : Mk | a < q.2}.indicator (fun _ => B.indicator (1 : PathC → ℝ≥0∞) (win σ ρ u (v - u) q)) q by rw [← e0]; rfl]
          by_cases h1 : a < q.2
          · by_cases h2 : win σ ρ u (v - u) q ∈ B
            · simp [indicator, hB', h1, h2, ha.trans h1]
            · simp [indicator, hB', h1, h2]
          · simp [indicator, h1]
        · have e : ∀ t ∈ Ioi a, D t = ∫⁻ w, B.indicator 1 w * (ENNReal.ofReal (1 / 2 * sideDeriv (angle ρ) ((t : ℝ) - v) (w (v - u)) ξ) *
              (ENNReal.ofReal (exitVertex (expo ρ) ‖ξ‖))⁻¹) ∂pathM (angle ρ) u (v - u) := fun t ht => by
            rw [hD]
            simp only
            rw [← lintegral_indicator hB]
            refine lintegral_congr fun w => ?_
            have h3 : v < t := ha.trans ht
            by_cases h2 : w ∈ B
            · simp only [indicator, h2, ite_true, Lt, h3, Pi.one_apply, one_mul]; rfl
            · simp only [indicator, h2, ite_false, zero_mul]
          rw [setLIntegral_congr_fun measurableSet_Ioi e]
          have hm2 : Measurable fun q : ℝ≥0 × PathC => ENNReal.ofReal (1 / 2 * sideDeriv (angle ρ) ((q.1 : ℝ) - v) (q.2 (v - u)) ξ) *
              (ENNReal.ofReal (exitVertex (expo ρ) ‖ξ‖))⁻¹ := (measurable_sideW _ _ _ _).mul_const _
          rw [lintegral_lintegral_swap ((((measurable_one.indicator hB).comp measurable_snd).mul hm2).aemeasurable)]
          refine lintegral_congr fun w => ?_
          exact (lintegral_const_mul _ (hm2.comp (measurable_id.prodMk measurable_const))).symm
    have e1 : ((fun q : Mk => (q.2, lastW u v (fun r => whiten σ ρ (q.1 r)) q.2)) ⁻¹' A ×ˢ B) ∩ {q : Mk | v < q.2} = Prod.snd ⁻¹' A ∩ B' := by
      ext q
      simp only [mem_inter_iff, mem_preimage, mem_prod, mem_ofPred_eq, hB', lastW_eq]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        rw [ite_eq_left h3] at h2
        exact ⟨h1, h3, h2⟩
      · rintro ⟨h1, h3, h2⟩
        rw [ite_eq_left h3]
        exact ⟨⟨h1, h2⟩, h3⟩
    rw [e1, ← Measure.restrict_apply (measurable_snd hA), ← Measure.map_apply measurable_snd hA, key, withDensity_apply _ hA, ← lintegral_indicator hA]
    refine lintegral_congr fun t => ?_
    by_cases h1 : t ∈ A
    · rw [indicator_of_mem h1, hD]
      simp only
      rw [← lintegral_indicator hB]
      refine lintegral_congr fun w => ?_
      by_cases h2 : w ∈ B <;> simp [indicator, h1, h2]
    · rw [indicator_of_notMem h1]
      refine ((lintegral_congr fun w => ?_).trans lintegral_zero).symm
      exact indicator_of_notMem (fun h => h1 h.1) _

end MoT.S24N5A
