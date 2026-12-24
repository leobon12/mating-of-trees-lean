import MoT.S24N16B

/-!
# 24.N16, part C: `R^{d/b} E[g(Z R); ℓ(Z R) > 1]` converges

Along a subsequence on which the masses `R^{d/b} P(yout ≥ R/2)` are summable, their sum is part of an integrable bound; so one dominated convergence is enough.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction Real

namespace MoT.S24N16

open MoT.Sk24t

section Limit

variable {E S : Type} [MeasurableSpace S] [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {ν : Measure S} [IsProbabilityMeasure ν] {V : S × ℝ → E} {d : ℝ} {ℓ : E → ℝ}

theorem qmp_tot (d : ℝ) : Measure.QuasiMeasurePreserving (tot (S := S)) ((maxInt 2 d).prod (ρ.prod ν)) (ν.prod (maxInt 2 d)) :=
  ⟨measurable_tot, by rw [map_tot]; exact Measure.smul_absolutelyContinuous⟩

omit [TopologicalSpace E] [OpensMeasurableSpace E] in
/-- For almost every `m` the limit variable is measurable. -/
theorem ae_meas (hV : AEMeasurable V (ν.prod (maxInt 2 d))) : ∀ᵐ m ∂maxInt 2 d, AEMeasurable (fun y => V (tot (m, y))) (ρ.prod ν) := by
  have h := hV.comp_quasiMeasurePreserving (qmp_tot (ρ := ρ) (ν := ν) d)
  filter_upwards [Measure.ae_ae_of_ae_prod h.ae_eq_mk] with m hm
  exact ⟨fun y => h.mk _ (m, y), h.measurable_mk.comp measurable_prodMk_left, hm⟩

omit [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] in
/-- For almost every `m` the limit perimeter is not one. -/
theorem ae_ne (h0 : ∀ᵐ p ∂ν.prod (maxInt 2 d), ℓ (V p) ≠ 1) : ∀ᵐ m ∂maxInt 2 d, ∀ᵐ y ∂ρ.prod ν, ℓ (V (tot (m, y))) ≠ 1 :=
  Measure.ae_ae_of_ae_prod ((qmp_tot (ρ := ρ) (ν := ν) d).ae h0)

/-- The limit integral. -/
theorem int_lim (hV : AEMeasurable V (ν.prod (maxInt 2 d))) (hℓ : Continuous ℓ) (hρ : ∫⁻ D, ENNReal.ofReal (Real.exp (d * D)) ∂ρ < ⊤)
    (hfin : (ν.prod (maxInt 2 d)) {p | 1 < ℓ (V p)} < ⊤) (g : E →ᵇ ℝ) :
    ∫ m, ∫ y, cutg ℓ g (V (tot (m, y))) ∂ρ.prod ν ∂maxInt 2 d =
      (∫⁻ D, ENNReal.ofReal (Real.exp (d * D)) ∂ρ).toReal * ∫ p, cutg ℓ g (V p) ∂ν.prod (maxInt 2 d) := by
  have hm : AEStronglyMeasurable (fun p => cutg ℓ g (V p)) (ν.prod (maxInt 2 d)) :=
    ((measurable_cutg hℓ g).comp_aemeasurable hV).aestronglyMeasurable
  have hi : Integrable (fun p => cutg ℓ g (V p)) (ν.prod (maxInt 2 d)) := by
    have h1 : IntegrableOn (fun p => cutg ℓ g (V p)) {p | 1 < ℓ (V p)} (ν.prod (maxInt 2 d)) :=
      Measure.integrableOn_of_bounded hfin.ne hm (M := ‖g‖) (ae_of_all _ fun p => cutg_le' g _)
    refine (integrableOn_iff_integrable_of_support_subset fun p hp => ?_).1 h1
    by_contra hc
    exact hp (ite_eq_right hc)
  have hi' : Integrable (fun p => cutg ℓ g (V p)) (((maxInt 2 d).prod (ρ.prod ν)).map tot) := by
    rw [map_tot]
    exact hi.smul_measure hρ.ne
  have h2 := integral_map measurable_tot.aemeasurable hi'.aestronglyMeasurable
  rw [map_tot, integral_smul_measure, smul_eq_mul] at h2
  rw [h2]
  exact (integral_prod _ (hi'.comp_measurable measurable_tot)).symm

end Limit

/-- A subsequence with summable errors. -/
theorem exists_sub {a : ℝ → ℝ≥0∞} (ha : Tendsto a atTop (𝓝 0)) {ns : ℕ → ℝ} (hns : Tendsto ns atTop atTop) :
    ∃ ms : ℕ → ℕ, (∀ n, 0 < ns (ms n)) ∧ (∀ n, a (ns (ms n)) ≤ 2⁻¹ ^ n) ∧ Tendsto (fun n => ns (ms n)) atTop atTop := by
  have h (n : ℕ) : ∃ k, 0 < ns k ∧ a (ns k) ≤ 2⁻¹ ^ n ∧ (n : ℝ) ≤ ns k := by
    have h1 : (0 : ℝ≥0∞) < 2⁻¹ ^ n := ENNReal.pow_pos (by simp) n
    exact ((hns.eventually_gt_atTop 0).and (((ha.comp hns).eventually (ge_mem_nhds h1)).and (hns.eventually_ge_atTop _))).exists
  choose ms h1 h2 h3 using h
  exact ⟨ms, h1, h2, tendsto_atTop_mono h3 tendsto_natCast_atTop_atTop⟩

theorem core {X E S : Type} [MeasurableSpace X] [MeasurableSpace S] [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {P : Measure X} [IsProbabilityMeasure P] {κ : Kernel ℝ X} [IsMarkovKernel κ] {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    {ν : Measure S} [IsProbabilityMeasure ν] {V : S × ℝ → E} {b d q : ℝ} (hb : 0 < b) (hd : 0 < d) (hq : d < b * q)
    (hV : AEMeasurable V (ν.prod (maxInt 2 d))) (hP : P = (expLaw d).bind κ) (hρ : ∫⁻ D, ENNReal.ofReal (Real.exp (d * D)) ∂ρ < ⊤)
    {Z : ℝ → X → E} (hZ : ∀ R, AEMeasurable (Z R) P) {ℓ : E → ℝ} (hℓ : Continuous ℓ)
    {yin yout : X → ℝ≥0∞} (hyi : AEMeasurable yin P) (hyo : AEMeasurable yout P)
    (hle : ∀ R : ℝ, 0 < R → ∀ᵐ x ∂P, ENNReal.ofReal (R * ℓ (Z R x)) ≤ yin x + yout x)
    (hout : ∫⁻ x, yout x ^ q ∂P < ⊤)
    (hin : ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ᵐ M ∂expLaw d, ∫⁻ x, yin x ^ q ∂κ M ≤ C * ENNReal.ofReal (Real.exp (b * q * M)))
    (hconv : ∀ (g : E →ᵇ ℝ) (R : ℕ → ℝ), Tendsto R atTop atTop → ∀ᵐ m : ℝ,
      Tendsto (fun n => ∫ x, g (Z (R n) x) ∂κ (b⁻¹ * Real.log (R n) + m)) atTop (𝓝 (∫ D, ∫ s, g (V (s, D + m)) ∂ν ∂ρ)))
    (h0 : ∀ᵐ p ∂ν.prod (maxInt 2 d), ℓ (V p) ≠ 1) (hfin : (ν.prod (maxInt 2 d)) {p | 1 < ℓ (V p)} < ⊤) (g : E →ᵇ ℝ) :
    Tendsto (fun R => Real.exp (d * (b⁻¹ * Real.log R)) * ∫ x, cutg ℓ g (Z R x) ∂P) atTop
      (𝓝 ((∫⁻ D, ENNReal.ofReal (Real.exp (d * D)) ∂ρ).toReal * ∫ p, cutg ℓ g (V p) ∂ν.prod (maxInt 2 d))) := by
  have hq0 : 0 < q := pos_of_mul_pos_right (hd.trans hq) hb.le
  have hκ : AEMeasurable κ (expLaw d) := κ.measurable.aemeasurable
  have hfe : IsFiniteMeasure (expLaw d) := ⟨by
    have h1 : P univ = expLaw d univ := by rw [hP, Measure.bind_apply .univ hκ]; simp
    rw [← h1]
    exact measure_lt_top _ _⟩
  obtain ⟨C, hC, hin⟩ := hin
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ms, hR, ha, hlim⟩ := exists_sub (outer_lim hyo hb hd hq hout) hns
  refine ⟨ms, ?_⟩
  generalize hRR : (fun n => ns (ms n)) = R at hlim
  have hRn (n : ℕ) : ns (ms n) = R n := congrFun hRR n
  simp only [hRn] at hR ha ⊢
  set L : ℕ → ℝ := fun n => b⁻¹ * Real.log (R n) with hL
  have hLlim : Tendsto L atTop atTop := (Real.tendsto_log_atTop.comp hlim).const_mul_atTop (inv_pos.2 hb)
  let U : ℕ → Set X := fun n => toMeasurable P {x | ENNReal.ofReal (R n / 2) ≤ yout x}
  have hU (n : ℕ) : MeasurableSet (U n) := measurableSet_toMeasurable _ _
  let H : ℕ → ℝ → ℝ≥0∞ := fun n => (Ioi (-L n)).indicator fun m => κ (L n + m) (U n)
  have hκU (n : ℕ) : Measurable fun M => κ M (U n) := κ.measurable_coe (hU n)
  have hHm (n : ℕ) : Measurable (H n) := ((hκU n).comp (measurable_const_add (L n))).indicator measurableSet_Ioi
  have hH (n : ℕ) : ∫⁻ m, H n m ∂maxInt 2 d ≤ 2⁻¹ ^ n := by
    rw [lintegral_indicator measurableSet_Ioi, ← lintegral_shift d (L n) (hκU n), ← Measure.bind_apply (hU n) hκ, ← hP, measure_toMeasurable]
    exact ha n
  have hBm : Measurable fun m => bd b q C m + ∑' n, H n m := (measurable_bd b q C).add (Measurable.tsum hHm)
  have hB : ∫⁻ m, (bd b q C m + ∑' n, H n m) ∂maxInt 2 d ≠ ⊤ := by
    rw [lintegral_add_left (measurable_bd b q C), lintegral_tsum fun n => (hHm n).aemeasurable]
    refine (ENNReal.add_lt_top.2 ⟨bd_fin hd hq hC, (ENNReal.tsum_le_tsum hH).trans_lt ?_⟩).ne
    rw [ENNReal.tsum_geometric_two]
    exact ENNReal.ofNat_lt_top
  let F : ℕ → ℝ → ℝ := fun n => (Ioi (-L n)).indicator fun m => ∫ x, cutg ℓ g (Z (R n) x) ∂κ (L n + m)
  have hI (n : ℕ) : Integrable (fun x => cutg ℓ g (Z (R n) x)) ((κ ∘ₖ Kernel.const Unit (expLaw d)) ()) := by
    rw [← Measure.comp_eq_comp_const_apply, ← hP]
    exact int_cutg (hZ _) hℓ g
  have hF (n : ℕ) : Real.exp (d * L n) * ∫ x, cutg ℓ g (Z (R n) x) ∂P = ∫ m, F n m ∂maxInt 2 d := by
    have h1 := Kernel.integral_comp (hI n)
    rw [← Measure.comp_eq_comp_const_apply, ← hP, Kernel.const_apply] at h1
    rw [h1, integral_shift, integral_indicator measurableSet_Ioi]
  have hFm (n : ℕ) : AEStronglyMeasurable (F n) (maxInt 2 d) := by
    have h1 := (hI n).integral_comp
    rw [Kernel.const_apply] at h1
    have h2 := h1.smul_measure (c := ENNReal.ofReal (Real.exp (d * L n))) ENNReal.ofReal_ne_top
    rw [shift] at h2
    exact (aestronglyMeasurable_indicator_iff measurableSet_Ioi).2 (h2.comp_measurable (measurable_const_add (L n))).aestronglyMeasurable
  have hZm : ∀ᵐ m ∂maxInt 2 d, ∀ n, -L n < m → AEMeasurable (Z (R n)) (κ (L n + m)) :=
    ae_all_iff.2 fun n => ae_shift (hκ.ae_of_bind (hP ▸ hZ (R n))) (L n)
  have hbound (n : ℕ) : ∀ᵐ m ∂maxInt 2 d, ‖F n m‖ ≤ ‖g‖ * (bd b q C m + ∑' n, H n m).toReal := by
    have e1 := ae_shift (Measure.ae_ae_of_ae_bind hκ (hP ▸ hle (R n) (hR n))) (L n)
    have e2 := ae_shift (hκ.ae_of_bind (hP ▸ hyi)) (L n)
    filter_upwards [e1, e2, ae_shift hin (L n), hZm, ae_lt_top hBm hB] with m a1 a2 a3 a4 a5
    by_cases hm : m ∈ Ioi (-L n)
    · have hm' : -L n < m := hm
      simp only [F, indicator_of_mem hm]
      refine (norm_int_cut (a4 n hm') hℓ g).trans (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono a5.ne ?_) (norm_nonneg _))
      have b1 : κ (L n + m) {x | 1 < ℓ (Z (R n) x)} ≤ κ (L n + m) ({x | ENNReal.ofReal (R n / 2) ≤ yin x} ∪ U n) := by
        refine measure_mono_ae ((a1 hm').mono fun x hx h1 => ?_)
        exact (split_half (hR n) h1 hx).imp id fun h => subset_toMeasurable _ _ h
      refine b1.trans ((measure_union_le _ _).trans (add_le_add (inner_le (a2 hm') hb hq0 (hR n) (a3 hm')) ?_))
      refine le_trans (le_of_eq ?_) (ENNReal.le_tsum n)
      simp only [H, indicator_of_mem hm]
    · simp only [F, indicator_of_notMem hm, norm_zero]
      positivity
  have hpt : ∀ᵐ m ∂maxInt 2 d, Tendsto (fun n => F n m) atTop (𝓝 (∫ y, cutg ℓ g (V (tot (m, y))) ∂ρ.prod ν)) := by
    have c1 := ae_all_iff.2 fun k => (maxInt_ac d).ae_le (hconv (gUp hℓ g k) R hlim)
    have c2 := ae_all_iff.2 fun k => (maxInt_ac d).ae_le (hconv (gAt hℓ k) R hlim)
    filter_upwards [c1, c2, hZm, ae_meas (ρ := ρ) hV, ae_ne (ρ := ρ) h0] with m a1 a2 a3 a4 a5
    have ev : ∀ᶠ n in atTop, -L n < m := (hLlim.eventually_gt_atTop (-m)).mono fun n hn => by linarith
    have key := tendsto_cut (fun n => inferInstance) (ev.mono fun n hn => a3 n hn) a4 hℓ g
      (fun k => (a1 k).trans_eq (congrArg 𝓝 (integral_prod _ (int_bcf a4 _)).symm))
      (fun k => (a2 k).trans_eq (congrArg 𝓝 (integral_prod _ (int_bcf a4 _)).symm)) a5
    refine key.congr' (ev.mono fun n hn => ?_)
    exact (indicator_of_mem (s := Ioi (-L n)) (a := m) hn fun m => ∫ x, cutg ℓ g (Z (R n) x) ∂κ (L n + m)).symm
  rw [← int_lim hV hℓ hρ hfin g]
  refine Tendsto.congr (fun n => (hF n).symm) ?_
  exact tendsto_integral_of_dominated_convergence _ hFm ((integrable_toReal_of_lintegral_ne_top hBm.aemeasurable hB).const_mul _) hbound hpt

end MoT.S24N16
