import MoT.S02C9I

/-!
# 2.C9, part J: `Z^b(T_v) = Phi c p (axM b) v` almost surely
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev MoT.Sec2 MoT.Pf.S02_C0 MoT.Pf.S27_F1
open scoped NNReal ENNReal

namespace MoT.S02C9

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ β : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ}
  {𝓕 : Filtration ℝ≥0 mΩ} {ℓ : ℝ≥0 → Ω → ℝ≥0} {n : Measure Mk}

/-- The bound of the first moment of the centred integral of `dif` tends to zero. -/
lemma tendsto_bound [SigmaFinite n] (h : Sett σ ρ β Z 𝓕 ℓ n P) (b : Bool) (v : ℝ≥0) :
    Tendsto (fun m => ∫⁻ x in univ ×ˢ {q : Mk | supN q ≤ 1}, ‖dif b v (ud m) x‖ₑ ^ 2 ∂leb.prod n) atTop (𝓝 0) ∧
      Tendsto (fun m => ∫⁻ x in (univ ×ˢ {q : Mk | supN q ≤ 1})ᶜ, ‖dif b v (ud m) x‖ₑ ∂leb.prod n) atTop (𝓝 0) ∧
      ∀ m, ∫⁻ x in univ ×ˢ {q : Mk | supN q ≤ 1}, ‖dif b v (ud m) x‖ₑ ^ 2 ∂leb.prod n ≠ ⊤ := by
  have hC : MeasurableSet ((univ : Set ℝ≥0) ×ˢ {q : Mk | supN q ≤ 1}) :=
    MeasurableSet.univ.prod (measurableSet_le measurable_supN measurable_const)
  set B : ℝ≥0 × Mk → ℝ≥0∞ := (Iic v ×ˢ (univ : Set Mk)).indicator fun x => 9 * min (supN x.2 ^ 2) (supN x.2) with hB
  have hBi : ∫⁻ x, B x ∂leb.prod n < ⊤ := by
    refine lint_window v (f := fun q => 9 * min (supN q ^ 2) (supN q)) (measurable_mom.const_mul 9) ?_
    rw [lintegral_const_mul _ measurable_mom]
    exact ENNReal.mul_lt_top (by simp) h.moment
  have hbase : ∀ m x, ‖dif b v (ud m) x‖ₑ ≤ (Iic v ×ˢ (univ : Set Mk)).indicator (fun x => 3 * supN x.2) x :=
    fun m x => dif_le b v (ud m) x
  have hB1 : ∀ m, ∀ᵐ x ∂(leb.prod n).restrict (univ ×ˢ {q : Mk | supN q ≤ 1}), ‖dif b v (ud m) x‖ₑ ^ 2 ≤ B x := fun m => by
    refine (ae_restrict_iff' hC).2 (Eventually.of_forall fun x hx => ?_)
    refine (pow_le_pow_left' (hbase m x) 2).trans ?_
    by_cases hv : x ∈ Iic v ×ˢ (univ : Set Mk)
    · rw [hB, indicator_of_mem hv, indicator_of_mem hv, mul_pow, min_eq_left]
      · norm_num
      · rw [sq]; exact mul_le_of_le_one_left' hx.2
    · rw [hB, indicator_of_notMem hv, indicator_of_notMem hv]; simp
  have hB2 := (lintegral_mono' (μ := (leb.prod n).restrict (univ ×ˢ {q : Mk | supN q ≤ 1})) Measure.restrict_le_self
    (le_refl B)).trans_lt hBi
  refine ⟨?_, ?_, fun m => ((lintegral_mono_ae (hB1 m)).trans_lt hB2).ne⟩
  · have := tendsto_lintegral_of_dominated_convergence (μ := (leb.prod n).restrict (univ ×ˢ {q : Mk | supN q ≤ 1}))
      (F := fun m x => ‖dif b v (ud m) x‖ₑ ^ 2) (f := fun _ => 0) B (fun m => (measurable_dif b v _).enorm.pow_const 2) hB1 hB2.ne ?_
    · simpa using this
    · refine ae_restrict_of_ae ((ae_good_prod h).mono fun x hx => ?_)
      simpa using (ENNReal.Tendsto.pow (n := 2) (dif_tendsto b v hx))
  · have := tendsto_lintegral_of_dominated_convergence (μ := (leb.prod n).restrict (univ ×ˢ {q : Mk | supN q ≤ 1})ᶜ)
      (F := fun m x => ‖dif b v (ud m) x‖ₑ) (f := fun _ => 0) B (fun m => (measurable_dif b v _).enorm) (fun m => ?_)
      ((lintegral_mono' Measure.restrict_le_self le_rfl).trans_lt hBi).ne ?_
    · simpa using this
    · refine (ae_restrict_iff' hC.compl).2 (Eventually.of_forall fun x hx => ?_)
      refine (hbase m x).trans ?_
      have hx1 : 1 ≤ supN x.2 := not_lt.1 fun hlt => hx ⟨mem_univ _, le_of_lt hlt⟩
      by_cases hv : x ∈ Iic v ×ˢ (univ : Set Mk)
      · rw [hB, indicator_of_mem hv, indicator_of_mem hv, min_eq_right (by simpa using pow_le_pow_right₀ hx1 one_le_two)]
        gcongr; norm_num
      · rw [hB, indicator_of_notMem hv, indicator_of_notMem hv]
    · exact ae_restrict_of_ae ((ae_good_prod h).mono fun x hx => dif_tendsto b v hx)

lemma far_lt_top (h : Sett σ ρ β Z 𝓕 ℓ n P) (b : Bool) {δ : ℝ≥0} (hδ : 0 < δ) : n {q : Mk | (δ : ℝ) < cr b (endp q)} < ⊤ := by
  have h1 := tail_supN h.hG (NNReal.coe_pos.2 hδ)
  refine lt_of_le_of_lt (measure_mono fun q hq => ?_) (h1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h.big))
  refine lt_of_lt_of_le ?_ ((enorm_cr_le b _).trans (le_supN q q.2))
  exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg δ.coe_nonneg).2 hq).trans_le (Real.ofReal_le_enorm _)

variable {c : ℝ}

lemma mean_bigf [SigmaFinite n] (h : Sett σ ρ β Z 𝓕 ℓ n P) (hc0 : 0 < c) (b : Bool)
    (hc : (n.restrict (Ax b)).map (fun q => cr b (endp q)) = PiSt c (expo ρ)) (v : ℝ≥0) (m : ℕ) :
    Integrable (bigf b v (ud m)) (leb.prod n) ∧ ∫ x, bigf b v (ud m) x ∂leb.prod n = v * mm c (expo ρ) m := by
  have hax := (ae_good_prod h).mono fun x hx => hx.2.2
  have h1 : ∫⁻ x in Iic v ×ˢ Ioi ((ud m : ℝ≥0) : ℝ), ENNReal.ofReal x.2 ∂axM b (leb.prod n) = v * ENNReal.ofReal (mm c (expo ρ) m) := by
    rw [axM_intensity b hc, coe_ud, mean_tail hc0 h.hp _ (un_pos m), leb_Iic]; rfl
  refine ⟨⟨(measurable_bigf b v _).aestronglyMeasurable, ?_⟩, ?_⟩
  · have h2 : ∀ x, ‖bigf b v (ud m) x‖ₑ = ENNReal.ofReal (bigf b v (ud m) x) := fun x =>
      Real.enorm_of_nonneg (bigf_nonneg b v _ x)
    rw [HasFiniteIntegral, lintegral_congr h2, lint_bigf b v _ hax, h1]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top
  · have h3 : 0 ≤ mm c (expo ρ) m := by
      have := cStable_pos h.hp
      have := un_pos m
      have := h.hp.1
      exact div_nonneg (by positivity) (by linarith)
    rw [integral_bigf b v _ hax, h1, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal h3]

/-- **The sums over the gaps and the compensated sums of the jumps are close in the first moment.** -/
theorem close [SigmaFinite n] (h : Sett σ ρ β Z 𝓕 ℓ n P) (hc0 : 0 < c) (b : Bool)
    (hc : (n.restrict (Ax b)).map (fun q => cr b (endp q)) = PiSt c (expo ρ)) (v : ℝ≥0) :
    Tendsto (fun m => ∫⁻ ω, ‖∫ x, agef b v (ud m) x ∂pts (path Z ω) (path ℓ ω) -
      Sn c (expo ρ) (axM b (pts (path Z ω) (path ℓ ω))) m v‖ₑ ∂P) atTop (𝓝 0) := by
  have hae := h.aem.ae_eq_mk
  set N := h.aem.mk (fun ω => pts (path Z ω) (path ℓ ω)) with hN
  have hNm : Measurable N := h.aem.measurable_mk
  have hNp : IsPoisson N (leb.prod n) P := MoT.POIA.isPoisson_of_identDistrib h.hn (IdentDistrib.of_ae_eq h.aem hae)
  obtain ⟨b1, b2, b3⟩ := tendsto_bound h b v
  have hlim : Tendsto (fun m => 2 * (∫⁻ x in univ ×ˢ {q : Mk | supN q ≤ 1}, ‖dif b v (ud m) x‖ₑ ^ 2 ∂leb.prod n) ^ (1 / 2 : ℝ) +
      2 * ∫⁻ x in (univ ×ˢ {q : Mk | supN q ≤ 1})ᶜ, ‖dif b v (ud m) x‖ₑ ∂leb.prod n) atTop (𝓝 0) := by
    have c1 := ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp b1
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at c1
    have c2 := (ENNReal.Tendsto.const_mul (a := 2) c1 (Or.inr (by simp))).add (ENNReal.Tendsto.const_mul (a := 2) b2 (Or.inr (by simp)))
    simpa using c2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim (Eventually.of_forall fun _ => zero_le)
    ((eventually_ge_atTop 0).mono fun m _ => ?_)
  have hu := ud_pos m
  obtain ⟨g1, g2⟩ := mean_bigf h hc0 b hc v m
  have g3 := integrable_agef h hu v b
  have hfin : (leb.prod n) (Iic v ×ˢ ({q : Mk | ud m < q.2} ∪ {q : Mk | ((ud m : ℝ≥0) : ℝ) < cr b (endp q)})) ≠ ⊤ := by
    rw [Measure.prod_prod, leb_Iic]
    exact (ENNReal.mul_lt_top ENNReal.coe_lt_top ((measure_union_le _ _).trans_lt
      (ENNReal.add_lt_top.2 ⟨h.long _ hu, far_lt_top h b hu⟩))).ne
  have h0 : ∀ x ∉ Iic v ×ˢ ({q : Mk | ud m < q.2} ∪ {q : Mk | ((ud m : ℝ≥0) : ℝ) < cr b (endp q)}), dif b v (ud m) x = 0 := by
    intro x hx
    rw [dif, agef, bigf, indicator_of_notMem (fun hh => hx ⟨hh.1, Or.inl hh.2⟩), indicator_of_notMem (fun hh => hx ⟨hh.1, Or.inr hh.2⟩),
      sub_zero]
  have key := centred_le hNp hNm (measurable_dif b v (ud m)) (g3.sub g1)
    (MeasurableSet.univ.prod (measurableSet_le measurable_supN measurable_const))
    (measurableSet_Iic.prod ((measurableSet_long _).union (measurableSet_far b _))) hfin h0 (b3 m)
  refine le_trans (lintegral_mono_ae ?_) key
  filter_upwards [hae, ae_integrable h.hn h.aem (measurable_agef b v (ud m)) g3,
    ae_integrable h.hn h.aem (measurable_bigf b v (ud m)) g1, pts_axes h] with ω a1 a2 a3 a4
  have e1 : ∫ x, dif b v (ud m) x ∂leb.prod n = -(v * mm c (expo ρ) m) := by
    simp only [dif]
    rw [integral_sub g3 g1, g2, integral_agef, mean_age h hu b, mul_zero, zero_sub]
  rw [← a1, e1]
  simp only [dif]
  rw [integral_sub a2 a3, integral_bigf b v _ a4, coe_ud, Sn]
  refine le_of_eq (congrArg _ ?_)
  ring

/-- **Each coordinate at a fixed label.** -/
theorem coord_eq [SigmaFinite n] (h : Sett σ ρ β Z 𝓕 ℓ n P) (hc0 : 0 < c) (b : Bool)
    (hc : (n.restrict (Ax b)).map (fun q => cr b (endp q)) = PiSt c (expo ρ)) (v : ℝ≥0) :
    ∀ᵐ ω ∂P, cr b (Z (invR (path ℓ ω) v) ω) = Phi c (expo ρ) (axM b (pts (path Z ω) (path ℓ ω))) v := by
  set f : ℕ → Ω → ℝ := fun m ω => ∫ x, agef b v (ud m) x ∂pts (path Z ω) (path ℓ ω)
  set s : ℕ → Ω → ℝ := fun m ω => Sn c (expo ρ) (axM b (pts (path Z ω) (path ℓ ω))) m v
  have hfm : ∀ m, AEMeasurable (f m) P := fun m =>
    aemeasurable_integral h.hn h.aem (measurable_agef b v _) (integrable_agef h (ud_pos m) v b)
  have hsm : ∀ m, AEMeasurable (s m) P := fun m =>
    (measurable_Sn c (expo ρ) m v).comp_aemeasurable ((measurable_axM b).comp_aemeasurable h.aem)
  have h1 : TendstoInMeasure P f atTop fun ω => cr b (Z (invR (path ℓ ω) v) ω) := by
    refine tendstoInMeasure_iff_norm.2 fun ε hε => ?_
    refine (full_tendsto h v b hε).congr fun m => ?_
    simp only [Real.norm_eq_abs, abs_sub_comm, f]
  have h2 : TendstoInMeasure P (fun m ω => f m ω - s m ω) atTop fun _ => 0 := by
    refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero (fun m => ((hfm m).sub (hsm m)).aestronglyMeasurable)
      aestronglyMeasurable_const ?_
    refine (close h hc0 b hc v).congr fun m => ?_
    rw [eLpNorm_one_eq_lintegral_enorm]
    refine lintegral_congr fun ω => ?_
    simp [f, s]
  obtain ⟨k, hk, h3⟩ := h1.exists_seq_tendsto_ae
  have h4 : TendstoInMeasure P (fun m ω => f (k m) ω - s (k m) ω) atTop fun _ => 0 := fun ε hε => (h2 ε hε).comp hk.tendsto_atTop
  obtain ⟨k', hk', h5⟩ := h4.exists_seq_tendsto_ae
  have h6 : ∀ᵐ ω ∂P, Tendsto (fun m => s m ω) atTop (𝓝 (Phi c (expo ρ) (axM b (pts (path Z ω) (path ℓ ω))) v)) := by
    have hNm : Measurable fun ω => axM b (h.aem.mk _ ω) := (measurable_axM b).comp h.aem.measurable_mk
    have hNp : IsPoisson (fun ω => axM b (h.aem.mk _ ω)) (IntSt c (expo ρ)) P := by
      have q1 : IsPoisson (h.aem.mk _) (leb.prod n) P :=
        MoT.POIA.isPoisson_of_identDistrib h.hn (IdentDistrib.of_ae_eq h.aem h.aem.ae_eq_mk)
      have q2 := MoT.POIA.isPoisson_map (MoT.POIA.isPoisson_restrict q1 (MeasurableSet.univ.prod (measurableSet_Ax b))) (measurable_jp b)
      rwa [show ((leb.prod n).restrict (univ ×ˢ Ax b)).map (jp b) = IntSt c (expo ρ) from axM_intensity b hc] at q2
    filter_upwards [ae_uniform hNp hNm hc0 h.hp, h.aem.ae_eq_mk] with ω a1 a2
    have := (a1 v).tendsto_at (mem_Iic.2 le_rfl)
    rw [← a2] at this
    exact this
  filter_upwards [h3, h5, h6] with ω a1 a2 a3
  have b1 := (a1.comp hk'.tendsto_atTop).sub a2
  simp only [Function.comp_apply, sub_sub_cancel, sub_zero] at b1
  exact tendsto_nhds_unique b1 (a3.comp (hk.comp hk').tendsto_atTop)

end MoT.S02C9
