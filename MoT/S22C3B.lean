import MoT.Pf.S24_N1a

/-!
# 22.C3b: simultaneous running minima near time one (`29-records.tex` 63-103)

The bounds for `ρ > 0` are `Pf.S24_N1.meets_le`, `meets_ge`. For `ρ ≤ 0` one has `p ≥ 2`, and the upper bound needs the
moment of order `p` of the increment after time one; all moments are finite (`Pf.S02_Dynkin.integrable_sup_pow`).
-/

set_option autoImplicit false

universe u

noncomputable section

namespace MoT.S22C3B

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real
open MoT.Lev InteractingSLE MoT.Pf.S02_C0 MoT.Pf.S02_C5 MoT.Pf.S02_C6 MoT.Pf.S24_N1

section Bounds

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ}
  {W : ℝ≥0 → Ω → ℝ × ℝ} {𝓕 : Filtration ℝ≥0 mΩ}

/-- All moments of the size of the path on `[0,1]` are finite (`Pf.S24_N1.lintegral_size_lt_top` has only the order `p ≤ 2`). -/
lemma lintegral_size_lt_top' (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (hW : IsPlanarBM σ ρ W P)
    (hWc : ∀ ω, Continuous fun t => W t ω) (p : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (size (pathC W hWc ω) ^ p) ∂P < ⊤ := by
  obtain ⟨n, hp⟩ := exists_nat_ge p
  obtain ⟨Z', 𝓖, hZ', hZf, haeZ⟩ := exists_isIncrFilt hσ hρ hW
  obtain ⟨B, hB, hB0, haeB⟩ := isPlanarBrownian_whiten hσ hρ hZ' hZf
  set S : Ω → ℝ := fun ω => ⨆ s : Iic (1 : ℝ≥0), ‖B s ω‖ with hS
  have hint : Integrable (fun ω => 2 ^ (n - 1) * ((2 * σ) ^ n * S ω ^ n + 1)) P :=
    (((MoT.Pf.S02_Dynkin.integrable_sup_pow hB hB0 1 n).const_mul _).add (integrable_const _)).const_mul _
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) hint.lintegral_lt_top
  filter_upwards [haeB, haeZ] with ω h1 h2
  refine ENNReal.ofReal_le_ofReal ?_
  have hbdd : BddAbove (range fun s : Iic (1 : ℝ≥0) => ‖B s ω‖) := by
    have : CompactSpace (Iic (1 : ℝ≥0)) := by
      have e : Iic (1 : ℝ≥0) = Icc 0 1 := by
        ext
        simp
      rw [e]
      infer_instance
    exact (isCompact_range (((hB.continuous ω).comp continuous_subtype_val).norm)).bddAbove
  have hS0 : 0 ≤ S ω := Real.iSup_nonneg fun _ => norm_nonneg _
  have hle : size (pathC W hWc ω) ≤ 2 * σ * S ω + 1 := by
    refine add_le_add ?_ le_rfl
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun u => ?_
    have hu : ‖B u ω‖ ≤ S ω := le_ciSup hbdd ⟨u.1, u.2.2⟩
    have e : W u ω = unwhiten σ ρ (B u ω) := by
      rw [h1, h2, unwhiten_whiten hσ hρ]
    change ‖W u ω‖ ≤ _
    rw [e]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (by positivity))
    have hre := Complex.abs_re_le_norm (B u ω)
    have him := Complex.abs_im_le_norm (B u ω)
    have hsin : |Real.sin (angle ρ)| ≤ 1 := Real.abs_sin_le_one _
    have hcos : |Real.cos (angle ρ)| ≤ 1 := Real.abs_cos_le_one _
    have hb : ∀ a c : ℝ, |a| ≤ ‖B u ω‖ → |c| ≤ 1 → |a * σ * c| ≤ σ * ‖B u ω‖ := by
      intro a c ha hc
      rw [abs_mul, abs_mul, abs_of_pos hσ, mul_comm σ]
      exact (mul_le_of_le_one_right (by positivity) hc).trans (mul_le_mul_of_nonneg_right ha hσ.le)
    refine max_le ?_ ?_
    · change |(B u ω).re * σ * Real.sin (angle ρ) - (B u ω).im * σ * Real.cos (angle ρ)| ≤ _
      refine (abs_sub _ _).trans ?_
      have := add_le_add (hb _ _ hre hsin) (hb _ _ him hcos)
      linarith
    · change |(B u ω).im * σ| ≤ _
      rw [abs_mul, abs_of_pos hσ]
      have := mul_le_mul_of_nonneg_right him hσ.le
      nlinarith [norm_nonneg (B u ω)]
  refine (Real.rpow_le_rpow_of_exponent_le (one_le_size _) hp).trans ?_
  rw [Real.rpow_natCast]
  have h0 : 0 ≤ size (pathC W hWc ω) := zero_le_one.trans (one_le_size _)
  refine (pow_le_pow_left₀ h0 hle n).trans ?_
  have h3 := add_pow_le (show 0 ≤ 2 * σ * S ω by positivity) zero_le_one n
  rwa [mul_pow, one_pow] at h3

/-- The upper bound for every correlation; the proof of `Pf.S24_N1.meets_le` with the moment of order `p` of any size. -/
lemma meets_le' (hσ : 0 < σ) (hρ' : -1 < ρ ∧ ρ < 1) (hW : IsPlanarBM σ ρ W P) (hW𝓕 : IsIncrFilt 𝓕 W P)
    (hWc : ∀ ω, Continuous fun t => W t ω) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ≥0, 0 < ε →
      P.real (pathC W hWc ⁻¹' meets 1 (1 + ε)) ≤ C * (ε : ℝ) ^ (expo ρ / 2) := by
  have hWm : ∀ t, Measurable (W t) := fun t => (hW𝓕.adapted t).mono (𝓕.le t) le_rfl
  have hWC : Measurable (pathC W hWc) := measurable_pathC _ hWm
  obtain ⟨K, hK0, hK⟩ := low_le.{u} hσ hρ'
  set I : ℝ≥0∞ := ∫⁻ y, ENNReal.ofReal (size y ^ expo ρ) ∂(P.map (pathC W hWc)) with hI
  have hIfin : I < ⊤ := by
    rw [hI, lintegral_map (continuous_size.measurable.pow_const _).ennreal_ofReal hWC]
    exact lintegral_size_lt_top' hσ hρ' hW hWc _
  refine ⟨K * I.toReal, mul_nonneg hK0 ENNReal.toReal_nonneg, fun ε hε => ?_⟩
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  have hsq : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε'
  obtain ⟨hm, hind, hlaw⟩ := after_law hσ hρ' hW hW𝓕 hWc 1 hε.ne'
  set V := stopC W hWc 1 with hV
  set Y := pathC (after W 1 ε) (continuous_after hWc 1 ε) with hY
  have hVm : Measurable V := (measurable_stopC hW𝓕 hWc 1).mono (𝓕.le 1) le_rfl
  set S : Set (C(ℝ≥0, ℝ × ℝ) × C(ℝ≥0, ℝ × ℝ)) := {q | q.1 ∈ low 1 (Real.sqrt ε * size q.2)} with hSdef
  have hS : MeasurableSet S := by
    have e : S = ⋂ s ∈ Iic (1 : ℝ≥0), {q | (q.1 1).1 - (q.1 s).1 ≤ Real.sqrt ε * size q.2} ∩
        {q | (q.1 1).2 - (q.1 s).2 ≤ Real.sqrt ε * size q.2} := by
      ext q
      simp only [hSdef, low, mem_iInter, mem_inter_iff, mem_ofPred_eq, mem_Iic]
    rw [e]
    refine (isClosed_biInter fun s _ => ?_).measurableSet
    have h : ∀ r : ℝ≥0, Continuous fun q : C(ℝ≥0, ℝ × ℝ) × C(ℝ≥0, ℝ × ℝ) => q.1 r := fun r =>
      (continuous_eval_const r).comp continuous_fst
    have hr : Continuous fun q : C(ℝ≥0, ℝ × ℝ) × C(ℝ≥0, ℝ × ℝ) => Real.sqrt ε * size q.2 :=
      continuous_const.mul (continuous_size.comp continuous_snd)
    exact (isClosed_le ((h 1).fst.sub (h s).fst) hr).inter (isClosed_le ((h 1).snd.sub (h s).snd) hr)
  have hsub : pathC W hWc ⁻¹' meets 1 (1 + ε) ⊆ (fun ω => (V ω, Y ω)) ⁻¹' S := by
    rintro ω ⟨t, ht, ht1, ht2⟩
    refine (stopC_low hWc 1 _ ω).2 fun s hs => ?_
    change (W 1 ω).1 - (W s ω).1 ≤ _ ∧ (W 1 ω).2 - (W s ω).2 ≤ _
    set u : ℝ≥0 := (t - 1) / ε with hu
    have hu1 : u ≤ 1 := by
      rw [hu, div_le_one hε]
      exact tsub_le_iff_left.2 ht2
    have htu : 1 + ε * u = t := by rw [hu, mul_div_cancel₀ _ hε.ne', add_tsub_cancel_of_le ht1]
    have hY' : W t ω - W 1 ω = Real.sqrt ε • Y ω u := by
      change _ = Real.sqrt ε • ((Real.sqrt ε)⁻¹ • (W (1 + ε * u) ω - W 1 ω))
      rw [smul_inv_smul₀ hsq.ne', htu]
    have hn := (norm_le_size (Y ω) hu1)
    have hb1 : -size (Y ω) ≤ (Y ω u).1 := (abs_le.1 ((norm_fst_le (Y ω u)).trans hn)).1
    have hb2 : -size (Y ω) ≤ (Y ω u).2 := (abs_le.1 ((norm_snd_le (Y ω u)).trans hn)).1
    have h1 := congrArg Prod.fst hY'
    have h2 := congrArg Prod.snd hY'
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
    have h3 : (W t ω).1 ≤ (W s ω).1 ∧ (W t ω).2 ≤ (W s ω).2 := ht s (hs.trans ht1)
    have h4 := mul_le_mul_of_nonneg_left hb1 hsq.le
    have h5 := mul_le_mul_of_nonneg_left hb2 hsq.le
    rw [mul_neg] at h4 h5
    exact ⟨by linarith [h3.1], by linarith [h3.2]⟩
  have hprod : P.map (fun ω => (V ω, Y ω)) = (P.map V).prod (P.map (pathC W hWc)) := by
    have h : IndepFun V Y P :=
      (IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_left hind (measurable_stopC hW𝓕 hWc 1).comap_le)
    rw [(indepFun_iff_map_prod_eq_prod_map_map hVm.aemeasurable hm.aemeasurable).1 h, hlaw]
  have hbound : P (pathC W hWc ⁻¹' meets 1 (1 + ε)) ≤ ENNReal.ofReal (K * (ε : ℝ) ^ (expo ρ / 2)) * I := by
    refine (measure_mono hsub).trans ?_
    rw [← Measure.map_apply (hVm.prodMk hm) hS, hprod, Measure.prod_apply_symm hS, hI,
      ← lintegral_const_mul _ (continuous_size.measurable.pow_const _).ennreal_ofReal]
    refine lintegral_mono fun y => ?_
    have hx : 0 < Real.sqrt ε * size y := mul_pos hsq (zero_lt_one.trans_le (one_le_size y))
    have e : (fun v => (v, y)) ⁻¹' S = low 1 (Real.sqrt ε * size y) := rfl
    have e2 : V ⁻¹' low 1 (Real.sqrt ε * size y) = pathC W hWc ⁻¹' low 1 (Real.sqrt ε * size y) := by
      ext ω
      exact stopC_low hWc 1 _ ω
    rw [e, Measure.map_apply hVm (isClosed_low _ _).measurableSet, e2]
    refine (hK Ω mΩ P W hW hWc _ hx).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.mul_rpow hsq.le (zero_le_one.trans (one_le_size y)), Real.sqrt_eq_rpow, ← Real.rpow_mul hε'.le,
      mul_assoc]
    congr 3
    ring
  rw [Measure.real]
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hIfin.ne) hbound).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  ring

end Bounds

/-- **22.C3 (b).** A simultaneous running minimum lies in `[1,1+ε]` with probability at most `C ε^{p/2}`, for every correlation; and for
`ρ > 0` (that is `θ > π/2`) with probability at least `c ε^{p/2}`. Text 29-records 78-100. This is `S22C3B.records`. -/
theorem records {σ ρ : ℝ} (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (Z : ℝ≥0 → Ω → ℝ × ℝ)
    (hZ : IsPlanarBM σ ρ Z P) :
    (∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ≥0, 0 < ε → ε ≤ 1 → P.real {ω | (simMin (path Z ω) ∩ Icc 1 (1 + ε)).Nonempty} ≤ C * (ε : ℝ) ^ (expo ρ / 2)) ∧
    (0 < ρ → ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ≥0, 0 < ε → ε ≤ 1 →
      c * (ε : ℝ) ^ (expo ρ / 2) ≤ P.real {ω | (simMin (path Z ω) ∩ Icc 1 (1 + ε)).Nonempty}) := by
  have : IsProbabilityMeasure P := hZ.gauss.isProbabilityMeasure
  obtain ⟨Z', 𝓖, hZ', hZf, haeZ⟩ := exists_isIncrFilt hσ hρ hZ
  obtain ⟨W, hW, hW𝓕, hWc, hae⟩ := exists_good_version hZ' hZf
  have hev : ∀ ε : ℝ≥0, P.real {ω | (simMin (path Z ω) ∩ Icc 1 (1 + ε)).Nonempty} = P.real (pathC W hWc ⁻¹' meets 1 (1 + ε)) := by
    intro ε
    refine measureReal_congr ?_
    filter_upwards [haeZ, hae] with ω h1 h2
    have e : path Z ω = path W ω := (funext fun t => (h1 t).symm).trans h2
    change (simMin (path Z ω) ∩ Icc 1 (1 + ε)).Nonempty = (simMin (path W ω) ∩ Icc 1 (1 + ε)).Nonempty
    rw [e]
  simp only [hev]
  refine ⟨?_, fun h0 => ?_⟩
  · obtain ⟨C, hC, h⟩ := meets_le' hσ hρ hW hW𝓕 hWc
    exact ⟨C + 1, by linarith, fun ε hε _ => (h ε hε).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg ε.coe_nonneg _))⟩
  · obtain ⟨c, ε₀, hc, hε₀, h⟩ := meets_ge hσ ⟨h0, hρ.2⟩ hW hW𝓕 hWc
    have hp : 0 ≤ expo ρ / 2 := (div_pos (div_pos Real.pi_pos (angle_mem hρ).1) two_pos).le
    -- the constant for `ε ≤ 1`: compare with `ε m`, `m = min ε₀ 1`
    set m : ℝ≥0 := (min ε₀ 1).toNNReal with hm
    have hm' : (m : ℝ) = min ε₀ 1 := Real.coe_toNNReal _ (le_min hε₀.le zero_le_one)
    have hm0 : 0 < m := Real.toNNReal_pos.2 (lt_min hε₀ one_pos)
    have hm1 : m ≤ 1 := by
      rw [← NNReal.coe_le_coe, hm']
      exact min_le_right _ _
    refine ⟨c * (m : ℝ) ^ (expo ρ / 2), mul_pos hc (Real.rpow_pos_of_pos hm0 _), fun ε hε hε1 => ?_⟩
    have h1 := h (m * ε) (mul_pos hm0 hε) (by
      rw [NNReal.coe_mul]
      exact (mul_le_of_le_one_right m.coe_nonneg hε1).trans (hm'.le.trans (min_le_left _ _)))
    rw [NNReal.coe_mul, Real.mul_rpow m.coe_nonneg ε.coe_nonneg, ← mul_assoc] at h1
    refine h1.trans (measureReal_mono ?_)
    rintro ω ⟨t, ht, ht1, ht2⟩
    exact ⟨t, ht, ht1, ht2.trans (add_le_add le_rfl (mul_le_of_le_one_left zero_le hm1))⟩

end MoT.S22C3B
