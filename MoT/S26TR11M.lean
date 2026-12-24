import MoT.S26TR11J
import MoT.S33P1D

/-!
# 26.Tr11, part M: from the length off the mark to the length on the whole line

`event_univ`: if the averaged approximants have little mass near `0`, uniformly in the scale, the length on `ℝ ∖ {0}` is the length on `ℝ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S26TR11

open MoT.Anc MoT.S03F1 MoT.S03A1B MoT.S04L6
open MoT.S10 hiding apx

variable {γ : ℝ}

/-- The mass of the averaged approximant. -/
theorem seq_mass (γ : ℝ) (h : HField) (j : ℕ) {A : Set ℝ} (hA : MeasurableSet A) :
    edgeSeq γ h j A = ((2 : ℝ≥0∞) ^ j)⁻¹ * ∫⁻ s in Ioc ((2 : ℝ) ^ j) (2 * 2 ^ j), apx γ s A h := by
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  have hc := continuous_lenDens γ h
  have hm : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (lenDens γ h p.2 p.1) := (hc.comp continuous_swap).measurable.ennreal_ofReal
  unfold edgeSeq edgeApp apx
  have hsw : ∫⁻ s in Ioc ((2 : ℝ) ^ j) (2 * 2 ^ j), ∫⁻ t in A, ENNReal.ofReal (lenDens γ h s t) =
      ∫⁻ t in A, ∫⁻ s in Ioc ((2 : ℝ) ^ j) (2 * 2 ^ j), ENNReal.ofReal (lenDens γ h s t) :=
    lintegral_lintegral_swap (f := fun s t => ENNReal.ofReal (lenDens γ h s t)) hc.measurable.ennreal_ofReal.aemeasurable
  rw [withDensity_apply _ hA, hsw, ← lintegral_const_mul _ (hm.lintegral_prod_right')]
  refine lintegral_congr fun x => ?_
  have hi : IntegrableOn (fun s => lenDens γ h s x) (Ioc ((2 : ℝ) ^ j) (2 * 2 ^ j)) :=
    ((hc.comp (continuous_id.prodMk continuous_const)).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  simp only [edgeDens_half, Nat.cast_pow, Nat.cast_ofNat]
  rw [intervalIntegral.integral_of_le (by linarith), ENNReal.ofReal_mul (inv_pos.2 h2).le,
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun s => (lenDens_pos _ _ _ _).le), ENNReal.ofReal_inv_of_pos h2, ENNReal.ofReal_pow zero_le_two]
  norm_num

/-- Little mass near `0`, uniformly in the scales. -/
def Thin0 (γ : ℝ) (h : HField) : Prop := ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
  ∫⁻ s in Icc T₀ T, apx γ s (Ioo (-δ) δ) h ≤ ENNReal.ofReal (ε * T)

theorem lf_seq (γ : ℝ) (h : HField) (j : ℕ) : IsLocallyFiniteMeasure (edgeSeq γ h j) := by
  unfold edgeSeq edgeApp
  simp only [edgeDens_half]
  exact IsLocallyFiniteMeasure.withDensity_ofReal (lD_cont γ h (2 ^ j))

theorem event_univ {h : HField} (H : EdgeEvent γ {0}ᶜ h) (hfin : qLen γ h univ < ⊤) (hT : Thin0 γ h) : EdgeEvent γ univ h ∧ For.rootLen γ h = qLen γ h := by
  set ν := qLen γ h with hν
  have e0 : edgeLen γ {0}ᶜ h = ν := edgeLen_half γ _ h
  have : IsFiniteMeasure ν := ⟨hfin⟩
  have hν0 : ν {0} = 0 := by rw [← e0]; simpa using H.lim.1
  -- small neighbourhoods
  have hsmall : ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∃ T₀ : ℝ, ν (Ioo (-δ) δ) ≤ ENNReal.ofReal ε ∧ ∀ T ≥ T₀,
      ∫⁻ s in Icc T₀ T, apx γ s (Ioo (-δ) δ) h ≤ ENNReal.ofReal (ε * T) := fun ε hε => by
    obtain ⟨δ, hδ, T₀, h1⟩ := hT ε hε
    have h2 : Tendsto (fun n : ℕ => ν (Ioo (-(1 / ((n : ℝ) + 1))) (1 / ((n : ℝ) + 1)))) atTop (𝓝 (ν (⋂ n : ℕ, Ioo (-(1 / ((n : ℝ) + 1))) (1 / ((n : ℝ) + 1))))) :=
      tendsto_measure_iInter_atTop (fun n => measurableSet_Ioo.nullMeasurableSet) (fun m n hmn => by
        have := one_div_le_one_div_of_le (show (0 : ℝ) < m + 1 by positivity) (show (m : ℝ) + 1 ≤ n + 1 by exact_mod_cast Nat.succ_le_succ hmn)
        exact Ioo_subset_Ioo (by linarith) this) ⟨0, measure_ne_top _ _⟩
    have h3 : (⋂ n : ℕ, Ioo (-(1 / ((n : ℝ) + 1))) (1 / ((n : ℝ) + 1))) = {0} := by
      ext x
      simp only [mem_iInter, mem_singleton_iff]
      constructor
      · intro hx
        by_contra h0
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.2 h0)
        exact absurd (abs_lt.2 (hx n)) (not_lt.2 hn.le)
      · rintro rfl n
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        exact ⟨by linarith, this⟩
    rw [h3, hν0] at h2
    obtain ⟨n, hn, hn'⟩ := ((h2.eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 hε))).and (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ))).exists
    have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    refine ⟨1 / ((n : ℝ) + 1), hp, T₀, hn, fun T hT' => (lintegral_mono fun s => lintegral_mono_set ?_).trans (h1 T hT')⟩
    exact Ioo_subset_Ioo (by linarith) hn'.le
  have hpow : Tendsto (fun j : ℕ => (2 : ℝ) ^ j) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have hseq : ∀ {ε δ T₀ : ℝ}, (∀ T ≥ T₀, ∫⁻ s in Icc T₀ T, apx γ s (Ioo (-δ) δ) h ≤ ENNReal.ofReal (ε * T)) → 0 < ε →
      ∀ᶠ j in atTop, edgeSeq γ h j (Ioo (-δ) δ) ≤ ENNReal.ofReal (2 * ε) := fun {ε δ T₀} h1 hε => by
    filter_upwards [hpow.eventually_ge_atTop T₀] with j hj
    have hp : (0 : ℝ) < 2 ^ j := by positivity
    have e2 : ((2 : ℝ≥0∞) ^ j)⁻¹ = ENNReal.ofReal ((2 ^ j)⁻¹) := by rw [ENNReal.ofReal_inv_of_pos hp, ENNReal.ofReal_pow zero_le_two]; norm_num
    rw [seq_mass γ h j measurableSet_Ioo, e2]
    refine (mul_le_mul' le_rfl ((lintegral_mono_set (t := Icc T₀ (2 * 2 ^ j)) fun s hs => ⟨hj.trans hs.1.le, hs.2⟩).trans (h1 (2 * 2 ^ j) (by linarith)))).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (inv_pos.2 hp).le]
    congr 1; field_simp
  have hlim : QuantumZipper.IsVagueLimitOnR univ (edgeSeq γ h) ν := by
    refine ⟨by simp, fun K _ _ => measure_lt_top _ _, fun f hf hfc _ => ?_⟩
    obtain ⟨M, hM⟩ := hf.bounded_above_of_compact_support hfc
    have M0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
    refine Metric.tendsto_atTop'.2 fun ε hε => ?_
    set ε' := ε / (4 * (M + 1)) with hε'
    have he : 0 < ε' := by positivity
    obtain ⟨δ, hδ, T₀, a1, a2⟩ := hsmall ε' he
    obtain ⟨χ, c1, c2, c3, c4⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen (isCompact_Icc (a := -(δ / 2)) (b := δ / 2)) (isOpen_Ioo (a := -δ) (b := δ))
      (Icc_subset_Ioo (by linarith) (by linarith))
    have hχ0 : ∀ x ∉ Ioo (-δ) δ, χ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (c3 h)
    set g : ℝ → ℝ := fun x => f x * (1 - χ x) with hg
    have hgc : Continuous g := hf.mul (continuous_const.sub χ.continuous)
    have hgs : HasCompactSupport g := hfc.mul_right
    have hg0 : tsupport g ⊆ {0}ᶜ := by
      have : tsupport g ⊆ (Ioo (-(δ / 2)) (δ / 2))ᶜ := closure_minimal (fun x hx h' => hx (by
        rw [hg]; simp only
        rw [c1 (Ioo_subset_Icc_self h')]; simp)) isOpen_Ioo.isClosed_compl
      exact fun x hx h0 => this hx (by rw [mem_singleton_iff.1 h0]; exact ⟨by linarith, by linarith⟩)
    have h1 := H.lim.2.2 g hgc hgs hg0
    rw [e0] at h1
    -- the part near zero
    have hnear : ∀ (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] {r : ℝ}, 0 ≤ r → μ (Ioo (-δ) δ) ≤ ENNReal.ofReal r → |∫ x, f x ∂μ - ∫ x, g x ∂μ| ≤ M * r := fun μ _ r hr hμ => by
      have i1 : Integrable f μ := hf.integrable_of_hasCompactSupport hfc
      have i2 : Integrable g μ := hgc.integrable_of_hasCompactSupport hgs
      rw [← integral_sub i1 i2]
      have e1 : ∫ x, (f x - g x) ∂μ = ∫ x in Ioo (-δ) δ, (f x - g x) ∂μ := (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [hg]; simp only [hχ0 x hx]; ring).symm
      rw [e1, ← Real.norm_eq_abs]
      refine (norm_setIntegral_le_of_norm_le_const (C := M) (hμ.trans_lt ENNReal.ofReal_lt_top) fun x _ => ?_).trans ?_
      · have e : f x - g x = f x * χ x := by rw [hg]; ring
        rw [e, norm_mul]
        refine (mul_le_mul (hM x) (?_ : ‖χ x‖ ≤ 1) (norm_nonneg _) M0).trans (mul_one M).le
        rw [Real.norm_of_nonneg (c4 x).1]; exact (c4 x).2
      · refine mul_le_mul_of_nonneg_left ?_ M0
        exact ENNReal.toReal_le_of_le_ofReal hr hμ
    have hM1 : M * ε' ≤ ε / 4 := by
      rw [hε', mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((hseq a2 he).and (Metric.tendsto_nhds.1 h1 (ε / 8) (by positivity)))
    refine ⟨N, fun j hj => ?_⟩
    obtain ⟨b1, b2⟩ := hN j hj.le
    have := lf_seq γ h j
    have k1 := hnear (edgeSeq γ h j) (by positivity) b1
    have k2 := hnear ν he.le a1
    rw [Real.dist_eq] at b2 ⊢
    have e : (∫ x, f x ∂edgeSeq γ h j) - ∫ x, f x ∂ν = ((∫ x, f x ∂edgeSeq γ h j) - ∫ x, g x ∂edgeSeq γ h j) + ((∫ x, g x ∂edgeSeq γ h j) - ∫ x, g x ∂ν) -
      ((∫ x, f x ∂ν) - ∫ x, g x ∂ν) := by ring
    rw [e]
    refine (abs_sub _ _).trans_lt ((add_le_add ((abs_add_le _ _).trans (add_le_add k1 b2.le)) k2).trans_lt ?_)
    nlinarith
  have hroot : For.rootLen γ h = ν := by
    rw [← S33P1.edgeLen_univ]
    exact S03A2.Vg.unique isOpen_univ (edgeLen_eq hlim) hlim
  refine ⟨⟨edgeLen_eq hlim, fun M K hK _ => ?_⟩, hroot⟩
  -- the end bands
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨r, hr, hrε⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ ε := by
    rcases eq_or_ne ε ⊤ with rfl | h'
    · exact ⟨1, one_pos, le_top⟩
    · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' h', ENNReal.ofReal_toReal_le⟩
  obtain ⟨δ, hδ, T₀, -, a2⟩ := hsmall (r / 8) (by positivity)
  have hK2 : IsCompact (K \ Ioo (-δ) δ) := hK.diff isOpen_Ioo
  have hK3 : K \ Ioo (-δ) δ ⊆ {0}ᶜ := fun x hx h0 => hx.2 (by rw [mem_singleton_iff.1 h0]; exact ⟨by linarith, hδ⟩)
  have b := (ENNReal.tendsto_nhds_zero.1 (H.bands M _ hK2 hK3)) (ENNReal.ofReal (r / 2)) (ENNReal.ofReal_pos.2 (by positivity))
  filter_upwards [b, hpow.eventually_ge_atTop (T₀ + |M|), hpow.eventually_ge_atTop |M|] with j b1 b2 b3
  have hp : (0 : ℝ) < 2 ^ j := by positivity
  have e2 : ((2 : ℝ≥0∞) ^ j)⁻¹ = ENNReal.ofReal ((2 ^ j)⁻¹) := by rw [ENNReal.ofReal_inv_of_pos hp, ENNReal.ofReal_pow zero_le_two]; norm_num
  have hends : ends M (2 ^ j) ⊆ Icc T₀ (3 * 2 ^ j) := fun s hs => by
    have := le_abs_self M
    rcases hs with hs | hs <;> exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hsplit : ∀ s, ∫⁻ x in K, ENNReal.ofReal (edgeDens γ h s x) ≤ apx γ s (Ioo (-δ) δ) h + ∫⁻ x in K \ Ioo (-δ) δ, ENNReal.ofReal (edgeDens γ h s x) := fun s => by
    simp only [edgeDens_half]
    refine (lintegral_mono_set (t := Ioo (-δ) δ ∪ K \ Ioo (-δ) δ) fun x hx => ?_).trans (lintegral_union_le _ _ _)
    by_cases h' : x ∈ Ioo (-δ) δ
    · exact Or.inl h'
    · exact Or.inr ⟨hx, h'⟩
  have ma : Measurable fun s : ℝ => apx γ s (Ioo (-δ) δ) h := (measurable_apx2 γ _).comp (measurable_const.prodMk measurable_id)
  refine le_trans ?_ hrε
  calc _ ≤ ((2 : ℝ≥0∞) ^ j)⁻¹ * (∫⁻ s in ends M (2 ^ j), apx γ s (Ioo (-δ) δ) h) +
        ((2 : ℝ≥0∞) ^ j)⁻¹ * ∫⁻ s in ends M (2 ^ j), ∫⁻ x in K \ Ioo (-δ) δ, ENNReal.ofReal (edgeDens γ h s x) := by
        rw [← mul_add, ← lintegral_add_left ma]
        exact mul_le_mul' le_rfl (lintegral_mono hsplit)
    _ ≤ ENNReal.ofReal (r / 2) + ENNReal.ofReal (r / 2) := by
        refine add_le_add ?_ b1
        rw [e2]
        refine (mul_le_mul' le_rfl ((lintegral_mono_set hends).trans (a2 (3 * 2 ^ j) (by linarith [abs_nonneg M])))).trans ?_
        rw [← ENNReal.ofReal_mul (inv_pos.2 hp).le]
        refine ENNReal.ofReal_le_ofReal ?_
        have : (2 ^ j)⁻¹ * (r / 8 * (3 * 2 ^ j)) = 3 / 8 * r := by field_simp
        rw [this]; linarith
    _ = ENNReal.ofReal r := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

end MoT.S26TR11
