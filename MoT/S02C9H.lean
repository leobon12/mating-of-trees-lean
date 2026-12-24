import MoT.S02C9E
import MoT.S02C9G
import MoT.Pf.S02_C5

/-!
# 2.C9, part H: the mean over the gaps is zero, and `Z(T_v)` is the limit of the sums over the gaps

`Sett` collects the hypotheses: correlated Brownian motion, `θ > π/2`, local time of index `β < 1`, the measure `n` of the gaps with
the properties of 2.C8b.
* `mean_age`: `n(J - e(δ); ζ > δ) = 0`.
* `full_tendsto`: the sums of the increments from age `2^{-m}` to the end tend to `Z(T_v)` in probability.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev MoT.Sec2 MoT.Pf.S02_C0 MoT.Pf.S27_F1
open scoped NNReal ENNReal

namespace MoT.S02C9

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ β : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ}
  {𝓕 : Filtration ℝ≥0 mΩ} {ℓ : ℝ≥0 → Ω → ℝ≥0} {n : Measure Mk}

/-- The hypotheses of the piece. -/
structure Sett (σ ρ β : ℝ) (Z : ℝ≥0 → Ω → ℝ × ℝ) (𝓕 : Filtration ℝ≥0 mΩ) (ℓ : ℝ≥0 → Ω → ℝ≥0) (n : Measure Mk) (P : Measure Ω) :
    Prop where
  hσ : 0 < σ
  hρ : 0 < ρ ∧ ρ < 1
  hZ : IsPlanarBM σ ρ Z P
  h𝓕 : IsIncrFilt 𝓕 Z P
  h0 : 0 < β
  h1 : β < 1
  hℓ : IsLocalTime 𝓕 (fun ω => ancFree (path Z ω)) Z β ℓ P
  hn : IsPoisson (fun ω => pts (path Z ω) (path ℓ ω)) (leb.prod n) P
  hp : 1 < expo ρ ∧ expo ρ < 2
  hG : IsGapMeasure σ ρ n
  long : ∀ δ : ℝ≥0, 0 < δ → n {q | δ < q.2} < ⊤
  big : n {q | 1 < supN q} < ⊤

namespace Sett

lemma hρ' (h : Sett σ ρ β Z 𝓕 ℓ n P) : -1 < ρ ∧ ρ < 1 := ⟨by linarith [h.hρ.1], h.hρ.2⟩

lemma reg (h : Sett σ ρ β Z 𝓕 ℓ n P) : IsRegen 𝓕 (fun ω => ancFree (path Z ω)) Z P :=
  Pf.S02_C5.lemma_2_3 h.hσ h.hρ' h.hZ h.h𝓕

lemma good (h : Sett σ ρ β Z 𝓕 ℓ n P) : ∀ᵐ ω ∂P, Continuous (path Z ω) ∧ IsClock (ancFree (path Z ω)) (path ℓ ω) ∧
    (0 : ℝ≥0) ∈ ancFree (path Z ω) ∧ Z 0 ω = 0 := by
  filter_upwards [h.hZ.cont, h.hℓ.clock, h.reg.zero_mem, h.reg.zero] with ω a1 a2 a3 a4
  exact ⟨a1, a2, a3, a4⟩

lemma stop (h : Sett σ ρ β Z 𝓕 ℓ n P) (v : ℝ≥0) : ∃ S : Ω → ℝ≥0, IsStoppingTime 𝓕 (fun ω => (S ω : WithTop ℝ≥0)) ∧
    ∀ᵐ ω ∂P, S ω = invR (path ℓ ω) v ∧ S ω ∈ ancFree (path Z ω) := by
  obtain ⟨S, hS, hae⟩ := Pf.S02_B6b.localTime_stop h.reg h.h0 h.h1.le h.hℓ v
  exact ⟨S, hS, hae.mono fun ω hω => ⟨hω.1.trans hω.2.1, hω.2.2.2⟩⟩

lemma aem [SigmaFinite n] (h : Sett σ ρ β Z 𝓕 ℓ n P) : AEMeasurable (fun ω => pts (path Z ω) (path ℓ ω)) P :=
  MoT.POIA.aemeasurable h.hn

lemma moment (h : Sett σ ρ β Z 𝓕 ℓ n P) : ∫⁻ q, min (supN q ^ 2) (supN q) ∂n < ⊤ := moment_supN h.hG h.hp h.big

end Sett

lemma supN_le (q : Mk) : supN q ≤ 1 + min (supN q ^ 2) (supN q) := by
  rcases le_total (supN q) 1 with h | h
  · exact h.trans le_self_add
  · rw [min_eq_right (by simpa using pow_le_pow_right₀ h one_le_two)]
    exact le_add_self

lemma measurable_mom : Measurable fun q => min (supN q ^ 2) (supN q) := (measurable_supN.pow_const 2).min measurable_supN

lemma lint_long [SigmaFinite n] (h : Sett σ ρ β Z 𝓕 ℓ n P) {δ : ℝ≥0} (hδ : 0 < δ) : ∫⁻ q in {q | δ < q.2}, supN q ∂n < ⊤ := by
  refine (lintegral_mono fun q => supN_le q).trans_lt ?_
  rw [lintegral_add_left measurable_const, setLIntegral_one]
  exact ENNReal.add_lt_top.2 ⟨h.long δ hδ, (setLIntegral_le_lintegral _ _).trans_lt h.moment⟩

lemma lint_dom [SigmaFinite n] (h : Sett σ ρ β Z 𝓕 ℓ n P) {δ : ℝ≥0} (hδ : 0 < δ) (v : ℝ≥0) :
    ∫⁻ x, (Iic v ×ˢ {q : Mk | δ < q.2}).indicator (fun x => 2 * supN x.2) x ∂leb.prod n < ⊤ := by
  have hm : Measurable fun q => 2 * supN q := measurable_supN.const_mul 2
  rw [lintegral_indicator (measurableSet_Iic.prod (measurableSet_long δ)), ← Measure.prod_restrict,
    lintegral_prod (fun x : ℝ≥0 × Mk => 2 * supN x.2) (hm.comp measurable_snd).aemeasurable]
  simp only
  rw [lintegral_const, Measure.restrict_apply_univ, leb_Iic, lintegral_const_mul _ measurable_supN]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) (lint_long h hδ)) ENNReal.coe_lt_top

lemma enorm_age_le (b : Bool) (δ : ℝ≥0) (q : Mk) : ‖cr b (endp q) - cr b (q.1 δ)‖ₑ ≤ 2 * supN q := by
  rw [two_mul]
  exact enorm_sub_le.trans (add_le_add ((enorm_cr_le b _).trans (le_supN q _)) ((enorm_cr_le b _).trans (le_supN q _)))

lemma integrable_agef [SigmaFinite n] (h : Sett σ ρ β Z 𝓕 ℓ n P) {δ : ℝ≥0} (hδ : 0 < δ) (v : ℝ≥0) (b : Bool) :
    Integrable (agef b v δ) (leb.prod n) := by
  refine ⟨(measurable_agef b v δ).aestronglyMeasurable, (lintegral_mono fun x => ?_).trans_lt (lint_dom h hδ v)⟩
  rw [agef, enorm_indicator_eq_indicator_enorm]
  exact indicator_le_indicator (enorm_age_le b δ x.2)

lemma integral_agef [SigmaFinite n] (b : Bool) (v δ : ℝ≥0) :
    ∫ x, agef b v δ x ∂leb.prod n = v * ∫ q in {q | δ < q.2}, (cr b (endp q) - cr b (q.1 δ)) ∂n := by
  simp only [agef]
  rw [integral_indicator (measurableSet_Iic.prod (measurableSet_long δ)), ← Measure.prod_restrict,
    integral_fun_snd (fun q : Mk => cr b (endp q) - cr b (q.1 δ)), smul_eq_mul, measureReal_def, Measure.restrict_apply_univ,
    leb_Iic, ENNReal.coe_toReal]

/-- `n(J - e(δ); ζ > δ) = 0`. -/
theorem mean_age [SigmaFinite n] (h : Sett σ ρ β Z 𝓕 ℓ n P) {δ : ℝ≥0} (hδ : 0 < δ) (b : Bool) :
    ∫ q in {q | δ < q.2}, (cr b (endp q) - cr b (q.1 δ)) ∂n = 0 := by
  obtain ⟨S, hS, hae⟩ := h.stop 1
  have hW := incL2_coord h.hZ h.h𝓕 b
  have hWc : ∀ᵐ ω ∂P, Continuous fun t => cr b (Z t ω) := h.good.mono fun ω hω => (cr b).continuous.comp hω.1
  have hW0 : ∀ᵐ ω ∂P, cr b (Z 0 ω) = 0 := h.good.mono fun ω hω => by rw [hω.2.2.2, map_zero]
  have hSF : ∀ᵐ ω ∂P, S ω ∈ ancFree (path Z ω) := hae.mono fun ω hω => hω.2
  set D : Ω → ℝ≥0∞ := fun ω => ∫⁻ x, (Iic (1 : ℝ≥0) ×ˢ {q : Mk | δ < q.2}).indicator (fun x => 2 * supN x.2) x ∂pts (path Z ω) (path ℓ ω)
  have hDm : Measurable ((Iic (1 : ℝ≥0) ×ˢ {q : Mk | δ < q.2}).indicator fun x => 2 * supN x.2) :=
    ((measurable_supN.comp measurable_snd).const_mul 2).indicator (measurableSet_Iic.prod (measurableSet_long δ))
  have hD : AEMeasurable D P := (Measure.measurable_lintegral hDm).comp_aemeasurable h.aem
  have hDi : ∫⁻ ω, D ω ∂P ≠ ⊤ := by
    rw [mean_lintegral h.hn h.aem hDm]; exact (lint_dom h hδ 1).ne
  have hDt : ∀ᵐ ω ∂P, D ω < ⊤ := ae_lt_top' hD hDi
  set G : ℕ → Ω → ℝ := fun m ω => gapSum (ancFree (path Z ω)) hδ (S ω) (fun t => cr b (Z t ω)) m
  have hGm : ∀ m, AEMeasurable (G m) P := fun m => (aemeasurable_gapSum h.reg hW (sq_nonneg σ) hWc hW0 hS hSF hδ m).1
  have hbd : ∀ m, ∀ᵐ ω ∂P, ‖G m ω‖ ≤ (D ω).toReal := fun m => by
    filter_upwards [h.good, hae, hDt] with ω a1 a2 a3
    have := gapSum_le a1.1 a1.2.1 a1.2.2.1 hδ 1 b m
    rw [← a2.1] at this
    rw [← toReal_enorm]
    exact ENNReal.toReal_mono a3.ne this
  have hDr : Integrable (fun ω => (D ω).toReal) P := integrable_toReal_of_lintegral_ne_top hD hDi
  have h0 : ∀ m, ∫ ω, G m ω ∂P = 0 := fun m => mean_gapSum h.reg hW (sq_nonneg σ) hWc hW0 hS hSF hδ m
    (hDr.mono' (hGm m).aestronglyMeasurable (hbd m))
  have hlim := tendsto_integral_of_dominated_convergence (F := G)
    (f := fun ω => ∫ x, agef b 1 δ x ∂pts (path Z ω) (path ℓ ω)) (fun ω => (D ω).toReal)
    (fun m => (hGm m).aestronglyMeasurable) hDr hbd (by
      filter_upwards [h.good, hae] with ω a1 a2
      obtain ⟨m, hm⟩ := exists_nat_ge (S ω)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop m] with k hk
      rw [(fullSum_eq a1.1 a1.2.1 a1.2.2.1 hδ 1 b).2, ← a2.1]
      exact (gapSum_eq_fullSum hδ _ (hm.trans (Nat.cast_le.2 hk))).symm)
  simp only [h0] at hlim
  have h2 := (campbell h.hn h.aem (measurable_agef b 1 δ) (integrable_agef h hδ 1 b)).2.2
  rw [integral_agef, NNReal.coe_one, one_mul] at h2
  rw [← h2]
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- The ages `2^{-m}`. -/
def ud (m : ℕ) : ℝ≥0 := (1 / 2) ^ m

lemma ud_pos (m : ℕ) : 0 < ud m := by unfold ud; positivity

lemma coe_ud (m : ℕ) : (ud m : ℝ) = un m := by simp [ud, un]

lemma tendsto_ud : Tendsto ud atTop (𝓝 0) := NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)

/-- **`Z(T_v)` is the limit in probability of the sums over the gaps.** -/
theorem full_tendsto [SigmaFinite n] (h : Sett σ ρ β Z 𝓕 ℓ n P) (v : ℝ≥0) (b : Bool) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m => P {ω | ε ≤ |cr b (Z (invR (path ℓ ω) v) ω) - ∫ x, agef b v (ud m) x ∂pts (path Z ω) (path ℓ ω)|})
      atTop (𝓝 0) := by
  obtain ⟨S, hS, hae⟩ := h.stop v
  have hW := incL2_coord h.hZ h.h𝓕 b
  have hWc : ∀ᵐ ω ∂P, Continuous fun t => cr b (Z t ω) := h.good.mono fun ω hω => (cr b).continuous.comp hω.1
  have hW0 : ∀ᵐ ω ∂P, cr b (Z 0 ω) = 0 := h.good.mono fun ω hω => by rw [hω.2.2.2, map_zero]
  have hSF : ∀ᵐ ω ∂P, S ω ∈ ancFree (path Z ω) := hae.mono fun ω hω => hω.2
  refine ENNReal.tendsto_nhds_zero.2 fun θ hθ => ?_
  have hθ2 : 0 < θ / 2 := ENNReal.half_pos hθ.ne'
  have hk : Tendsto (fun k : ℕ => P {ω | (k : ℝ≥0) < S ω}) atTop (𝓝 0) := by
    have h1 := tendsto_measure_iInter_atTop (μ := P) (s := fun k : ℕ => {ω | (k : ℝ≥0) < S ω}) (fun k => by
        have h2 : MeasurableSet {ω | (k : ℝ≥0) < S ω} := by
          have := (𝓕.le _ _ (hS (k : ℝ≥0))).compl
          convert this using 1
          ext ω
          simp only [mem_ofPred_eq, mem_compl_iff, WithTop.coe_le_coe, not_le]
        exact h2.nullMeasurableSet)
      (fun i j hij ω (hω : (j : ℝ≥0) < S ω) => show (i : ℝ≥0) < S ω from lt_of_le_of_lt (Nat.cast_le.2 hij) hω) ⟨0, measure_ne_top _ _⟩
    have h3 : ⋂ k : ℕ, {ω | (k : ℝ≥0) < S ω} = ∅ := by
      refine eq_empty_of_forall_notMem fun ω hω => ?_
      obtain ⟨k, hk⟩ := exists_nat_ge (S ω)
      exact not_lt.2 hk (mem_iInter.1 hω k)
    rwa [h3, measure_empty] at h1
  obtain ⟨k, hk⟩ := (hk.eventually_le_const hθ2).exists
  have hη : Tendsto (fun η : ℝ≥0 => ENNReal.ofReal (σ ^ 2 * (η + η)) / ENNReal.ofReal (ε ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun η : ℝ≥0 => σ ^ 2 * ((η : ℝ) + η)) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun η : ℝ≥0 => σ ^ 2 * ((η : ℝ) + η) := by fun_prop
      have h2 := this.tendsto 0
      simp only [NNReal.coe_zero, add_zero, mul_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    have h2 := ENNReal.Tendsto.div_const (b := ENNReal.ofReal (ε ^ 2)) (ENNReal.tendsto_ofReal h1)
      (Or.inr (ENNReal.ofReal_pos.2 (by positivity)).ne')
    simpa using h2
  obtain ⟨η, hη1, hη0⟩ := ((hη.eventually_le_const hθ2).and self_mem_nhdsWithin).exists
  have hη0 : 0 < η := hη0
  have hnear : Tendsto (fun m => (k : ℝ) * (nearP (fun ω => ancFree (path Z ω)) P (ud m / η)).toReal) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m => ud m / η) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨by simpa using tendsto_ud.div_const η, Eventually.of_forall fun m => div_pos (ud_pos m) hη0⟩
    have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ((tendsto_nearP h.reg h.h0 h.h1 h.hℓ).comp h1)
    simpa using h2.const_mul (k : ℝ)
  filter_upwards [hnear.eventually_le_const (show (0 : ℝ) < η from hη0)] with m hm
  set f : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal ((cr b (Z (min (S ω) k) ω) -
    gapSum (ancFree (path Z ω)) (ud_pos m) (S ω) (fun t => cr b (Z t ω)) k) ^ 2)
  have hf := sq_gapSum h.reg hW (sq_nonneg σ) hWc hW0 hS hSF (ud_pos m) k hη0
  have hfm : AEMeasurable f P :=
    ((aemeasurable_gapSum h.reg hW (sq_nonneg σ) hWc hW0 hS hSF (ud_pos m) k).2.pow_const 2).ennreal_ofReal
  calc _ ≤ P ({ω | (k : ℝ≥0) < S ω} ∪ {ω | ENNReal.ofReal (ε ^ 2) ≤ f ω}) := by
        refine measure_mono_ae ?_
        filter_upwards [h.good, hae] with ω a1 a2 hω
        rcases lt_or_ge (k : ℝ≥0) (S ω) with hkS | hkS
        · exact Or.inl hkS
        · refine Or.inr (ENNReal.ofReal_le_ofReal ?_)
          rw [gapSum_eq_fullSum _ _ hkS, min_eq_left hkS, ← sq_abs (_ - _), a2.1]
          have hω' : ε ≤ |_| := hω
          rw [(fullSum_eq a1.1 a1.2.1 a1.2.2.1 (ud_pos m) v b).2] at hω'
          exact pow_le_pow_left₀ hε.le hω' 2
    _ ≤ θ / 2 + θ / 2 := by
        refine (measure_union_le _ _).trans (add_le_add hk ?_)
        refine (meas_ge_le_lintegral_div hfm (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top).trans ?_
        refine le_trans ?_ hη1
        gcongr
        exact hf.trans (ENNReal.ofReal_le_ofReal (by gcongr))
    _ = θ := ENNReal.add_halves θ

end MoT.S02C9
