import MoT.Pf.S24_N14d
import MoT.SrfChain
import MoT.S03F1Def
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N21_2LogIntegrable
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
The lateral field of the half plane seen at the scale `a → 0` is asymptotically independent of the field, also jointly with any
integrable function of a sample which has a density against one carrying the field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S24_N14

/-! ## The `L¹` form and the sample form -/

/-- The mixing with an integrable second factor and a bounded first one. -/
theorem mix_L1 {U : Window} (μ : Measure (Fld U)) [IsProbabilityMeasure μ] (T : ℕ → Fld U → Fld U)
    (hT : ∀ n, MeasurePreserving (T n) μ μ)
    (hchr : ∀ φ ψ : Test U, Tendsto (fun n => ∫ h, chr φ (T n h) * chr ψ h ∂μ) atTop
      (𝓝 ((∫ h, chr φ h ∂μ) * ∫ h, chr ψ h ∂μ)))
    {G K : Fld U → ℂ} (hG : Measurable G) {M : ℝ} (hM : ∀ h, ‖G h‖ ≤ M) (hK : Integrable K μ) :
    Tendsto (fun n => ∫ h, G (T n h) * K h ∂μ) atTop (𝓝 ((∫ h, G h ∂μ) * ∫ h, K h ∂μ)) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hG2 : MemLp G 2 μ := MemLp.of_bound hG.aestronglyMeasurable M (ae_of_all _ hM)
  have hGint : ‖∫ h, G h ∂μ‖ ≤ M := by
    refine (norm_integral_le_of_norm_le_const (ae_of_all _ hM)).trans ?_
    simp
  refine Metric.tendsto_atTop.2 fun η hη => ?_
  set δ : ℝ := η / (4 * (M + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hMδ : M * δ ≤ η / 4 := by
    rw [hδ, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨K', hK', hK'2⟩ : ∃ K' : Fld U → ℂ, (∫ h, ‖K h - K' h‖ ∂μ) < δ ∧ MemLp K' 2 μ := by
    obtain ⟨g, hg, hg1⟩ := (memLp_one_iff_integrable.2 hK).exists_simpleFunc_eLpNorm_sub_lt ENNReal.one_ne_top
      (ε := ENNReal.ofReal δ) (by simpa using hδ0)
    refine ⟨g, ?_, ?_⟩
    · have hi : Integrable (K - ⇑g) μ := hK.sub (memLp_one_iff_integrable.1 hg1)
      rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm hi] at hg
      exact (ENNReal.ofReal_lt_ofReal_iff hδ0).1 hg
    · obtain ⟨C, hC⟩ := g.exists_forall_norm_le
      exact MemLp.of_bound g.aestronglyMeasurable C (ae_of_all _ hC)
  have hK'1 : Integrable K' μ := hK'2.integrable one_le_two
  have hclose : ∀ (F : Fld U → ℂ), Measurable F → (∀ h, ‖F h‖ ≤ M) →
      ‖(∫ h, F h * K h ∂μ) - ∫ h, F h * K' h ∂μ‖ ≤ M * δ := by
    intro F hF hFM
    have i1 : Integrable (fun h => F h * K h) μ := hK.bdd_mul (c := M) hF.aestronglyMeasurable (ae_of_all _ hFM)
    have i2 : Integrable (fun h => F h * K' h) μ := hK'1.bdd_mul (c := M) hF.aestronglyMeasurable (ae_of_all _ hFM)
    rw [← integral_sub i1 i2]
    refine (norm_integral_le_of_norm_le ((hK.sub hK'1).norm.const_mul M) (ae_of_all _ fun h => ?_)).trans ?_
    · rw [← mul_sub, norm_mul]
      exact mul_le_mul_of_nonneg_right (hFM h) (norm_nonneg _)
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hK'.le hM0
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (mix_of_chr μ T hT hchr hG2 hK'2) (η / 4) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  rw [dist_eq_norm] at h1 ⊢
  have h2 := hclose (fun h => G (T n h)) (hG.comp (hT n).measurable) (fun h => hM _)
  have h3 : ‖(∫ h, G h ∂μ) * (∫ h, K h ∂μ) - (∫ h, G h ∂μ) * ∫ h, K' h ∂μ‖ ≤ M * δ := by
    rw [← mul_sub, norm_mul, ← integral_sub hK hK'1]
    exact mul_le_mul hGint ((norm_integral_le_integral_norm _).trans hK'.le) (norm_nonneg _) hM0
  have e : (∫ h, G (T n h) * K h ∂μ) - (∫ h, G h ∂μ) * ∫ h, K h ∂μ
      = ((∫ h, G (T n h) * K h ∂μ) - ∫ h, G (T n h) * K' h ∂μ)
        + ((∫ h, G (T n h) * K' h ∂μ) - (∫ h, G h ∂μ) * ∫ h, K' h ∂μ)
        - ((∫ h, G h ∂μ) * (∫ h, K h ∂μ) - (∫ h, G h ∂μ) * ∫ h, K' h ∂μ) := by ring
  rw [e]
  refine lt_of_le_of_lt ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) ?_
  linarith

/-- The same for a sample `ω` which carries the field `Y ω` under `Q`, seen under a probability with a density against `Q`. -/
theorem mix_sample {U : Window} {Ω : Type*} [MeasurableSpace Ω] {Q P : Measure Ω} [IsProbabilityMeasure Q] [IsFiniteMeasure P]
    (hPQ : P ≪ Q) {Y : Ω → Fld U} (hY : Measurable Y) (μ : Measure (Fld U)) [IsProbabilityMeasure μ] (hμ : Q.map Y = μ)
    (T : ℕ → Fld U → Fld U) (hT : ∀ n, MeasurePreserving (T n) μ μ)
    (hchr : ∀ φ ψ : Test U, Tendsto (fun n => ∫ h, chr φ (T n h) * chr ψ h ∂μ) atTop
      (𝓝 ((∫ h, chr φ h ∂μ) * ∫ h, chr ψ h ∂μ)))
    {G : Fld U → ℂ} (hG : Measurable G) {M : ℝ} (hM : ∀ h, ‖G h‖ ≤ M) {K : Ω → ℂ} (hK : Integrable K P) :
    Tendsto (fun n => ∫ ω, G (T n (Y ω)) * K ω ∂P) atTop (𝓝 ((∫ h, G h ∂μ) * ∫ ω, K ω ∂P)) := by
  set ρ : Ω → ℝ := fun ω => (P.rnDeriv Q ω).toReal with hρ
  have hmp : Measure.QuasiMeasurePreserving id Q Q := Measure.QuasiMeasurePreserving.id Q
  have hle : MeasurableSpace.comap Y inferInstance ≤ (inferInstance : MeasurableSpace Ω) := hY.comap_le
  set J : Ω → ℂ := fun ω => ρ ω • K ω with hJ
  have hJint : Integrable J Q := (integrable_rnDeriv_smul_iff hPQ).2 hK
  set κ0 : Ω → ℂ := Q[J | MeasurableSpace.comap Y inferInstance] with hκ0
  have hsm : StronglyMeasurable[MeasurableSpace.comap Y inferInstance] κ0 := stronglyMeasurable_condExp
  obtain ⟨κ, hκm, hκ⟩ : ∃ κ : Fld U → ℂ, Measurable κ ∧ κ0 = κ ∘ Y := hsm.measurable.exists_eq_measurable_comp
  have hκint : Integrable κ μ := by
    rw [← hμ, integrable_map_measure hκm.aestronglyMeasurable hY.aemeasurable, ← hκ]
    exact integrable_condExp
  have hkey : ∀ F : Fld U → ℂ, Measurable F → (∀ h, ‖F h‖ ≤ M) → ∫ ω, F (Y ω) * K ω ∂P = ∫ h, F h * κ h ∂μ := by
    intro F hF hFM
    have h1 : ∫ ω, F (Y ω) * K ω ∂P = ∫ ω, F (Y ω) * J ω ∂Q := by
      rw [← integral_rnDeriv_smul hPQ]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      change ρ ω • (F (Y ω) * K ω) = F (Y ω) * (ρ ω • K ω)
      rw [mul_smul_comm]
    have hFY : StronglyMeasurable[MeasurableSpace.comap Y inferInstance] fun ω => F (Y ω) :=
      (hF.comp (comap_measurable Y)).stronglyMeasurable
    have hFJ : Integrable (fun ω => F (Y ω) * J ω) Q :=
      hJint.bdd_mul (c := M) (hF.comp hY).aestronglyMeasurable (ae_of_all _ fun ω => hFM _)
    have h2 : Q[(fun ω => F (Y ω)) * J | MeasurableSpace.comap Y inferInstance]
        =ᵐ[Q] (fun ω => F (Y ω)) * κ0 := 
      condExp_bilin_of_stronglyMeasurable_left (B := ContinuousLinearMap.mul ℝ ℂ) hFY hFJ hJint
    have h3 : ∫ ω, F (Y ω) * J ω ∂Q = ∫ ω, F (Y ω) * κ0 ω ∂Q :=
      (integral_condExp hle).symm.trans (integral_congr_ae h2)
    have h4 := integral_map (μ := Q) (φ := Y) hY.aemeasurable (f := fun h => F h * κ h)
      (hF.mul hκm).aestronglyMeasurable
    rw [h1, h3, ← hμ, h4, hκ]
    rfl
  have h4 : ∫ ω, K ω ∂P = ∫ h, κ h ∂μ := by
    have h5 : ∫ ω, K ω ∂P = ∫ ω, J ω ∂Q := (integral_rnDeriv_smul hPQ).symm
    have h6 := integral_map (μ := Q) (φ := Y) hY.aemeasurable (f := κ) hκm.aestronglyMeasurable
    rw [h5, ← integral_condExp hle, ← hμ, h6]
    change ∫ ω, κ0 ω ∂Q = _
    rw [hκ]; rfl
  rw [h4]
  refine (mix_L1 μ T hT hchr hG hM hκint).congr fun n => ?_
  exact (hkey (fun h => G (T n h)) (hG.comp (hT n).measurable) fun h => hM _).symm

/-! ## The covariance of the lateral field -/

theorem exists_bump (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ points hWin) :
    ∃ χ : HTest, ∀ z ∈ K, χ z = 1 := by
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hWin.isOpen hKU
  obtain ⟨g, hcd, -, h0, h1⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed (n := (⊤ : ℕ∞))
    (s := (interior L)ᶜ) (t := K) isOpen_interior.isClosed_compl hK.isClosed
    (disjoint_compl_left_iff_subset.2 hKL)
  have hs : ∀ z, g z ≠ 0 → z ∈ L := by
    intro z hz
    by_contra hzL
    exact hz ((h0 z).1 fun hc => hzL (interior_subset hc))
  have ht : tsupport g ⊆ L := closure_minimal (fun z hz => hs z hz) hL.isClosed
  refine ⟨⟨g, hcd, hL.of_isClosed_subset (isClosed_tsupport _) ht, ht.trans hLU⟩, fun z hz => ?_⟩
  exact (h1 z).1 hz

theorem mem_hWin' {z : ℂ} : z ∈ points hWin ↔ 0 < z.im := Iff.rfl

theorem latH_symm (z w : ℂ) : latH z w = latH w z := by
  unfold latH
  have h1 : ‖z - w‖ = ‖w - z‖ := norm_sub_rev _ _
  have h2 : ‖z - star w‖ = ‖w - star z‖ := by
    rw [← norm_star (z - star w), star_sub, star_star, norm_sub_rev]
  rw [h1, h2, max_comm]

theorem measurable_latH : Measurable fun p : ℂ × ℂ => latH p.1 p.2 := by
  unfold latH
  refine ((Real.measurable_log.comp (measurable_fst.sub measurable_snd).norm).neg.sub
    (Real.measurable_log.comp (measurable_fst.sub (continuous_star.measurable.comp measurable_snd)).norm)).add
    ((Real.measurable_log.comp (measurable_fst.norm.max measurable_snd.norm)).const_mul 2)

theorem int_latH (f g : HTest) : Integrable (fun p : ℂ × ℂ => latH p.1 p.2 * f p.1 * g p.2) (volume.prod volume) := by
  set K : Set ℂ := tsupport (f : ℂ → ℝ) ∪ tsupport (g : ℂ → ℝ) with hKd
  have hK : IsCompact K := f.hasCompactSupport.isCompact.union g.hasCompactSupport.isCompact
  have hKU : K ⊆ points hWin := union_subset f.tsupport_subset g.tsupport_subset
  obtain ⟨χ, hχ⟩ := exists_bump K hK hKU
  have hbd : Integrable (fun p : ℂ × ℂ => f p.1 * g p.2) (volume.prod volume) :=
    (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport).mul_prod
      (g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport)
  obtain ⟨Mf, hMf⟩ := f.continuous.bounded_above_of_compact_support f.hasCompactSupport
  obtain ⟨Mg, hMg⟩ := g.continuous.bounded_above_of_compact_support g.hasCompactSupport
  have hMf0 : 0 ≤ Mf := (norm_nonneg _).trans (hMf 0)
  -- the singular term
  have h1 : Integrable (fun p : ℂ × ℂ => f p.1 * g p.2 * Real.log ‖p.1 - p.2‖) (volume.prod volume) := by
    refine ((IGBlueprint.Lib.N21_2.integrable_test_log_prod χ).norm.const_mul (Mf * Mg)).mono'
      (((((f.continuous.measurable.comp measurable_fst).mul (g.continuous.measurable.comp measurable_snd)).mul
        (Real.measurable_log.comp (measurable_fst.sub measurable_snd).norm))).aestronglyMeasurable)
      (ae_of_all _ fun p => ?_)
    by_cases h1 : p.1 ∈ K
    · by_cases h2 : p.2 ∈ K
      · rw [hχ _ h1, hχ _ h2, one_mul, one_mul, norm_mul, norm_mul]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (hMf _) (hMg _) (norm_nonneg _) hMf0) (norm_nonneg _)
      · have : g p.2 = 0 := image_eq_zero_of_notMem_tsupport fun h => h2 (Or.inr h)
        rw [this, mul_zero, zero_mul, norm_zero]
        have hMg0 : 0 ≤ Mg := (norm_nonneg _).trans (hMg 0)
        positivity
    · have : f p.1 = 0 := image_eq_zero_of_notMem_tsupport fun h => h1 (Or.inl h)
      rw [this, zero_mul, zero_mul, norm_zero]
      have hMg0 : 0 ≤ Mg := (norm_nonneg _).trans (hMg 0)
      positivity
  -- the rest is continuous on the supports
  set r : ℂ × ℂ → ℝ := fun p => -Real.log ‖p.1 - star p.2‖ + 2 * Real.log (max ‖p.1‖ ‖p.2‖) with hr
  have hrc : ContinuousOn r (K ×ˢ K) := by
    refine ContinuousOn.add (ContinuousOn.neg ?_) (ContinuousOn.const_mul ?_ _)
    · refine ContinuousOn.log (by fun_prop) fun p hp => ?_
      have i1 : 0 < p.1.im := hKU hp.1
      have i2 : 0 < p.2.im := hKU hp.2
      refine norm_ne_zero_iff.2 fun h => ?_
      have h3 := congrArg Complex.im h
      rw [Complex.sub_im, Complex.star_def, Complex.conj_im, Complex.zero_im] at h3
      linarith
    · refine ContinuousOn.log (by fun_prop) fun p hp => ?_
      have i1 : 0 < p.1.im := hKU hp.1
      have : p.1 ≠ 0 := fun h => by rw [h, Complex.zero_im] at i1; exact lt_irrefl _ i1
      exact ((norm_pos_iff.2 this).trans_le (le_max_left _ _)).ne'
  obtain ⟨C, hC⟩ := (hK.prod hK).exists_bound_of_continuousOn hrc
  have hrm : Measurable r := by
    refine (Real.measurable_log.comp (measurable_fst.sub (continuous_star.measurable.comp measurable_snd)).norm).neg.add
      ((Real.measurable_log.comp (measurable_fst.norm.max measurable_snd.norm)).const_mul 2)
  have h2 : Integrable (fun p : ℂ × ℂ => r p * (f p.1 * g p.2)) (volume.prod volume) := by
    refine (hbd.norm.const_mul (max C 0)).mono'
      (hrm.aestronglyMeasurable.mul hbd.aestronglyMeasurable) (ae_of_all _ fun p => ?_)
    rw [norm_mul]
    by_cases h1 : p.1 ∈ K
    · by_cases h2 : p.2 ∈ K
      · exact mul_le_mul_of_nonneg_right ((hC p ⟨h1, h2⟩).trans (le_max_left _ _)) (norm_nonneg _)
      · have : g p.2 = 0 := image_eq_zero_of_notMem_tsupport fun h => h2 (Or.inr h)
        simp [this]
    · have : f p.1 = 0 := image_eq_zero_of_notMem_tsupport fun h => h1 (Or.inl h)
      simp [this]
  refine (h2.sub h1).congr (ae_of_all _ fun p => ?_)
  simp only [Pi.sub_apply, hr, latH]
  ring

/-- The covariance form. -/
def cov (f g : ℂ → ℝ) : ℝ := ∫ z, ∫ w, latH z w * f z * g w

theorem cov_prod (f g : HTest) : cov f g = ∫ p : ℂ × ℂ, latH p.1 p.2 * f p.1 * g p.2 ∂(volume.prod volume) :=
  (integral_prod _ (int_latH f g)).symm

theorem cov_comm (f g : HTest) : cov f g = cov g f := by
  rw [cov_prod, cov_prod, ← integral_prod_swap]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  change latH p.2 p.1 * f p.2 * g p.1 = latH p.1 p.2 * g p.1 * f p.2
  rw [latH_symm p.2 p.1]; ring

theorem cov_add (f g : HTest) : cov (f + g : HTest) (f + g : HTest) = cov f f + cov g g + 2 * cov f g := by
  have h2 : 2 * cov f g = cov f g + cov g f := by rw [cov_comm g f]; ring
  rw [h2, cov_prod, cov_prod, cov_prod, cov_prod, cov_prod]
  have i1 := int_latH f f
  have i2 := int_latH g g
  have i3 := int_latH f g
  have i4 := int_latH g f
  have i5 : Integrable (fun p : ℂ × ℂ => latH p.1 p.2 * f p.1 * f p.2 + latH p.1 p.2 * g p.1 * g p.2)
      (volume.prod volume) := i1.add i2
  have i6 : Integrable (fun p : ℂ × ℂ => latH p.1 p.2 * f p.1 * g p.2 + latH p.1 p.2 * g p.1 * f p.2)
      (volume.prod volume) := i3.add i4
  rw [← integral_add i1 i2, ← integral_add i3 i4, ← integral_add i5 i6]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  change latH p.1 p.2 * (f p.1 + g p.1) * (f p.2 + g p.2) = _
  ring

/-! ## Decay under dilations -/

theorem abs_log_norm_one_sub {u : ℂ} {r : ℝ} (hu : ‖u‖ ≤ r) (hr : r ≤ 1 / 2) : |Real.log ‖1 - u‖| ≤ 2 * r := by
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hu
  have h1 : ‖1 - u‖ ≤ 1 + r := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  have h2 : 1 - r ≤ ‖1 - u‖ := by
    have := norm_sub_norm_le (1 : ℂ) u
    rw [norm_one] at this
    linarith
  have h3 : 0 < ‖1 - u‖ := by linarith
  rw [abs_le]
  constructor
  · have h4 := Real.one_sub_inv_le_log_of_pos h3
    have h5 : ‖1 - u‖⁻¹ ≤ (1 - r)⁻¹ := inv_anti₀ (by linarith) h2
    have h6 : (1 - r)⁻¹ ≤ 1 + 2 * r := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      nlinarith
    linarith
  · have h4 := Real.log_le_sub_one_of_pos h3
    linarith

theorem latH_small {z w : ℂ} {r : ℝ} (hw : 0 < w.im) (hz : ‖z‖ ≤ r * ‖w‖) (hr : r ≤ 1 / 2) : |latH z w| ≤ 4 * r := by
  have hw0 : w ≠ 0 := fun h => by rw [h, Complex.zero_im] at hw; exact lt_irrefl _ hw
  have hnw : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have hsw : star w ≠ 0 := star_ne_zero.2 hw0
  have hmax : max ‖z‖ ‖w‖ = ‖w‖ :=
    max_eq_right (hz.trans (mul_le_of_le_one_left hnw.le (by linarith)))
  have key : ∀ v : ℂ, v ≠ 0 → ‖v‖ = ‖w‖ → |Real.log ‖z - v‖ - Real.log ‖w‖| ≤ 2 * r := by
    intro v hv hvw
    have hu : ‖z / v‖ ≤ r := by
      rw [norm_div, hvw, div_le_iff₀ hnw]; exact hz
    have h1 : z - v = -(v * (1 - z / v)) := by field_simp; ring
    have h2 : 0 < ‖1 - z / v‖ := by
      have := norm_sub_norm_le (1 : ℂ) (z / v)
      rw [norm_one] at this
      linarith
    rw [h1, norm_neg, norm_mul, hvw, Real.log_mul hnw.ne' h2.ne', add_sub_cancel_left]
    exact abs_log_norm_one_sub hu hr
  have a := abs_le.1 (key w hw0 rfl)
  have b := abs_le.1 (key (star w) hsw (norm_star w))
  unfold latH
  rw [hmax, abs_le]
  exact ⟨by linarith [a.2, b.2], by linarith [a.1, b.1]⟩

/-- The dilation preserves the half plane. -/
theorem dil_maps {a : ℝ} (ha : 0 < a) : MapsTo (mulChart a) (points hWin) (points hWin) := by
  intro z hz
  change 0 < ((a : ℂ) * z).im
  rw [Complex.im_ofReal_mul]
  exact mul_pos ha hz

/-- The push of a test by the dilation, and the value of the dilated field. -/
theorem dil_rule {a : ℝ} (ha : 0 < a) :
    ∃ P : HTest → HTest, (∀ (h : HField) (φ : HTest), S03F1.comp hWin (mulChart a) h φ = h (P φ)) ∧
      ∀ (F : ℂ → ℝ) (φ : HTest), ∫ y, F y * P φ y = ∫ z, F (mulChart a z) * φ z := by
  have hd : DifferentiableOn ℂ (mulChart a) (points hWin) := (differentiable_id.const_mul _).differentiableOn
  have hi : InjOn (mulChart a) (points hWin) := fun x _ y _ h =>
    mul_left_cancel₀ (Complex.ofReal_ne_zero.2 ha.ne') h
  obtain ⟨P, -, hP, hPi, -⟩ := IGBlueprint.Lib.N4_6FieldCompose.pullAdd_rule (U := hWin) (V := hWin)
    (b := fun _ => 0) hd hi (dil_maps ha) continuousOn_const
  refine ⟨P, fun h φ => ?_, hPi⟩
  change pullAdd hWin (mulChart a) (fun _ => 0) h φ = h (P φ)
  rw [hP]
  simp

theorem meas_dil {a : ℝ} (ha : 0 < a) : Measurable fun h : HField => S03F1.comp hWin (mulChart a) h := by
  obtain ⟨P, hP, -⟩ := dil_rule ha
  refine Measurable.mono ?_ le_rfl le_rfl
  refine Measurable.of_comap_le ?_
  change MeasurableSpace.comap _ (MeasurableSpace.comap (fun (h : HField) (φ : HTest) => h φ) MeasurableSpace.pi) ≤ _
  rw [MeasurableSpace.comap_comp]
  refine Measurable.comap_le (measurable_pi_iff.2 fun φ => ?_)
  have e : (fun h : HField => S03F1.comp hWin (mulChart a) h φ) = fun h => h (P φ) := funext fun h => hP h φ
  change Measurable fun h : HField => S03F1.comp hWin (mulChart a) h φ
  rw [e]
  exact meas_eval (P φ)

/-- The cross covariance of a dilated test and a fixed one tends to zero. -/
theorem cross_small (ψ φ : HTest) {η : ℝ} (hη : 0 < η) :
    ∃ a0 : ℝ, 0 < a0 ∧ ∀ (a : ℝ), 0 < a → a < a0 → ∀ Pψ : HTest,
      (∀ (F : ℂ → ℝ), ∫ y, F y * Pψ y = ∫ z, F (mulChart a z) * ψ z) → |cov Pψ φ| ≤ η := by
  obtain ⟨R, hR0, hR⟩ := (ψ.hasCompactSupport.isCompact.isBounded).exists_pos_norm_le
  have hφK : IsCompact (tsupport (φ : ℂ → ℝ)) := φ.hasCompactSupport
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ tsupport (φ : ℂ → ℝ), δ ≤ ‖w‖ := by
    rcases (tsupport (φ : ℂ → ℝ)).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun w hw => by rw [h] at hw; exact absurd hw (notMem_empty _)⟩
    · obtain ⟨w0, hw0, hmin⟩ := hφK.exists_isMinOn h continuous_norm.continuousOn
      have i0 : 0 < w0.im := φ.tsupport_subset hw0
      have : w0 ≠ 0 := fun h => by rw [h, Complex.zero_im] at i0; exact lt_irrefl _ i0
      exact ⟨‖w0‖, norm_pos_iff.2 this, fun w hw => hmin hw⟩
  set Iφ : ℝ := ∫ w, ‖φ w‖ with hIφ
  set Iψ : ℝ := ∫ z, ‖ψ z‖ with hIψ
  have hIφ0 : 0 ≤ Iφ := integral_nonneg fun _ => norm_nonneg _
  have hIψ0 : 0 ≤ Iψ := integral_nonneg fun _ => norm_nonneg _
  have hD : 0 < 4 * (R / δ) * (Iφ * Iψ + 1) := by positivity
  refine ⟨min (δ / (2 * R)) (η / (4 * (R / δ) * (Iφ * Iψ + 1))), lt_min (by positivity) (by positivity),
    fun a ha haa Pψ hPψ => ?_⟩
  set r : ℝ := a * R / δ with hr
  have hr0 : 0 ≤ r := by positivity
  have hr2 : r ≤ 1 / 2 := by
    have h1 := (haa.trans_le (min_le_left _ _)).le
    rw [le_div_iff₀ (by positivity)] at h1
    rw [hr, div_le_iff₀ hδ0]
    linarith
  set F : ℂ → ℝ := fun y => ∫ w, latH y w * φ w with hF
  have hcov : cov Pψ φ = ∫ y, F y * Pψ y := by
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    change (∫ w, latH y w * Pψ y * φ w) = F y * Pψ y
    rw [hF, ← integral_mul_const]
    exact integral_congr_ae (ae_of_all _ fun w => by ring)
  have hFz : ∀ z : ℂ, ‖F (mulChart a z) * ψ z‖ ≤ 4 * r * Iφ * ‖ψ z‖ := by
    intro z
    by_cases hz : z ∈ tsupport (ψ : ℂ → ℝ)
    · rw [norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have hint : Integrable fun w => 4 * r * ‖φ w‖ :=
        (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).norm.const_mul _
      refine (norm_integral_le_of_norm_le hint (ae_of_all _ fun w => ?_)).trans (by rw [integral_const_mul])
      by_cases hw : w ∈ tsupport (φ : ℂ → ℝ)
      · rw [norm_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        refine latH_small (φ.tsupport_subset hw) ?_ hr2
        have h1 : ‖mulChart a z‖ = a * ‖z‖ := by
          change ‖(a : ℂ) * z‖ = _
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le]
        rw [h1]
        calc a * ‖z‖ ≤ a * R := mul_le_mul_of_nonneg_left (hR z hz) ha.le
          _ = r * δ := by rw [hr]; field_simp
          _ ≤ r * ‖w‖ := mul_le_mul_of_nonneg_left (hδ w hw) hr0
      · rw [image_eq_zero_of_notMem_tsupport hw, mul_zero, norm_zero]
        positivity
    · rw [image_eq_zero_of_notMem_tsupport hz]
      simp
  rw [hcov, hPψ, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le
    ((ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport).norm.const_mul _) (ae_of_all _ hFz)).trans ?_
  rw [integral_const_mul, ← hIψ]
  have h1 := (haa.trans_le (min_le_right _ _)).le
  rw [le_div_iff₀ hD] at h1
  have h2 : 4 * r * Iφ * Iψ = a * (4 * (R / δ) * (Iφ * Iψ)) := by rw [hr]; field_simp
  rw [h2]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ ha.le) h1
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- The characters of the lateral field decorrelate under dilations. -/
theorem lat_chr (a : ℕ → ℝ) (ha : ∀ n, 0 < a n) (ha0 : Tendsto a atTop (𝓝 0))
    (hinv : ∀ b : ℝ, 0 < b → HasLawOn (gaussField hWin latH) (S03F1.comp hWin (mulChart b)) (gaussField hWin latH))
    (ψ φ : HTest) :
    Tendsto (fun n => ∫ h, chr ψ (S03F1.comp hWin (mulChart (a n)) h) * chr φ h ∂gaussField hWin latH) atTop
      (𝓝 ((∫ h, chr ψ h ∂gaussField hWin latH) * ∫ h, chr φ h ∂gaussField hWin latH)) := by
  set μ := gaussField hWin latH with hμ
  by_cases hex : ∃ P, IsGaussField hWin latH P
  swap
  · have hd : μ = Measure.dirac 0 := by rw [hμ]; unfold gaussField; rw [dite_eq_right hex]
    have h0 : ∀ b : ℝ, 0 < b → ∀ χ : HTest, (S03F1.comp hWin (mulChart b) (0 : HField)) χ = 0 := by
      intro b hb χ
      obtain ⟨P, hP, -⟩ := dil_rule hb
      rw [hP]; rfl
    have h1 : ∀ χ : HTest, chr χ (0 : HField) = 1 := fun χ => by
      unfold chr cis
      rw [show (0 : HField) χ = 0 from rfl]; simp
    have h2 : ∀ n, chr ψ (S03F1.comp hWin (mulChart (a n)) (0 : HField)) = 1 := fun n => by
      unfold chr cis
      rw [h0 _ (ha n)]; simp
    rw [hd]
    have h3 : ∀ n, ∫ h, chr ψ (S03F1.comp hWin (mulChart (a n)) h) * chr φ h ∂Measure.dirac (0 : HField) = 1 := by
      intro n
      have hm : Measurable fun h : HField => chr ψ (S03F1.comp hWin (mulChart (a n)) h) * chr φ h :=
        ((meas_chr ψ).comp (meas_dil (ha n))).mul (meas_chr φ)
      rw [integral_dirac' (fun h : HField => chr ψ (S03F1.comp hWin (mulChart (a n)) h) * chr φ h) 0
        hm.stronglyMeasurable, h2, h1, one_mul]
    have h4 : ∀ χ : HTest, ∫ h, chr χ h ∂Measure.dirac (0 : HField) = 1 := fun χ => by
      rw [integral_dirac' _ _ (meas_chr χ).stronglyMeasurable, h1]
    simp_rw [h3, h4, one_mul]
    exact tendsto_const_nhds
  have hg : IsGaussField hWin latH μ := by
    rw [hμ]; unfold gaussField; rw [dite_eq_left hex]; exact hex.choose_spec
  have hch : ∀ χ : HTest, ∫ h, chr χ h ∂μ = Complex.exp (-(cov χ χ : ℂ) / 2) := by
    intro χ
    change ∫ h, cis (h χ) ∂μ = _
    rw [hg.2 χ]
    unfold charGaussian cov
    congr 1
    simp; ring
  choose P hP hPi using fun n => dil_rule (ha n)
  -- the law of the dilated field is that of the field
  have hsame : ∀ n, ∫ h, chr (P n ψ) h ∂μ = ∫ h, chr ψ h ∂μ := by
    intro n
    have h1 : ∫ h, chr (P n ψ) h ∂μ = ∫ h, chr ψ (S03F1.comp hWin (mulChart (a n)) h) ∂μ := by
      refine integral_congr_ae (ae_of_all _ fun h => ?_)
      change cis (h (P n ψ)) = cis (S03F1.comp hWin (mulChart (a n)) h ψ)
      rw [hP]
    have h2 := integral_map (μ := μ) (φ := S03F1.comp hWin (mulChart (a n))) (meas_dil (ha n)).aemeasurable
      (f := chr ψ) (meas_chr ψ).aestronglyMeasurable
    rw [(hinv _ (ha n)).2] at h2
    rw [h1, ← h2]
  have hprod : ∀ n, ∫ h, chr ψ (S03F1.comp hWin (mulChart (a n)) h) * chr φ h ∂μ
      = (∫ h, chr ψ h ∂μ) * (∫ h, chr φ h ∂μ) * Complex.exp (-(cov (P n ψ) φ : ℂ)) := by
    intro n
    have h1 : ∫ h, chr ψ (S03F1.comp hWin (mulChart (a n)) h) * chr φ h ∂μ = ∫ h, chr (P n ψ + φ) h ∂μ := by
      refine integral_congr_ae (ae_of_all _ fun h => ?_)
      change cis (S03F1.comp hWin (mulChart (a n)) h ψ) * cis (h φ) = cis (h (P n ψ + φ))
      rw [hP, map_add]
      unfold cis
      rw [← Complex.exp_add]
      congr 1
      push_cast; ring
    rw [h1, hch, cov_add, ← hsame n, hch, hch, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast; ring
  have hc0 : Tendsto (fun n => cov (P n ψ) φ) atTop (𝓝 0) := by
    refine Metric.tendsto_atTop.2 fun η hη => ?_
    obtain ⟨a0, ha00, h⟩ := cross_small ψ φ (η := η / 2) (by positivity)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (ha0.eventually_lt_const ha00)
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero]
    exact (h (a n) (ha n) (hN n hn) (P n ψ) fun F => hPi n F ψ).trans_lt (by linarith)
  simp_rw [hprod]
  have h1 : Tendsto (fun n => Complex.exp (-(cov (P n ψ) φ : ℂ))) atTop (𝓝 1) := by
    have h2 : Tendsto (fun n => Complex.exp (-(cov (P n ψ) φ : ℂ))) atTop (𝓝 (Complex.exp (-((0 : ℝ) : ℂ)))) :=
      (Complex.continuous_exp.tendsto _).comp ((Complex.continuous_ofReal.tendsto _).comp hc0).neg
    simpa using h2
  simpa using h1.const_mul ((∫ h, chr ψ h ∂μ) * ∫ h, chr φ h ∂μ)

end MoT.Pf.S24_N14
