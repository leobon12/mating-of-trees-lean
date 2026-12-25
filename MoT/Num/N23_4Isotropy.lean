import MoT.Num.N23_4Pieces
import MoT.Pf.S17_N1
import MoT.Pf.S17_N17_3b

/-! # Proposition 23.4 (e): second moment and isotropy of `ξ(1)`

The second moment is taken from the moments of the diameter (the statement of `n23_4_moments` at `n = 2`), isotropy from
the rotation invariance of the law, and positivity of the variance from the dilation invariance. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical RealInnerProductSpace
open IGBlueprint

namespace MoT.N23.Iso

lemma measurable_eta (u : ℝ) : Measurable fun c : Contour => c.η u :=
  (measurable_pi_apply u).comp (measurable_fst.comp (comap_measurable _))

/-- A map of contours is measurable if its values are and it keeps continuity. -/
lemma measurable_contour (F : Contour → Contour) (h : ∀ t, Measurable fun c => (F c).η t)
    (hc : ∀ c, Continuous (F c).η ↔ Continuous c.η) : Measurable F := by
  have hdm : Measurable fun c : Contour => decide (Continuous c.η) := measurable_snd.comp (comap_measurable _)
  have e : (fun c : Contour => decide (Continuous (F c).η)) = fun c => decide (Continuous c.η) :=
    funext fun c => decide_eq_decide.2 (hc c)
  refine measurable_comap_iff.2 (Measurable.prodMk (measurable_pi_iff.2 h) ?_)
  change Measurable fun c => decide (Continuous (F c).η)
  rw [e]
  exact hdm

/-- A centred contour starts at the origin. -/
lemma eta_zero {c : Contour} (h : c.atArea) (hc : c.centered) : c.η 0 = 0 := by
  have hne : (c.η ⁻¹' {0}).Nonempty := h.2.1 0
  have hcl : IsClosed (c.η ⁻¹' {0}) := isClosed_singleton.preimage h.1.1
  have hbd : BddBelow (c.η ⁻¹' {0}) := by
    have hev : ∀ᶠ t in atBot, pt (c.η t) ≠ pt 0 := h.1.2.1.eventually_ne (OnePoint.infty_ne_coe 0)
    obtain ⟨a, ha⟩ := eventually_atBot.1 hev
    refine ⟨a, fun t ht => le_of_not_ge fun hta => ha t hta ?_⟩
    rw [show c.η t = 0 from ht]
  have hmem := hcl.csInf_mem hne hbd
  rw [show sInf (c.η ⁻¹' {0}) = 0 from hc] at hmem
  exact hmem

lemma integrable_sq {γ : ℝ} (hγ : γ ∈ Ioo 0 2)
    (hmom : ∫⁻ c, ENNReal.ofReal (Metric.diam (c.interval 0 1) ^ 2) ∂Sfc.curveLaw γ < ⊤) :
    Integrable (fun c : Contour => ‖c.η 1‖ ^ 2) (Sfc.curveLaw γ) := by
  have hm : AEStronglyMeasurable (fun c : Contour => ‖c.η 1‖ ^ 2) (Sfc.curveLaw γ) :=
    ((measurable_eta 1).norm.pow_const 2).aestronglyMeasurable
  refine ⟨hm, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun c => sq_nonneg _)).2
    (lt_of_le_of_lt (lintegral_mono_ae ?_) hmom)⟩
  filter_upwards [MoT.Pf.S17_N1.n17_1 γ hγ] with c hc
  refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
  have hb : Bornology.IsBounded (c.interval 0 1) := (isCompact_Icc.image hc.1.1.1).isBounded
  have h := Metric.dist_le_diam_of_mem hb (mem_image_of_mem c.η (right_mem_Icc.2 zero_le_one))
    (mem_image_of_mem c.η (left_mem_Icc.2 zero_le_one))
  rwa [eta_zero hc.1 hc.2.1, dist_zero_right] at h

/-- The variance of one coordinate. -/
def kappa (γ : ℝ) : ℝ := ∫ c, (c.η 1).re ^ 2 ∂Sfc.curveLaw γ

lemma isotropy {γ : ℝ} (hrot : ∀ θ : ℝ, (Sfc.curveLaw γ).map (Sfc.rotate θ) = Sfc.curveLaw γ) (v : ℂ) :
    ∫ c, ⟪v, c.η 1⟫ ^ 2 ∂Sfc.curveLaw γ = kappa γ * ‖v‖ ^ 2 := by
  set θ := Complex.arg v with hθ
  have hr : Measurable (Sfc.rotate θ) := by
    have hne : cis θ ≠ 0 := Complex.exp_ne_zero _
    refine measurable_contour _ (fun t => (measurable_eta t).const_mul _) fun c =>
      ⟨fun hc => ?_, fun hc => continuous_const.mul hc⟩
    have := (continuous_const (y := (cis θ)⁻¹)).mul hc
    exact this.congr fun t => by simp [Sfc.rotate, inv_mul_cancel_left₀ hne]
  have hfm : Measurable fun c : Contour => ⟪v, c.η 1⟫ ^ 2 := ((measurable_eta 1).const_inner (c := v)).pow_const 2
  conv_lhs => rw [← hrot θ]
  rw [integral_map hr.aemeasurable hfm.aestronglyMeasurable, kappa, mul_comm, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun c => ?_)
  have key : ∀ z : ℂ, ⟪v, cis θ * z⟫ = ‖v‖ * z.re := by
    intro z
    have hv : v = (‖v‖ : ℂ) * cis θ := (Complex.norm_mul_exp_arg_mul_I v).symm
    have h1 : cis θ * (starRingEnd ℂ) (cis θ) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, cis, Complex.norm_exp_ofReal_mul_I]
      norm_num
    have h2 : cis θ * z * (starRingEnd ℂ) v = (‖v‖ : ℂ) * z := by
      conv_lhs => rw [hv]
      rw [map_mul, Complex.conj_ofReal]
      linear_combination (‖v‖ : ℂ) * z * h1
    rw [Complex.inner, h2, Complex.re_ofReal_mul]
  change ⟪v, cis θ * c.η 1⟫ ^ 2 = ‖v‖ ^ 2 * (c.η 1).re ^ 2
  rw [key, mul_pow]

lemma kappa_pos {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (hrot : ∀ θ : ℝ, (Sfc.curveLaw γ).map (Sfc.rotate θ) = Sfc.curveLaw γ)
    (hscale : ∀ a : ℝ, 0 < a → (Sfc.curveLaw γ).map (scale a) = Sfc.curveLaw γ)
    (hint : Integrable (fun c : Contour => ‖c.η 1‖ ^ 2) (Sfc.curveLaw γ)) : 0 < kappa γ := by
  have hP : IsProbabilityMeasure (Sfc.curveLaw γ) := MoT.Pf.S17_N17_3b.curve_prob hγ
  refine lt_of_le_of_ne (integral_nonneg fun _ => sq_nonneg _) fun h0 => ?_
  have hcoord : ∀ v : ℂ, ‖v‖ = 1 → ∀ᵐ c ∂Sfc.curveLaw γ, ⟪v, c.η 1⟫ = 0 := by
    intro v hv
    have hi : Integrable (fun c : Contour => ⟪v, c.η 1⟫ ^ 2) (Sfc.curveLaw γ) := by
      refine hint.mono' (((measurable_eta 1).const_inner (c := v)).pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun c => ?_)
      rw [Real.norm_eq_abs, abs_pow]
      refine pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans_eq ?_) 2
      rw [hv, one_mul]
    have h := isotropy hrot v
    rw [← h0, zero_mul] at h
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi).1 h] with c hc
    exact pow_eq_zero_iff two_ne_zero |>.1 hc
  have h1 : ∀ᵐ c ∂Sfc.curveLaw γ, c.η 1 = 0 := by
    filter_upwards [hcoord 1 norm_one, hcoord Complex.I Complex.norm_I] with c a b
    apply Complex.ext
    · simpa [Complex.inner] using a
    · simpa [Complex.inner] using b
  have hq : ∀ q : ℚ, 0 < q → ∀ᵐ c ∂Sfc.curveLaw γ, c.η q = 0 := by
    intro q hq
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    set a : ℝ := (Real.sqrt q)⁻¹ with ha
    have ha0 : 0 < a := inv_pos.2 (Real.sqrt_pos.2 hq')
    have hs : AEMeasurable (scale a) (Sfc.curveLaw γ) := by
      have hne : (a : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
      refine (measurable_contour _ (fun t => (measurable_eta _).const_mul _) fun c =>
        ⟨fun hc => ?_, fun hc => continuous_const.mul (hc.comp (continuous_id.div_const _))⟩).aemeasurable
      have h' := (continuous_const (y := (a : ℂ)⁻¹)).mul (hc.comp (continuous_id.mul (continuous_const (y := a ^ 2))))
      refine h'.congr fun t => ?_
      simp [scale, inv_mul_cancel_left₀ hne, ha0.ne']
    have h := ae_of_ae_map (p := fun c : Contour => c.η 1 = 0) hs (by rw [hscale a ha0]; exact h1)
    filter_upwards [h] with c hc
    have e : (1 : ℝ) / a ^ 2 = q := by
      rw [ha, inv_pow, Real.sq_sqrt hq'.le, one_div, inv_inv]
    change (a : ℂ) * c.η (1 / a ^ 2) = 0 at hc
    rw [e] at hc
    exact (mul_eq_zero.1 hc).resolve_left (by exact_mod_cast ha0.ne')
  have hall : ∀ᵐ c ∂Sfc.curveLaw γ, ∀ q : ℚ, 0 < q → c.η q = 0 := by
    rw [ae_all_iff]
    intro q
    by_cases h : 0 < q
    · exact (hq q h).mono fun c hc _ => hc
    · exact Eventually.of_forall fun c h' => absurd h' h
  have hF : ∀ᵐ c ∂Sfc.curveLaw γ, False := by
    filter_upwards [hall, MoT.Pf.S17_N1.n17_1 γ hγ] with c hc hA
    have hsub : c.interval 1 2 ⊆ {0} := by
      rintro _ ⟨t, ht, rfl⟩
      have hcl : IsClosed {x : ℝ | c.η x = 0} := isClosed_eq hA.1.1.1 continuous_const
      have hrat : Ioi (0 : ℝ) ∩ range ((↑) : ℚ → ℝ) ⊆ {x : ℝ | c.η x = 0} := by
        rintro _ ⟨hx, q, rfl⟩
        exact hc q (by exact_mod_cast (mem_Ioi.1 hx))
      have ht0 : t ∈ Ioi (0 : ℝ) := lt_of_lt_of_le zero_lt_one ht.1
      exact hcl.closure_subset_iff.2 hrat
        ((Rat.denseRange_cast (𝕜 := ℝ)).open_subset_closure_inter isOpen_Ioi ht0)
    have hv := hA.1.2.2 1 2 one_le_two
    rw [measure_mono_null hsub (measure_singleton 0)] at hv
    norm_num at hv
  have : (ae (Sfc.curveLaw γ)).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero _)
  exact hF.exists.elim fun _ h => h

end MoT.N23.Iso
