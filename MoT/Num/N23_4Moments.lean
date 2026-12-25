import MoT.Num.N23_4Pieces
import MoT.Num.N23_4Isotropy
import MoT.Pf.S23_P7
import MoT.Pf.S17_N1
import MoT.Pf.S17_N17_3b

/-! # Proposition 23.4 (c): the diameter of `ξ [0,1]` has all moments

If the diameter is at least `2^(m+2)`, an initial piece reaches radius `2^m`. It has area at most one, so the packing
lemma at the scale `2^m` forces its constant to be at least `2^m`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical RealInnerProductSpace
open IGBlueprint

namespace MoT.N23.Mom

/-- A curve from the origin whose diameter over `[0,1]` is at least `2^(m+2)` has an initial piece of diameter at least
`2^m` in the disk of radius `2^m`. -/
lemma first_exit (c : Contour) (hc : Continuous c.η) (h0 : c.η 0 = 0) (m : ℕ)
    (hD : (2 : ℝ) ^ (m + 2) ≤ Metric.diam (c.interval 0 1)) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ c.interval 0 s ⊆ Metric.closedBall 0 ((2 : ℝ) ^ m) ∧
      (2 : ℝ) ^ m ≤ Metric.diam (c.interval 0 s) := by
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  set S : Set ℝ := Icc 0 1 ∩ {t | (2 : ℝ) ^ m ≤ ‖c.η t‖} with hS
  have hne : S.Nonempty := by
    by_contra h
    have hb : c.interval 0 1 ⊆ Metric.closedBall 0 ((2 : ℝ) ^ m) := by
      rintro _ ⟨t, ht, rfl⟩
      rw [mem_closedBall_zero_iff]
      exact le_of_not_ge fun hm => h ⟨t, ht, hm⟩
    have := (Metric.diam_mono hb Metric.isBounded_closedBall).trans (Metric.diam_closedBall h2.le)
    have e : (2 : ℝ) ^ (m + 2) = 4 * 2 ^ m := by ring
    linarith
  have hcl : IsClosed S := isClosed_Icc.inter (isClosed_le continuous_const hc.norm)
  have hbd : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
  have hs : sInf S ∈ S := hcl.csInf_mem hne hbd
  have hs0 : 0 < sInf S := by
    refine lt_of_le_of_ne hs.1.1 fun h => ?_
    have := hs.2
    rw [mem_ofPred_eq, ← h, h0, norm_zero] at this
    linarith
  refine ⟨sInf S, hs0, hs.1.2, ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    have hsub : Ico 0 (sInf S) ⊆ {t | ‖c.η t‖ ≤ 2 ^ m} := fun u hu => show ‖c.η u‖ ≤ 2 ^ m from le_of_not_ge fun hm =>
      not_le.2 hu.2 (csInf_le hbd ⟨⟨hu.1, hu.2.le.trans hs.1.2⟩, hm⟩)
    have := (isClosed_le hc.norm continuous_const).closure_subset_iff.2 hsub
    rw [closure_Ico hs0.ne] at this
    rw [mem_closedBall_zero_iff]
    exact this ht
  · have hb : Bornology.IsBounded (c.interval 0 (sInf S)) := (isCompact_Icc.image hc).isBounded
    have h := Metric.dist_le_diam_of_mem hb (mem_image_of_mem c.η (right_mem_Icc.2 hs0.le))
      (mem_image_of_mem c.η (left_mem_Icc.2 hs0.le))
    rw [h0, dist_zero_right] at h
    exact hs.2.trans h

end MoT.N23.Mom

namespace MoT.N23

variable (γ : ℝ) (hγ : γ ∈ Ioo 0 2)

include hγ

/-- (c) The diameter of `ξ [0,1]` has all moments (packing lemma). -/
theorem n23_4_moments (n : ℕ) : ∫⁻ c, ENNReal.ofReal (Metric.diam (c.interval 0 1) ^ n) ∂Sfc.curveLaw γ < ⊤ := by
  have hP : IsProbabilityMeasure (Sfc.curveLaw γ) := MoT.Pf.S17_N17_3b.curve_prob hγ
  obtain ⟨C, hCm, hC1, hCp, -, hlaw, hdisk⟩ := MoT.Pf.S23_P7.P7_packing γ hγ
  have e : contourLaw (γ ^ 2) = Sfc.curveLaw γ := rfl
  rw [e] at hCp hlaw hdisk
  set μ := Sfc.curveLaw γ with hμ
  set S : ℕ → Contour → Contour := fun m c =>
    MoT.Sfc.retime (MoT.Sfc.dilate ((2 : ℂ) ^ (m : ℤ))⁻¹ c) fun t => (4 : ℝ) ^ (m : ℤ) * t with hSdef
  have hS : ∀ m, μ.map (S m) = μ := fun m => hlaw (m : ℤ)
  have hSm : ∀ m, AEMeasurable (S m) μ := fun m => by
    have hz : ((2 : ℂ) ^ (m : ℤ))⁻¹ ≠ 0 := inv_ne_zero (zpow_ne_zero _ two_ne_zero)
    have h4 : (4 : ℝ) ^ (m : ℤ) ≠ 0 := zpow_ne_zero _ (by norm_num)
    refine (Iso.measurable_contour _ (fun t => (Iso.measurable_eta _).const_mul _) fun c =>
      ⟨fun hc => ?_, fun hc => continuous_const.mul (hc.comp (continuous_const.mul continuous_id))⟩).aemeasurable
    have h' := (continuous_const (y := (((2 : ℂ) ^ (m : ℤ))⁻¹)⁻¹)).mul
      (hc.comp (continuous_id.div_const ((4 : ℝ) ^ (m : ℤ))))
    refine h'.congr fun t => ?_
    change (((2 : ℂ) ^ (m : ℤ))⁻¹)⁻¹ * (((2 : ℂ) ^ (m : ℤ))⁻¹ *
      c.η ((4 : ℝ) ^ (m : ℤ) * (t / (4 : ℝ) ^ (m : ℤ)))) = c.η t
    rw [inv_mul_cancel_left₀ hz, mul_div_cancel₀ _ h4]
  set B : ℕ → Set Contour := fun m => {c | (2 : ℝ) ^ m ≤ C c} with hB
  have hBm : ∀ m, MeasurableSet (B m) := fun m => measurableSet_le measurable_const hCm
  set w : ℕ → ℝ≥0∞ := fun m => ENNReal.ofReal (2 ^ ((m + 3) * n)) with hw
  have hae : ∀ᵐ c ∂μ, ENNReal.ofReal (Metric.diam (c.interval 0 1) ^ n)
      ≤ ENNReal.ofReal (4 ^ n) + ∑' m, (B m).indicator (fun _ => w m) (S m c) := by
    filter_upwards [MoT.Pf.S17_N1.n17_1 γ hγ, hdisk] with c hA hd
    set D := Metric.diam (c.interval 0 1) with hD
    have hD0 : 0 ≤ D := Metric.diam_nonneg
    rcases lt_or_ge D 4 with h4 | h4
    · exact (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hD0 h4.le n)).trans le_self_add
    obtain ⟨m, h1, h2⟩ := exists_nat_pow_near (x := D / 4) (y := (2 : ℝ)) (by linarith) one_lt_two
    have hlow : (2 : ℝ) ^ (m + 2) ≤ D := by
      have e : (2 : ℝ) ^ (m + 2) = 4 * 2 ^ m := by ring
      linarith
    have hup : D ≤ (2 : ℝ) ^ (m + 3) := by
      have e : (2 : ℝ) ^ (m + 3) = 4 * 2 ^ (m + 1) := by ring
      linarith
    have h0 : c.η 0 = 0 := by
      have hne : (c.η ⁻¹' {0}).Nonempty := hA.1.2.1 0
      have hbd : BddBelow (c.η ⁻¹' {0}) := by
        have hev : ∀ᶠ t in atBot, pt (c.η t) ≠ pt 0 := hA.1.1.2.1.eventually_ne (OnePoint.infty_ne_coe 0)
        obtain ⟨a, ha⟩ := eventually_atBot.1 hev
        refine ⟨a, fun t ht => le_of_not_ge fun hta => ha t hta ?_⟩
        rw [show c.η t = 0 from ht]
      have hmem := (isClosed_singleton.preimage hA.1.1.1).csInf_mem hne hbd
      rw [show sInf (c.η ⁻¹' {0}) = 0 from hA.2.1] at hmem
      exact hmem
    obtain ⟨s, hs0, hs1, hsub, hdiam⟩ := Mom.first_exit c hA.1.1.1 h0 m hlow
    have hmem : S m c ∈ B m := by
      have h2m : (0 : ℝ) < 2 ^ m := by positivity
      have hz : ((2 : ℝ) ^ (m : ℤ)) = 2 ^ m := zpow_natCast _ _
      obtain ⟨z, hz'⟩ := hd (m : ℤ) 0 s hs0 (by
          rw [hz]
          exact hsub.trans (Metric.closedBall_subset_closedBall (by linarith)))
        (lt_of_lt_of_le h2m hdiam)
      rw [hz] at hz'
      change (2 : ℝ) ^ m ≤ C (S m c)
      by_contra hlt
      rw [not_le] at hlt
      have hC0 : 0 < C (S m c) := zero_lt_one.trans_le (hC1 _)
      set r := (2 : ℝ) ^ m * (Metric.diam (c.interval 0 s) / 2 ^ m) ^ (5 / 4 : ℝ) / C (S m c) with hr
      have hr1 : 1 ≤ r := by
        rw [hr, le_div_iff₀ hC0, one_mul]
        refine hlt.le.trans (le_mul_of_one_le_right h2m.le ?_)
        exact Real.one_le_rpow ((one_le_div h2m).2 hdiam) (by norm_num)
      have hv : volume (Metric.ball z r) ≤ 1 := by
        refine (measure_mono hz').trans ?_
        rw [hA.1.2.2 0 s hs0.le, sub_zero]
        exact ENNReal.ofReal_le_one.2 hs1
      rw [Complex.volume_ball] at hv
      have h3 : (1 : ℝ≥0∞) < ENNReal.ofReal r ^ 2 * NNReal.pi := by
        have hpi : (1 : ℝ≥0∞) < NNReal.pi := by
          rw [← ENNReal.coe_one, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, NNReal.coe_one, NNReal.coe_real_pi]
          linarith [Real.pi_gt_three]
        refine hpi.trans_le (le_mul_of_one_le_left' (one_le_pow₀ ?_))
        exact ENNReal.one_le_ofReal.2 hr1
      exact absurd hv (not_le.2 h3)
    refine le_trans ?_ le_add_self
    refine le_trans ?_ (ENNReal.le_tsum m)
    rw [indicator_of_mem hmem]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [pow_mul]
    exact pow_le_pow_left₀ hD0 hup n
  set M : ℝ≥0∞ := ∫⁻ c, ENNReal.ofReal (C c ^ ((n : ℝ) + 1)) ∂μ with hM
  have hMt : M < ⊤ := hCp _ (by positivity)
  have hmarkov : ∀ m : ℕ, ENNReal.ofReal (2 ^ (m * (n + 1))) * μ (B m) ≤ M := by
    intro m
    refine le_trans ?_ (mul_meas_ge_le_lintegral₀ (hCm.pow_const _).ennreal_ofReal.aemeasurable
      (ENNReal.ofReal (2 ^ (m * (n + 1)))))
    refine mul_le_mul_right (measure_mono fun c hc => ?_) _
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, pow_mul]
    exact pow_le_pow_left₀ (by positivity) hc _
  have hterm : ∀ m, ∫⁻ c, (B m).indicator (fun _ => w m) (S m c) ∂μ
      ≤ ENNReal.ofReal (8 ^ n) * M * (2 : ℝ≥0∞)⁻¹ ^ m := by
    intro m
    have h1 : ∫⁻ c, (B m).indicator (fun _ => w m) (S m c) ∂μ = w m * μ (B m) := by
      have h2 := lintegral_map' (μ := μ) (g := S m) (f := (B m).indicator fun _ => w m)
        (measurable_const.indicator (hBm m)).aemeasurable (hSm m)
      rw [hS m] at h2
      rw [← h2, lintegral_indicator_const (hBm m)]
    have hw' : w m = ENNReal.ofReal (8 ^ n) * (2 : ℝ≥0∞)⁻¹ ^ m * ENNReal.ofReal (2 ^ (m * (n + 1))) := by
      have e2 : (2 : ℝ≥0∞)⁻¹ ^ m = ENNReal.ofReal ((2 : ℝ)⁻¹ ^ m) := by
        rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
      rw [e2, hw, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine congrArg _ ?_
      have e3 : (2 : ℝ) ^ ((m + 3) * n) = 8 ^ n * (2 ^ m) ^ n := by
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_mul, ← pow_mul, ← pow_add]
        congr 1
        ring
      have e4 : (2 : ℝ) ^ (m * (n + 1)) = (2 ^ m) ^ n * 2 ^ m := by
        rw [← pow_mul, ← pow_add]
        congr 1
      rw [e3, e4, inv_pow]
      field_simp
    rw [h1, hw', mul_assoc]
    refine (mul_le_mul_right (hmarkov m) _).trans_eq ?_
    ring
  have hmeas : ∀ m, AEMeasurable (fun c => (B m).indicator (fun _ => w m) (S m c)) μ := fun m =>
    (measurable_const.indicator (hBm m)).comp_aemeasurable (hSm m)
  refine lt_of_le_of_lt (lintegral_mono_ae hae) ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, lintegral_tsum hmeas]
  refine ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ?_⟩
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum hterm) ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hMt) ENNReal.ofNat_lt_top

end MoT.N23
