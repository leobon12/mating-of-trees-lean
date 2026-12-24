import IGBlueprint.Lib.N73_1FinSym
import MoT.S03F3C
import MoT.S04L4B

/-!
# 22.G8, part W: the radial path at a far place is above any level on a whole band, with probability close to one half
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.S22G8
open S04L4

/-- `N(0,v)(-∞, c) ≤ 1/2 + c/√v`. -/
theorem gauss_low {v : ℝ≥0} (hv : v ≠ 0) {c : ℝ} (hc : 0 ≤ c) : gaussianReal 0 v (Iio c) ≤ ENNReal.ofReal (1 / 2 + c / √v) := by
  have hv0 : (0 : ℝ) < v := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
  haveI := noAtoms_gaussianReal (μ := 0) hv
  have h1 : gaussianReal 0 v (Iio 0) = gaussianReal 0 v (Ioi 0) := by
    have := gaussianReal_map_neg (μ := 0) (v := v)
    rw [neg_zero] at this
    conv_lhs => rw [← this, Measure.map_apply measurable_neg measurableSet_Iio]
    congr 1; ext x; simp
  have h2 : (gaussianReal 0 v).real (Iio 0) ≤ 1 / 2 := by
    have h3 : (gaussianReal 0 v).real (Iio 0) + (gaussianReal 0 v).real (Ioi 0) ≤ 1 := by
      rw [← measureReal_union (show Disjoint (Iio (0 : ℝ)) (Ioi 0) from disjoint_left.2 fun x (hx : x < 0) (hx' : 0 < x) => lt_asymm hx hx') measurableSet_Ioi]
      exact measureReal_le_one
    have h4 : (gaussianReal 0 v).real (Iio 0) = (gaussianReal 0 v).real (Ioi 0) := congrArg ENNReal.toReal h1
    linarith
  have h5 : gaussianReal 0 v (Ico 0 c) ≤ ENNReal.ofReal (c / √v) := by
    rw [gaussianReal_apply 0 hv]
    have hb : ∀ x, gaussianPDF 0 v x ≤ ENNReal.ofReal (1 / √v) := fun x => by
      refine ENNReal.ofReal_le_ofReal ?_
      unfold gaussianPDFReal
      have e1 : Real.exp (-(x - 0) ^ 2 / (2 * v)) ≤ 1 := Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (x - 0)]) (by positivity))
      have e2 : √(v : ℝ) ≤ √(2 * π * v) := Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_three])
      calc _ ≤ (√(2 * π * v))⁻¹ * 1 := by gcongr
        _ ≤ _ := by rw [mul_one, one_div]; exact inv_anti₀ (Real.sqrt_pos.2 hv0) e2
    refine (lintegral_mono hb).trans ?_
    rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ico, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by rw [one_div, inv_mul_eq_div])
  calc gaussianReal 0 v (Iio c) ≤ gaussianReal 0 v (Iio 0 ∪ Ico 0 c) := measure_mono fun x hx => by
        rcases lt_or_ge x 0 with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h, hx⟩
    _ ≤ gaussianReal 0 v (Iio 0) + gaussianReal 0 v (Ico 0 c) := measure_union_le _ _
    _ ≤ ENNReal.ofReal (1 / 2) + ENNReal.ofReal (c / √v) := by
        refine add_le_add ?_ h5
        rw [← ENNReal.ofReal_toReal (measure_ne_top (gaussianReal 0 v) (Iio 0))]
        exact ENNReal.ofReal_le_ofReal h2
    _ = _ := (ENNReal.ofReal_add (by norm_num) (by positivity)).symm

/-- Brownian motion is above the level `M` on the whole band `[s, s+r]`, except with probability `0.6`. -/
theorem brown_big (M : ℝ) {r : ℝ≥0} (hr : 0 < r) : ∃ s₀ : ℝ≥0, ∀ s ≥ s₀,
    wiener {w | ∃ u ≤ r, √2 * w (s + u) < M} ≤ ENNReal.ofReal (6 / 10) := by
  have htail : Tendsto (fun l : ℝ => S03F3.tailK * Real.exp (-l)) atTop (𝓝 (S03F3.tailK * 0)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul _
  rw [mul_zero] at htail
  obtain ⟨l, hl⟩ := (htail.eventually_le_const (show (0 : ℝ) < 5 / 100 by norm_num)).exists
  set c : ℝ := max 0 (M / √2 + l * √r) with hc
  have hc0 : 0 ≤ c := le_max_left _ _
  refine ⟨(400 * c ^ 2 + 1).toNNReal, fun s hs => ?_⟩
  have hs1 : 400 * c ^ 2 + 1 ≤ (s : ℝ) := Real.toNNReal_le_iff_le_coe.1 hs
  have hs0 : (0 : ℝ) < s := by nlinarith [sq_nonneg c]
  have hs' : s ≠ 0 := (NNReal.coe_pos.1 hs0).ne'
  have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  have hsub : {w : HalfPath | ∃ u ≤ r, √2 * w (s + u) < M} ⊆
      (fun w : HalfPath => w s) ⁻¹' Iio c ∪ S04L1.incr s ⁻¹' {w | ∃ u ≤ r, l * √r < |w u|} := by
    rintro w ⟨u, hu, h⟩
    by_contra hn
    rw [mem_union, not_or] at hn
    have h3 : c ≤ w s := not_lt.1 hn.1
    have h4 : |w (s + u) - w s| ≤ l * √r := not_lt.1 fun h5 => hn.2 ⟨u, hu, h5⟩
    have h5 := (abs_le.1 h4).1
    have h6 := (le_max_right 0 (M / √2 + l * √r)).trans h3
    have h7 : M / √2 ≤ w (s + u) := by linarith
    rw [div_le_iff₀ h2] at h7
    linarith
  have hi := S04L1.measurable_incr s
  have e1 : wiener ((fun w : HalfPath => w s) ⁻¹' Iio c) = gaussianReal 0 s (Iio c) := by
    rw [S04L1.wiener_eq, ← S04L1.map_eval s, Measure.map_apply (S04L1.measurable_eval s) measurableSet_Iio]
  have hO : MeasurableSet {w : HalfPath | ∃ u ≤ r, l * √r < |w u|} := by
    have e : {w : HalfPath | ∃ u ≤ r, l * √r < |w u|} = ⋃ u ∈ Iic r, {w : HalfPath | l * √r < |w u|} := by ext w; simp
    rw [e]
    exact (isOpen_biUnion fun u _ => isOpen_lt continuous_const (continuous_eval_const u).abs).measurableSet
  have e2 : wiener (S04L1.incr s ⁻¹' {w | ∃ u ≤ r, l * √r < |w u|}) = wiener {w | ∃ u ≤ r, l * √r < |w u|} := by
    rw [S04L1.wiener_eq, ← Measure.map_apply hi hO, S04L1.map_incr]
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [e1, e2]
  refine (add_le_add (gauss_low hs' hc0) (S03F3.wiener_tail hr l)).trans ?_
  have h8 : c / √s ≤ 5 / 100 := by
    rw [div_le_iff₀ (Real.sqrt_pos.2 hs0)]
    have : 20 * c ≤ √s := Real.le_sqrt_of_sq_le (by nlinarith)
    linarith
  rw [← ENNReal.ofReal_add (by positivity) (mul_nonneg S03F3.tailK_nonneg (Real.exp_pos _).le)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- The set of paths which are at least `M` on the band. -/
def high (M T R : ℝ) : Set C(ℝ, ℝ) := {X | ∀ x ∈ Icc (T - R) (T + R), M ≤ X x}

theorem measurableSet_high (M T R : ℝ) : MeasurableSet (high M T R) := by
  have e : high M T R = ⋂ x ∈ Icc (T - R) (T + R), {X : C(ℝ, ℝ) | M ≤ X x} := by ext X; simp [high]
  rw [e]
  exact (isClosed_biInter fun x _ => isClosed_le continuous_const (continuous_eval_const x)).measurableSet

/-- **The radial path of the first-hit chart**, `d ≥ 0`. -/
theorem rad_big {d : ℝ} (hd : 0 ≤ d) (M : ℝ) {R : ℝ} (hR : 0 < R) : ∃ T₀ : ℝ, ∀ T ≥ T₀, radF 2 d (high M T R)ᶜ ≤ ENNReal.ofReal (6 / 10) := by
  obtain ⟨s₀, hs₀⟩ := brown_big M (r := (2 * R).toNNReal) (Real.toNNReal_pos.2 (by linarith))
  refine ⟨s₀ + R, fun T hT => ?_⟩
  have hTR : (s₀ : ℝ) ≤ T - R := by linarith
  have h0 : 0 ≤ T - R := s₀.2.trans hTR
  have hmp := (mp_two (Dl 2 d) (Cl 2 d)).comp (mp_hp 2 d)
  have e : radF 2 d (high M T R)ᶜ = twoSided ((two ∘ hp 2 d) ⁻¹' (high M T R)ᶜ) :=
    (hmp.measure_preimage (measurableSet_high M T R).compl.nullMeasurableSet).symm
  rw [e]
  set S : Set HalfPath := {w | ∃ u ≤ (2 * R).toNNReal, √2 * w ((T - R).toNNReal + u) < M} with hS
  have hSm : MeasurableSet S := by
    have e : S = ⋃ u ∈ Iic (2 * R).toNNReal, {w : HalfPath | √2 * w ((T - R).toNNReal + u) < M} := by ext w; simp [hS]
    rw [e]
    exact (isOpen_biUnion fun u _ => isOpen_lt (f := fun w : HalfPath => √2 * w ((T - R).toNNReal + u)) (continuous_const.mul (continuous_eval_const _)) continuous_const).measurableSet
  have hle : (two ∘ hp 2 d) ⁻¹' (high M T R)ᶜ ≤ᵐ[twoSided] (fun b : TwoSided => b.1) ⁻¹' S := by
    filter_upwards [S04B1.ae_zero 2 d] with b hb hbad
    have h1 : ¬ ∀ x ∈ Icc (T - R) (T + R), M ≤ two (hp 2 d b) x := hbad
    push Not at h1
    obtain ⟨x, hx, hlt⟩ := h1
    have hx0 : 0 ≤ x := h0.trans hx.1
    rw [two_nonneg (p := (hp 2 d b).1) (r := (hp 2 d b).2) hb.2 hx0] at hlt
    have h2 : (hp 2 d b).1 x.toNNReal = 0 + √2 * b.1 x.toNNReal + d * (x.toNNReal : ℝ) := rfl
    have h3 : (T - R).toNNReal + (x - (T - R)).toNNReal = x.toNNReal := by
      rw [← Real.toNNReal_add h0 (by linarith [hx.1])]; congr 1; ring
    refine ⟨(x - (T - R)).toNNReal, Real.toNNReal_le_toNNReal (by linarith [hx.2]), ?_⟩
    rw [h3]
    have h4 : 0 ≤ d * (x.toNNReal : ℝ) := mul_nonneg hd (NNReal.coe_nonneg _)
    linarith
  refine (measure_mono_ae hle).trans ?_
  rw [S04B1.measurePreserving_fst₁.measure_preimage hSm.nullMeasurableSet]
  exact hs₀ _ (NNReal.coe_le_coe.1 (by rwa [Real.coe_toNNReal _ h0]))

end MoT.S22G8
