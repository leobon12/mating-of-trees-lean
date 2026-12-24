import MoT.SrfOpen
import IGBlueprint.Lib.N27_1TotalField
import MoT.Anc_3_1
import MoT.Anc_3_text
import MoT.Anc_3_text2

/-!
# 22.G3: negative moments of the length of a unit band of the lateral field

The band at `0` comes from the negative moments of the length of a short interval (`anc_3_text_negLength`): the lateral field
differs from the Gaussian field by a continuous function which is bounded on the band. The other bands come from the invariance
of the law of the lateral field under dilations (`anc_3_text_symm`) and the rule of the length under charts (`anc_3_1`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Topology

namespace MoT.Pf.S22_G3

open MoT MoT.Anc

/-- The radial correction of the lateral field. -/
def corrFun (γ : ℝ) : ℂ → ℝ := fun z => 0 - Q γ * Real.log ‖z‖

theorem latField_eq (γ : ℝ) (Y : HField) : latField γ Y = Y + regular hWin (corrFun γ) := rfl

theorem corrFun_cont (γ : ℝ) : ContinuousOn (corrFun γ) ({0}ᶜ : Set ℂ) :=
  continuousOn_const.sub (continuousOn_const.mul
    (continuous_norm.continuousOn.log fun _ hz => norm_ne_zero_iff.2 hz))

theorem win_ne {z : ℂ} (hz : z ∈ points hWin) : z ≠ 0 := by
  rintro rfl
  have h : (0 : ℝ) < (0 : ℂ).im := hz
  simp at h

theorem points_sub (γ : ℝ) : ContinuousOn (corrFun γ) (points hWin ∪ onLine {0}ᶜ) := by
  refine (corrFun_cont γ).mono ?_
  rintro z (hz | ⟨t, ht, rfl⟩)
  · exact win_ne hz
  · exact Complex.ofReal_ne_zero.2 ht

theorem flat : FlatEdge hWin {0}ᶜ := ⟨isOpen_compl_singleton, fun _ _ => ⟨1, one_pos, by
  rw [inter_comm]; rfl⟩⟩

theorem loc_int (γ : ℝ) : LocallyIntegrableOn (corrFun γ) (points hWin) :=
  ((corrFun_cont γ).mono fun _ hz => win_ne hz).locallyIntegrableOn hWin.isOpen.measurableSet

/-- The lateral field is a chart image, hence a measurable function of the field. -/
theorem latField_eq_pull (γ : ℝ) (Y : HField) : latField γ Y = pullAdd hWin id (corrFun γ) Y := by
  have h1 : pullAdd hWin id (fun _ => 0) (Y + regular hWin (corrFun γ)) =
      pullAdd hWin id (fun z => 0 + corrFun γ (id z)) Y :=
    Lib.N27_1.TotalField.pullAdd_add_regular differentiable_id.differentiableOn Function.injective_id.injOn
      (mapsTo_id _) continuousOn_const ((corrFun_cont γ).mono fun _ hz => win_ne hz) (loc_int γ) Y
  have h2 (k : HField) : pullAdd hWin id (fun _ => 0) k = k := by
    refine Eq.trans ?_ (chg_id γ k)
    exact Lib.N21_2Fin.pullAdd_congr_window k (fun _ _ => rfl) fun z _ => by simp [corr, deriv_id]
  rw [latField_eq, ← h2 (Y + regular hWin (corrFun γ)), h1]
  simp

theorem measurable_latField (γ : ℝ) : Measurable (latField γ : HField → HField) := by
  rw [show (latField γ : HField → HField) = pullAdd hWin id (corrFun γ) from
    funext (latField_eq_pull γ)]
  exact Lib.N25_6.measurable_pullAdd_window differentiable_id.differentiableOn Function.injective_id.injOn
    (mapsTo_id _) ((corrFun_cont γ).mono fun _ hz => win_ne hz)

/-- Dilating the field and then taking the lateral field is the coordinate change of the lateral field. -/
theorem latField_comp (γ : ℝ) {a : ℝ} (ha : 0 < a) (Y : HField) :
    latField γ (S03F1.comp hWin (mulChart a) Y) = chg γ hWin (mulChart a) (latField γ Y) := by
  have hf := conf_mul_half ha
  have hb : ContinuousOn (corr γ (mulChart a)) (points hWin) := hf.corr_cont γ
  have hu : ContinuousOn (corrFun γ) (points hWin) := (corrFun_cont γ).mono fun _ hz => win_ne hz
  have huf : ContinuousOn (fun z => corrFun γ (mulChart a z)) (points hWin) :=
    hu.comp hf.diff.continuousOn hf.maps
  have h1 : chg γ hWin (mulChart a) (latField γ Y) =
      pullAdd hWin (mulChart a) (corrFun γ) Y := by
    unfold chg
    rw [latField_eq, Lib.N27_1.TotalField.pullAdd_add_regular hf.diff hf.inj hf.maps hb huf
      (loc_int γ) Y]
    refine Lib.N21_2Fin.pullAdd_congr_window Y (fun _ _ => rfl) fun z hz => ?_
    have hd : deriv (mulChart a) z = a := by
      show deriv (fun w : ℂ => (a : ℂ) * w) z = a
      simp
    have hz0 : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 (win_ne hz)
    have hn : ‖(a : ℂ)‖ = a := by rw [Complex.norm_real, Real.norm_of_nonneg ha.le]
    show corr γ (mulChart a) z + corrFun γ (mulChart a z) = corrFun γ z
    simp only [corr, corrFun, hd, mulChart, norm_mul, hn]
    rw [Real.log_mul ha.ne' hz0]
    ring
  have h2 : latField γ (S03F1.comp hWin (mulChart a) Y) =
      pullAdd hWin (mulChart a) (corrFun γ) Y := by
    rw [latField_eq_pull]
    unfold S03F1.comp
    rw [Lib.N4_6FieldCompose.pullAdd_comp hf.diff hf.inj hf.maps continuousOn_const
      differentiable_id.differentiableOn Function.injective_id.injOn (mapsTo_id _) hu Y]
    simp
  rw [h1, h2]

/-- The unit band at position `x` on the bank `s`, as a subset of the real line. -/
def bandSet (s : Side) (x : ℝ) : Set ℝ :=
  (fun t => s.sign * t) ⁻¹' Icc (Real.exp x) (Real.exp (x + 1))

theorem measurableSet_bandSet (s : Side) (x : ℝ) : MeasurableSet (bandSet s x) :=
  measurableSet_Icc.preimage (measurable_const_mul _)

theorem bandSet_sub (s : Side) (x : ℝ) : bandSet s x ⊆ {0}ᶜ := by
  intro t ht h0
  have h0' : t = 0 := h0
  have h : Real.exp x ≤ s.sign * t := ht.1
  rw [h0', mul_zero] at h
  exact absurd h (not_le.2 (Real.exp_pos x))

theorem bankLen_eq (γ : ℝ) (Y : HField) (s : Side) (x : ℝ) :
    bankLen γ (latField γ Y) s (Icc (Real.exp x) (Real.exp (x + 1))) =
      edgeLen γ {0}ᶜ (latField γ Y) (bandSet s x) := by
  unfold bankLen qLen bandSet
  have hI : Icc (Real.exp x) (Real.exp (x + 1)) ⊆ Ioi 0 := fun t ht =>
    lt_of_lt_of_le (Real.exp_pos x) ht.1
  rw [edgeLen_half, Measure.restrict_apply measurableSet_Icc, inter_eq_left.2 hI,
    Measure.map_apply (measurable_const_mul _) measurableSet_Icc]

theorem image_bandSet (s : Side) (x : ℝ) :
    (fun t => Real.exp x * t) '' bandSet s 0 = bandSet s x := by
  have he : 0 < Real.exp x := Real.exp_pos x
  have h1 : Real.exp (x + 1) = Real.exp x * Real.exp 1 := Real.exp_add _ _
  ext t
  simp only [bandSet, mem_image, mem_preimage, mem_Icc, zero_add, Real.exp_zero, h1]
  constructor
  · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
    rw [mul_left_comm]
    exact ⟨le_mul_of_one_le_right he.le hy1, mul_le_mul_of_nonneg_left hy2 he.le⟩
  · rintro ⟨ht1, ht2⟩
    refine ⟨t / Real.exp x, ?_, mul_div_cancel₀ _ he.ne'⟩
    rw [mul_div_assoc', le_div_iff₀ he, div_le_iff₀ he, one_mul, mul_comm (Real.exp 1)]
    exact ⟨ht1, ht2⟩

/-- The rule of the length for the lateral field under a dilation. -/
theorem len_comp {γ : ℝ} {Y : HField} (hY : EdgeRule γ hWin {0}ᶜ Y) (s : Side) (x : ℝ) :
    edgeLen γ {0}ᶜ (latField γ (S03F1.comp hWin (mulChart (Real.exp x)) Y)) (bandSet s 0) =
      edgeLen γ {0}ᶜ (latField γ Y) (bandSet s x) := by
  have he : 0 < Real.exp x := Real.exp_pos x
  have hmem (t : ℝ) (ht : t ∈ ({0}ᶜ : Set ℝ)) : Real.exp x * t ∈ ({0}ᶜ : Set ℝ) :=
    mul_ne_zero he.ne' ht
  have hc : EdgeChart (mulChart (Real.exp x)) hWin hWin {0}ᶜ {0}ᶜ fun t => Real.exp x * t := by
    refine ⟨conf_mul_half he, flat, fun t ht => ⟨hmem t ht, ?_⟩⟩
    have h : Tendsto (mulChart (Real.exp x)) (𝓝 (t : ℂ)) (𝓝 ((Real.exp x * t : ℝ) : ℂ)) := by
      have := (continuous_const_mul ((Real.exp x : ℝ) : ℂ)).tendsto (t : ℂ)
      rwa [← Complex.ofReal_mul] at this
    exact h.mono_left nhdsWithin_le_nhds
  have hid : EdgeChart id hWin hWin {0}ᶜ {0}ᶜ id :=
    ⟨⟨differentiable_id.differentiableOn, Function.injective_id.injOn, mapsTo_id _⟩, flat,
      fun t ht => ⟨ht, tendsto_id.mono_left nhdsWithin_le_nhds⟩⟩
  have hsub : bandSet s x ⊆ {0}ᶜ := bandSet_sub s x
  rw [latField_comp γ he, latField_eq γ Y,
    (hY _ (points_sub γ) _ _ _ _ hc).2.2 _ (bandSet_sub s 0) (measurableSet_bandSet s 0),
    image_bandSet]
  have h := (hY _ (points_sub γ) _ _ _ _ hid).2.2 _ hsub (measurableSet_bandSet s x)
  rw [chg_id, image_id] at h
  exact h.symm

/-- On the band at `0` the lateral field has at least a fixed part of the length of the Gaussian field. -/
theorem len_low {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {Y : HField} (hY : EdgeRule γ hWin {0}ᶜ Y) (s : Side) :
    ENNReal.ofReal (Real.exp (-(γ / 2 * Q γ))) * edgeLen γ {0}ᶜ Y (bandSet s 0) ≤
      edgeLen γ {0}ᶜ (latField γ Y) (bandSet s 0) := by
  have hid : EdgeChart id hWin hWin {0}ᶜ {0}ᶜ id :=
    ⟨⟨differentiable_id.differentiableOn, Function.injective_id.injOn, mapsTo_id _⟩, flat,
      fun t ht => ⟨ht, tendsto_id.mono_left nhdsWithin_le_nhds⟩⟩
  have h := (hY _ (points_sub γ) _ _ _ _ hid).2.2 _ (bandSet_sub s 0) (measurableSet_bandSet s 0)
  rw [chg_id, image_id] at h
  rw [latField_eq, h, ← setLIntegral_const]
  refine setLIntegral_mono' (measurableSet_bandSet s 0) fun t ht => ENNReal.ofReal_le_ofReal ?_
  refine Real.exp_le_exp.2 ?_
  have hs : |s.sign| = 1 := by cases s <;> simp [Side.sign]
  have habs : |t| = s.sign * t := by
    have h1 : (0 : ℝ) ≤ s.sign * t := le_trans (Real.exp_pos 0).le ht.1
    rw [← abs_of_nonneg h1, abs_mul, hs, one_mul]
  have ht1 : |t| ≤ Real.exp 1 := by
    rw [habs]
    simpa using ht.2
  have ht0 : 1 ≤ |t| := by
    rw [habs]
    simpa using ht.1
  have hlog : Real.log |t| ≤ 1 := by
    have := Real.log_le_log (lt_of_lt_of_le one_pos ht0) ht1
    rwa [Real.log_exp] at this
  have hQ : 0 ≤ Q γ := by
    unfold Q
    exact (add_pos (div_pos two_pos hγ.1) (half_pos hγ.1)).le
  have hg : 0 ≤ γ / 2 := by linarith [hγ.1]
  show -(γ / 2 * Q γ) ≤ γ / 2 * corrFun γ (t : ℂ)
  rw [corrFun, Complex.norm_real, Real.norm_eq_abs, zero_sub, mul_neg, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hQ hlog) hg

theorem latH_edge : latH = edgeKer fun z w => 2 * Real.log (max ‖z‖ ‖w‖) := by
  funext z w
  unfold latH edgeKer S03F1.kerH
  ring

theorem cont2_latH :
    Cont2 (fun z w => 2 * Real.log (max ‖z‖ ‖w‖)) (points hWin ∪ onLine {0}ᶜ) := by
  have hne : ∀ z ∈ points hWin ∪ onLine {0}ᶜ, z ≠ 0 := by
    rintro z (hz | ⟨t, ht, rfl⟩)
    · exact win_ne hz
    · exact Complex.ofReal_ne_zero.2 ht
  refine continuousOn_const.mul (ContinuousOn.log ?_ fun p hp => ?_)
  · exact (continuous_fst.norm.max continuous_snd.norm).continuousOn
  · exact (lt_of_lt_of_le (norm_pos_iff.2 (hne _ hp.1)) (le_max_left _ _)).ne'

/-- Negative moments on the band at `0`. -/
theorem base {γ u : ℝ} (hγ : γ ∈ Ioo 0 2) (hu : 0 < u)
    (hae : ∀ᵐ Y ∂gaussField hWin latH, EdgeRule γ hWin {0}ᶜ Y)
    (hloc : LocGFFEdge hWin {0}ᶜ (gaussField hWin latH)) (s : Side) :
    ∫⁻ Y, edgeLen γ {0}ᶜ (latField γ Y) (bandSet s 0) ^ (-u) ∂gaussField hWin latH < ⊤ := by
  have hμ : IsGaussField hWin (edgeKer fun z w => 2 * Real.log (max ‖z‖ ‖w‖))
      (gaussField hWin latH) := by
    rw [← latH_edge]
    exact gaussField_spec exists_latH
  set c : ℝ := s.sign * 2 with hc
  have hs : |s.sign| = 1 := by cases s <;> simp [Side.sign]
  have hss : s.sign * s.sign = 1 := by cases s <;> simp [Side.sign]
  have hcK : ({c} : Set ℝ) ⊆ {0}ᶜ := by
    rintro t rfl h0
    have h : c = 0 := h0
    have : |c| = 2 := by rw [hc, abs_mul, hs]; norm_num
    rw [h, abs_zero] at this
    norm_num at this
  obtain ⟨C, D, r₀, hr₀, H⟩ := anc_3_text_negLength hγ hWin {0}ᶜ _ (gaussField hWin latH) flat
    cont2_latH hμ hloc {c} hcK isCompact_singleton u hu
  set r : ℝ := min (r₀ / 2) (1 / 2) with hr
  have hr0 : 0 < r := lt_min (half_pos hr₀) (by norm_num)
  have hrr : r < r₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₀)
  have hsub : Ioo (c - r) (c + r) ⊆ bandSet s 0 := by
    intro t ht
    have h2 : |t - c| < r := abs_sub_lt_iff.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h3 : |s.sign * t - 2| < r := by
      have : s.sign * t - 2 = s.sign * (t - c) := by
        rw [hc, mul_sub, ← mul_assoc, hss, one_mul]
      rwa [this, abs_mul, hs, one_mul]
    have h4 := abs_sub_lt_iff.1 h3
    have h5 : r ≤ 1 / 2 := min_le_right _ _
    have he : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    refine ⟨?_, ?_⟩
    · rw [Real.exp_zero]; linarith [h4.2]
    · rw [zero_add]; linarith [h4.1]
  set k : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(γ / 2 * Q γ))) with hk
  have hk0 : k ≠ 0 := by rw [hk]; exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have hkt : k ≠ ⊤ := ENNReal.ofReal_ne_top
  have hle : ∀ᵐ Y ∂gaussField hWin latH,
      edgeLen γ {0}ᶜ (latField γ Y) (bandSet s 0) ^ (-u) ≤
        k ^ (-u) * edgeLen γ {0}ᶜ Y (Ioo (c - r) (c + r)) ^ (-u) := by
    filter_upwards [hae] with Y hY
    have h1 : k * edgeLen γ {0}ᶜ Y (Ioo (c - r) (c + r)) ≤
        edgeLen γ {0}ᶜ (latField γ Y) (bandSet s 0) :=
      le_trans (mul_le_mul_right (measure_mono hsub) k) (len_low hγ hY s)
    refine le_trans (b := (k * edgeLen γ {0}ᶜ Y (Ioo (c - r) (c + r))) ^ (-u)) ?_ (le_of_eq ?_)
    · rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
      exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow h1 hu.le)
    · by_cases ht : edgeLen γ {0}ᶜ Y (Ioo (c - r) (c + r)) = ⊤
      · rw [ht, ENNReal.mul_top hk0, ENNReal.top_rpow_of_neg (neg_neg_of_pos hu), mul_zero]
      · exact ENNReal.mul_rpow_of_ne_top hkt ht _
  refine lt_of_le_of_lt (lintegral_mono_ae hle) ?_
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_ne_zero hk0 hkt)]
  refine ENNReal.mul_lt_top (ENNReal.rpow_ne_top_of_ne_zero hk0 hkt).lt_top ?_
  exact lt_of_le_of_lt (H c rfl r ⟨hr0, hrr⟩) ENNReal.ofReal_lt_top

/-- **22.G3**: the lengths of the unit bands of the lateral field have all negative moments, uniformly. -/
theorem n22_G3 {γ u : ℝ} (hγ : γ ∈ Ioo 0 2) (hu : 0 < u) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (s : Side) (x : ℝ),
      ∫⁻ Y, bankLen γ (latField γ Y) s (Icc (Real.exp x) (Real.exp (x + 1))) ^ (-u) ∂gaussField hWin latH ≤ C := by
  have hloc : LocGFFEdge hWin {0}ᶜ (gaussField hWin latH) := (anc_3_text_fields hγ).2.2.2.1.2
  have hae : ∀ᵐ Y ∂gaussField hWin latH, EdgeRule γ hWin {0}ᶜ Y :=
    (anc_3_1 hγ).2.1 hWin {0}ᶜ _ flat hloc
  have hmL : Measurable (edgeLen γ {0}ᶜ : HField → Measure ℝ) :=
    (anc_3_1 hγ).2.2.2.1 hWin {0}ᶜ flat
  have hm (s : Side) : Measurable fun Y : HField =>
      edgeLen γ {0}ᶜ (latField γ Y) (bandSet s 0) ^ (-u) :=
    (((Measure.measurable_coe (measurableSet_bandSet s 0)).comp hmL).comp
      (measurable_latField γ)).pow_const _
  set I : Side → ℝ≥0∞ := fun s =>
    ∫⁻ Y, edgeLen γ {0}ᶜ (latField γ Y) (bandSet s 0) ^ (-u) ∂gaussField hWin latH with hI
  refine ⟨I .left + I .right, ENNReal.add_lt_top.2
    ⟨base hγ hu hae hloc .left, base hγ hu hae hloc .right⟩, fun s x => ?_⟩
  have hsI : I s ≤ I .left + I .right := by
    cases s
    · exact le_self_add
    · exact le_add_self
  refine le_trans (le_of_eq ?_) hsI
  have hlaw := (anc_3_text_symm.1 (Real.exp x) (Real.exp_pos x))
  rw [hI]
  show _ = ∫⁻ Y, edgeLen γ {0}ᶜ (latField γ Y) (bandSet s 0) ^ (-u) ∂gaussField hWin latH
  conv_rhs => rw [← hlaw.2]
  rw [lintegral_map' (hm s).aemeasurable hlaw.1]
  refine lintegral_congr_ae ?_
  filter_upwards [hae] with Y hY
  rw [bankLen_eq, len_comp hY]

end MoT.Pf.S22_G3
