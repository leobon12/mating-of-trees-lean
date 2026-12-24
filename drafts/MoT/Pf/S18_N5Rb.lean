import MoT.Pf.S18_N5R
import MoT.Pf.S18_N7w
import SmallGammaGeodesics.CC.Pullback

/-!
# 18.N18.5: the change of chart

Near a point of `J` where `F` reads the first line, `F` is `ψ ∘ f ∘ M` with `f` the chart of the slit and `M` a conformal
map of a half disk, real on the diameter. Hence a chart of the line, `N`, with `F ∘ N = ψ ∘ f ∘ m` for a chart `m` of one
of countably many half disks.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical ComplexConjugate
open IGBlueprint MoT MoT.Sfc MoT.Anc

namespace MoT.Pf.S18_N5

/-! ## Charts of half disks -/

/-- The conformal map of the half plane onto the upper half of the unit disk, the inverse of `w = 2z/(1+z²)`. -/
def halfMap (w : ℂ) : ℂ := w / (1 + (1 - w ^ 2) ^ (2⁻¹ : ℂ))

/-- The chart of the half disk with centre `a` and radius `b`. -/
def diskChart (a b : ℝ) (w : ℂ) : ℂ := a + b * halfMap w

lemma root_props {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    (z ^ (2⁻¹ : ℂ)) ^ 2 = z ∧ 0 < (z ^ (2⁻¹ : ℂ)).re := by
  refine ⟨by simpa using Complex.cpow_nat_inv_pow z two_ne_zero, ?_⟩
  have h0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have h1 : z.arg < π :=
    lt_of_le_of_ne (Complex.arg_le_pi z) (Complex.slitPlane_arg_ne_pi hz)
  have h2 := Complex.neg_pi_lt_arg z
  rw [Complex.cpow_def_of_ne_zero h0, Complex.exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  have h3 : (Complex.log z * 2⁻¹).im = z.arg / 2 := by
    rw [show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.im_mul_ofReal, Complex.log_im]
    ring
  rw [h3]
  constructor <;> linarith

/-- The points at which `halfMap` is used. -/
def halfDom : Set ℂ := points hWin ∪ onLine (Ioo (-1) 1)

lemma slit_of_mem {w : ℂ} (hw : w ∈ halfDom) : 1 - w ^ 2 ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  rcases hw with hw | ⟨t, ht, rfl⟩
  · have hy : 0 < w.im := hw
    by_cases hx : w.re = 0
    · left
      have : (1 - w ^ 2).re = 1 + w.im ^ 2 := by
        simp [pow_two, Complex.mul_re, hx]
      rw [this]
      positivity
    · right
      have : (1 - w ^ 2).im = -(2 * w.re * w.im) := by
        simp [pow_two, Complex.mul_im]
        ring
      rw [this, neg_ne_zero]
      exact mul_ne_zero (mul_ne_zero two_ne_zero hx) hy.ne'
  · left
    have : (1 - (t : ℂ) ^ 2).re = 1 - t ^ 2 := by
      simp [pow_two]
    rw [this]
    nlinarith [ht.1, ht.2]

lemma halfMap_den {w : ℂ} (hw : w ∈ halfDom) : 1 + (1 - w ^ 2) ^ (2⁻¹ : ℂ) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  rw [Complex.add_re, Complex.one_re, Complex.zero_re] at this
  linarith [(root_props (slit_of_mem hw)).2]

lemma halfMap_eq {w : ℂ} (hw : w ∈ halfDom) : w * (1 + halfMap w ^ 2) = 2 * halfMap w := by
  have hd := halfMap_den hw
  have h2 := (root_props (slit_of_mem hw)).1
  unfold halfMap
  generalize (1 - w ^ 2) ^ (2⁻¹ : ℂ) = R at hd h2 ⊢
  field_simp
  linear_combination w * h2

lemma norm_halfMap {w : ℂ} (hw : w ∈ halfDom) : ‖halfMap w‖ < 1 := by
  obtain ⟨h2, hr⟩ := root_props (slit_of_mem hw)
  have hd := halfMap_den hw
  unfold halfMap
  rw [norm_div, div_lt_one (norm_pos_iff.2 hd)]
  generalize (1 - w ^ 2) ^ (2⁻¹ : ℂ) = R at hd h2 hr ⊢
  have h3 : ‖w‖ ^ 2 ≤ ‖R‖ ^ 2 + 1 := by
    have h4 : w ^ 2 = 1 - R ^ 2 := by rw [h2]; ring
    rw [← norm_pow, ← norm_pow, h4]
    exact (norm_sub_le _ _).trans (by rw [norm_one, add_comm])
  have h5 : ‖1 + R‖ ^ 2 = 1 + 2 * R.re + ‖R‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp
    ring
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)

lemma differentiableAt_halfMap {w : ℂ} (hw : w ∈ halfDom) : DifferentiableAt ℂ halfMap w := by
  refine differentiableAt_id.div ((differentiableAt_const _).add ?_) (halfMap_den hw)
  exact ((differentiableAt_const _).sub (differentiableAt_id.pow 2)).cpow_const (slit_of_mem hw)

lemma injOn_halfMap : InjOn halfMap halfDom := by
  intro v hv w hw h
  have h1 := halfMap_eq hv
  have h2 := halfMap_eq hw
  rw [h] at h1
  have h0 : 1 + halfMap w ^ 2 ≠ 0 := by
    intro h0
    have h3 : ‖halfMap w ^ 2‖ = 1 := by
      rw [show halfMap w ^ 2 = -1 by linear_combination h0, norm_neg, norm_one]
    rw [norm_pow] at h3
    have h4 := norm_halfMap hw
    nlinarith [norm_nonneg (halfMap w)]
  exact mul_right_cancel₀ h0 (h1.trans h2.symm)

lemma im_halfMap {w : ℂ} (hw : w ∈ points hWin) : 0 < (halfMap w).im := by
  have hw' : w ∈ halfDom := Or.inl hw
  have hy : 0 < w.im := hw
  have he := halfMap_eq hw'
  have hm := norm_halfMap hw'
  set m := halfMap w with hmd
  have hm2 : m.re ^ 2 + m.im ^ 2 < 1 := by
    have : ‖m‖ ^ 2 < 1 := by nlinarith [norm_nonneg m]
    rw [Complex.sq_norm, Complex.normSq_apply] at this
    nlinarith
  have h1 := congrArg Complex.re he
  have h2 := congrArg Complex.im he
  simp only [pow_two, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.one_re,
    Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, add_zero, zero_add] at h1 h2
  have h3 : w.im * ((1 + m.re ^ 2 - m.im ^ 2) ^ 2 + (2 * m.re * m.im) ^ 2)
      = 2 * m.im * (1 - (m.re ^ 2 + m.im ^ 2)) := by
    linear_combination (1 + m.re ^ 2 - m.im ^ 2) * h2 - (2 * m.re * m.im) * h1
  by_contra hc
  have h4 : 2 * m.im * (1 - (m.re ^ 2 + m.im ^ 2)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.1 hc]) (by linarith)
  have h5 : (1 + m.re ^ 2 - m.im ^ 2) ^ 2 + (2 * m.re * m.im) ^ 2 ≤ 0 := by
    by_contra h6
    exact absurd (h3 ▸ mul_pos hy (not_le.1 h6)) (not_lt.2 h4)
  have h7 : 1 + m.re ^ 2 - m.im ^ 2 = 0 := by
    nlinarith [sq_nonneg (1 + m.re ^ 2 - m.im ^ 2), sq_nonneg (2 * m.re * m.im)]
  nlinarith [sq_nonneg m.re]

lemma halfMap_real {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) : (halfMap t).im = 0 := by
  have h0 : (0 : ℝ) ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have : halfMap t = ((t / (1 + (1 - t ^ 2) ^ (2⁻¹ : ℝ)) : ℝ) : ℂ) := by
    unfold halfMap
    rw [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_cpow h0]
    push_cast
    rfl
  rw [this, Complex.ofReal_im]

lemma halfMap_surj {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) : ∃ y ∈ Ioo (-1 : ℝ) 1, halfMap y = s := by
  have h1 : 0 < 1 + s ^ 2 := by positivity
  set y := 2 * s / (1 + s ^ 2) with hy
  have hys : y * (1 + s ^ 2) = 2 * s := div_mul_cancel₀ _ h1.ne'
  have hyI : y ∈ Ioo (-1 : ℝ) 1 := by
    constructor
    · rw [hy, lt_div_iff₀ h1]
      nlinarith [mul_pos (show (0 : ℝ) < 1 + s by linarith [hs.1]) (show (0 : ℝ) < 1 + s by linarith [hs.1])]
    · rw [hy, div_lt_one h1]
      nlinarith [mul_pos (show (0 : ℝ) < 1 - s by linarith [hs.2]) (show (0 : ℝ) < 1 - s by linarith [hs.2])]
  have hyD : (y : ℂ) ∈ halfDom := Or.inr ⟨y, hyI, rfl⟩
  refine ⟨y, hyI, ?_⟩
  have he := halfMap_eq hyD
  have hn := norm_halfMap hyD
  set m := halfMap y with hm
  have hm' : m = (m.re : ℂ) := Complex.ext rfl (by rw [Complex.ofReal_im]; exact halfMap_real hyI)
  rw [hm'] at he hn ⊢
  have he' : y * (1 + m.re ^ 2) = 2 * m.re := by exact_mod_cast he
  rw [Complex.norm_real, Real.norm_eq_abs] at hn
  have h3 : (m.re - s) * (y * (m.re + s) - 2) = 0 := by linear_combination he' - hys
  have h4 : y * (m.re + s) - 2 ≠ 0 := by
    intro h
    have h5 : |y * (m.re + s)| ≤ 1 * 2 := by
      rw [abs_mul]
      refine mul_le_mul (abs_lt.2 hyI).le ?_ (abs_nonneg _) zero_le_one
      exact (abs_add_le _ _).trans (by linarith [(abs_lt.2 hs : |s| < 1)])
    have h6 : |y * (m.re + s)| < 1 * 2 := by
      rw [abs_mul]
      refine mul_lt_mul'' (abs_lt.2 hyI) ?_ (abs_nonneg _) (abs_nonneg _)
      exact (abs_add_le _ _).trans_lt (by linarith [(abs_lt.2 hs : |s| < 1)])
    rw [show y * (m.re + s) = 2 by linarith, abs_two] at h6
    linarith
  rw [show m.re = s from sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right h4)]

section Chart

variable (a : ℝ) {b : ℝ} (hb : 0 < b)
include hb

omit hb in
lemma differentiableOn_diskChart : DifferentiableOn ℂ (diskChart a b) (points hWin) := fun _ hw =>
  ((differentiableAt_const _).add ((differentiableAt_const _).mul
    (differentiableAt_halfMap (Or.inl hw)))).differentiableWithinAt

lemma injOn_diskChart : InjOn (diskChart a b) (points hWin) := by
  intro v hv w hw h
  have hb' : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb.ne'
  exact injOn_halfMap (Or.inl hv) (Or.inl hw) (mul_left_cancel₀ hb' (add_left_cancel h))

lemma mapsTo_diskChart : MapsTo (diskChart a b) (points hWin) (points hWin) := by
  intro w hw
  show 0 < (diskChart a b w).im
  simp [diskChart, Complex.mul_im, mul_pos hb (im_halfMap hw)]

omit hb in
lemma continuousAt_diskChart {w : ℂ} (hw : w ∈ halfDom) : ContinuousAt (diskChart a b) w :=
  (continuousAt_const.add (continuousAt_const.mul (differentiableAt_halfMap hw).continuousAt))

lemma norm_diskChart_sub {w : ℂ} (hw : w ∈ halfDom) : ‖diskChart a b w - a‖ < b := by
  unfold diskChart
  rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hb.le]
  exact (mul_lt_mul_of_pos_left (norm_halfMap hw) hb).trans_eq (mul_one b)

omit hb in
lemma diskChart_real {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) : (diskChart a b y).im = 0 := by
  simp [diskChart, Complex.mul_im, halfMap_real hy]

lemma diskChart_surj {X : ℝ} (hX : X ∈ Ioo (a - b) (a + b)) :
    ∃ y ∈ Ioo (-1 : ℝ) 1, diskChart a b y = X := by
  have hs : (X - a) / b ∈ Ioo (-1 : ℝ) 1 := by
    constructor
    · rw [lt_div_iff₀ hb]; linarith [hX.1]
    · rw [div_lt_one hb]; linarith [hX.2]
  obtain ⟨y, hy, e⟩ := halfMap_surj hs
  refine ⟨y, hy, ?_⟩
  unfold diskChart
  rw [e, ← Complex.ofReal_mul, ← Complex.ofReal_add, mul_div_cancel₀ _ hb.ne']
  congr 1
  ring

end Chart

/-! ## The boundary values of a map into the slit domain -/

lemma isOpen_image_of_injOn {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f U)
    (hi : InjOn f U) : IsOpen (f '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z, hz, rfl⟩
  rcases (hd.analyticAt (hU.mem_nhds hz)).eventually_constant_or_nhds_le_map_nhds with h | h
  · exfalso
    have h1 : ∀ᶠ w in 𝓝[≠] z, f w = f z ∧ w ∈ U :=
      (h.and (hU.mem_nhds hz)).filter_mono nhdsWithin_le_nhds
    obtain ⟨w, ⟨hw, hwU⟩, hne⟩ := (h1.and self_mem_nhdsWithin).exists
    exact hne (hi hwU hz hw)
  · exact h (image_mem_map (hU.mem_nhds hz))

/-- A map `M` of a half disk into the half plane, with `f ∘ M` tending to a point of the slit, has a real limit. -/
lemma tendsto_of_chart {f M G : ℂ → ℂ} {δ x x' : ℝ} {w₀ : ℂ}
    (hfc : ContinuousOn f {z | 0 ≤ z.im})
    (htop : Tendsto f (cocompact ℂ ⊓ 𝓟 {z | 0 ≤ z.im}) (cocompact ℂ))
    (hfib : {y : ℝ | f y = w₀}.Finite) (hw₀ : w₀ ∉ f '' points hWin)
    (hMm : MapsTo M (points hWin ∩ Metric.ball (x : ℂ) δ) (points hWin))
    (hMc : ContinuousOn M (points hWin ∩ Metric.ball (x : ℂ) δ))
    (hx' : (x' : ℂ) ∈ Metric.ball (x : ℂ) δ)
    (hfM : ∀ z ∈ points hWin ∩ Metric.ball (x : ℂ) δ, f (M z) = G z)
    (hG : Tendsto G (𝓝[points hWin] (x' : ℂ)) (𝓝 w₀)) :
    ∃ y : ℝ, f y = w₀ ∧ Tendsto M (𝓝[points hWin] (x' : ℂ)) (𝓝 (y : ℂ)) := by
  set l := 𝓝[points hWin] (x' : ℂ) with hl
  have hne : l.NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    show (x' : ℂ) ∈ closure {y : ℂ | 0 < y.im}
    rw [Complex.closure_setOfPred_lt_im]
    simp
  have hB : ∀ᶠ z in l, z ∈ points hWin ∩ Metric.ball (x : ℂ) δ :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds hx'))
  have hfMG : (fun z => f (M z)) =ᶠ[l] G := hB.mono fun z hz => hfM z hz
  have himM : ∀ᶠ z in l, 0 ≤ (M z).im := hB.mono fun z hz => le_of_lt (hMm hz : 0 < (M z).im)
  have hcl : IsClosed {z : ℂ | 0 ≤ z.im} := isClosed_le continuous_const Complex.continuous_im
  obtain ⟨K₂, hK₂, hK⟩ : ∃ K₂ : Set ℂ, IsCompact K₂ ∧
      ∀ w : ℂ, w ∉ K₂ → 0 ≤ w.im → f w ∉ Metric.closedBall (0 : ℂ) (‖w₀‖ + 1) := by
    have h1 := htop (isCompact_closedBall (0 : ℂ) (‖w₀‖ + 1)).compl_mem_cocompact
    rw [mem_map, mem_inf_principal] at h1
    obtain ⟨K₂, hK₂, h2⟩ := mem_cocompact.1 h1
    exact ⟨K₂, hK₂, fun w hw hwi => h2 hw hwi⟩
  set K₀ := K₂ ∩ {z : ℂ | 0 ≤ z.im} with hK₀
  have hK₀c : IsCompact K₀ := hK₂.inter_right hcl
  have hev : ∀ᶠ z in l, M z ∈ K₀ := by
    have h1 : ∀ᶠ z in l, ‖G z‖ < ‖w₀‖ + 1 := hG.norm.eventually_lt_const (lt_add_one _)
    filter_upwards [h1, hfMG, himM] with z h1 h2 h3
    refine ⟨by_contra fun hn => hK (M z) hn h3 ?_, h3⟩
    rw [mem_closedBall_zero_iff, h2]
    exact h1.le
  set Sc : Set ℂ := (fun y : ℝ => (y : ℂ)) '' {y : ℝ | f y = w₀} with hSc
  have hScf : Sc.Finite := hfib.image _
  have hclu : ∀ w ∈ K₀, MapClusterPt w l M → w ∈ Sc := by
    intro w hw hc
    have hne' : (l ⊓ comap M (𝓝 w)).NeBot := by
      rw [inf_comm]
      exact neBot_inf_comap_iff_map'.2 hc
    set l' := l ⊓ comap M (𝓝 w) with hl'
    have h1 : Tendsto M l' (𝓝[{z : ℂ | 0 ≤ z.im}] w) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_comap.mono_left inf_le_right, himM.filter_mono inf_le_left⟩
    have h2 : Tendsto (fun z => f (M z)) l' (𝓝 (f w)) := (hfc w hw.2).tendsto.comp h1
    have h3 : Tendsto (fun z => f (M z)) l' (𝓝 w₀) :=
      (hG.congr' hfMG.symm).mono_left inf_le_left
    have h4 : f w = w₀ := tendsto_nhds_unique h2 h3
    rcases (show (0 : ℝ) ≤ w.im from hw.2).lt_or_eq with h | h
    · exact absurd ⟨w, h, h4⟩ hw₀
    · have e : ((w.re : ℝ) : ℂ) = w := Complex.ext (by simp) (by simpa using h)
      refine ⟨w.re, ?_, e⟩
      show f (w.re : ℂ) = w₀
      rw [e, h4]
  obtain ⟨U, hU, hdisj⟩ := hScf.t2_separation
  have hUo : IsOpen (⋃ y ∈ Sc, U y) := isOpen_biUnion fun y _ => (hU y).2
  have hin : ∀ᶠ z in l, M z ∈ ⋃ y ∈ Sc, U y := by
    by_contra h
    have h' : ∃ᶠ z in l, M z ∈ K₀ \ ⋃ y ∈ Sc, U y :=
      ((not_eventually.1 h).and_eventually hev).mono fun z hz => ⟨hz.2, hz.1⟩
    obtain ⟨w, hw, hc⟩ := (hK₀c.diff hUo).exists_mapClusterPt_of_frequently h'
    exact hw.2 (mem_biUnion (hclu w hw.1 hc) (hU w).1)
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhdsWithin_iff.1 (inter_mem hin hB)
  set A := Metric.ball (x' : ℂ) ε ∩ points hWin with hA
  have hAp : IsPreconnected A :=
    ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hAB : A ⊆ points hWin ∩ Metric.ball (x : ℂ) δ := fun z hz => (hεs hz).2
  obtain ⟨a, ha⟩ : A.Nonempty := by
    obtain ⟨z, hz⟩ := (inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (x' : ℂ) hε))
      self_mem_nhdsWithin : A ∈ l) |> hne.nonempty_of_mem
    exact ⟨z, hz⟩
  obtain ⟨y₀, hy₀, hay⟩ := mem_iUnion₂.1 (hεs ha).1
  have hsub : M '' A ⊆ U y₀ := by
    refine (hAp.image M (hMc.mono hAB)).subset_left_of_subset_union (hU y₀).2
      (isOpen_biUnion (s := Sc \ {y₀}) (f := U) fun y _ => (hU y).2) ?_ ?_ ⟨M a, mem_image_of_mem M ha, hay⟩
    · exact disjoint_iUnion₂_right.2 fun y hy => hdisj hy₀ hy.1 (Ne.symm hy.2)
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 (hεs hz).1
      by_cases h : y = y₀
      · exact Or.inl (h ▸ hzy)
      · exact Or.inr (mem_biUnion (show y ∈ Sc \ {y₀} from ⟨hy, h⟩) hzy)
  have hevA : ∀ᶠ z in l, M z ∈ U y₀ := by
    have : A ∈ l := inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (x' : ℂ) hε))
      self_mem_nhdsWithin
    exact mem_of_superset this fun z hz => hsub (mem_image_of_mem M hz)
  have hT : Tendsto M l (𝓝 y₀) := by
    refine hK₀c.tendsto_nhds_of_unique_mapClusterPt hev fun w hw hc => ?_
    have hwS := hclu w hw hc
    by_contra h
    obtain ⟨z, hz1, hz2⟩ := ((mapClusterPt_iff_frequently.1 hc _ ((hU w).2.mem_nhds (hU w).1)).and_eventually
      hevA).exists
    exact (hdisj hwS hy₀ h).le_bot ⟨hz1, hz2⟩
  obtain ⟨y, hy, rfl⟩ := hy₀
  exact ⟨y, hy, hT⟩

end MoT.Pf.S18_N5
