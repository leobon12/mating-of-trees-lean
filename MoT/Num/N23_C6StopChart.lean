import MoT.Num.N23_C1
import MoT.Num.N23_ContLim
import IGBlueprint.Lib.N19_2
import IGBlueprint.Lib.N11_1FinGeo
import IGBlueprint.Lib.N10_7Later

/-! # The mass of a chord in a chart

Let `f` be a chart from the half-plane onto a domain `U` of the half-plane which holds the disc of radius `2t` about
`z₀`, and let a point at distance `2t` from `z₀` be outside `U`. The points which `f` sends to distance at most `6t/5`
from `z₀` lie in a box of the size `y` of the imaginary part of the preimage of `z₀` (`chart_box`, by the lemma of
Schwarz), and there `|f'| ≤ 768 t/y`, by the covering theorem of Koebe. The scaled area of the image of a chord near
`z₀` is then compared with the content of finitely many arcs of the chord (`boxLim_map_box_le`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Function
open scoped NNReal ENNReal
open IGBlueprint

namespace MoT.N23.C6Stop

/-! ### The chart in the plane -/

private lemma sub_conj_ne {w v : ℂ} (hw : 0 < w.im) (hv : 0 < v.im) : w - (starRingEnd ℂ) v ≠ 0 := fun h => by
  have h1 := congrArg Complex.im h
  simp only [Complex.sub_im, Complex.conj_im, Complex.zero_im] at h1
  linarith

private lemma sq_norm (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

private lemma norm_cayley_le {w v : ℂ} (hw : 0 < w.im) (hv : 0 < v.im) :
    ‖(w - v) / (w - (starRingEnd ℂ) v)‖ ≤ 1 := by
  rw [norm_div]
  refine div_le_one_of_le₀ (abs_le_of_sq_le_sq' ?_ (norm_nonneg _)).2 (norm_nonneg _)
  rw [sq_norm, sq_norm]
  simp only [Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
  nlinarith [mul_pos hw hv]

private lemma box_of_cayley {w v : ℂ} (hw : 0 < w.im) (hv : 0 < v.im)
    (h : ‖(w - v) / (w - (starRingEnd ℂ) v)‖ ≤ 3 / 5) :
    w ∈ Icc (v.re - 4 * v.im) (v.re + 4 * v.im) ×ℂ Icc (v.im / 4) (4 * v.im) := by
  rw [norm_div, div_le_iff₀ (norm_pos_iff.2 (sub_conj_ne hw hv))] at h
  have h1 : ‖w - v‖ ^ 2 ≤ (3 / 5 * ‖w - (starRingEnd ℂ) v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, sq_norm, sq_norm] at h1
  simp only [Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im] at h1
  have h2 : (4 * w.im - v.im) * (w.im - 4 * v.im) ≤ 0 := by nlinarith [sq_nonneg (w.re - v.re)]
  have h3 : (w.re - v.re) ^ 2 ≤ (4 * v.im) ^ 2 := by nlinarith [sq_nonneg (w.im - 17 / 8 * v.im), sq_nonneg v.im]
  have h4 := abs_le_of_sq_le_sq' h3 (by linarith)
  refine Complex.mem_reProdIm.2 ⟨⟨by linarith [h4.1], by linarith [h4.2]⟩, ?_, ?_⟩
  · by_contra hc
    push Not at hc
    nlinarith
  · by_contra hc
    push Not at hc
    nlinarith

/-- **The box in the chart and the bound of the derivative there.** -/
theorem chart_box {g : ℂ → ℂ} (hd : DifferentiableOn ℂ g IGBlueprint.H) (hi : InjOn g IGBlueprint.H) {z₀ q : ℂ} {t : ℝ}
    (ht : 0 < t) (hball : Metric.ball z₀ (2 * t) ⊆ g '' IGBlueprint.H) (hqd : dist q z₀ = 2 * t)
    (hq : q ∉ g '' IGBlueprint.H) :
    ∃ x y : ℝ, 0 < y ∧ ∀ w ∈ IGBlueprint.H, dist (g w) z₀ ≤ 6 / 5 * t →
      w ∈ Icc (x - 4 * y) (x + 4 * y) ×ℂ Icc (y / 4) (4 * y) ∧ ‖deriv g w‖ ≤ 768 * (t / y) := by
  obtain ⟨v, hv, hvz⟩ := hball (Metric.mem_ball_self (by linarith))
  have hv0 : 0 < v.im := hv
  have hHo : IsOpen IGBlueprint.H := Lib.N1_1.isOpen_H
  set φ := invFunOn g IGBlueprint.H with hφ
  have hφd : DifferentiableOn ℂ φ (Metric.ball z₀ (2 * t)) := (Lib.N11_1FinGeo.inv_diff hHo hd hi).mono hball
  have hφg : ∀ w ∈ IGBlueprint.H, φ (g w) = w := fun w hw => hi.leftInvOn_invFunOn hw
  have hφH : ∀ z ∈ Metric.ball z₀ (2 * t), 0 < (φ z).im := fun z hz => by
    obtain ⟨w, hw, rfl⟩ := hball hz
    rw [hφg w hw]
    exact hw
  refine ⟨v.re, v.im, hv0, fun w hw hwz => ?_⟩
  have hw0 : 0 < w.im := hw
  have hbox : w ∈ Icc (v.re - 4 * v.im) (v.re + 4 * v.im) ×ℂ Icc (v.im / 4) (4 * v.im) := by
    refine box_of_cayley hw0 hv0 ?_
    set ψ : ℂ → ℂ := fun z => (φ z - v) / (φ z - (starRingEnd ℂ) v) with hψ
    have hψd : DifferentiableOn ℂ ψ (Metric.ball z₀ (2 * t)) :=
      (hφd.sub_const v).div (hφd.sub_const _) fun z hz => sub_conj_ne (hφH z hz) hv0
    have hψ0 : ψ z₀ = 0 := by
      simp only [hψ]
      rw [← hvz, hφg v hv, sub_self, zero_div]
    have hmaps : MapsTo ψ (Metric.ball z₀ (2 * t)) (Metric.closedBall (ψ z₀) 1) := fun z hz => by
      rw [hψ0, mem_closedBall_zero_iff]
      exact norm_cayley_le (hφH z hz) hv0
    have h1 := Complex.dist_le_div_mul_dist_of_mapsTo_ball hψd hmaps
      (Metric.mem_ball.2 (by linarith : dist (g w) z₀ < 2 * t))
    rw [hψ0, dist_zero_right] at h1
    simp only [hψ] at h1
    rw [hφg w hw] at h1
    refine h1.trans ?_
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by linarith)]
    linarith
  refine ⟨hbox, ?_⟩
  have hsub : Metric.ball w w.im ⊆ IGBlueprint.H := fun u hu => by
    have h1 := (Complex.abs_im_le_norm (u - w)).trans_lt (mem_ball_iff_norm.1 hu)
    rw [Complex.sub_im] at h1
    change 0 < u.im
    linarith [(abs_lt.1 h1).1]
  have hK := QuantumZipper.CA.Koebe.ball_subset_image_koebe (hd.mono hsub) (hi.mono hsub)
  have h2 : 1 / 48 * w.im * ‖deriv g w‖ ≤ 4 * t := by
    by_contra hc
    push Not at hc
    refine hq (image_mono hsub (hK (Metric.mem_ball.2 ?_)))
    have h3 := dist_triangle q z₀ (g w)
    rw [dist_comm z₀] at h3
    rw [QuantumZipper.CA.Koebe.koebeCovConst]
    linarith
  have h4 : v.im / 4 ≤ w.im := (Complex.mem_reProdIm.1 hbox).2.1
  rw [mul_div_assoc', le_div_iff₀ hv0]
  nlinarith [mul_le_mul_of_nonneg_right h4 (norm_nonneg (deriv g w))]

/-! ### A chord at interior times -/

theorem run_eq_extend (B : Curve) (t : ℝ) : B.run t = B.rep (projIcc 0 1 zero_le_one t) := by
  rcases lt_or_ge t 0 with h | h
  · rw [projIcc_of_le_left _ h.le, Curve.run, dite_eq_right fun ht => absurd ht.1 (not_le.2 h), ite_eq_left h]
    rfl
  · rcases le_or_gt t 1 with h1 | h1
    · rw [projIcc_of_mem _ ⟨h, h1⟩, ← Lib.N1_2.run_eq_rep]
    · rw [projIcc_of_right_le _ h1.le, Curve.run, dite_eq_right fun ht => absurd ht.2 (not_le.2 h1),
        ite_eq_right (not_lt.2 h)]
      rfl

theorem measurable_point (B : Curve) : Measurable (point B) := by
  have := Lib.PathMeasurable.sph_borel
  have h1 : Continuous B.run := by
    rw [show B.run = fun t => B.rep (projIcc 0 1 zero_le_one t) from funext (run_eq_extend B)]
    exact B.rep.continuous.comp continuous_projIcc
  exact Lib.N1_1.measurable_value.comp h1.measurable

/-- At interior times a simple chord which meets the real line only at `0` is in the open half-plane. -/
theorem run_interior {B : Curve} (hs : B.Simple) (hc : halfChord B) (hr : B.realTrace = {0}) {s : ℝ}
    (hsI : s ∈ Ioo (0 : ℝ) 1) :
    B.run s = pt (point B s) ∧ 0 < (point B s).im := by
  have hI : s ∈ unitInterval := Ioo_subset_Icc_self hsI
  have hne : B.run s ≠ pole := fun h =>
    hsI.2.ne (hs hI (right_mem_Icc.2 zero_le_one) (h.trans (show B.run 1 = pole from hc.2.1).symm))
  have hp : B.run s = pt (point B s) := (Lib.N17_2Chart.pt_value hne).symm
  refine ⟨hp, lt_of_le_of_ne (Lib.N10_7.im_nonneg_of_mem_closure_half (hp ▸ hc.2.2 ⟨s, hI, rfl⟩)) fun h0 => ?_⟩
  have h1 : point B s = (((point B s).re : ℝ) : ℂ) := Complex.ext rfl (by simp [← h0])
  have h2 : (point B s).re ∈ B.realTrace := by
    change pt (((point B s).re : ℝ) : ℂ) ∈ B.trace
    rw [← h1, ← hp]
    exact ⟨s, hI, rfl⟩
  rw [hr, mem_singleton_iff] at h2
  refine hsI.1.ne' (hs hI (left_mem_Icc.2 zero_le_one) ?_)
  rw [hp, h1, h2, Complex.ofReal_zero]
  exact hc.1.symm

theorem continuousOn_point {B : Curve} (hs : B.Simple) (hc : halfChord B) : ContinuousOn (point B) (Ioo 0 1) :=
    fun s hsI => by
  have hI : s ∈ unitInterval := Ioo_subset_Icc_self hsI
  have hne : B.run s ≠ pole := fun h =>
    hsI.2.ne (hs hI (right_mem_Icc.2 zero_le_one) (h.trans (show B.run 1 = pole from hc.2.1).symm))
  have h1 : ContinuousAt value (B.run s) := by
    rw [← Lib.N17_2Chart.pt_value hne]
    exact Lib.N1_1.continuousAt_value _
  exact h1.comp_continuousWithinAt ((Lib.N1_2.continuousOn_run B s hI).mono Ioo_subset_Icc_self)

/-! ### Finitely many arcs -/

private lemma exists_step (τ : ℕ → ℝ) {s : ℝ} : ∀ n : ℕ, s ∈ Icc (τ 0) (τ (n + 1)) → ∃ i ∈ Finset.range (n + 1),
    s ∈ Icc (τ i) (τ (i + 1))
  | 0, h => ⟨0, by simp, h⟩
  | n + 1, h => by
    rcases le_total s (τ (n + 1)) with h1 | h1
    · obtain ⟨i, hi, his⟩ := exists_step τ n ⟨h.1, h1⟩
      exact ⟨i, Finset.mem_range.2 ((Finset.mem_range.1 hi).trans (Nat.lt_succ_self _)), his⟩
    · exact ⟨n + 1, Finset.self_mem_range_succ _, h1, h.2⟩

private lemma sum_arcs_le {τ : ℕ → ℝ} (hτ : Monotone τ) {m : Measure ℝ} (hm : ∀ t, m {t} = 0) (J : Finset ℕ) {E : Set ℝ}
    (hE : ∀ i ∈ J, Icc (τ i) (τ (i + 1)) ⊆ E) : ∑ i ∈ J, m (Icc (τ i) (τ (i + 1))) ≤ m E := by
  have : NullSingletonClass m := ⟨hm⟩
  have h1 : ∀ i ∈ J, m (Icc (τ i) (τ (i + 1))) = m (Ioc (τ i) (τ (i + 1))) := fun i _ =>
    (measure_congr Ioc_ae_eq_Icc).symm
  rw [Finset.sum_congr rfl h1, ← measure_biUnion_finset]
  · exact measure_mono (iUnion₂_subset fun i hi => Ioc_subset_Icc_self.trans (hE i hi))
  · exact fun i _ j _ hij => hτ.pairwise_disjoint_on_Ioc_succ hij
  · exact fun i _ => measurableSet_Ioc

/-- The scaled area near a finite union of arcs. -/
theorem boxLim_le_sum {d : ℝ} {A : Curve} {S : Set ℂ} {ι : Type} (J : Finset ι) (K : ι → Set ℂ) (M : ι → ℝ≥0∞)
    (hK : ∀ i ∈ J, IsCompact (K i)) (hc : ∀ i ∈ J, HasContent d (K i) (M i)) {t : ℝ} (ht : 0 < t)
    (hS : ∀ z ∈ S, ∀ w ∈ A.finiteTrace, dist z w < t → w ∈ ⋃ i ∈ J, K i) (hne : A.finiteTrace.Nonempty) :
    boxLim d A S ≤ ∑ i ∈ J, M i := by
  have he : Tendsto (fun r : ℝ => Real.exp (-r)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨Real.tendsto_exp_neg_atTop_nhds_zero, .of_forall fun r => Real.exp_pos _⟩
  have hlim := (tendsto_finsetSum J fun i hi => hc i hi).comp he
  refine le_trans (limsup_le_limsup ?_) hlim.limsup_eq.le
  have hev : ∀ᶠ r : ℝ in atTop, Real.exp (-r) < t := Real.tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const ht
  filter_upwards [hev] with r hr
  have hexp : Real.exp (-r) ^ (d - 2) = Real.exp ((2 - d) * r) := by
    rw [← Real.exp_mul]
    congr 1
    ring
  have hsub : S ∩ {z | Metric.infDist z A.finiteTrace ≤ Real.exp (-r)} ⊆
      ⋃ i ∈ J, Metric.cthickening (Real.exp (-r)) (K i) := by
    rintro z ⟨hzS, hz⟩
    have hU : IsCompact (⋃ i ∈ J, K i) := J.isCompact_biUnion hK
    have h1 : ∀ a, Real.exp (-r) < a → ∃ w ∈ ⋃ i ∈ J, K i, dist z w < a := fun a ha => by
      obtain ⟨w, hw, hzw⟩ := (Metric.infDist_lt_iff hne).1 (lt_of_le_of_lt hz (lt_min ha hr))
      exact ⟨w, hS z hzS w hw (hzw.trans_le (min_le_right _ _)), hzw.trans_le (min_le_left _ _)⟩
    obtain ⟨w₁, hw₁, -⟩ := h1 _ hr
    obtain ⟨w, hw, hzw⟩ := hU.exists_infDist_eq_dist ⟨w₁, hw₁⟩ z
    have h2 : dist z w ≤ Real.exp (-r) := le_of_forall_gt_imp_ge_of_dense fun a ha => by
      obtain ⟨w₂, hw₂, h3⟩ := h1 a ha
      exact hzw ▸ (Metric.infDist_le_dist_of_mem hw₂).trans h3.le
    obtain ⟨i, hi, hwi⟩ := mem_iUnion₂.1 hw
    exact mem_iUnion₂.2 ⟨i, hi, Metric.mem_cthickening_of_dist_le z w _ _ hwi h2⟩
  change _ ≤ ∑ i ∈ J, volume (Metric.cthickening (Real.exp (-r)) (K i)) * ENNReal.ofReal (Real.exp (-r) ^ (d - 2))
  rw [hexp, ← Finset.sum_mul]
  exact mul_le_mul_left ((measure_mono hsub).trans (measure_biUnion_finset_le _ _)) _

/-! ### The mass of the image -/

/-- **The mass of the image of a chord near `z₀`** is at most `(768 t/y)^d` times the mass of the chord in the box. -/
theorem boxLim_map_box_le {d : ℝ} (hd : d ∈ Ioo 1 2) {U : Region} {f : SphereMap} {p : Sph} {z₀ : ℂ} {t : ℝ}
    (ht : 0 < t) (hf : ChordChart f U p pole) (hU : U ⊆ half) (hball : pt '' Metric.ball z₀ (2 * t) ⊆ U)
    (hp : p ∈ pt '' Metric.sphere z₀ (2 * t)) (hpU : p ∉ U) :
    ∃ x y : ℝ, 0 < y ∧ ∀ B : Curve, B.Simple → halfChord B → B.realTrace = {0} →
      ∀ m : Measure ℝ, IsArcMeasure d B m → ∀ S ⊆ Metric.closedBall z₀ t,
        boxLim d (B.map f) S ≤ ENNReal.ofReal ((768 * (t / y)) ^ d) *
          m.map (point B) (Icc (x - 4 * y) (x + 4 * y) ×ℂ Icc (y / 4) (4 * y)) := by
  obtain ⟨⟨⟨-, -, hbij, -, hdiff⟩, hfc⟩, hf0, hfp⟩ := hf
  obtain ⟨q, hqs, rfl⟩ := hp
  set g : ℂ → ℂ := localCoord f with hg
  have hfg : ∀ w ∈ IGBlueprint.H, f (pt w) = pt (g w) ∧ pt (g w) ∈ U := fun w hw => by
    have h1 : f (pt w) ∈ U := hbij.mapsTo ⟨w, hw, rfl⟩
    obtain ⟨v, -, hv⟩ := hU h1
    have h2 : g w = v := by
      change value (f (pt w)) = v
      rw [← hv]
      rfl
    rw [h2, hv]
    exact ⟨rfl, h1⟩
  have hgd : DifferentiableOn ℂ g IGBlueprint.H := fun w hw =>
    (hdiff w ⟨w, hw, rfl⟩ (by rw [(hfg w hw).1]; exact OnePoint.coe_ne_infty _)).differentiableWithinAt
  have hgi : InjOn g IGBlueprint.H := fun w hw v hv h =>
    OnePoint.coe_injective (hbij.injOn ⟨w, hw, rfl⟩ ⟨v, hv, rfl⟩
      ((hfg w hw).1.trans ((congrArg pt h).trans (hfg v hv).1.symm)))
  have himg : ∀ u : ℂ, pt u ∈ U → u ∈ g '' IGBlueprint.H := fun u hu => by
    obtain ⟨_, ⟨w, hw, rfl⟩, hwu⟩ := hbij.surjOn hu
    exact ⟨w, hw, OnePoint.coe_injective ((hfg w hw).1.symm.trans hwu)⟩
  obtain ⟨x, y, hy, hbox⟩ := chart_box hgd hgi ht (fun u hu => himg u (hball ⟨u, hu, rfl⟩)) hqs
    (fun ⟨w, hw, h⟩ => hpU (h ▸ (hfg w hw).2))
  refine ⟨x, y, hy, fun B hs hc hr m hm S hS => ?_⟩
  set c := point B with hcdef
  have hcI := fun {s : ℝ} (h : s ∈ Ioo (0 : ℝ) 1) => run_interior hs hc hr h
  have hcc : ContinuousOn c (Ioo 0 1) := continuousOn_point hs hc
  have hci : InjOn c (Ioo 0 1) := fun s hs1 u hu h => by
    refine hs (Ioo_subset_Icc_self hs1) (Ioo_subset_Icc_self hu) ?_
    rw [(hcI hs1).1, (hcI hu).1]
    exact congrArg pt h
  have htr : (B.map f).trace = f '' B.trace := Lib.N19_2.trace_map_eq hc.2.2 hfc
  -- the times at which the image is near `z₀`
  set T : Set ℝ := {s ∈ Icc (0 : ℝ) 1 | f (B.run s) ∈ pt '' Metric.closedBall z₀ (6 / 5 * t)} with hT
  have hTc : IsCompact T := by
    have hrc : ContinuousOn (fun s => f (B.run s)) (Icc 0 1) :=
      hfc.comp (Lib.N1_2.continuousOn_run B) fun s h => hc.2.2 ⟨s, h, rfl⟩
    exact isCompact_Icc.of_isClosed_subset (hrc.preimage_isClosed_of_isClosed isClosed_Icc
      ((isCompact_closedBall z₀ _).image OnePoint.continuous_coe).isClosed) fun s h => h.1
  have hTI : T ⊆ Ioo 0 1 := fun s h => by
    obtain ⟨hs1, u, hu, hus⟩ := h
    refine ⟨lt_of_le_of_ne hs1.1 fun h0 => ?_, lt_of_le_of_ne hs1.2 fun h1 => ?_⟩
    · rw [← h0, show B.run 0 = pt 0 from hc.1, hf0] at hus
      have h2 : u = q := OnePoint.coe_injective hus
      have h3 : dist u z₀ ≤ 6 / 5 * t := hu
      rw [h2, Metric.mem_sphere.1 hqs] at h3
      linarith
    · rw [h1, show B.run 1 = pole from hc.2.1, hfp] at hus
      exact OnePoint.coe_ne_infty _ hus
  obtain ⟨a, b, ha, hab, hb, hTab⟩ : ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ b < 1 ∧ T ⊆ Icc a b := by
    rcases T.eq_empty_or_nonempty with h | h
    · exact ⟨1 / 2, 1 / 2, by norm_num, le_rfl, by norm_num, h ▸ empty_subset _⟩
    · obtain ⟨a, haT, ha⟩ := hTc.exists_isLeast h
      obtain ⟨b, hbT, hb⟩ := hTc.exists_isGreatest h
      exact ⟨a, b, (hTI haT).1, hb haT, (hTI hbT).2, fun s hsT => ⟨ha hsT, hb hsT⟩⟩
  have hI01 : Icc a b ⊆ Ioo 0 1 := fun s h => ⟨ha.trans_le h.1, h.2.trans_lt hb⟩
  have hmaps : MapsTo c (Icc a b) IGBlueprint.H := fun s h => (hcI (hI01 h)).2
  have hgc : ContinuousOn (g ∘ c) (Icc a b) := hgd.continuousOn.comp (hcc.mono hI01) hmaps
  -- short arcs
  obtain ⟨δ, hδ, hosc⟩ := Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous hgc)
    (t / 10) (by linarith)
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / δ)
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set τ : ℕ → ℝ := fun i => a + i * ((b - a) / (n + 1)) with hτ
  have hstep : 0 ≤ (b - a) / ((n : ℝ) + 1) := div_nonneg (by linarith) hn1.le
  have hτm : Monotone τ := fun i j hij => by
    simp only [hτ]
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    nlinarith
  have hτ0 : τ 0 = a := by simp [hτ]
  have hτn : τ (n + 1) = b := by
    simp only [hτ]
    push_cast
    field_simp
    ring
  have hτd : ∀ i, τ (i + 1) - τ i < δ := fun i => by
    have h1 : τ (i + 1) - τ i = (b - a) / ((n : ℝ) + 1) := by
      simp only [hτ]
      push_cast
      ring
    rw [h1, div_lt_iff₀ hn1]
    rw [div_lt_iff₀ hδ] at hn
    nlinarith
  classical
  set J : Finset ℕ := (Finset.range (n + 1)).filter fun i =>
    ∃ s ∈ Icc (τ i) (τ (i + 1)), dist (g (c s)) z₀ ≤ 11 / 10 * t with hJ
  have hJab : ∀ i ∈ J, a ≤ τ i ∧ τ (i + 1) ≤ b := fun i hi => by
    have h1 := Finset.mem_range.1 (Finset.mem_filter.1 hi).1
    exact ⟨hτ0 ▸ hτm (Nat.zero_le i), hτn ▸ hτm h1⟩
  have hJsub : ∀ i ∈ J, Icc (τ i) (τ (i + 1)) ⊆ Icc a b := fun i hi => Icc_subset_Icc (hJab i hi).1 (hJab i hi).2
  have hJnear : ∀ i ∈ J, ∀ s ∈ Icc (τ i) (τ (i + 1)), dist (g (c s)) z₀ ≤ 6 / 5 * t := fun i hi s hsi => by
    obtain ⟨u, hu, hd1⟩ := (Finset.mem_filter.1 hi).2
    have h1 : dist s u < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hsi.1, hsi.2, hu.1, hu.2, hτd i]
    have h2 : dist (g (c s)) (g (c u)) < t / 10 := hosc s (hJsub i hi hsi) u (hJsub i hi hu) h1
    linarith [dist_triangle (g (c s)) (g (c u)) z₀]
  -- the content of the arcs and of their images
  have harc : ∀ s u, a ≤ s → s ≤ u → u ≤ b → HasContent d (c '' Icc s u) (m (Icc s u)) := fun s u has hsu hub => by
    have h1 := hm.content s u (ha.trans_le has) hsu (hub.trans_lt hb)
    have h2 : arc B s u = c '' Icc s u := by
      ext z
      constructor
      · rintro ⟨v, hv, hvz⟩
        exact ⟨v, hv, OnePoint.coe_injective ((hcI (hI01 (Icc_subset_Icc has hub hv))).1.symm.trans hvz)⟩
      · rintro ⟨v, hv, rfl⟩
        exact ⟨v, hv, (hcI (hI01 (Icc_subset_Icc has hub hv))).1⟩
    rwa [h2] at h1
  have himage := Piece.content_change_of_chart hd (hcc.mono hI01) (hci.mono hI01) m hm.diffuse (hm.finite a b ha hb)
    harc Lib.N1_1.isOpen_H hmaps hgd hgi
  have hne : (B.map f).finiteTrace.Nonempty := by
    refine ⟨q, ?_⟩
    change pt q ∈ (B.map f).trace
    rw [htr]
    exact ⟨pt 0, ⟨0, left_mem_Icc.2 zero_le_one, hc.1⟩, hf0⟩
  have hsum := boxLim_le_sum (d := d) (A := B.map f) (S := S) J (fun i => (g ∘ c) '' Icc (τ i) (τ (i + 1)))
    (fun i => ∫⁻ u in Icc (τ i) (τ (i + 1)), ENNReal.ofReal (‖deriv g (c u)‖ ^ d) ∂m)
    (fun i hi => isCompact_Icc.image_of_continuousOn (hgc.mono (hJsub i hi)))
    (fun i hi => himage _ _ (hJab i hi).1 (hτm (Nat.le_succ i)) (hJab i hi).2) (t := t / 10) (by linarith)
    (fun z hz w hw hzw => ?_) hne
  · refine hsum.trans ?_
    have hterm : ∀ i ∈ J, ∫⁻ u in Icc (τ i) (τ (i + 1)), ENNReal.ofReal (‖deriv g (c u)‖ ^ d) ∂m ≤
        ENNReal.ofReal ((768 * (t / y)) ^ d) * m (Icc (τ i) (τ (i + 1))) := fun i hi => by
      rw [← setLIntegral_const]
      refine setLIntegral_mono measurable_const fun u hu => ENNReal.ofReal_le_ofReal ?_
      exact Real.rpow_le_rpow (norm_nonneg _) (hbox _ (hmaps (hJsub i hi hu)) (hJnear i hi u hu)).2 (by linarith [hd.1])
    refine (Finset.sum_le_sum hterm).trans ?_
    have hcm : Measurable c := measurable_point B
    have hbm : MeasurableSet (Icc (x - 4 * y) (x + 4 * y) ×ℂ Icc (y / 4) (4 * y)) :=
      (measurableSet_Icc.preimage Complex.measurable_re).inter (measurableSet_Icc.preimage Complex.measurable_im)
    rw [← Finset.mul_sum, Measure.map_apply hcm hbm]
    exact mul_le_mul_right (sum_arcs_le hτm hm.diffuse J fun i hi u hu =>
      (hbox _ (hmaps (hJsub i hi hu)) (hJnear i hi u hu)).1) _
  · have hwz : dist w z₀ ≤ 11 / 10 * t := by
      have h1 : dist z z₀ ≤ t := hS hz
      have h2 := dist_triangle w z z₀
      rw [dist_comm w z] at h2
      linarith
    have hw' : pt w ∈ f '' B.trace := htr ▸ hw
    obtain ⟨_, ⟨s, hsI, rfl⟩, hsw⟩ := hw'
    have hsT : s ∈ T := ⟨hsI, w, Metric.mem_closedBall.2 (by linarith), hsw.symm⟩
    have hgw : g (c s) = w := by
      rw [(hcI (hTI hsT)).1, (hfg _ (hcI (hTI hsT)).2).1] at hsw
      exact OnePoint.coe_injective hsw
    obtain ⟨i, hi, his⟩ := exists_step τ (s := s) n (by rw [hτ0, hτn]; exact hTab hsT)
    exact mem_iUnion₂.2 ⟨i, Finset.mem_filter.2 ⟨hi, s, his, by rw [hgw]; exact hwz⟩, s, his, hgw⟩

end MoT.N23.C6Stop
