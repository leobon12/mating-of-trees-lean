import MoT.Num.N23_ray_piecelen
import MoT.Pf.S18_N6t
import MoT.Pf.S18_N5Rb
import MoT.S03S2A

/-! # 23.6: the length of a piece of a curve

`piece_of_common`: the common length of a field on the plane, with the edge rule, is the length of every piece.
`wall_chart`: the length of a piece moves with a conformal map defined near the piece. Only the edge rule of the image
curve is used; the curve before the map carries no rule of its own.

The chart of the curve before the map is built near the piece from a shore chart of the image curve, as in
`MoT.Pf.S18_N6t.local_length`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical ComplexConjugate
open IGBlueprint MoT MoT.Sfc MoT.Anc

namespace MoT.N23.Piece

open MoT.N23 IGBlueprint.Lib MoT.Pf.S18_N5 MoT.Pf.S18_N6t InteractingSLE.R16 QuantumZipper.CA

namespace Wall

/-! ## Measures on the line -/

theorem meas_pre {u : ℝ → ℝ} {J A : Set ℝ} (hu : ContinuousOn u J) (hJ : MeasurableSet J) (hA : MeasurableSet A) :
    MeasurableSet (J ∩ u ⁻¹' A) := by
  have h : J ∩ u ⁻¹' A = Subtype.val '' (J.restrict u ⁻¹' A) := by
    ext x
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨x, h1⟩, h2, rfl⟩
    · rintro ⟨⟨y, hy⟩, h2, rfl⟩
      exact ⟨hy, h2⟩
  rw [h]
  exact hJ.subtype_image (hu.restrict.measurable hA)

theorem meas_image {g : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) (hg : ContinuousOn g I) : MeasurableSet (g '' I) := by
  obtain ⟨K, hKc, hKI, hKu, -⟩ := hI.exists_iUnion_isClosed
  have h : g '' I = ⋃ n : ℕ, ⋃ m : ℕ, g '' (K n ∩ Icc (-(m : ℝ)) m) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      rw [← hKu] at ht
      obtain ⟨n, hn⟩ := mem_iUnion.1 ht
      obtain ⟨m, hm⟩ := exists_nat_ge |t|
      exact mem_iUnion₂.2 ⟨n, m, mem_image_of_mem _ ⟨hn, abs_le.1 hm⟩⟩
    · exact iUnion₂_subset fun n m => image_mono (inter_subset_left.trans (hKI n))
  rw [h]
  refine MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun m => ?_
  have hc : IsCompact (K n ∩ Icc (-(m : ℝ)) m) := isCompact_Icc.inter_left (hKc n)
  exact (hc.image_of_continuousOn (hg.mono (inter_subset_left.trans (hKI n)))).isClosed.measurableSet

theorem map_res {m : Measure ℝ} {u : ℝ → ℝ} {S A : Set ℝ} (hu : ContinuousOn u S) (hS : MeasurableSet S)
    (hA : MeasurableSet A) : (m.restrict S).map u A = m (u ⁻¹' A ∩ S) := by
  rw [Measure.map_apply_of_aemeasurable (hu.aemeasurable hS) hA, Measure.restrict_apply' hS]

/-- A rule `ν = u_* m` on an arc holds on every part of the arc. -/
theorem ri {ν m : Measure ℝ} {u : ℝ → ℝ} {J S : Set ℝ} (hu : ContinuousOn u J) (hi : InjOn u J) (hJ : MeasurableSet J)
    (h : ν.restrict (u '' J) = (m.restrict J).map u) (hSJ : S ⊆ J) (hS : MeasurableSet S) :
    ν.restrict (u '' S) = (m.restrict S).map u := by
  have hm : MeasurableSet (u '' S) := hS.image_of_continuousOn_injOn (hu.mono hSJ) (hi.mono hSJ)
  refine Measure.ext fun A hA => ?_
  rw [map_res (hu.mono hSJ) hS hA, ← Measure.restrict_restrict_of_subset (μ := ν) (image_mono (f := u) hSJ), h,
    Measure.restrict_apply hA, map_res hu hJ (hA.inter hm)]
  congr 1
  ext t
  constructor
  · rintro ⟨⟨ht1, s, hs, hst⟩, htJ⟩
    rw [hi (hSJ hs) htJ hst] at hs
    exact ⟨ht1, hs⟩
  · rintro ⟨ht1, ht2⟩
    exact ⟨⟨ht1, mem_image_of_mem _ ht2⟩, hSJ ht2⟩

theorem map_rule {q m : Measure ℝ} {g u : ℝ → ℝ} {I J : Set ℝ} (hI : IsOpen I) (hJ : IsOpen J)
    (hg : ContinuousOn g I) (hgJ : MapsTo g I J) (hu : ContinuousOn u J)
    (hq : ∀ B ⊆ I, MeasurableSet B → q B = m (g '' B)) :
    (q.restrict I).map (u ∘ g) = (m.restrict (g '' I)).map u := by
  have hgI : g '' I ⊆ J := hgJ.image_subset
  refine Measure.ext fun A hA => ?_
  rw [map_res (hu.comp hg hgJ) hI.measurableSet hA, map_res (hu.mono hgI) (meas_image hI hg) hA]
  have hB : (u ∘ g) ⁻¹' A ∩ I = I ∩ g ⁻¹' (J ∩ u ⁻¹' A) := by
    ext t
    exact ⟨fun h => ⟨h.2, hgJ h.2, h.1⟩, fun h => ⟨h.2.2, h.1⟩⟩
  have hBm : MeasurableSet ((u ∘ g) ⁻¹' A ∩ I) := by
    rw [hB]
    exact meas_pre hg hI.measurableSet (meas_pre hu hJ.measurableSet hA)
  have hC : g '' ((u ∘ g) ⁻¹' A ∩ I) = u ⁻¹' A ∩ g '' I := by
    rw [inter_comm, preimage_comp, image_inter_preimage, inter_comm]
  rw [hq _ inter_subset_right hBm, hC]

/-- Two measures on `S` which agree near each point of `S` are equal. -/
theorem eq_of_local {μ ν : Measure ℝ} {S : Set ℝ} (hμ : μ Sᶜ = 0) (hν : ν Sᶜ = 0)
    (h : ∀ t ∈ S, ∃ W : Set ℝ, IsOpen W ∧ t ∈ W ∧ μ.restrict W = ν.restrict W) : μ = ν := by
  choose W ho ht he using h
  obtain ⟨T, hTc, hTu⟩ := TopologicalSpace.isOpen_iUnion_countable (fun t : S => W t t.2) fun t => ho t t.2
  have h1 : μ.restrict (⋃ t ∈ T, W t t.2) = ν.restrict (⋃ t ∈ T, W t t.2) :=
    (Measure.restrict_biUnion_congr hTc).2 fun t _ => he t t.2
  have hS : S ⊆ ⋃ t ∈ T, W t t.2 := by
    intro t htS
    rw [hTu]
    exact mem_iUnion.2 ⟨⟨t, htS⟩, ht t htS⟩
  have key : ∀ m : Measure ℝ, m Sᶜ = 0 → m.restrict (⋃ t ∈ T, W t t.2) = m := fun m hm =>
    Measure.restrict_eq_self_of_ae_mem (ae_iff.2 (measure_mono_null (compl_subset_compl.2 hS) hm))
  rwa [key μ hμ, key ν hν] at h1

/-! ## The edge rule in a chart -/

theorem reg0 (U : Window) : regular U (fun _ => (0 : ℝ)) = 0 := by
  refine Lib.N25_2.fld_ext fun φ => ?_
  rw [Lib.N25_2.regular_apply (continuousOn_const.locallyIntegrableOn U.isOpen.measurableSet)]
  simp

theorem edge_apply {γ : ℝ} {J : Set ℝ} {hF : HField} (he : EdgeRule γ hWin J hF) {φ : ℂ → ℂ} {I : Set ℝ} {g : ℝ → ℝ}
    (hc : EdgeChart φ hWin hWin I J g) :
    ∀ B ⊆ I, MeasurableSet B → qLenOn γ I (chg γ hWin φ hF) B = qLenOn γ J hF (g '' B) := by
  intro B hB hBm
  have h := (he (fun _ => 0) continuousOn_const hWin φ I g hc).2.2 B hB hBm
  rw [reg0, add_zero, edgeLen_half, edgeLen_half] at h
  simpa using h

theorem edge_cont {φ : ℂ → ℂ} {U : Window} {I J : Set ℝ} {g : ℝ → ℝ} (hc : EdgeChart φ hWin U I J g) :
    ContinuousOn g I := by
  have hH : points hWin = {z : ℂ | 0 < z.im} := rfl
  intro x hx
  refine (Metric.continuousAt_iff.2 fun ε hε => ?_).continuousWithinAt
  obtain ⟨δ, hδ, h⟩ := Metric.tendsto_nhdsWithin_nhds.1 (hc.2.2 x hx).2 (ε / 2) (half_pos hε)
  obtain ⟨ρ, hρ, hρI⟩ := Metric.isOpen_iff.1 hc.2.1.1 x hx
  refine ⟨min (δ / 2) ρ, lt_min (half_pos hδ) hρ, fun y hy => ?_⟩
  have hyI : y ∈ I := hρI (Metric.mem_ball.2 (hy.trans_le (min_le_right _ _)))
  have hne : (𝓝[points hWin] (y : ℂ)).NeBot := by
    apply mem_closure_iff_nhdsWithin_neBot.1
    rw [hH, Complex.closure_setOfPred_lt_im]
    simp
  have h2 : dist (g y : ℂ) (g x : ℂ) ≤ ε / 2 := by
    refine le_of_tendsto ((hc.2.2 y hyI).2.dist tendsto_const_nhds) ?_
    have h3 : ∀ᶠ z in 𝓝[points hWin] (y : ℂ), dist z (x : ℂ) < δ := by
      refine nhdsWithin_le_nhds (Metric.eventually_nhds_iff.2 ⟨δ / 2, half_pos hδ, fun z hz => ?_⟩)
      have : dist (y : ℂ) (x : ℂ) < δ / 2 := by
        rw [Complex.isometry_ofReal.dist_eq]; exact hy.trans_le (min_le_left _ _)
      linarith [dist_triangle z (y : ℂ) (x : ℂ)]
    filter_upwards [h3, self_mem_nhdsWithin] with z hz hzH
    exact (h hzH hz).le
  rw [Complex.isometry_ofReal.dist_eq] at h2
  linarith

/-- The clause of `IsPieceLen` for one shore chart, from the edge rule of that chart. -/
theorem part_rule (γ : ℝ) {g : PlaneField} {A : Curve} (hAp : A.finish = pole) (he : MoT.Pf.S18_N4.Edge γ g A)
    {i : Side} {F : SphereMap} {J : Set ℝ} {u : ℝ → ℝ} (c : ShoreChart A i F J u) (U : Window) {T : Set ℝ}
    (hT : IsOpen T) (ν : Measure ℝ)
    (h : ν.restrict (u '' (J ∩ u ⁻¹' T)) =
      ((qLenOn γ J (chg γ hWin (localCoord F) g)).restrict (J ∩ u ⁻¹' T)).map u)
    (φ : ℂ → ℂ) (I : Set ℝ) (g1 : ℝ → ℝ) (hc : EdgeChart φ hWin hWin I J g1)
    (hm : MapsTo (localCoord F ∘ φ) (points hWin) (points U)) (hmT : MapsTo (u ∘ g1) I T) :
    ν.restrict ((u ∘ g1) '' I) =
      ((qLenOn γ I (chg γ hWin (localCoord F ∘ φ) (restrictField U g))).restrict I).map (u ∘ g1) := by
  have hF := (MoT.Pf.S18_N4.conf_chart hAp c).1
  have hφ : Conf φ hWin hWin := hc.1
  have hΨ : Conf (localCoord F ∘ φ) hWin U :=
    ⟨hF.diff.comp hφ.diff hφ.maps, hF.inj.comp hφ.inj hφ.maps, hm⟩
  have hk : chg γ hWin (localCoord F ∘ φ) (restrictField U g) = chg γ hWin φ (chg γ hWin (localCoord F) g) := by
    rw [MoT.S03S2.chg_rest γ hΨ le_top, chg_comp γ hF hφ]
  have hIo : IsOpen I := hc.2.1.1
  have hg1 : ContinuousOn g1 I := edge_cont hc
  have hg1J : MapsTo g1 I J := fun x hx => (hc.2.2 x hx).1
  have hS : g1 '' I ⊆ J ∩ u ⁻¹' T := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨hg1J ht, hmT ht⟩
  rw [image_comp, ri (c.cont.mono inter_subset_left) (c.injOn.mono inter_subset_left)
    (c.cont.isOpen_inter_preimage c.isOpen hT).measurableSet h hS (meas_image hIo hg1), hk]
  exact (map_rule hIo c.isOpen hg1 hg1J c.cont (edge_apply (he i F J u c) hc)).symm

/-! ## A conformal map of the half-plane onto a half-disc -/

def beta (x r : ℝ) (z : ℂ) : ℂ := x + r * ((z ^ (2⁻¹ : ℂ) - 1) / (z ^ (2⁻¹ : ℂ) + 1))

def gbeta (x r t : ℝ) : ℝ := x + r * ((√t - 1) / (√t + 1))

theorem root_re {z : ℂ} (hz : 0 < z.im) : 0 < (z ^ (2⁻¹ : ℂ)).re := by
  rw [Complex.cpow_inv_two_re]
  refine Real.sqrt_pos.2 ?_
  have : |z.re| < ‖z‖ := Complex.abs_re_lt_norm.2 hz.ne'
  linarith [neg_abs_le z.re]

theorem root_im {z : ℂ} (hz : 0 < z.im) : 0 < (z ^ (2⁻¹ : ℂ)).im := by
  rw [Complex.cpow_inv_two_im_eq_sqrt hz.le]
  refine Real.sqrt_pos.2 ?_
  have : |z.re| < ‖z‖ := Complex.abs_re_lt_norm.2 hz.ne'
  linarith [le_abs_self z.re]

theorem root_sq (z : ℂ) : (z ^ (2⁻¹ : ℂ)) ^ 2 = z := by
  simpa using Complex.cpow_nat_inv_pow z two_ne_zero

theorem root_ne {z : ℂ} (hz : 0 < z.im) : z ^ (2⁻¹ : ℂ) + 1 ≠ 0 := by
  intro h
  have h1 := congrArg Complex.re h
  rw [Complex.add_re, Complex.one_re, Complex.zero_re] at h1
  linarith [root_re hz]

theorem beta_mem (x r : ℝ) (hr : 0 < r) {z : ℂ} (hz : 0 < z.im) :
    0 < (beta x r z).im ∧ beta x r z ∈ Metric.ball (x : ℂ) r := by
  have h1 := root_re hz
  have h2 := root_im hz
  have h3 := root_ne hz
  set w : ℂ := z ^ (2⁻¹ : ℂ) with hw
  have hn : 0 < Complex.normSq (w + 1) := Complex.normSq_pos.2 h3
  have him : ((w - 1) / (w + 1)).im = 2 * w.im / Complex.normSq (w + 1) := by
    rw [Complex.div_im]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    ring
  have hlt : ‖(w - 1) / (w + 1)‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.2 h3)]
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im]
    nlinarith
  constructor
  · have e : (beta x r z).im = r * ((w - 1) / (w + 1)).im := by
      simp only [beta, ← hw, Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul]
    rw [e, him]
    exact mul_pos hr (div_pos (by linarith) hn)
  · rw [Metric.mem_ball, dist_eq_norm, beta, ← hw, add_sub_cancel_left, norm_mul, Complex.norm_of_nonneg hr.le]
    exact (mul_lt_mul_of_pos_left hlt hr).trans_eq (mul_one r)

theorem beta_diff (x r : ℝ) : DifferentiableOn ℂ (beta x r) {z : ℂ | 0 < z.im} := by
  intro z hz
  have h1 : DifferentiableAt ℂ (fun w : ℂ => w ^ (2⁻¹ : ℂ)) z :=
    differentiableAt_id.cpow_const (Or.inr (ne_of_gt hz))
  exact (((h1.sub_const 1).div (h1.add_const 1) (root_ne hz)).const_mul (r : ℂ)).const_add (x : ℂ)
    |>.differentiableWithinAt

theorem beta_inj (x r : ℝ) (hr : 0 < r) : InjOn (beta x r) {z : ℂ | 0 < z.im} := by
  intro a ha b hb h
  have h1 := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') (add_left_cancel h)
  rw [div_eq_div_iff (root_ne ha) (root_ne hb)] at h1
  have h2 : a ^ (2⁻¹ : ℂ) = b ^ (2⁻¹ : ℂ) := by linear_combination h1 / 2
  rw [← root_sq a, ← root_sq b, h2]

theorem beta_tendsto (x r : ℝ) {t : ℝ} (ht : 0 < t) (D : Set ℂ) :
    Tendsto (beta x r) (𝓝[D] (t : ℂ)) (𝓝 (gbeta x r t : ℂ)) := by
  have hr : (t : ℂ) ^ (2⁻¹ : ℂ) = ((√t : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow ht.le]
    norm_num
  have hne : (t : ℂ) ^ (2⁻¹ : ℂ) + 1 ≠ 0 := by
    rw [hr]
    exact_mod_cast (show √t + 1 ≠ 0 by positivity)
  have h1 : ContinuousAt (fun w : ℂ => w ^ (2⁻¹ : ℂ)) (t : ℂ) :=
    (differentiableAt_id.cpow_const (c := (2⁻¹ : ℂ)) (Or.inl (by simpa using ht))).continuousAt
  have h2 : ContinuousAt (beta x r) (t : ℂ) :=
    continuousAt_const.add (continuousAt_const.mul ((h1.sub continuousAt_const).div (h1.add continuousAt_const) hne))
  have e : beta x r (t : ℂ) = (gbeta x r t : ℂ) := by
    simp only [beta, gbeta, hr]
    push_cast
    rfl
  exact e ▸ h2.tendsto.mono_left nhdsWithin_le_nhds

theorem gbeta_mem (x r : ℝ) (hr : 0 < r) (t : ℝ) (ht : 0 < t) : gbeta x r t ∈ Ioo (x - r) (x + r) := by
  have h0 : 0 < √t := Real.sqrt_pos.2 ht
  have h1 : -1 < (√t - 1) / (√t + 1) := by rw [lt_div_iff₀ (by linarith)]; linarith
  have h2 : (√t - 1) / (√t + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have h3 := mul_lt_mul_of_pos_left h1 hr
  have h4 := mul_lt_mul_of_pos_left h2 hr
  unfold gbeta
  constructor <;> linarith

theorem gbeta_image (x r : ℝ) (hr : 0 < r) : gbeta x r '' Ioi 0 = Ioo (x - r) (x + r) := by
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨t, ht, rfl⟩
    exact gbeta_mem x r hr t ht
  · obtain ⟨s, hs⟩ : ∃ s, s = (y - x) / r := ⟨_, rfl⟩
    have h1 : -1 < s := by rw [hs, lt_div_iff₀ hr]; linarith [hy.1]
    have h2 : s < 1 := by rw [hs, div_lt_one hr]; linarith [hy.2]
    have h3 : 0 < (1 + s) / (1 - s) := div_pos (by linarith) (by linarith)
    refine ⟨((1 + s) / (1 - s)) ^ 2, pow_pos h3 2, ?_⟩
    have h4 : (1 : ℝ) - s ≠ 0 := by linarith
    have h5 : ((1 + s) / (1 - s) - 1) / ((1 + s) / (1 - s) + 1) = s := by
      rw [div_sub_one h4, div_add_one h4, div_div_div_cancel_right₀ h4,
        show 1 + s + (1 - s) = 2 by ring, show 1 + s - (1 - s) = s * 2 by ring]
      ring
    rw [gbeta, Real.sqrt_sq h3.le, h5, hs, mul_div_cancel₀ _ hr.ne']
    ring

theorem beta_chart (x r : ℝ) (hr : 0 < r) (J : Set ℝ) (hJ : Ioo (x - r) (x + r) ⊆ J) :
    EdgeChart (beta x r) hWin hWin (Ioi 0) J (gbeta x r) := by
  refine ⟨⟨beta_diff x r, beta_inj x r hr, fun z hz => (beta_mem x r hr hz).1⟩,
    ⟨isOpen_Ioi, fun t _ => ⟨1, one_pos, inter_comm _ _⟩⟩,
    fun t ht => ⟨hJ (gbeta_mem x r hr t ht), beta_tendsto x r ht _⟩⟩

/-! ## A chart of a curve near a piece -/

/-- A conformal map `Φ` of a half-disc off the curve, whose real boundary lies on the curve, is read by a chart of a
component of the complement: `Φ = G ∘ ψ` with `ψ` real and increasing on the real line. -/
theorem chart_near (C : Curve) (h01 : C.run 0 ≠ C.run 1) (x r : ℝ) (hr : 0 < r) (Φ : ℂ → ℂ)
    (hΦd : DifferentiableOn ℂ Φ ({z : ℂ | 0 < z.im} ∩ Metric.ball (x : ℂ) r))
    (hΦi : InjOn Φ ({z : ℂ | 0 < z.im} ∩ Metric.ball (x : ℂ) r))
    (hΦc : ContinuousOn Φ ({z : ℂ | 0 ≤ z.im} ∩ Metric.ball (x : ℂ) r))
    (hΦD : ∀ z ∈ {z : ℂ | 0 < z.im} ∩ Metric.ball (x : ℂ) r, pt (Φ z) ∉ C.trace)
    (hΦR : ∀ y : ℝ, (y : ℂ) ∈ Metric.ball (x : ℂ) r → pt (Φ y) ∈ C.trace) :
    ∃ (G : SphereMap) (V : Set Sph), IsComp C.traceᶜ V ∧ Extended G half V ∧
      ∃ s : ℝ, 0 < s ∧ s ≤ r ∧ ∃ ψ : ℂ → ℂ,
        DifferentiableOn ℂ ψ ({z : ℂ | 0 < z.im} ∩ Metric.ball (x : ℂ) s) ∧
        InjOn ψ ({z : ℂ | 0 < z.im} ∩ Metric.ball (x : ℂ) s) ∧
        ContinuousOn ψ ({z : ℂ | 0 ≤ z.im} ∩ Metric.ball (x : ℂ) s) ∧
        MapsTo ψ ({z : ℂ | 0 < z.im} ∩ Metric.ball (x : ℂ) s) {z : ℂ | 0 < z.im} ∧
        (∀ y : ℝ, (y : ℂ) ∈ Metric.ball (x : ℂ) s → (ψ y).im = 0) ∧
        (∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ Metric.ball (x : ℂ) s, G (pt (ψ z)) = pt (Φ z)) ∧
        StrictMonoOn (fun y : ℝ => (ψ y).re) (Icc (x - s / 2) (x + s / 2)) ∧
        ContinuousOn (fun y : ℝ => (ψ y).re) (Icc (x - s / 2) (x + s / 2)) := by
  have hBc : Continuous C.run := MoT.Pf.S18_N4.continuous_run C
  set H0 : Set ℂ := {z : ℂ | 0 < z.im} with hH0
  set D0 : Set ℂ := H0 ∩ Metric.ball (x : ℂ) r with hD0
  set X : Set ℂ := {z : ℂ | 0 ≤ z.im} ∩ Metric.ball (x : ℂ) r with hX
  have hH0o : IsOpen H0 := isOpen_lt continuous_const Complex.continuous_im
  have hD0o : IsOpen D0 := hH0o.inter Metric.isOpen_ball
  have hD0c : Convex ℝ D0 := (convex_halfSpace_im_gt 0).inter (convex_ball _ _)
  have hD0X : D0 ⊆ X := fun z hz => ⟨show 0 ≤ z.im from (show 0 < z.im from hz.1).le, hz.2⟩
  have hXD : X ⊆ closure D0 := by
    intro z hz
    have h1 : z ∈ closure H0 := by rw [hH0, Complex.closure_setOfPred_lt_im]; exact hz.1
    rw [hD0, inter_comm]
    exact Metric.isOpen_ball.inter_closure ⟨hz.2, h1⟩
  have hPpt : ContinuousOn (fun z : ℂ => pt (Φ z)) X := OnePoint.continuous_coe.comp_continuousOn hΦc
  -- the component of the complement of the curve
  set z0 : ℂ := (x : ℂ) + (r / 2 : ℝ) * Complex.I with hz0
  have hz0D : z0 ∈ D0 := by
    refine ⟨show 0 < z0.im by simp [hz0]; linarith, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm, hz0, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_of_nonneg (by linarith)]
    linarith
  set V : Set Sph := connectedComponentIn C.traceᶜ (pt (Φ z0)) with hVdef
  have hVcomp : IsComp C.traceᶜ V := ⟨_, hΦD z0 hz0D, rfl⟩
  have hFV : ∀ z ∈ D0, pt (Φ z) ∈ V := by
    intro z hz
    have hcon : IsPreconnected ((fun w => pt (Φ w)) '' D0) := hD0c.isPreconnected.image _ (hPpt.mono hD0X)
    refine hcon.subset_connectedComponentIn (mem_image_of_mem _ hz0D) ?_ (mem_image_of_mem _ hz)
    rintro _ ⟨w, hw, rfl⟩
    exact hΦD w hw
  have hVB : V ⊆ C.traceᶜ := connectedComponentIn_subset _ _
  -- the Riemann map of `V`
  have hBtc : IsCompact C.trace := isCompact_Icc.image hBc
  have hBlc : LocallyConnectedSpace C.trace := by
    let g : unitInterval → C.trace := fun t => ⟨C.run t, mem_image_of_mem _ t.2⟩
    have hg : Continuous g := (hBc.comp continuous_subtype_val).subtype_mk _
    have hgs : Function.Surjective g := by
      rintro ⟨_, t, ht, rfl⟩
      exact ⟨⟨t, ht⟩, rfl⟩
    have := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
    exact (hg.isClosedMap.isQuotientMap hg hgs).isCoinducing.locallyConnectedSpace
  have hBnt : C.trace.Nontrivial :=
    ⟨C.run 0, mem_image_of_mem _ ⟨le_rfl, zero_le_one⟩, C.run 1, mem_image_of_mem _ ⟨zero_le_one, le_rfl⟩, h01⟩
  obtain ⟨f, hf⟩ := SphereRiemann.exists_extended hBtc
    ((isConnected_Icc (zero_le_one' ℝ)).image _ hBc.continuousOn) hBnt hBlc hVcomp
  have hdisc : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, pt ζ ∈ disc := fun ζ hζ => ⟨ζ, hζ, rfl⟩
  have hfV : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, f (pt ζ) ∈ V := fun ζ hζ => hf.1.2.2.1.mapsTo (hdisc ζ hζ)
  have hfc : ContinuousOn (fun ζ : ℂ => f (pt ζ)) (Metric.closedBall (0 : ℂ) 1) :=
    hf.2.comp OnePoint.continuous_coe.continuousOn fun ζ hζ =>
      ArcNonconstancy.image_closedBall_subset ⟨ζ, hζ, rfl⟩
  set Ω : Set ℂ := Metric.ball (0 : ℂ) 1 ∩ (fun ζ : ℂ => f (pt ζ)) ⁻¹' {pole}ᶜ with hΩ
  have hΩo : IsOpen Ω := (hfc.mono Metric.ball_subset_closedBall).isOpen_inter_preimage Metric.isOpen_ball
    isOpen_compl_singleton
  have hpt : ∀ p : Sph, p ≠ pole → pt (value p) = p := by
    intro p hp
    obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hp
    rfl
  have hfl : ∀ ζ ∈ Ω, pt (localCoord f ζ) = f (pt ζ) := fun ζ hζ => hpt _ hζ.2
  have hfd : DifferentiableOn ℂ (localCoord f) Ω := fun ζ hζ =>
    (hf.1.2.2.2.2 ζ (hdisc ζ hζ.1) hζ.2).differentiableWithinAt
  have hfi : InjOn (localCoord f) Ω := by
    intro a ha b hb hab
    have h1 : f (pt a) = f (pt b) := by rw [← hfl a ha, ← hfl b hb, hab]
    exact OnePoint.coe_injective (hf.1.2.2.1.injOn (hdisc a ha.1) (hdisc b hb.1) h1)
  -- the change of chart
  set inv : ℂ → ℂ := Function.invFunOn (localCoord f) Ω with hinv
  have hinvd : DifferentiableOn ℂ inv (localCoord f '' Ω) :=
    SmallGammaGeodesics.CC.differentiableOn_leftInv hΩo hfd hfi fun z hz => hfi.leftInvOn_invFunOn hz
  have hFim : ∀ z ∈ D0, ∃ ζ ∈ Ω, f (pt ζ) = pt (Φ z) := by
    intro z hz
    obtain ⟨p, ⟨ζ, hζ, rfl⟩, hp⟩ := hf.1.2.2.1.surjOn (hFV z hz)
    refine ⟨ζ, ⟨hζ, ?_⟩, hp⟩
    show f (pt ζ) ≠ pole
    rw [hp]
    exact OnePoint.coe_ne_infty _
  have hFim' : MapsTo Φ D0 (localCoord f '' Ω) := by
    intro z hz
    obtain ⟨ζ, hζ, h⟩ := hFim z hz
    exact ⟨ζ, hζ, OnePoint.coe_injective (show pt (localCoord f ζ) = pt (Φ z) by rw [hfl ζ hζ, h])⟩
  set ψ0 : ℂ → ℂ := inv ∘ Φ with hψ0
  have hψ0b : ∀ z ∈ D0, ψ0 z ∈ Ω := fun z hz => Function.invFunOn_mem (hFim' hz)
  have hψ0e : ∀ z ∈ D0, f (pt (ψ0 z)) = pt (Φ z) := by
    intro z hz
    rw [← hfl _ (hψ0b z hz)]
    exact congrArg pt (Function.invFunOn_eq (hFim' hz))
  have hψ0d : DifferentiableOn ℂ ψ0 D0 := hinvd.comp hΦd hFim'
  have hψ0i : InjOn ψ0 D0 := by
    intro a ha b hb hab
    have h1 : pt (Φ a) = pt (Φ b) := by rw [← hψ0e a ha, ← hψ0e b hb, hab]
    exact hΦi ha hb (OnePoint.coe_injective h1)
  -- boundary values
  have hcl : ∀ y : ℂ, y ∈ X → ∀ ζ ∈ Metric.closedBall (0 : ℂ) 1, MapClusterPt ζ (𝓝[D0] y) ψ0 →
      f (pt ζ) = pt (Φ y) := by
    intro y hy ζ hζ hc
    have hne : (𝓝[D0] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hXD hy)
    have h1 : MapClusterPt (f (pt ζ)) (𝓝[D0] y) ((fun w => f (pt w)) ∘ ψ0) := by
      refine hc.tendsto_comp' ?_
      refine (hfc ζ hζ).tendsto.mono_left (le_inf inf_le_left ?_)
      refine inf_le_right.trans (le_principal_iff.2 (mem_map.2 ?_))
      exact mem_of_superset self_mem_nhdsWithin fun w hw => Metric.ball_subset_closedBall (hψ0b w hw).1
    have h2 : Tendsto ((fun w => f (pt w)) ∘ ψ0) (𝓝[D0] y) (𝓝 (pt (Φ y))) := by
      have h3 : Tendsto (fun w => pt (Φ w)) (𝓝[D0] y) (𝓝 (pt (Φ y))) :=
        (hPpt y hy).mono_left (nhdsWithin_mono _ hD0X)
      exact h3.congr' (eventually_mem_nhdsWithin.mono fun w hw => (hψ0e w hw).symm)
    exact eq_of_nhds_neBot (ClusterPt.mono h1 h2)
  have hlim : ∀ y ∈ X, ∃ w, Tendsto ψ0 (𝓝[D0] y) (𝓝 w) := by
    intro y hy
    rcases (show 0 ≤ y.im from hy.1).eq_or_lt with h0 | h0
    swap
    · exact ⟨ψ0 y, (hψ0d.continuousOn y ⟨h0, hy.2⟩).tendsto⟩
    have hyr : ((y.re : ℝ) : ℂ) = y := Complex.ext rfl (by simpa using h0)
    refine limit_exists hψ0d.continuousOn (fun δ _ => (hD0c.inter (convex_ball _ _)).isPreconnected)
      (mem_closure_iff_nhdsWithin_neBot.1 (hXD hy))
      (fun w hw => Metric.ball_subset_closedBall (hψ0b w hw).1) hf (q := pt (Φ y)) fun ζ hζ hc => ?_
    have h1 := hcl y hy ζ hζ hc
    refine ⟨le_antisymm (mem_closedBall_zero_iff.1 hζ) (not_lt.1 fun hlt => ?_), h1⟩
    refine hVB (hfV ζ (mem_ball_zero_iff.2 hlt)) ?_
    rw [h1, ← hyr]
    exact hΦR y.re (by rw [hyr]; exact hy.2)
  set Ψ : ℂ → ℂ := extendFrom D0 ψ0 with hΨ
  have hΨc : ContinuousOn Ψ X := continuousOn_extendFrom hXD hlim
  have hΨD : ∀ z ∈ D0, Ψ z = ψ0 z := fun z hz =>
    extendFrom_eq (subset_closure hz) (hψ0d.continuousOn z hz)
  have hΨt : ∀ y ∈ X, Tendsto ψ0 (𝓝[D0] y) (𝓝 (Ψ y)) := fun y hy => tendsto_extendFrom (hlim y hy)
  have hΨb : ∀ y ∈ X, Ψ y ∈ Metric.closedBall (0 : ℂ) 1 := by
    intro y hy
    have hne : (𝓝[D0] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hXD hy)
    exact Metric.isClosed_closedBall.mem_of_tendsto (hΨt y hy)
      (eventually_mem_nhdsWithin.mono fun w hw => Metric.ball_subset_closedBall (hψ0b w hw).1)
  have hΨf : ∀ y ∈ X, f (pt (Ψ y)) = pt (Φ y) := by
    intro y hy
    have hne : (𝓝[D0] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hXD hy)
    exact hcl y hy _ (hΨb y hy) (hΨt y hy).mapClusterPt
  have hΨ1 : ∀ y : ℝ, (y : ℂ) ∈ Metric.ball (x : ℂ) r → ‖Ψ y‖ = 1 := by
    intro y hy
    have hyX : (y : ℂ) ∈ X := ⟨by simp, hy⟩
    refine le_antisymm (mem_closedBall_zero_iff.1 (hΨb _ hyX)) (not_lt.1 fun hlt => ?_)
    refine hVB (hfV _ (mem_ball_zero_iff.2 hlt)) ?_
    rw [hΨf _ hyX]
    exact hΦR y hy
  -- rotate and shrink
  have hxX : (x : ℂ) ∈ X := ⟨by simp, Metric.mem_ball_self hr⟩
  obtain ⟨ζ0, hζ0n, hζ0⟩ : ∃ ζ0 : ℂ, ‖ζ0‖ = 1 ∧ Ψ x ≠ ζ0 := by
    by_cases h : Ψ x = 1
    · exact ⟨-1, by simp, by rw [h]; norm_num⟩
    · exact ⟨1, by simp, h⟩
  have h4 : ∀ᶠ z in 𝓝[X] (x : ℂ), Ψ z ≠ ζ0 :=
    (hΨc x hxX).tendsto.eventually (isOpen_compl_singleton.mem_nhds hζ0)
  obtain ⟨r4, hr4, h4'⟩ := Metric.mem_nhdsWithin_iff.1 h4
  set s : ℝ := min r4 r with hsdef
  have hs : 0 < s := lt_min hr4 hr
  have hsr : s ≤ r := min_le_right _ _
  set D1 : Set ℂ := H0 ∩ Metric.ball (x : ℂ) s with hD1
  set X1 : Set ℂ := {z : ℂ | 0 ≤ z.im} ∩ Metric.ball (x : ℂ) s with hX1
  have hD10 : D1 ⊆ D0 := inter_subset_inter_right _ (Metric.ball_subset_ball hsr)
  have hX10 : X1 ⊆ X := inter_subset_inter_right _ (Metric.ball_subset_ball hsr)
  have hD1X : D1 ⊆ X1 := fun z hz => ⟨show 0 ≤ z.im from (show 0 < z.im from hz.1).le, hz.2⟩
  have hζ00 : ζ0 ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hζ0n; exact one_ne_zero hζ0n.symm
  have hΨζ : ∀ z ∈ X1, Ψ z / ζ0 ≠ 1 := by
    intro z hz h
    rw [div_eq_one_iff_eq hζ00] at h
    exact h4' ⟨Metric.ball_subset_ball (min_le_left _ _) hz.2, hX10 hz⟩ h
  set ψ : ℂ → ℂ := fun z => N7_4.cayleyℂ (Ψ z / ζ0) with hψdef
  have hψpt : ∀ z ∈ X1, ζ0 * N9_4Redraw.mC (pt (ψ z)) = Ψ z := by
    intro z hz
    have h1 : pt (ψ z) = N7_4.cayley (Ψ z / ζ0) := by
      rw [N7_4.cayley, if_neg (hΨζ z hz)]
    have h2 : Ψ z / ζ0 ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, norm_div, hζ0n, div_one]
      exact mem_closedBall_zero_iff.1 (hΨb z (hX10 hz))
    rw [h1, N9_4Redraw.mC_cayley h2, mul_div_cancel₀ _ hζ00]
  have hψc : ContinuousOn ψ X1 := by
    intro z hz
    have h1 : ContinuousWithinAt (fun z => Ψ z / ζ0) X1 z := ((hΨc z (hX10 hz)).mono hX10).div_const _
    refine ((continuousWithinAt_const.mul (continuousWithinAt_const.add h1)).div
      (continuousWithinAt_const.sub h1) (sub_ne_zero.2 (hΨζ z hz).symm) :)
  have hψd : DifferentiableOn ℂ ψ D1 := by
    intro z hz
    have h1 : DifferentiableWithinAt ℂ (fun z => Ψ z / ζ0) D1 z := by
      refine ((hψ0d.mono hD10 z hz).div_const ζ0).congr (fun w hw => ?_) ?_
      · rw [hΨD w (hD10 hw)]
      · rw [hΨD z (hD10 hz)]
    exact (((differentiableWithinAt_const _).add h1).const_mul _).div ((differentiableWithinAt_const _).sub h1)
      (sub_ne_zero.2 (hΨζ z (hD1X hz)).symm)
  have him : ∀ w : ℂ, (N7_4.cayleyℂ w).im = (1 - Complex.normSq w) / Complex.normSq (1 - w) := by
    intro w
    unfold N7_4.cayleyℂ
    rw [Complex.div_im]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.normSq_apply]
    ring
  have hψH : MapsTo ψ D1 H0 := by
    intro z hz
    have h1 : ‖Ψ z / ζ0‖ < 1 := by
      rw [norm_div, hζ0n, div_one, hΨD z (hD10 hz)]
      exact mem_ball_zero_iff.1 (hψ0b z (hD10 hz)).1
    show 0 < (ψ z).im
    rw [hψdef]
    simp only [him]
    refine div_pos ?_ (Complex.normSq_pos.2 (sub_ne_zero.2 (hΨζ z (hD1X hz)).symm))
    rw [Complex.normSq_eq_norm_sq]
    have := norm_nonneg (Ψ z / ζ0)
    nlinarith
  have hψr : ∀ y : ℝ, (y : ℂ) ∈ Metric.ball (x : ℂ) s → (ψ y).im = 0 := by
    intro y hy
    rw [hψdef]
    simp only [him]
    rw [Complex.normSq_eq_norm_sq, norm_div, hζ0n, div_one, hΨ1 y (Metric.ball_subset_ball hsr hy)]
    norm_num
  have hψi : InjOn ψ D1 := by
    intro a ha b hb hab
    refine hψ0i (hD10 ha) (hD10 hb) ?_
    rw [← hΨD a (hD10 ha), ← hΨD b (hD10 hb), ← hψpt a (hD1X ha), ← hψpt b (hD1X hb), hab]
  -- the chart of the component
  set G : SphereMap := fun p => f (pt (ζ0 * N9_4Redraw.mC p)) with hGdef
  have hGψ : ∀ z ∈ X1, G (pt (ψ z)) = pt (Φ z) := by
    intro z hz
    rw [hGdef]
    simp only
    rw [hψpt z hz, hΨf z (hX10 hz)]
  have hmb : ∀ w : ℂ, ‖ζ0 * w‖ = ‖w‖ := fun w => by rw [norm_mul, hζ0n, one_mul]
  have hmD : ∀ p ∈ half, ζ0 * N9_4Redraw.mC p ∈ Metric.ball (0 : ℂ) 1 := by
    intro p hp
    rw [mem_ball_zero_iff, hmb]
    exact N9_4Redraw.norm_mC_lt hp
  have hG : Extended G half V := by
    refine ⟨⟨N1_2.isRegion_half, hf.1.2.1, ⟨?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
    · intro p hp
      exact hfV _ (hmD p hp)
    · intro p hp p' hp' h
      have h1 := hf.1.2.2.1.injOn (hdisc _ (hmD p hp)) (hdisc _ (hmD p' hp')) h
      have h2 := mul_left_cancel₀ hζ00 (OnePoint.coe_injective h1)
      exact N9_4Redraw.mC_injOn (subset_closure hp) (subset_closure hp') h2
    · intro q hq
      obtain ⟨_, ⟨ζ, hζ, rfl⟩, h⟩ := hf.1.2.2.1.surjOn hq
      have hw : ζ / ζ0 ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_div, hζ0n, div_one]; exact mem_ball_zero_iff.1 hζ
      have hw1 : ζ / ζ0 ≠ 1 := by
        intro h1
        rw [h1, mem_ball_zero_iff, norm_one] at hw
        exact lt_irrefl _ hw
      refine ⟨N7_4.cayley (ζ / ζ0), ?_, ?_⟩
      · rw [N7_4.cayley, if_neg hw1]
        refine ⟨_, show 0 < (N7_4.cayleyℂ (ζ / ζ0)).im from ?_, rfl⟩
        rw [him]
        refine div_pos ?_ (Complex.normSq_pos.2 (sub_ne_zero.2 hw1.symm))
        rw [Complex.normSq_eq_norm_sq]
        have h1 := mem_ball_zero_iff.1 hw
        have := norm_nonneg (ζ / ζ0)
        nlinarith
      · rw [hGdef]
        simp only
        rw [N9_4Redraw.mC_cayley (Metric.ball_subset_closedBall hw), mul_div_cancel₀ _ hζ00]
        exact h
    · have h1 : ContinuousOn (fun p => ζ0 * N9_4Redraw.mC p) half :=
        continuousOn_const.mul (N9_4Redraw.continuousOn_mC.mono subset_closure)
      exact hfc.comp h1 fun p hp => Metric.ball_subset_closedBall (hmD p hp)
    · intro z hz hne
      have hz' : 0 < z.im := by
        obtain ⟨w, hw, hwz⟩ := hz
        rwa [OnePoint.coe_injective hwz] at hw
      have hzI : z + Complex.I ≠ 0 := by
        intro h
        have := congrArg Complex.im h
        simp only [Complex.add_im, Complex.I_im, Complex.zero_im] at this
        linarith
      have e : localCoord G = fun w => localCoord f (ζ0 * N9_4Redraw.mC (pt w)) := rfl
      rw [e]
      have h1 : DifferentiableAt ℂ (fun w => ζ0 * N9_4Redraw.mC (pt w)) z := by
        have e1 : (fun w => ζ0 * N9_4Redraw.mC (pt w)) = fun w => ζ0 * ((w - Complex.I) / (w + Complex.I)) := by
          funext w
          rw [N9_4Redraw.mC_pt]
        rw [e1]
        exact ((by fun_prop : DifferentiableAt ℂ (fun w : ℂ => w - Complex.I) z).div
          (by fun_prop : DifferentiableAt ℂ (fun w : ℂ => w + Complex.I) z) hzI).const_mul _
      have h2 : ζ0 * N9_4Redraw.mC (pt z) ∈ Ω := ⟨hmD (pt z) hz, hne⟩
      have h3 : DifferentiableAt ℂ (localCoord f) (ζ0 * N9_4Redraw.mC (pt z)) :=
        hfd.differentiableAt (hΩo.mem_nhds h2)
      exact DifferentiableAt.comp (𝕜 := ℂ) (g := localCoord f) z h3 h1
    · have h1 : ContinuousOn (fun p => ζ0 * N9_4Redraw.mC p) (closure half) :=
        continuousOn_const.mul N9_4Redraw.continuousOn_mC
      refine hfc.comp h1 fun p hp => ?_
      rw [mem_closedBall_zero_iff, hmb]
      exact N9_4Redraw.norm_mC_le hp
  -- boundary values increase
  have hR : IsRealBoundaryConformal ψ x s := by
    refine ⟨hψd, hψc, fun z hz hz0 => ?_, hψH, hψi⟩
    have hzr : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl (by simpa using hz0.symm)
    rw [← hzr]
    exact hψr z.re (by rwa [hzr])
  set g : ℝ → ℝ := fun y => (ψ y).re with hgdef
  have hIball : ∀ y ∈ Icc (x - s / 2) (x + s / 2), (y : ℂ) ∈ Metric.ball (x : ℂ) s := by
    intro y hy
    rw [Metric.mem_ball, Complex.isometry_ofReal.dist_eq, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hsw : ∀ y : ℝ, (schwarzReflect ψ y).re = g y := by
    intro y
    simp [schwarzReflect, hgdef]
  have hderiv : ∀ y ∈ Icc (x - s / 2) (x + s / 2), HasDerivAt g (deriv (schwarzReflect ψ) y).re y := by
    intro y hy
    have h1 := (hR.differentiableOn_schwarzReflect.differentiableAt
      (Metric.isOpen_ball.mem_nhds (hIball y hy))).hasDerivAt
    have h2 := h1.real_of_complex
    exact h2.congr_of_eventuallyEq (Eventually.of_forall fun t => (hsw t).symm)
  have hgc : ContinuousOn g (Icc (x - s / 2) (x + s / 2)) := fun y hy =>
    (hderiv y hy).continuousAt.continuousWithinAt
  have hgm : StrictMonoOn g (Icc (x - s / 2) (x + s / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hgc fun y hy => ?_
    have hy' : y ∈ Icc (x - s / 2) (x + s / 2) := interior_subset hy
    rw [(hderiv y hy').deriv]
    exact (hR.deriv_schwarzReflect_pos (hIball y hy')).2
  exact ⟨G, V, hVcomp, hG, s, hs, hsr, ψ, hψd, hψi, hψc, hψH, hψr, hGψ, hgm, hgc⟩

/-! ## The local step of the chart rule -/

/-- Near a time of a shore chart of the image curve which reads the piece, the moved length is the length of that
chart. -/
theorem local_step (γ : ℝ) {U V : Window} {f : ℂ → ℂ} (hf : Conf f V U) (g : PlaneField) (C A : Curve)
    (he : MoT.Pf.S18_N4.Edge γ g A) (hAp : A.finish = pole) (e : ℝ ≃o ℝ) (x y : ℝ) (h0 : 0 < x) (h1 : y < 1)
    (h0' : 0 < e x) (h1' : e y < 1) (hCs : C.Simple)
    (hC : ∀ u ∈ Icc x y, C.run u = pt (point C u) ∧ point C u ∈ points V)
    (hA : ∀ u ∈ Icc x y, A.run (e u) = pt (f (point C u)))
    (ν : Measure ℝ) (hν : IsPieceLen γ (chg γ V f (restrictField U g)) C (Ioo x y) ν)
    {i : Side} {F : SphereMap} {J : Set ℝ} {u : ℝ → ℝ} (c : ShoreChart A i F J u) {x0 : ℝ} (hx0 : x0 ∈ J)
    (hux : u x0 ∈ Ioo (e x) (e y)) :
    ∃ s : ℝ, 0 < s ∧ Ioo (x0 - s) (x0 + s) ⊆ J ∩ u ⁻¹' Ioo (e x) (e y) ∧
      (ν.map e).restrict (u '' Ioo (x0 - s) (x0 + s)) =
        ((qLenOn γ J (chg γ hWin (localCoord F) g)).restrict (Ioo (x0 - s) (x0 + s))).map u := by
  have hBc : Continuous C.run := MoT.Pf.S18_N4.continuous_run C
  obtain ⟨Uc, hUc, hF⟩ := c.comp
  have hUcA : Uc ⊆ A.traceᶜ := by
    obtain ⟨z, -, rfl⟩ := hUc
    exact connectedComponentIn_subset _ _
  have hsymm : ∀ t ∈ Ioo (e x) (e y), e.symm t ∈ Ioo x y := by
    intro t ht
    have h2 : e (e.symm t) = t := e.apply_symm_apply t
    exact ⟨e.lt_iff_lt.1 (by rw [h2]; exact ht.1), e.lt_iff_lt.1 (by rw [h2]; exact ht.2)⟩
  have hxy1 : ∀ v ∈ Icc x y, v ∈ unitInterval := fun v hv => ⟨h0.le.trans hv.1, hv.2.trans h1.le⟩
  have hmap : MapsTo pt {z : ℂ | 0 ≤ z.im} (closure half) := by
    intro z hz
    have h2 : z ∈ closure {z : ℂ | 0 < z.im} := by rwa [Complex.closure_setOfPred_lt_im]
    exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨_, h2, rfl⟩
  have hFpt : ContinuousOn (fun z : ℂ => F (pt z)) {z : ℂ | 0 ≤ z.im} :=
    hF.2.comp OnePoint.continuous_coe.continuousOn hmap
  have hfo : IsOpen (f '' points V) := isOpen_image_of_injOn V.isOpen hf.diff hf.inj
  set finv : ℂ → ℂ := Function.invFunOn f (points V) with hfinv
  have hfinvd : DifferentiableOn ℂ finv (f '' points V) :=
    SmallGammaGeodesics.CC.differentiableOn_leftInv V.isOpen hf.diff hf.inj fun z hz => hf.inj.leftInvOn_invFunOn hz
  -- the values at real points
  have hreal : ∀ t : ℝ, t ∈ J → u t ∈ Ioo (e x) (e y) → F (pt t) = pt (f (point C (e.symm (u t)))) := by
    intro t htJ htu
    have h2 := hA _ (Ioo_subset_Icc_self (hsymm _ htu))
    rw [e.apply_symm_apply] at h2
    rw [show pt (t : ℂ) = realPt t from rfl, c.value t htJ, h2]
  set w0 : ℝ := e.symm (u x0) with hw0
  have hw0m : w0 ∈ Ioo x y := hsymm _ hux
  -- a first radius
  have ha : ∀ᶠ z in 𝓝[{z : ℂ | 0 ≤ z.im}] (x0 : ℂ), F (pt z) ∈ pt '' (f '' points V) := by
    refine (hFpt (x0 : ℂ) (by simp)).tendsto.eventually
      ((OnePoint.isOpenEmbedding_coe.isOpenMap _ hfo).mem_nhds ?_)
    rw [hreal x0 hx0 hux]
    exact ⟨_, mem_image_of_mem _ (hC _ (Ioo_subset_Icc_self hw0m)).2, rfl⟩
  obtain ⟨r1, hr1, ha'⟩ := Metric.mem_nhdsWithin_iff.1 ha
  have hJ'o : IsOpen (J ∩ u ⁻¹' Ioo (e x) (e y)) := c.cont.isOpen_inter_preimage c.isOpen isOpen_Ioo
  obtain ⟨r2, hr2, hb'⟩ := Metric.isOpen_iff.1 hJ'o x0 ⟨hx0, hux⟩
  set R : ℝ := min r1 r2 with hR
  have hR0 : 0 < R := lt_min hr1 hr2
  set X1 : Set ℂ := {z : ℂ | 0 ≤ z.im} ∩ Metric.ball (x0 : ℂ) R with hX1
  have hdr : ∀ (t ρ : ℝ), (t : ℂ) ∈ Metric.ball (x0 : ℂ) ρ ↔ t ∈ Metric.ball x0 ρ := by
    intro t ρ
    rw [Metric.mem_ball, Metric.mem_ball, Complex.isometry_ofReal.dist_eq]
  have hlc : ∀ z ∈ X1, localCoord F z ∈ f '' points V ∧ pt (localCoord F z) = F (pt z) := by
    intro z hz
    obtain ⟨w, hw, hwz⟩ := ha' ⟨Metric.ball_subset_ball (min_le_left _ _) hz.2, hz.1⟩
    have h2 : localCoord F z = w := by
      show value (F (pt z)) = w
      rw [← hwz]
      rfl
    rw [h2]
    exact ⟨hw, hwz⟩
  have hlcc : ContinuousOn (localCoord F) X1 :=
    (OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff).2
      ((hFpt.mono inter_subset_left).congr fun z hz => (hlc z hz).2)
  set Φ : ℂ → ℂ := fun z => finv (localCoord F z) with hΦ
  have hΦc1 : ContinuousOn Φ X1 := hfinvd.continuousOn.comp hlcc fun z hz => (hlc z hz).1
  have hΦf : ∀ z ∈ X1, f (Φ z) = localCoord F z := fun z hz => Function.invFunOn_eq (hlc z hz).1
  have hΦV : ∀ z ∈ X1, Φ z ∈ points V := fun z hz => Function.invFunOn_mem (hlc z hz).1
  have hΦy : ∀ t : ℝ, (t : ℂ) ∈ Metric.ball (x0 : ℂ) R → Φ t = point C (e.symm (u t)) := by
    intro t ht
    have h2 := hb' (Metric.ball_subset_ball (min_le_right _ _) ((hdr _ _).1 ht))
    have h3 : localCoord F t = f (point C (e.symm (u t))) := by
      show value (F (pt t)) = _
      rw [hreal t h2.1 h2.2]
      rfl
    show finv (localCoord F t) = _
    rw [h3]
    exact hf.inj.leftInvOn_invFunOn (hC _ (Ioo_subset_Icc_self (hsymm _ h2.2))).2
  -- a second radius: the image stays off the rest of the curve
  set K : Set Sph := C.run '' (Icc 0 x ∪ Icc y 1) with hK
  have hKc : IsCompact K := (isCompact_Icc.union isCompact_Icc).image hBc
  have hw0K : C.run w0 ∉ K := by
    rintro ⟨w, hw, hwe⟩
    have hwI : w ∈ unitInterval := by
      rcases hw with hw | hw
      · exact ⟨hw.1, hw.2.trans (hw0m.1.le.trans (hw0m.2.le.trans h1.le))⟩
      · exact ⟨h0.le.trans (hw0m.1.le.trans (hw0m.2.le.trans hw.1)), hw.2⟩
    have h2 : w = w0 := hCs hwI (hxy1 _ (Ioo_subset_Icc_self hw0m)) hwe
    rcases hw with hw | hw
    · exact absurd (h2 ▸ hw.2) (not_le.2 hw0m.1)
    · exact absurd (h2 ▸ hw.1) (not_le.2 hw0m.2)
  have hx0X : (x0 : ℂ) ∈ X1 := ⟨by simp, Metric.mem_ball_self hR0⟩
  have hb : ∀ᶠ z in 𝓝[X1] (x0 : ℂ), pt (Φ z) ∉ K := by
    have h2 : ContinuousWithinAt (fun z => pt (Φ z)) X1 (x0 : ℂ) :=
      OnePoint.continuous_coe.continuousAt.comp_continuousWithinAt (hΦc1 _ hx0X)
    refine h2.tendsto.eventually (hKc.isClosed.isOpen_compl.mem_nhds ?_)
    rw [hΦy x0 (Metric.mem_ball_self hR0), ← (hC _ (Ioo_subset_Icc_self hw0m)).1]
    exact hw0K
  obtain ⟨r3, hr3, hb3⟩ := Metric.mem_nhdsWithin_iff.1 hb
  set r : ℝ := min r3 R with hr
  have hr0 : 0 < r := lt_min hr3 hR0
  have hrR : r ≤ R := min_le_right _ _
  set D0 : Set ℂ := {z : ℂ | 0 < z.im} ∩ Metric.ball (x0 : ℂ) r with hD0
  have hD01 : D0 ⊆ X1 := fun z hz =>
    ⟨show 0 ≤ z.im from (show 0 < z.im from hz.1).le, Metric.ball_subset_ball hrR hz.2⟩
  have hX01 : {z : ℂ | 0 ≤ z.im} ∩ Metric.ball (x0 : ℂ) r ⊆ X1 :=
    inter_subset_inter_right _ (Metric.ball_subset_ball hrR)
  have hptD : ∀ z ∈ D0, pt z ∈ half := fun z hz => ⟨z, hz.1, rfl⟩
  have hFne : ∀ z ∈ D0, F (pt z) ≠ pole := by
    intro z hz
    rw [← (hlc z (hD01 hz)).2]
    exact OnePoint.coe_ne_infty _
  have hΦd : DifferentiableOn ℂ Φ D0 := by
    have h2 : DifferentiableOn ℂ (localCoord F) D0 := fun z hz =>
      (hF.1.2.2.2.2 z (hptD z hz) (hFne z hz)).differentiableWithinAt
    exact hfinvd.comp h2 fun z hz => (hlc z (hD01 hz)).1
  have hΦi : InjOn Φ D0 := by
    intro a haD b hbD hab
    have h2 : localCoord F a = localCoord F b := by
      rw [← hΦf a (hD01 haD), ← hΦf b (hD01 hbD), hab]
    have h3 : F (pt a) = F (pt b) := by rw [← (hlc a (hD01 haD)).2, ← (hlc b (hD01 hbD)).2, h2]
    exact OnePoint.coe_injective (hF.1.2.2.1.injOn (hptD a haD) (hptD b hbD) h3)
  have hΦD : ∀ z ∈ D0, pt (Φ z) ∉ C.trace := by
    rintro z hz ⟨w, hw, hwz⟩
    by_cases hwm : w ∈ Icc x y
    · rw [(hC w hwm).1] at hwz
      have h2 : Φ z = point C w := (OnePoint.coe_injective hwz).symm
      have h3 : F (pt z) = A.run (e w) := by
        rw [hA w hwm, ← (hlc z (hD01 hz)).2, ← hΦf z (hD01 hz), h2]
      have h4 : e w ∈ unitInterval :=
        ⟨h0'.le.trans (e.le_iff_le.2 hwm.1), (e.le_iff_le.2 hwm.2).trans h1'.le⟩
      exact hUcA (hF.1.2.2.1.mapsTo (hptD z hz)) ⟨e w, h4, h3.symm⟩
    · have h2 : pt (Φ z) ∈ K := by
        refine ⟨w, ?_, hwz⟩
        rcases le_or_gt x w with h | h
        · exact Or.inr ⟨(not_le.1 fun h' => hwm ⟨h, h'⟩).le, hw.2⟩
        · exact Or.inl ⟨hw.1, h.le⟩
      exact hb3 ⟨Metric.ball_subset_ball (min_le_left _ _) hz.2, hD01 hz⟩ h2
  have hΦR : ∀ t : ℝ, (t : ℂ) ∈ Metric.ball (x0 : ℂ) r → pt (Φ t) ∈ C.trace := by
    intro t ht
    have htR := Metric.ball_subset_ball hrR ht
    have h2 := hb' (Metric.ball_subset_ball (min_le_right _ _) ((hdr _ _).1 htR))
    have h3 := Ioo_subset_Icc_self (hsymm _ h2.2)
    rw [hΦy t htR, ← (hC _ h3).1]
    exact mem_image_of_mem _ (hxy1 _ h3)
  have h01 : C.run 0 ≠ C.run 1 := fun h =>
    zero_ne_one (hCs ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ h)
  obtain ⟨G, Vc, hVc, hG, s, hs, hsr, ψ, hψd, hψi, hψc, hψH, hψr, hGψ, hgm, hgc⟩ :=
    chart_near C h01 x0 r hr0 Φ hΦd hΦi (hΦc1.mono hX01) hΦD hΦR
  -- the chart of `C`
  set gψ : ℝ → ℝ := fun t => (ψ t).re with hgψ
  set a : ℝ := x0 - s / 2 with haa
  set b : ℝ := x0 + s / 2 with hbb
  have hab : a ≤ b := by linarith
  have hball : ∀ t ∈ Icc a b, (t : ℂ) ∈ Metric.ball (x0 : ℂ) s := by
    intro t ht
    rw [Metric.mem_ball, Complex.isometry_ofReal.dist_eq, Real.dist_eq, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hIJ : ∀ t ∈ Icc a b, t ∈ J ∧ u t ∈ Ioo (e x) (e y) := fun t ht =>
    hb' (Metric.ball_subset_ball (min_le_right _ _)
      ((hdr _ _).1 (Metric.ball_subset_ball (hsr.trans hrR) (hball t ht))))
  set gi : ℝ → ℝ := Function.invFunOn gψ (Icc a b) with hgi
  set J1 : Set ℝ := gψ '' Ioo a b with hJ1
  have hJ1e : J1 = Ioo (gψ a) (gψ b) := by
    refine Subset.antisymm ?_ (intermediate_value_Ioo hab hgc)
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨hgm (left_mem_Icc.2 hab) (Ioo_subset_Icc_self ht) ht.1,
      hgm (Ioo_subset_Icc_self ht) (right_mem_Icc.2 hab) ht.2⟩
  have hgil : ∀ t ∈ Icc a b, gi (gψ t) = t := fun t ht => hgm.injOn.leftInvOn_invFunOn ht
  have hgiI : ∀ z ∈ J1, gi z ∈ Ioo a b ∧ gψ (gi z) = z := by
    rintro _ ⟨t, ht, rfl⟩
    rw [hgil t (Ioo_subset_Icc_self ht)]
    exact ⟨ht, rfl⟩
  have hgic : ContinuousOn gi J1 :=
    N9_4Redraw.continuousOn_leftInv (f := gψ) isCompact_Icc hgc (s := J1) (g := gi)
      (fun z hz => Ioo_subset_Icc_self (hgiI z hz).1) (fun z hz => (hgiI z hz).2) hgil
  have hgim : StrictMonoOn gi J1 := by
    intro z hz z' hz' hzz
    refine (hgm.lt_iff_lt (Ioo_subset_Icc_self (hgiI z hz).1) (Ioo_subset_Icc_self (hgiI z' hz').1)).1 ?_
    rwa [(hgiI z hz).2, (hgiI z' hz').2]
  set u' : ℝ → ℝ := fun z => e.symm (u (gi z)) with hu'
  have hgiJ : MapsTo gi J1 J := fun z hz => (hIJ _ (Ioo_subset_Icc_self (hgiI z hz).1)).1
  have cC : ShoreChart C i G J1 u' := by
    refine ⟨⟨Vc, hVc, hG⟩, hJ1e ▸ isOpen_Ioo, hJ1e ▸ ordConnected_Ioo, ?_, ?_, ?_, ?_⟩
    · exact e.symm.continuous.comp_continuousOn (c.cont.comp hgic hgiJ)
    · have hm := c.mono
      cases i
      · have hm' : StrictMonoOn u J := by simpa [Side.select] using hm
        have : StrictMonoOn u' J1 := fun z hz z' hz' hzz =>
          e.symm.strictMono (hm' (hgiJ hz) (hgiJ hz') (hgim hz hz' hzz))
        simpa [Side.select] using this
      · have hm' : StrictAntiOn u J := by simpa [Side.select] using hm
        have : StrictAntiOn u' J1 := fun z hz z' hz' hzz =>
          e.symm.strictMono (hm' (hgiJ hz) (hgiJ hz') (hgim hz hz' hzz))
        simpa [Side.select] using this
    · intro z hz
      have h2 := hsymm _ (hIJ _ (Ioo_subset_Icc_self (hgiI z hz).1)).2
      exact ⟨h0.trans h2.1, h2.2.trans h1⟩
    · intro z hz
      have ht := Ioo_subset_Icc_self (hgiI z hz).1
      have htb := hball _ ht
      have h2 : realPt z = pt (ψ (gi z)) := by
        have h3 : ((gψ (gi z) : ℝ) : ℂ) = ψ (gi z) :=
          Complex.ext (by simp [hgψ]) (by simpa using (hψr _ htb).symm)
        rw [(hgiI z hz).2] at h3
        rw [← h3]
        rfl
      have h4 := Ioo_subset_Icc_self (hsymm _ (hIJ _ ht).2)
      rw [h2, hGψ _ ⟨by simp, htb⟩, hΦy _ (Metric.ball_subset_ball (hsr.trans hrR) htb), ← (hC _ h4).1]
  -- the edge chart of the half-disc
  set s2 : ℝ := s / 4 with hs2
  have hs20 : 0 < s2 := by positivity
  set S : Set ℝ := Ioo (x0 - s2) (x0 + s2) with hS
  have hSI : S ⊆ Ioo a b := Ioo_subset_Ioo (by linarith) (by linarith)
  have hSJ : S ⊆ J ∩ u ⁻¹' Ioo (e x) (e y) := fun t ht => hIJ t (Ioo_subset_Icc_self (hSI ht))
  set χ : ℂ → ℂ := beta x0 s2 with hχ
  set gβ : ℝ → ℝ := gbeta x0 s2 with hgβ
  have hgβS : ∀ t ∈ Ioi (0 : ℝ), gβ t ∈ S := fun t ht => gbeta_mem x0 s2 hs20 t ht
  set H0 : Set ℂ := {z : ℂ | 0 < z.im} with hH0
  set D1 : Set ℂ := H0 ∩ Metric.ball (x0 : ℂ) s with hD1
  have hχD : MapsTo χ H0 D1 := by
    intro z hz
    have h2 := beta_mem x0 s2 hs20 hz
    exact ⟨h2.1, Metric.ball_subset_ball (by linarith) h2.2⟩
  have hD1D0 : D1 ⊆ D0 := inter_subset_inter_right _ (Metric.ball_subset_ball hsr)
  have hφ' : EdgeChart (ψ ∘ χ) hWin hWin (Ioi 0) J1 (gψ ∘ gβ) := by
    refine ⟨⟨hψd.comp (beta_diff x0 s2) hχD, hψi.comp (beta_inj x0 s2 hs20) hχD, hψH.comp hχD⟩,
      ⟨isOpen_Ioi, fun t _ => ⟨1, one_pos, inter_comm _ _⟩⟩, fun t ht => ⟨?_, ?_⟩⟩
    · exact mem_image_of_mem _ (hSI (hgβS t ht))
    · have htb := hball _ (Ioo_subset_Icc_self (hSI (hgβS t ht)))
      have htX : (gβ t : ℂ) ∈ {z : ℂ | 0 ≤ z.im} ∩ Metric.ball (x0 : ℂ) s := ⟨by simp, htb⟩
      have h2 : Tendsto χ (𝓝[points hWin] (t : ℂ)) (𝓝[{z : ℂ | 0 ≤ z.im} ∩ Metric.ball (x0 : ℂ) s] (gβ t : ℂ)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨beta_tendsto x0 s2 ht _, ?_⟩
        refine eventually_mem_nhdsWithin.mono fun z hz => ?_
        have h3 := hχD hz
        exact ⟨show 0 ≤ (χ z).im from (show 0 < (χ z).im from h3.1).le, h3.2⟩
      have h4 : ((gψ (gβ t) : ℝ) : ℂ) = ψ (gβ t) :=
        Complex.ext (by simp [hgψ]) (by simpa using (hψr _ htb).symm)
      show Tendsto (ψ ∘ χ) (𝓝[points hWin] (t : ℂ)) (𝓝 ((gψ (gβ t) : ℝ) : ℂ))
      rw [h4]
      exact (hψc _ htX).tendsto.comp h2
  set L : ℂ → ℂ := localCoord G ∘ (ψ ∘ χ) with hL
  have hLeq : EqOn L (Φ ∘ χ) H0 := by
    intro z hz
    have h2 := hχD hz
    show value (G (pt (ψ (χ z)))) = Φ (χ z)
    rw [hGψ _ ⟨show 0 ≤ (χ z).im from (show 0 < (χ z).im from h2.1).le, h2.2⟩]
    rfl
  have hχD0 : MapsTo χ H0 D0 := fun z hz => hD1D0 (hχD hz)
  have hLV : MapsTo L H0 (points V) := by
    intro z hz
    rw [hLeq hz]
    exact hΦV _ (hD01 (hχD0 hz))
  have hLc : Conf L hWin V := by
    refine ⟨?_, ?_, hLV⟩
    · exact (hΦd.comp (beta_diff x0 s2) hχD0).congr hLeq
    · exact (hΦi.comp (beta_inj x0 s2 hs20) hχD0).congr hLeq.symm
  have hmT : MapsTo (u' ∘ (gψ ∘ gβ)) (Ioi 0) (Ioo x y) := by
    intro t ht
    have h2 := Ioo_subset_Icc_self (hSI (hgβS t ht))
    show e.symm (u (gi (gψ (gβ t)))) ∈ Ioo x y
    rw [hgil _ h2]
    exact hsymm _ (hIJ _ h2).2
  have hpiece := hν.2.2 i G J1 u' cC (ψ ∘ χ) (Ioi 0) (gψ ∘ gβ) hφ' hLV hmT
  -- both charts read the same field
  have hχc : EdgeChart χ hWin hWin (Ioi 0) J gβ :=
    beta_chart x0 s2 hs20 J (hSJ.trans inter_subset_left)
  have hFc := (MoT.Pf.S18_N4.conf_chart hAp c).1
  have hFχ : Conf (localCoord F ∘ χ) hWin U := by
    have hχW : Conf χ hWin hWin := hχc.1
    refine ⟨hFc.diff.comp hχW.diff hχW.maps, hFc.inj.comp hχW.inj hχW.maps, fun z hz => ?_⟩
    have h2 : χ z ∈ X1 := hD01 (hχD0 hz)
    show localCoord F (χ z) ∈ points U
    rw [← hΦf _ h2]
    exact hf.maps (hΦV _ h2)
  have hk : chg γ hWin (localCoord G ∘ (ψ ∘ χ)) (chg γ V f (restrictField U g)) =
      chg γ hWin χ (chg γ hWin (localCoord F) g) := by
    have h2 : EqOn (f ∘ L) (localCoord F ∘ χ) (points hWin) := by
      intro z hz
      show f (L z) = localCoord F (χ z)
      rw [hLeq hz]
      exact hΦf _ (hD01 (hχD0 hz))
    rw [← hL, chg_comp γ hf hLc, MoT.S03S2.chg_congr' γ h2, MoT.S03S2.chg_rest γ hFχ le_top,
      chg_comp γ hFc hχc.1]
  have hEq : EqOn (u' ∘ (gψ ∘ gβ)) ((e.symm ∘ u) ∘ gβ) (Ioi 0) := by
    intro t ht
    show e.symm (u (gi (gψ (gβ t)))) = e.symm (u (gβ t))
    rw [hgil _ (Ioo_subset_Icc_self (hSI (hgβS t ht)))]
  have hgβc : ContinuousOn gβ (Ioi 0) := edge_cont hχc
  have hvc : ContinuousOn (e.symm ∘ u) J := e.symm.continuous.comp_continuousOn c.cont
  have hrule := map_rule isOpen_Ioi c.isOpen hgβc (fun t ht => (hSJ (hgβS t ht)).1) hvc
    (edge_apply (he i F J u c) hχc)
  have himg : gβ '' Ioi 0 = S := gbeta_image x0 s2 hs20
  rw [hk, Measure.map_congr (ae_restrict_of_forall_mem measurableSet_Ioi hEq), hrule, image_congr hEq,
    image_comp, himg, image_comp] at hpiece
  refine ⟨s2, hs20, hSJ, ?_⟩
  have hWm : MeasurableSet (u '' S) := measurableSet_Ioo.image_of_continuousOn_injOn
    (c.cont.mono (hSJ.trans inter_subset_left)) (c.injOn.mono (hSJ.trans inter_subset_left))
  have hpre : e ⁻¹' (u '' S) = e.symm '' (u '' S) := (e.toEquiv.image_symm_eq_preimage _).symm
  rw [Measure.restrict_map e.continuous.measurable hWm, hpre, hpiece,
    AEMeasurable.map_map_of_aemeasurable e.continuous.measurable.aemeasurable
      ((hvc.mono (hSJ.trans inter_subset_left)).aemeasurable measurableSet_Ioo)]
  congr 1
  funext t
  exact e.apply_symm_apply _

end Wall

open Wall

/-- The common length of a field on the plane, with the edge rule, is the length of every piece. -/
theorem piece_of_common (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (g : PlaneField) (C : Curve) (ν : Measure ℝ)
    (hν : IsCommonLength γ g C ν) (he : MoT.Pf.S18_N4.Edge γ g C) (hCp : C.finish = pole) (U : Window) (x y : ℝ) :
    IsPieceLen γ (restrictField U g) C (Ioo x y) (ν.restrict (Ioo x y)) := by
  refine ⟨?_, fun i => ?_, ?_⟩
  · rw [Measure.restrict_apply measurableSet_Ioo.compl, compl_inter_self, measure_empty]
  · exact measure_mono_null (show Ioo x y \ seen C i ⊆ (seen C i)ᶜ from fun t ht => ht.2)
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self (hν i).1)
  · intro i F J u c φ I g1 hc hm hmT
    refine part_rule γ hCp he c U isOpen_Ioo _ ?_ φ I g1 hc hm hmT
    have hJ' := (c.cont.isOpen_inter_preimage c.isOpen (isOpen_Ioo (a := x) (b := y))).measurableSet
    rw [Measure.restrict_restrict_of_subset (image_subset_iff.2 inter_subset_right)]
    exact ri c.cont c.injOn c.isOpen.measurableSet ((hν i).2 F J u c) inter_subset_left hJ'

/-- **The length of a piece moves with a conformal map** defined near the piece: `A` at the time `e u` is `f (C u)`. The
times of the piece which `A` does not see from a side (where `A` comes back) must have no length; `C` itself does not
come back. The field on `U` is the restriction of a field on the plane for which `A`, a curve to the pole, has the edge
rule. -/
theorem wall_chart (γ : ℝ) (hγ : γ ∈ Ioo 0 2) {U V : Window} {f : ℂ → ℂ} (hf : Conf f V U) (g : PlaneField)
    (C A : Curve) (he : MoT.Pf.S18_N4.Edge γ g A) (hAp : A.finish = pole)
    (e : ℝ ≃o ℝ) (x y : ℝ) (h0 : 0 < x) (hxy : x < y) (h1 : y < 1) (h0' : 0 < e x) (h1' : e y < 1)
    (hCs : C.Simple) (hC : ∀ u ∈ Icc x y, C.run u = pt (point C u) ∧ point C u ∈ points V) (hCi : InjOn (point C) (Icc x y))
    (hA : ∀ u ∈ Icc x y, A.run (e u) = pt (f (point C u)))
    (ν : Measure ℝ) (hν : IsPieceLen γ (chg γ V f (restrictField U g)) C (Ioo x y) ν)
    (hnull : ∀ i : Side, ν {u | u ∈ Ioo x y ∧ e u ∉ seen A i} = 0) :
    IsPieceLen γ (restrictField U g) A (Ioo (e x) (e y)) (ν.map e) := by
  have hpre : e ⁻¹' Ioo (e x) (e y) = Ioo x y := by
    ext t
    simp [e.lt_iff_lt]
  have hmap : ∀ s : Set ℝ, ν.map e s = ν (e ⁻¹' s) := fun s => e.toHomeomorph.toMeasurableEquiv.map_apply s
  refine ⟨?_, fun i => ?_, ?_⟩
  · rw [hmap, preimage_compl, hpre]
    exact hν.1
  · rw [hmap]
    refine measure_mono_null (fun t ht => ?_) (hnull i)
    exact ⟨by rw [← hpre]; exact ht.1, ht.2⟩
  · intro i F J u c φ I g1 hc hm hmT
    refine part_rule γ hAp he c U isOpen_Ioo _ ?_ φ I g1 hc hm hmT
    have hJ'o : IsOpen (J ∩ u ⁻¹' Ioo (e x) (e y)) := c.cont.isOpen_inter_preimage c.isOpen isOpen_Ioo
    have hu' : ContinuousOn u (J ∩ u ⁻¹' Ioo (e x) (e y)) := c.cont.mono inter_subset_left
    have hi' : InjOn u (J ∩ u ⁻¹' Ioo (e x) (e y)) := c.injOn.mono inter_subset_left
    have hS : MeasurableSet (u '' (J ∩ u ⁻¹' Ioo (e x) (e y))) :=
      hJ'o.measurableSet.image_of_continuousOn_injOn hu' hi'
    have hnull2 : ((qLenOn γ J (chg γ hWin (localCoord F) g)).restrict (J ∩ u ⁻¹' Ioo (e x) (e y))).map u
        (u '' (J ∩ u ⁻¹' Ioo (e x) (e y)))ᶜ = 0 := by
      rw [map_res hu' hJ'o.measurableSet hS.compl]
      refine measure_mono_null (fun s hs => ?_) measure_empty
      exact (hs.1 (mem_image_of_mem _ hs.2)).elim
    refine eq_of_local (S := u '' (J ∩ u ⁻¹' Ioo (e x) (e y))) ?_ hnull2 fun t ht => ?_
    · rw [Measure.restrict_apply hS.compl, compl_inter_self, measure_empty]
    · obtain ⟨x0, hx0, rfl⟩ := ht
      obtain ⟨s, hs, hsJ, hloc⟩ :=
        local_step γ hf g C A he hAp e x y h0 h1 h0' h1' hCs hC hA ν hν c hx0.1 hx0.2
      refine ⟨u '' Ioo (x0 - s) (x0 + s),
        (c.restrict isOpen_Ioo ordConnected_Ioo (hsJ.trans inter_subset_left)).isOpen_image,
        mem_image_of_mem _ ⟨by linarith, by linarith⟩, ?_⟩
      rw [Measure.restrict_restrict_of_subset (image_mono hsJ), hloc]
      exact (ri hu' hi' hJ'o.measurableSet (Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hnull2)) hsJ
        measurableSet_Ioo).symm

end MoT.N23.Piece

#print axioms MoT.N23.Piece.piece_of_common
#print axioms MoT.N23.Piece.wall_chart
