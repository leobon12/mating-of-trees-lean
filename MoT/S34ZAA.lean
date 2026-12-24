import MoT.S29N0D
import MoT.S29N0E

/-!
# Pieces 34.Z1'a, 34.Z1'c, part A: real points beyond the outermost hit, under two cuts one after the other

Deterministic, for a chord `a` in capacity time. `Zip.outer a e t` is the outermost hit of the ray of side `e`, `img a e t y` the place of
the real point `y` after the cut at `t`, `tail a t` the continuation.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint InteractingSLE
open scoped NNReal ENNReal

namespace MoT.S34ZA

open MoT.S29N0

variable {a : Stage} {c : Curve}

theorem abs_sign (e : Side) : |e.sign| = 1 := by cases e <;> simp [Side.sign]

theorem norm_side (e : Side) (r : ℝ) : ‖((e.sign * r : ℝ) : ℂ)‖ = |r| := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_sign, one_mul]

theorem side_inj {e : Side} {r s : ℝ} (h : ((e.sign * r : ℝ) : ℂ) = ((e.sign * s : ℝ) : ℂ)) : r = s := by
  have h1 := congrArg (e.sign * ·) (Complex.ofReal_injective h)
  simpa only [← mul_assoc, sign_sq, one_mul] using h1

theorem side_self (e : Side) (r : ℝ) : e.sign * (e.sign * r) = r := by rw [← mul_assoc, sign_sq, one_mul]

/-- The outermost hit is a hit. -/
theorem outer_mem (h : Zip.Drives a c) (e : Side) (t : ℝ≥0) : ((e.sign * Zip.outer a e t : ℝ) : ℂ) ∈ a.track t := by
  have hc : IsClosed {r : ℝ | 0 ≤ r ∧ ((e.sign * r : ℝ) : ℂ) ∈ a.track t} :=
    isClosed_Ici.inter ((track_compact h t).isClosed.preimage (by fun_prop))
  have h0 : (0 : ℝ) ∈ {r : ℝ | 0 ≤ r ∧ ((e.sign * r : ℝ) : ℂ) ∈ a.track t} :=
    ⟨le_rfl, 0, ⟨le_rfl, zero_le⟩, by simp [eta_zero h]⟩
  exact (hc.csSup_mem ⟨0, h0⟩ ⟨_, fun r hr => le_outer h e t hr.1 hr.2⟩).2

theorem outer_mono (h : Zip.Drives a c) (e : Side) {s t : ℝ≥0} (hst : s ≤ t) : Zip.outer a e s ≤ Zip.outer a e t :=
  le_outer h e t (outer_nonneg a e s) (track_mono hst (outer_mem h e s))

theorem outer_congr {b : Stage} (hη : a.η = b.η) (e : Side) (t : ℝ≥0) : Zip.outer a e t = Zip.outer b e t := by
  unfold Zip.outer Stage.track; rw [hη]

theorem img_congr {b : Stage} (hW : a.W = b.W) (e : Side) (t : ℝ≥0) (y : ℝ) : img a e t y = img b e t y := by
  unfold img Drive.centered Drive.realDriver; rw [hW]

theorem gBar_congr {b : Stage} (hW : a.W = b.W) (t : ℝ≥0) : gBar a t = gBar b t := by
  unfold gBar; rw [unzip_congr hW]

/-! ## `f_t` near a point which is not swallowed -/

/-- `f_t` is continuous at a real point beyond the outermost hit, from the remaining domain. -/
theorem ctr_tendsto (h : Zip.Drives a c) (t : ℝ≥0) (e : Side) {y : ℝ} (hy : Zip.outer a e t < y) :
    Tendsto (a.centered t) (𝓝[rest a t] ((e.sign * y : ℝ) : ℂ)) (𝓝 ((e.sign * img a e t y : ℝ) : ℂ)) := by
  obtain ⟨v, hv⟩ := alive h t e hy
  obtain ⟨hu, -, h2⟩ := img_eq h t e hv
  have ht : (t : ℝ) ∈ Icc (0 : ℝ) t := ⟨t.coe_nonneg, le_rfl⟩
  rw [← h2]
  obtain ⟨δ, hδ, hlow⟩ := exists_two_mul_le_norm_of_isForwardSol t.coe_nonneg hu
  set E := Real.exp (2 / δ ^ 2 * t) with hE
  have hE0 : 0 < E := Real.exp_pos _
  refine Metric.tendsto_nhdsWithin_nhds.2 fun ε hε => ⟨min (δ / E) (ε / E), by positivity, fun {w} hw hwy => ?_⟩
  obtain ⟨u, hu'⟩ := QuantumZipper.exists_isForwardSol_of_not_mem_fwdHull t.coe_nonneg hw.1 hw.2
  rw [dist_eq_norm] at hwy ⊢
  have h1 := norm_sub_le_of_isForwardSol (drv_cont h) hu hu' hδ t.coe_nonneg le_rfl hlow
    ((lt_div_iff₀ hE0).1 (hwy.trans_le (min_le_left _ _))) t ht
  have e1 : a.centered t w = u t := fwdMap_eq_of_isForwardSol (drv_cont h) hu' ht
  have e2 : a.centered t ((e.sign * y : ℝ) : ℂ) = _ := fwdMap_eq_of_isForwardSol (drv_cont h) hu ht
  rw [e1, e2]
  exact h1.trans_lt ((lt_div_iff₀ hE0).1 (hwy.trans_le (min_le_right _ _)))

/-- Near a real point beyond the outermost hit the remaining domain is the half-plane. -/
theorem half_ball (h : Zip.Drives a c) (t : ℝ≥0) (e : Side) {y : ℝ} (hy : Zip.outer a e t < y) :
    ∃ r > 0, rest a t ∩ Metric.ball ((e.sign * y : ℝ) : ℂ) r = Metric.ball ((e.sign * y : ℝ) : ℂ) r ∩ {z | 0 < z.im} := by
  have hn : ((e.sign * y : ℝ) : ℂ) ∉ a.track t := fun hm =>
    absurd (le_outer h e t ((outer_nonneg a e t).trans hy.le) hm) (not_le.2 hy)
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 (track_compact h t).isClosed.isOpen_compl _ hn
  refine ⟨r, hr, Subset.antisymm (fun z hz => ⟨hz.2, hz.1.1⟩) fun z hz => ⟨?_, hz.1⟩⟩
  have hconv : IsPreconnected (Metric.ball ((e.sign * y : ℝ) : ℂ) r ∩ {z | 0 < z.im}) :=
    ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hx : (0 : ℝ) ≤ (((e.sign * img a e t y : ℝ) : ℂ)).im := (Complex.ofReal_im _).ge
  have : (𝓝[IGBlueprint.H] ((e.sign * img a e t y : ℝ) : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (mem_clH hx)
  have h1 := gBar_tendsto h t hx
  rw [gBar_img h t e hy] at h1
  obtain ⟨w, hw, hwH⟩ := ((h1.eventually (Metric.ball_mem_nhds _ hr)).and eventually_mem_nhdsWithin).exists
  have hwr : a.unzip t w ∈ rest a t := (conf h t).2.mapsTo hwH
  exact conn_subset h hconv (fun p hp => ⟨hp.2, hb hp.1⟩) ⟨hw, hwr.1⟩ hwr hz

/-- Only `img y` goes to `y`. -/
theorem gBar_unique (h : Zip.Drives a c) (t : ℝ≥0) (e : Side) {y : ℝ} (hy : Zip.outer a e t < y) {z : ℂ} (hz : 0 ≤ z.im)
    (h1 : gBar a t z = ((e.sign * y : ℝ) : ℂ)) : z = ((e.sign * img a e t y : ℝ) : ℂ) := by
  have : (𝓝[IGBlueprint.H] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (mem_clH hz)
  have h2 := gBar_tendsto h t hz
  rw [h1] at h2
  have h3 : Tendsto (a.unzip t) (𝓝[IGBlueprint.H] z) (𝓝[rest a t] ((e.sign * y : ℝ) : ℂ)) :=
    tendsto_nhdsWithin_iff.2 ⟨h2, eventually_mem_nhdsWithin.mono fun w hw => (conf h t).2.mapsTo hw⟩
  refine tendsto_nhds_unique (((tendsto_id (α := ℂ)).mono_left nhdsWithin_le_nhds).congr' ?_) ((ctr_tendsto h t e hy).comp h3)
  exact eventually_mem_nhdsWithin.mono fun w hw => (ctr_unzip h t hw).symm

/-! ## Two cuts -/

theorem gBar_im (h : Zip.Drives a c) (t : ℝ≥0) {z : ℂ} (hz : 0 ≤ z.im) : 0 ≤ (gBar a t z).im :=
  closure_rest_im a t (gBar_mem_closure h t hz)

/-- The boundary values of two cuts one after the other. -/
theorem gBar_add (h : Zip.Drives a c) (t u : ℝ≥0) {z : ℂ} (hz : 0 ≤ z.im) :
    gBar a (t + u) z = gBar a t (gBar (tail a t) u z) := by
  have hd := drives_tail h t
  have : (𝓝[IGBlueprint.H] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (mem_clH hz)
  have h1 : Tendsto ((tail a t).unzip u) (𝓝[IGBlueprint.H] z) (𝓝[{z | 0 ≤ z.im}] (gBar (tail a t) u z)) :=
    tendsto_nhdsWithin_iff.2 ⟨gBar_tendsto hd u hz, eventually_mem_nhdsWithin.mono fun w hw =>
      le_of_lt (show 0 < ((tail a t).unzip u w).im from ((conf hd u).2.mapsTo hw).1)⟩
  refine tendsto_nhds_unique (gBar_tendsto h (t + u) hz) (((gBar_cont h t _ (gBar_im hd u hz)).tendsto.comp h1).congr' ?_)
  refine eventually_mem_nhdsWithin.mono fun w hw => ?_
  show gBar a t ((tail a t).unzip u w) = _
  rw [gBar_eq h t ((conf hd u).2.mapsTo hw).1, ← unzip_add h t u hw]

/-- **The later hits in the chart after `t`**: a point beyond the hits through `t` is beyond those through `t+u` exactly if its place in the
new chart is beyond the hits of the continuation. -/
theorem outer_tail (h : Zip.Drives a c) (e : Side) (t u : ℝ≥0) {y : ℝ} (hy : Zip.outer a e t < y) :
    Zip.outer a e (t + u) < y ↔ Zip.outer (tail a t) e u < img a e t y := by
  have hd := drives_tail h t
  constructor
  · intro h1
    by_contra hn
    push Not at hn
    obtain ⟨b, -, hb⟩ := img_image h t e
    have h2 : Zip.outer (tail a t) e u ∈ Ioi b :=
      lt_of_lt_of_le (hb ▸ mem_image_of_mem _ hy : img a e t y ∈ Ioi b) hn
    rw [← hb] at h2
    obtain ⟨y', hy', he⟩ := h2
    obtain ⟨s, hs, hsη⟩ := outer_mem hd e u
    have h3 : a.η (t + s) = ((e.sign * y' : ℝ) : ℂ) := by rw [← gBar_tail h, hsη, ← he, gBar_img h t e hy']
    have h4 := le_outer h e (t + u) ((outer_nonneg a e t).trans (le_of_lt hy')) ⟨t + s, ⟨zero_le, by gcongr; exact hs.2⟩, h3⟩
    have h5 : y' < y := h4.trans_lt h1
    exact absurd (img_mono h t e hy' hy h5) (not_lt.2 (he ▸ hn))
  · intro h1
    by_contra hn
    push Not at hn
    obtain ⟨s, hs, hsη⟩ := outer_mem h e (t + u)
    set r := Zip.outer a e (t + u)
    have hr : Zip.outer a e t < r := hy.trans_le hn
    have hts : t ≤ s := by
      by_contra hst
      exact absurd (le_outer h e t ((outer_nonneg a e t).trans hr.le) ⟨s, ⟨zero_le, (not_le.1 hst).le⟩, hsη⟩) (not_le.2 hr)
    obtain ⟨v, rfl⟩ := exists_add_of_le hts
    have h2 := gBar_unique h t e hr (tail_eta_im h t v) ((gBar_tail h t v).trans hsη)
    have h3 := le_outer hd e u (img_pos h t e hr).le ⟨v, ⟨zero_le, le_of_add_le_add_left hs.2⟩, h2⟩
    exact absurd ((img_mono h t e).monotoneOn hy hr hn) (not_le.2 (h3.trans_lt h1))

/-- The place after two cuts. -/
theorem img_add (h : Zip.Drives a c) (e : Side) (t u : ℝ≥0) {y : ℝ} (hy : Zip.outer a e (t + u) < y) :
    img a e (t + u) y = img (tail a t) e u (img a e t y) := by
  have hy' := (outer_mono h e (le_self_add : t ≤ t + u)).trans_lt hy
  have hd := drives_tail h t
  refine (side_inj (e := e) (gBar_unique h (t + u) e hy (Complex.ofReal_im _).ge ?_)).symm
  rw [gBar_add h t u (Complex.ofReal_im _).ge, gBar_img hd u e ((outer_tail h e t u hy').1 hy), gBar_img h t e hy']

end MoT.S34ZA
