import MoT.S34ZAA

/-!
# Pieces 34.Z1'a, 34.Z1'c, part B: short cuts, and nothing is hidden at the tip

`small`: after a short time `g_t` is near the identity, uniformly. `no_gap`: the part of the bank of the chart at `T` which was exposed
after every time `v > 0` has no interior: `g_T` would be constant on an interval.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint InteractingSLE
open scoped NNReal ENNReal

namespace MoT.S34ZA

open MoT.S29N0

variable {a : Stage} {c : Curve}

/-- For short times the boundary values of `g_t` are uniformly near the identity. -/
theorem small (h : Zip.Drives a c) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ u < δ, ∀ z : ℂ, 0 ≤ z.im → ‖gBar a u z - z‖ ≤ ε := by
  obtain ⟨d, hd, hW⟩ := Metric.continuous_iff.1 (drv_cont h) 0 (ε / 12) (by positivity)
  refine ⟨min (d / 2).toNNReal ((ε / 12) ^ 2).toNNReal, lt_min (by simpa using hd) (by simp; positivity), fun u hu z hz => ?_⟩
  rcases eq_zero_or_pos u with rfl | hu0
  · rw [gBar_id h hz, sub_self, norm_zero]; exact hε.le
  have h1 : (u : ℝ) < d / 2 := Real.lt_toNNReal_iff_coe_lt.1 (hu.trans_le (min_le_left _ _))
  have h2 : (u : ℝ) < (ε / 12) ^ 2 := Real.lt_toNNReal_iff_coe_lt.1 (hu.trans_le (min_le_right _ _))
  have hM : ∀ r ∈ Icc (0 : ℝ) u, |drv a r| ≤ ε / 12 := fun r hr => by
    have := hW r (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hr.1]; linarith [hr.2])
    rw [drv_zero h, Real.dist_eq, sub_zero] at this; exact this.le
  have h3 : √(u : ℝ) ≤ ε / 12 := by
    rw [Real.sqrt_le_left (by positivity)]; exact h2.le
  have : (𝓝[IGBlueprint.H] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (mem_clH hz)
  refine le_of_tendsto ((gBar_tendsto h u hz).sub (tendsto_id.mono_left nhdsWithin_le_nhds)).norm
    (eventually_mem_nhdsWithin.mono fun w hw => ?_)
  have h4 := QuantumZipper.B5.norm_fwdMapInv_sub_le (drv_cont h) (drv_zero h) (NNReal.coe_pos.2 hu0) hM hw
  exact h4.trans (by linarith)

/-- For short times the hits are near `0` and the places move little. -/
theorem small_real (h : Zip.Drives a c) (e : Side) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ u < δ, Zip.outer a e u ≤ ε ∧ (∀ y > Zip.outer a e u, |y - img a e u y| ≤ ε) ∧
      ∀ z : ℂ, 0 ≤ z.im → ‖gBar a u z - z‖ ≤ ε := by
  obtain ⟨δ, hδ, H⟩ := small h hε
  refine ⟨δ, hδ, fun u hu => ⟨?_, fun y hy => ?_, H u hu⟩⟩
  · obtain ⟨s, hs, hsη⟩ := outer_mem h e u
    have h1 := H s (hs.2.trans_lt hu) 0 (by simp)
    rw [gBar_zero h, hsη, sub_zero, norm_side, abs_of_nonneg (outer_nonneg a e u)] at h1
    exact h1
  · have h1 := H u hu ((e.sign * img a e u y : ℝ) : ℂ) (Complex.ofReal_im _).ge
    rwa [gBar_img h u e hy, ← Complex.ofReal_sub, ← mul_sub, norm_side] at h1

/-- A point beyond the hits through `t` stays so for a while. -/
theorem outer_later (h : Zip.Drives a c) (e : Side) (t : ℝ≥0) {y : ℝ} (hy : Zip.outer a e t < y) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ u < δ, Zip.outer a e (t + u) < y := by
  have h1 := img_pos h t e hy
  obtain ⟨δ, hδ, H⟩ := small_real (drives_tail h t) e (half_pos h1)
  exact ⟨δ, hδ, fun u hu => (outer_tail h e t u hy).2 ((H u hu).1.trans_lt (by linarith))⟩

theorem add_sub_nn {v T : ℝ≥0} (h : v ≤ T) : v + (T - v) = T := add_tsub_cancel_of_le h

/-- **Nothing is hidden at the tip.** Let `(p, ∞)` be the part of the bank at time `T` which was there at time `0`. No interval below `p`
consists of points which were on the bank at all times `v > 0` of a set which accumulates at `0`: they would all come from the tip. -/
theorem no_gap (h : Zip.Drives a c) (e : Side) {T : ℝ≥0} {p : ℝ} (hp : img a e T '' Ioi (Zip.outer a e T) = Ioi p) {V : Set ℝ≥0}
    (hV : ∀ δ : ℝ≥0, 0 < δ → ∃ v ∈ V, v < δ ∧ v ≤ T) {q₀ q₁ : ℝ} (h01 : q₀ < q₁) (h1 : q₁ ≤ p)
    (H : ∀ v ∈ V, v ≤ T → Ioo q₀ q₁ ⊆ img (tail a v) e (T - v) '' Ioi (Zip.outer (tail a v) e (T - v))) : False := by
  have key : ∀ q ∈ Ioo q₀ q₁, gBar a T ((e.sign * q : ℝ) : ℂ) = 0 := by
    intro q hq
    refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
    obtain ⟨δ, hδ, hs⟩ := small_real h e (ε := ε / 4) (by positivity)
    obtain ⟨v, hvV, hvδ, hvT⟩ := hV δ hδ
    obtain ⟨s1, s2, s3⟩ := hs v hvδ
    have hd := drives_tail h v
    obtain ⟨r, hr, hrq⟩ := H v hvV hvT hq
    have hr0 : 0 < r := (outer_nonneg _ _ _).trans_lt hr
    have h2 : gBar a T ((e.sign * q : ℝ) : ℂ) = gBar a v ((e.sign * r : ℝ) : ℂ) := by
      conv_lhs => rw [← add_sub_nn hvT]
      rw [gBar_add h v _ (Complex.ofReal_im _).ge, ← hrq, gBar_img hd _ e hr]
    -- the point `r` is on the new part of the bank at the time `v`
    have h3 : r ≤ ε / 2 := by
      by_contra hn
      push Not at hn
      obtain ⟨b, -, hb⟩ := img_image h v e
      have h4 : b < r := by
        have h5 : ε / 4 + 0 < ε / 4 + (r - ε / 2) := by linarith
        have h6 : Zip.outer a e v < ε / 4 + (r - ε / 2) := by linarith
        have h7 : img a e v (ε / 4 + (r - ε / 2)) ∈ Ioi b := hb ▸ mem_image_of_mem _ h6
        have h8 := (abs_le.1 (s2 _ h6)).1
        have h9 : b < img a e v (ε / 4 + (r - ε / 2)) := h7
        linarith
      have h10 : r ∈ Ioi b := h4
      rw [← hb] at h10
      obtain ⟨r₀, hr₀, he⟩ := h10
      have h11 := (outer_tail h e v (T - v) hr₀).2 (by rw [he]; exact hr)
      have h12 := img_add h e v (T - v) h11
      rw [he, hrq, add_sub_nn hvT] at h12
      rw [add_sub_nn hvT] at h11
      have h13 : q ∈ Ioi p := by rw [← hp, ← h12]; exact mem_image_of_mem _ h11
      exact absurd (hq.2.trans_le h1) (not_lt.2 (le_of_lt h13))
    have h4 := s3 ((e.sign * r : ℝ) : ℂ) (Complex.ofReal_im _).ge
    have h5 := norm_le_norm_add_norm_sub' (gBar a v ((e.sign * r : ℝ) : ℂ)) ((e.sign * r : ℝ) : ℂ)
    rw [norm_side, abs_of_pos hr0] at h5
    rw [h2]; linarith
  have hdiff : DifferentiableOn ℂ (gBar a T) QuantumZipper.H := (conf h T).1.congr (gBar_eq h T)
  have hinj : InjOn (gBar a T) QuantumZipper.H := (conf h T).2.injOn.congr (gBar_eq h T).symm
  cases e
  · obtain ⟨m, hm, hne⟩ := exists_ne_of_injOn hdiff (gBar_cont h T) hinj (neg_lt_neg h01) 0
    refine hne ?_
    have := key (-m) ⟨by linarith [hm.2], by linarith [hm.1]⟩
    simpa [Side.sign] using this
  · obtain ⟨m, hm, hne⟩ := exists_ne_of_injOn hdiff (gBar_cont h T) hinj h01 0
    exact hne (by simpa [Side.sign] using key m hm)

end MoT.S34ZA
