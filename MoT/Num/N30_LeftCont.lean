import MoT.Num.N30_CutCounts
import MoT.S13KC

/-!
# The charts for small times, and continuity from the left

`near_id`: `|g_t(z) - z| ≤ 6 M + 6 √t` on `ℍ` if the driver is at most `M` until `t`. `left_field`: `t ↦ (g_t^* h, φ)` is continuous
from the left for every field `h` and every test `φ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.N30

open MoT.S29N0

variable {a : Stage} {c : Curve}

theorem near_id (h : Zip.Drives a c) {t : ℝ≥0} {M : ℝ} (hM : ∀ r ≤ t, |a.W r| ≤ M) {z : ℂ} (hz : z ∈ IGBlueprint.H) :
    ‖a.unzip t z - z‖ ≤ 6 * M + 6 * Real.sqrt t := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 (zero_le))
  rcases (zero_le : 0 ≤ t).eq_or_lt with rfl | ht
  · have h1 := gBar_id h (le_of_lt (show 0 < z.im from hz))
    rw [gBar_eq h 0 hz] at h1
    rw [h1]; simpa using hM0
  · refine QuantumZipper.B5.norm_fwdMapInv_sub_le (drv_cont h) (drv_zero h) (NNReal.coe_pos.2 ht) (fun r hr => ?_) hz
    exact hM r.toNNReal (Real.toNNReal_le_iff_le_coe.2 hr.2)

/-- The charts from the left. -/
theorem left_charts (h : Zip.Drives a c) {t : ℝ≥0} {u : ℕ → ℝ≥0} (hu : ∀ n, u n ≤ t) (hl : Tendsto u atTop (𝓝 t)) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ n, ∀ z ∈ IGBlueprint.H, ‖(tail a (u n)).unzip (t - u n) z - z‖ ≤ e n := by
  have hW := h.cont
  have hc : ContinuousAt (fun s => a.W s) t := hW.continuousAt
  -- the largest increment on `[u n, t]`
  have hex : ∀ n, ∃ M : ℝ, (∀ r ≤ t - u n, |(tail a (u n)).W r| ≤ M) ∧ ∀ C, (∀ r ≤ t - u n, |(tail a (u n)).W r| ≤ C) → M ≤ C := fun n => by
    have hc : Continuous fun r => |(tail a (u n)).W r| := (tail_W_cont h (u n)).abs
    obtain ⟨r, hr, hm⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t - u n)).exists_isMaxOn ⟨0, le_rfl, zero_le⟩ hc.continuousOn
    exact ⟨_, fun s hs => hm ⟨zero_le, hs⟩, fun C hC => hC r hr.2⟩
  choose M hM hM' using hex
  refine ⟨fun n => 6 * M n + 6 * Real.sqrt (t - u n : ℝ≥0), ?_, fun n z hz => near_id (drives_tail h (u n)) (hM n) hz⟩
  have h1 : Tendsto (fun n => Real.sqrt (t - u n : ℝ≥0)) atTop (𝓝 0) := by
    have h2 : Continuous fun s : ℝ≥0 => Real.sqrt (t - s : ℝ≥0) := Real.continuous_sqrt.comp (NNReal.continuous_coe.comp (continuous_const.sub continuous_id))
    have h3 := (h2.tendsto t).comp hl
    have h4 : Real.sqrt (t - t : ℝ≥0) = 0 := by simp
    rw [h4] at h3; exact h3
  have h2 : Tendsto M atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨d, hd, hd'⟩ := Metric.continuousAt_iff.1 hc (ε / 4) (by positivity)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hl d hd
    refine ⟨N, fun n hn => ?_⟩
    have h0 : 0 ≤ M n := (abs_nonneg _).trans (hM n 0 (zero_le))
    have h3 : M n ≤ ε / 2 := hM' n _ fun r hr => by
      have hb : ∀ s, u n ≤ s → s ≤ t → |a.W s - a.W t| < ε / 4 := fun s h1 h2 => by
        have h4 := hd' (x := s) (by
          have h5 := hN n hn
          rw [NNReal.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 (hu n)))] at h5
          rw [NNReal.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 h2))]
          have := NNReal.coe_le_coe.2 h1
          linarith)
        rwa [Real.dist_eq] at h4
      have h5 : u n + r ≤ t := by
        have := add_le_add_right hr (u n)
        rwa [add_tsub_cancel_of_le (hu n)] at this
      have h6 := abs_lt.1 (hb (u n + r) le_self_add h5)
      have h7 := abs_lt.1 (hb (u n) le_rfl (hu n))
      show |a.W (u n + r) - a.W (u n)| ≤ ε / 2
      rw [abs_le]; constructor <;> linarith [h6.1, h6.2, h7.1, h7.2]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]; linarith
  simpa using (h2.const_mul 6).add (h1.const_mul 6)

/-- The charts up to a time `t` are at bounded distance from the identity. -/
theorem charts_bdd (h : Zip.Drives a c) (t : ℝ≥0) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s ≤ t, ∀ z ∈ IGBlueprint.H, ‖a.unzip s z - z‖ ≤ C := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn h.cont.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, zero_le⟩)
  refine ⟨6 * M + 6 * Real.sqrt t, by positivity, fun s hs z hz => (near_id h (M := M) (fun r hr => hM r ⟨zero_le, hr.trans hs⟩) hz).trans ?_⟩
  have := Real.sqrt_le_sqrt (NNReal.coe_le_coe.2 hs)
  linarith

/-- **Left continuity of the field in the chart.** -/
theorem left_field (γ : ℝ) (h : Zip.Drives a c) {t : ℝ≥0} {u : ℕ → ℝ≥0} (hu : ∀ n, u n ≤ t) (hl : Tendsto u atTop (𝓝 t)) (f : HField) (φ : HTest) :
    Tendsto (fun n => Zip.cutField γ f a (u n) φ) atTop (𝓝 (Zip.cutField γ f a t φ)) := by
  obtain ⟨e, he, hz⟩ := left_charts h hu hl
  obtain ⟨C, hC, hb⟩ := charts_bdd h t
  have hadd : ∀ n, ∀ z ∈ IGBlueprint.H, a.unzip t z = a.unzip (u n) ((tail a (u n)).unzip (t - u n) z) := fun n z hz => by
    have := unzip_add h (u n) (t - u n) hz
    rwa [add_tsub_cancel_of_le (hu n)] at this
  have hmap : ∀ n, ∀ z ∈ IGBlueprint.H, (tail a (u n)).unzip (t - u n) z ∈ IGBlueprint.H := fun n z hz =>
    ((conf (drives_tail h (u n)) (t - u n)).2.mapsTo hz).1
  have e0 : ∀ n, 0 ≤ e n := fun n => (norm_nonneg _).trans (hz n Complex.I (by show 0 < Complex.I.im; simp))
  refine S13K.chg_converge γ (fun n => unzip_conf h (u n)) (unzip_conf h t) ?_ (fun n => ?_) (fun K hK hKt => ?_) f φ
  · refine (tendstoLocallyUniformlyOn_iff_forall_isCompact (show IsOpen (points hWin) from hWin.isOpen)).2 ?_
    intro K hK hKc
    obtain ⟨r, hr, hr'⟩ := hKc.exists_cthickening_subset_open hWin.isOpen hK
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hball : ∀ z ∈ K, Metric.ball z r ⊆ IGBlueprint.H := fun z hz' w hw =>
      hr' (Metric.mem_cthickening_of_dist_le w z r K hz' (Metric.mem_ball.1 hw).le)
    have h1 : Tendsto (fun n => (2 * C + r + 1) / r * e n) atTop (𝓝 0) := by simpa using he.const_mul ((2 * C + r + 1) / r)
    filter_upwards [(Metric.tendsto_nhds.1 h1 ε hε), (Metric.tendsto_nhds.1 he r hr)] with n h2 h3 z hz'
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (e0 n)] at h3
    rw [Real.dist_eq, sub_zero] at h2
    have hzH := hK hz'
    set w := (tail a (u n)).unzip (t - u n) z with hw
    have h4 : dist w z ≤ e n := by rw [dist_eq_norm]; exact hz n z hzH
    have h5 : MapsTo (a.unzip (u n)) (Metric.ball z r) (Metric.ball (a.unzip (u n) z) (2 * C + r + 1)) := fun v hv => by
      have b1 := hb (u n) (hu n) v (hball z hz' hv)
      have b2 := hb (u n) (hu n) z hzH
      have b3 := Metric.mem_ball.1 hv
      rw [dist_eq_norm] at b3
      rw [Metric.mem_ball, dist_eq_norm]
      calc ‖a.unzip (u n) v - a.unzip (u n) z‖ = ‖(a.unzip (u n) v - v) - (a.unzip (u n) z - z) + (v - z)‖ := by congr 1; ring
        _ ≤ ‖a.unzip (u n) v - v‖ + ‖a.unzip (u n) z - z‖ + ‖v - z‖ := (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
        _ < _ := by linarith
    have h6 := Complex.dist_le_div_mul_dist_of_mapsTo_ball ((unzip_conf h (u n)).diff.mono (hball z hz')) (h5.mono_right Metric.ball_subset_closedBall) (Metric.mem_ball.2 (h4.trans_lt h3))
    rw [hadd n z hzH, ← hw]
    refine (h6.trans (mul_le_mul_of_nonneg_left h4 (by positivity))).trans_lt ((le_abs_self _).trans_lt h2)
  · rintro _ ⟨z, hz', rfl⟩
    exact ⟨_, hmap n z hz', (hadd n z hz').symm⟩
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.1 he ε hε] with n h2 y hy
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (e0 n)] at h2
    obtain ⟨z, hz', rfl⟩ := hKt hy
    have i1 := (unzip_conf h t).inj.leftInvOn_invFunOn hz'
    have i2 := (unzip_conf h (u n)).inj.leftInvOn_invFunOn (hmap n z hz')
    rw [i1]
    rw [← hadd n z hz'] at i2
    rw [i2, dist_comm, dist_eq_norm]
    exact (hz n z hz').trans_lt h2

end MoT.N30
