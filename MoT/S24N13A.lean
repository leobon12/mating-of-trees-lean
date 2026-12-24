import LQGMetric.Papers.CONF.S3D112M2
import MoT.Sk24tDef
import MoT.ZipCut
import MoT.S04L6A

/-!
# 24.N13, part A: the oscillation of the radial motion on a unit band, and the bounds of the mean

The bands are `[j, j+1]` with `j = n` or `j = -(n+1)` (`pos`). `oS a x X = sup_{s,t ∈ [x,x+1]} e^{a (X s - X t)}` has a mean which is bounded uniformly in
the band. In the coordinate of the strip the mean of the tagged field is `-c|x| + O(1)` off the unit half-disk about the tag.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal

namespace MoT.S24N13

open S04L1 (measurable_eval incr measurable_incr)
open S04L5A (gSup le_gSup measurable_gSup lintegral_gSup_lt_top)
open S03F3 (radLaw radPath)
open S04L6 (wS le_wS wS_le measurable_wS wS_lt_top)

/-- The left end of a band: `n` or `-(n+1)`; `n` is the distance of the band to `0`. -/
def pos (e : Bool) (n : ℕ) : ℝ := if e then (n : ℝ) else -((n : ℝ) + 1)

theorem abs_ge {e : Bool} {n : ℕ} {t : ℝ} (ht : t ∈ Icc (pos e n) (pos e n + 1)) : (n : ℝ) ≤ |t| := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  cases e
  · have h : t ≤ -((n : ℝ) + 1) + 1 := ht.2
    exact le_trans (by linarith) (neg_le_abs t)
  · exact ht.1.trans (le_abs_self t)

theorem abs_sub_le {x s t : ℝ} (hs : s ∈ Icc x (x + 1)) (ht : t ∈ Icc x (x + 1)) : |s| - |t| ≤ 1 :=
  (abs_sub_abs_le_abs_sub s t).trans (abs_le.2 ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩)

/-- Every real number lies in a band. -/
theorem exists_pos (t : ℝ) : ∃ e n, t ∈ Icc (pos e n) (pos e n + 1) := by
  have h1 := Int.floor_le t
  have h2 := (Int.lt_floor_add_one t).le
  rcases le_or_gt 0 ⌊t⌋ with h | h
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h
    refine ⟨true, n, ?_⟩
    rw [hn] at h1 h2
    exact ⟨by simpa [pos] using h1, by simpa [pos] using h2⟩
  · obtain ⟨n, hn⟩ := Int.eq_negSucc_of_lt_zero h
    refine ⟨false, n, ?_⟩
    rw [hn] at h1 h2
    push_cast [Int.negSucc_eq] at h1 h2
    exact ⟨by simpa [pos] using h1, by simpa [pos] using h2⟩

/-- `sup e^{a (X s - X t)}`, `s, t` in the band. -/
def oS (a x : ℝ) (X : C(ℝ, ℝ)) : ℝ≥0∞ :=
  ⨆ p : ℝ × ℝ, ENNReal.ofReal (Real.exp (a * (X (x + min (max p.1 0) 1) - X (x + min (max p.2 0) 1))))

theorem clamp {x t : ℝ} (ht : t ∈ Icc x (x + 1)) : x + min (max (t - x) 0) 1 = t := by
  rw [max_eq_left (by linarith [ht.1]), min_eq_left (by linarith [ht.2]), add_sub_cancel]

theorem clamp_mem (x s : ℝ) : x + min (max s 0) 1 ∈ Icc x (x + 1) :=
  ⟨by linarith [le_min (le_max_right s 0) (zero_le_one (α := ℝ))], by linarith [min_le_right (max s 0) 1]⟩

theorem le_oS (a : ℝ) {x s t : ℝ} (X : C(ℝ, ℝ)) (hs : s ∈ Icc x (x + 1)) (ht : t ∈ Icc x (x + 1)) :
    ENNReal.ofReal (Real.exp (a * (X s - X t))) ≤ oS a x X := by
  have h := le_iSup (fun p : ℝ × ℝ => ENNReal.ofReal (Real.exp (a * (X (x + min (max p.1 0) 1) - X (x + min (max p.2 0) 1))))) (s - x, t - x)
  dsimp only at h
  rwa [clamp hs, clamp ht] at h

theorem oS_le {a x : ℝ} {X : C(ℝ, ℝ)} {M : ℝ≥0∞}
    (h : ∀ s ∈ Icc x (x + 1), ∀ t ∈ Icc x (x + 1), ENNReal.ofReal (Real.exp (a * (X s - X t))) ≤ M) : oS a x X ≤ M :=
  iSup_le fun p => h _ (clamp_mem x p.1) _ (clamp_mem x p.2)

theorem measurable_oS (a x : ℝ) : Measurable (oS a x) := by
  have h1 : ∀ s t : ℝ, Continuous fun X : C(ℝ, ℝ) => a * (X s - X t) := fun s t =>
    continuous_const.mul ((continuous_eval_const s).sub (continuous_eval_const t))
  have h2 : ∀ s t : ℝ, LowerSemicontinuous fun X : C(ℝ, ℝ) => ENNReal.ofReal (Real.exp (a * (X s - X t))) := fun s t =>
    (ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp (h1 s t))).lowerSemicontinuous
  exact (lowerSemicontinuous_iSup fun p : ℝ × ℝ => h2 (x + min (max p.1 0) 1) (x + min (max p.2 0) 1)).measurable

theorem oS_rpow {a p : ℝ} (hp : 0 < p) (x : ℝ) (X : C(ℝ, ℝ)) : oS a x X ^ p ≤ oS (p * a) x X := by
  rw [← ENNReal.le_rpow_inv_iff hp]
  refine oS_le fun s hs t ht => ?_
  rw [ENNReal.le_rpow_inv_iff hp, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
  refine le_trans (le_of_eq ?_) (le_oS (p * a) X hs ht)
  congr 2; ring

/-- Increments of a half path on `[n, n+1]`. -/
theorem half_osc (c : ℝ) (n : ℕ) (w : HalfPath) {s t : ℝ≥0} (hs : s ∈ Icc (n : ℝ≥0) (n + 1)) (ht : t ∈ Icc (n : ℝ≥0) (n + 1)) :
    ENNReal.ofReal (Real.exp (c * (w s - w t))) ≤ gSup (2 * |c|) (incr n w) := by
  obtain ⟨s, rfl⟩ := exists_add_of_le hs.1
  obtain ⟨t, rfl⟩ := exists_add_of_le ht.1
  have hs : s ≤ 1 := le_of_add_le_add_left hs.2
  have ht : t ≤ 1 := le_of_add_le_add_left ht.2
  have e : c * (w (n + s) - w (n + t)) = c * incr n w s - c * incr n w t := by
    show _ = c * (w (n + s) - w n) - c * (w (n + t) - w n); ring
  have h1 : c * incr n w s ≤ |c| * |incr n w s| := by rw [← abs_mul]; exact le_abs_self _
  have h2 : -(c * incr n w t) ≤ |c| * |incr n w t| := by rw [← abs_mul]; exact neg_le_abs _
  rw [e]
  rcases le_total |incr n w s| |incr n w t| with h | h
  · refine le_trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) (le_gSup _ _ ht)
    nlinarith [mul_le_mul_of_nonneg_left h (abs_nonneg c)]
  · refine le_trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) (le_gSup _ _ hs)
    nlinarith [mul_le_mul_of_nonneg_left h (abs_nonneg c)]

/-- **The oscillation** has exponential moments, uniformly in the band. -/
theorem lintegral_oS (v a : ℝ) : ∃ K : ℝ≥0∞, K < ⊤ ∧ ∀ e n, ∫⁻ X, oS a (pos e n) X ∂radLaw v ≤ K := by
  set c := a * √v with hc
  refine ⟨∫⁻ w, gSup (2 * |c|) w ∂wiener, lintegral_gSup_lt_top _, fun e n => ?_⟩
  have p1 : MeasurePreserving (fun b : TwoSided => b.1) twoSided wiener :=
    (measurePreserving_fst (μ := wiener) (ν := wiener)).comp S03F3.twoSided_pair
  have p2 : MeasurePreserving (fun b : TwoSided => b.2.1 0) twoSided wiener :=
    (measurePreserving_snd (μ := wiener) (ν := wiener)).comp S03F3.twoSided_pair
  have mi : MeasurePreserving (incr (n : ℝ≥0)) wiener wiener := ⟨measurable_incr _, by rw [S04L1.wiener_eq']; exact S04L1.map_incr _⟩
  have rp : ∀ (b : TwoSided) (t : ℝ), radPath v b t = √v * ((b.1 t.toNNReal - b.1 0) + (b.2.1 0 (-t).toNNReal - b.2.1 0 0)) := fun _ _ => rfl
  rw [radLaw, lintegral_map (measurable_oS _ _) (S03F3.measurable_radPath v)]
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  cases e
  · rw [← (mi.comp p2).lintegral_comp (measurable_gSup _)]
    refine lintegral_mono fun b => oS_le fun s hs t ht => ?_
    have hs1 : -((n : ℝ) + 1) ≤ s := hs.1
    have hs2 : s ≤ -((n : ℝ) + 1) + 1 := hs.2
    have ht1 : -((n : ℝ) + 1) ≤ t := ht.1
    have ht2 : t ≤ -((n : ℝ) + 1) + 1 := ht.2
    have e : a * (radPath v b s - radPath v b t) = c * (b.2.1 0 (-s).toNNReal - b.2.1 0 (-t).toNNReal) := by
      rw [rp, rp, Real.toNNReal_of_nonpos (by linarith : s ≤ 0), Real.toNNReal_of_nonpos (by linarith : t ≤ 0), hc]; ring
    rw [e]
    refine half_osc c n _ ⟨?_, ?_⟩ ⟨?_, ?_⟩ <;> rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith)] <;> push_cast <;> linarith
  · rw [← (mi.comp p1).lintegral_comp (measurable_gSup _)]
    refine lintegral_mono fun b => oS_le fun s hs t ht => ?_
    have hs1 : (n : ℝ) ≤ s := hs.1
    have hs2 : s ≤ (n : ℝ) + 1 := hs.2
    have ht1 : (n : ℝ) ≤ t := ht.1
    have ht2 : t ≤ (n : ℝ) + 1 := ht.2
    have e : a * (radPath v b s - radPath v b t) = c * (b.1 s.toNNReal - b.1 t.toNNReal) := by
      rw [rp, rp, Real.toNNReal_of_nonpos (by linarith : -s ≤ 0), Real.toNNReal_of_nonpos (by linarith : -t ≤ 0), hc]; ring
    rw [e]
    refine half_osc c n _ ⟨?_, ?_⟩ ⟨?_, ?_⟩ <;> rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith)] <;> push_cast <;> linarith

/-- The radial factor on the band at distance `n`. -/
theorem lintegral_wS' (a : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ e n, ∫⁻ X, wS a (pos e n) X ∂radLaw 2 ≤ ENNReal.ofReal (C * Real.exp (a ^ 2 * n)) := by
  obtain ⟨C, hC, h⟩ := S04L6.lintegral_wS zero_le_two a
  refine ⟨C, hC, fun e n => ?_⟩
  rw [show a ^ 2 = a ^ 2 * 2 / 2 by ring]
  cases e
  · exact (h n).1
  · exact (h n).2

/-! ## The mean -/

/-- The mean of the tagged field in the coordinate of the strip, `x = log|z|`. -/
def mm (γ : ℝ) (z : ℂ) : ℝ := Sk24t.tagMean γ (Sk24t.cDr γ) 1 z + Q γ * Real.log ‖z‖

theorem mm_eq (γ : ℝ) (z : ℂ) :
    mm γ z = -(Sk24t.cDr γ * |Real.log ‖z‖|) + γ * (max (Real.log ‖z‖) 0 - Real.log ‖z - (Real.exp 1 : ℝ)‖ + 1) := by
  unfold mm Sk24t.tagMean
  rw [max_eq_left (zero_le_one (α := ℝ))]; ring

theorem cDr_pos {γ : ℝ} (hγ : Zip.Range γ) : 0 < Sk24t.cDr γ := by
  have h0 : 0 < γ := (Real.sqrt_nonneg 2).trans_lt hγ.1
  have h1 : 2 < γ ^ 2 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith [hγ.1, Real.sqrt_nonneg 2]
  show 0 < -((2 - γ ^ 2 / 2 - γ ^ 2 / 2) / γ)
  rw [← neg_div]
  exact div_pos (by linarith) h0

theorem lamS_mem {γ : ℝ} (hγ : Zip.Range γ) : Sk24t.lamS γ ∈ Ioo 0 1 := by
  have h0 : 0 < γ := (Real.sqrt_nonneg 2).trans_lt hγ.1
  have h1 : 2 < γ ^ 2 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith [hγ.1, Real.sqrt_nonneg 2]
  have h2 : γ ^ 2 < 4 := by nlinarith [hγ.2]
  have e : Sk24t.lamS γ = (4 - γ ^ 2) / γ ^ 2 := by
    show 2 * ((2 - γ ^ 2 / 2) / γ) / γ = _
    field_simp; ring
  rw [e]
  exact ⟨div_pos (by linarith) (by positivity), (div_lt_one (by positivity)).2 (by linarith)⟩

/-- The constant of the bounds of the mean. -/
def kap (γ : ℝ) : ℝ := γ * (Real.log (Real.exp 1 + 1) + 1)

/-- Off the unit half-disk about the tag the mean is at most `-c|x| + O(1)`. -/
theorem mm_up {γ : ℝ} (hγ : 0 < γ) {x : ℝ} (hx : 0 < x) (hx' : 1 ≤ |x - Real.exp 1|) :
    mm γ (x : ℂ) ≤ -(Sk24t.cDr γ * |Real.log ‖(x : ℂ)‖|) + kap γ := by
  have hE := Real.exp_pos 1
  rw [mm_eq, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs (x - _), Real.norm_of_nonneg hx.le]
  unfold kap
  have hy : 0 < |x - Real.exp 1| := by linarith
  have h1 : max (Real.log x) 0 ≤ Real.log |x - Real.exp 1| + Real.log (Real.exp 1 + 1) := by
    rw [← Real.log_mul hy.ne' (by linarith)]
    refine max_le (Real.log_le_log hx ?_) (Real.log_nonneg ?_)
    · have h2 : x ≤ |x - Real.exp 1| + Real.exp 1 := by linarith [le_abs_self (x - Real.exp 1)]
      nlinarith
    · nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h1 hγ.le]

/-- On the opposite bank the mean is at least `-c|x| - O(1)`. -/
theorem mm_low {γ : ℝ} (hγ : 0 < γ) {x : ℝ} (hx : x < 0) :
    -(Sk24t.cDr γ * |Real.log ‖(x : ℂ)‖|) - kap γ ≤ mm γ (x : ℂ) := by
  have hE := Real.exp_pos 1
  rw [mm_eq, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs (x - _), Real.norm_eq_abs,
    abs_of_neg (by linarith : x - Real.exp 1 < 0), abs_of_neg hx]
  unfold kap
  have h1 : Real.log (-(x - Real.exp 1)) ≤ max (Real.log (-x)) 0 + Real.log (Real.exp 1 + 1) := by
    rcases le_total (-x) 1 with h | h
    · refine (Real.log_le_log (by linarith) (by linarith : -(x - Real.exp 1) ≤ Real.exp 1 + 1)).trans ?_
      linarith [le_max_right (Real.log (-x)) 0]
    · refine le_trans (b := Real.log (-x) + Real.log (Real.exp 1 + 1)) ?_ (by gcongr; exact le_max_left _ _)
      rw [← Real.log_mul (by linarith) (by linarith)]
      exact Real.log_le_log (by linarith) (by nlinarith)
  have h2 : (0 : ℝ) < γ * 2 := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h1 hγ.le]

end MoT.S24N13
