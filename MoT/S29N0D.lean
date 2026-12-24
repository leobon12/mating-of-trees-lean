import MoT.S29N0A
import MoT.ZipDisk

/-!
# Piece 29.N0, part D: beyond the outermost hit of the real line
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint InteractingSLE
open scoped NNReal ENNReal

namespace MoT.S29N0

variable {a : Stage} {c : Curve}

theorem sign_sq (e : Side) : e.sign * e.sign = 1 := by cases e <;> norm_num [Side.sign]

/-- The driver read from the side `e`. -/
def sdrv (a : Stage) (e : Side) : ℝ → ℝ := fun s => e.sign * drv a s

theorem sdrv_cont (h : Zip.Drives a c) (e : Side) : Continuous (sdrv a e) := continuous_const.mul (drv_cont h)

theorem sdrv_zero (h : Zip.Drives a c) (e : Side) : sdrv a e 0 = 0 := by simp only [sdrv, drv_zero h, mul_zero]

/-- The flow read from the side `e`. -/
theorem flip {W : ℝ → ℝ} (e : Side) {x T : ℝ} {u : ℝ → ℂ} (hu : QuantumZipper.IsForwardSol W (x : ℂ) T u) :
    QuantumZipper.IsForwardSol (fun s => e.sign * W s) ((e.sign * x : ℝ) : ℂ) T fun s => (e.sign : ℂ) * u s := by
  cases e
  · have h1 := isForwardSol_neg_iff.2 hu
    simpa [Side.sign] using h1
  · simpa [Side.sign] using hu

theorem outer_nonneg (a : Stage) (e : Side) (t : ℝ≥0) : 0 ≤ Zip.outer a e t := Real.sSup_nonneg fun _ hr => hr.1

theorem le_outer (h : Zip.Drives a c) (e : Side) (t : ℝ≥0) {r : ℝ} (hr : 0 ≤ r) (h1 : ((e.sign * r : ℝ) : ℂ) ∈ a.track t) :
    r ≤ Zip.outer a e t := by
  refine le_csSup ?_ ⟨hr, h1⟩
  obtain ⟨R, hR⟩ := (track_compact h t).isBounded.exists_norm_le
  refine ⟨R, fun s hs => ?_⟩
  have h2 := hR _ hs.2
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul] at h2
  have h3 : |e.sign| = 1 := by cases e <;> simp [Side.sign]
  rw [h3, one_mul] at h2
  exact (le_abs_self s).trans h2

/-- Beyond the outermost hit the points are not swallowed. -/
theorem alive (h : Zip.Drives a c) (t : ℝ≥0) (e : Side) {y : ℝ} (hy : Zip.outer a e t < y) :
    ∃ v, QuantumZipper.IsForwardSol (sdrv a e) (y : ℂ) t v := by
  by_contra hn
  have hy0 := (outer_nonneg a e t).trans_lt hy
  obtain ⟨s, hs, r, hr, hsr⟩ : ∃ s : ℝ≥0, s ≤ t ∧ ∃ r : ℝ, y ≤ r ∧ a.η s = ((e.sign * r : ℝ) : ℂ) := by
    cases e
    · obtain ⟨s, hs, r, hr, hsr⟩ := CfNoReturn.exists_visit_of_isSwallowedBy (w := fun s => -a.W s)
        (LP.isGeneratingTrace_reflect (gen_top h)) h.cont.neg (by simp [h.zero]) hy0 (T := t) (by
          intro ⟨v, hv⟩
          refine hn ⟨v, ?_⟩
          have h1 : sdrv a .left = fun s : ℝ => -a.W s.toNNReal := by funext s; simp [sdrv, Side.sign, drv, Drive.realDriver]
          rw [h1]; exact hv)
      refine ⟨s, hs, r, hr, ?_⟩
      have h2 := congrArg (fun z : ℂ => -(starRingEnd ℂ) z) hsr
      simpa [LP.reflectC, Side.sign] using h2
    · obtain ⟨s, hs, r, hr, hsr⟩ := CfNoReturn.exists_visit_of_isSwallowedBy (gen_top h) h.cont h.zero hy0 (T := t) (by
          intro ⟨v, hv⟩
          refine hn ⟨v, ?_⟩
          have h1 : sdrv a .right = fun s : ℝ => a.W s.toNNReal := by funext s; simp [sdrv, Side.sign, drv, Drive.realDriver]
          rw [h1]; exact hv)
      exact ⟨s, hs, r, hr, by simpa [Side.sign] using hsr⟩
  exact absurd (le_outer h e t (hy0.le.trans hr) ⟨s, ⟨zero_le, hs⟩, hsr⟩) (not_le.2 (hy.trans_le hr))

/-- The solution from the side `e`, its value is `img`. -/
theorem img_eq (h : Zip.Drives a c) (t : ℝ≥0) (e : Side) {y : ℝ} {v : ℝ → ℂ}
    (hv : QuantumZipper.IsForwardSol (sdrv a e) (y : ℂ) t v) :
    QuantumZipper.IsForwardSol (drv a) ((e.sign * y : ℝ) : ℂ) t (fun s => (e.sign : ℂ) * v s) ∧ v t = (img a e t y : ℂ) ∧
      a.centered t ((e.sign * y : ℝ) : ℂ) = ((e.sign * img a e t y : ℝ) : ℂ) := by
  have ht : (t : ℝ) ∈ Icc (0 : ℝ) t := ⟨t.coe_nonneg, le_rfl⟩
  have h1 : QuantumZipper.IsForwardSol (drv a) ((e.sign * y : ℝ) : ℂ) t (fun s => (e.sign : ℂ) * v s) := by
    have h2 := flip e hv
    have h3 : (fun s => e.sign * sdrv a e s) = drv a := by
      funext s; simp only [sdrv, ← mul_assoc, sign_sq, one_mul]
    rwa [h3] at h2
  have h4 : a.centered t ((e.sign * y : ℝ) : ℂ) = (e.sign : ℂ) * v t := fwdMap_eq_of_isForwardSol (drv_cont h) h1 ht
  have him : (v t).im = 0 := im_eq_zero_of_isForwardSol_real (sdrv_cont h e) hv ht
  have h5 : v t = ((v t).re : ℂ) := Complex.ext rfl (by simp [him])
  have h6 : v t = (img a e t y : ℂ) := by
    unfold img
    rw [h4, h5, ← Complex.ofReal_mul, Complex.ofReal_re, ← mul_assoc, sign_sq, one_mul]
  exact ⟨h1, h6, by rw [h4, h6, Complex.ofReal_mul]⟩

theorem img_pos (h : Zip.Drives a c) (t : ℝ≥0) (e : Side) {y : ℝ} (hy : Zip.outer a e t < y) : 0 < img a e t y := by
  obtain ⟨v, hv⟩ := alive h t e hy
  obtain ⟨b, hb, hle⟩ := exists_pos_le_re_of_isForwardSol (sdrv_cont h e) (sdrv_zero h e) ((outer_nonneg a e t).trans_lt hy)
    t.coe_nonneg hv
  have h1 := hle t ⟨t.coe_nonneg, le_rfl⟩
  rw [(img_eq h t e hv).2.1, Complex.ofReal_re] at h1
  exact hb.trans_le h1

theorem gBar_img (h : Zip.Drives a c) (t : ℝ≥0) (e : Side) {y : ℝ} (hy : Zip.outer a e t < y) :
    gBar a t ((e.sign * img a e t y : ℝ) : ℂ) = ((e.sign * y : ℝ) : ℂ) := by
  obtain ⟨v, hv⟩ := alive h t e hy
  obtain ⟨h1, h2, -⟩ := img_eq h t e hv
  have h3 := WangWu.extendFrom_eq_of_isForwardSol (trc h) (drv_cont h) (drv_zero h) t.coe_nonneg
    (mem_Hbar_of_im_eq_zero (Complex.ofReal_im _)) h1
  rw [h2, ← Complex.ofReal_mul] at h3
  exact h3

theorem img_mono (h : Zip.Drives a c) (t : ℝ≥0) (e : Side) : StrictMonoOn (img a e t) (Ioi (Zip.outer a e t)) := by
  intro x hx y hy hxy
  obtain ⟨v, hv⟩ := alive h t e hx
  obtain ⟨w, hw⟩ := alive h t e hy
  have h1 := re_lt_of_isForwardSol (sdrv_cont h e) (sdrv_zero h e) ((outer_nonneg a e t).trans_lt hx) hxy hv hw t
    ⟨t.coe_nonneg, le_rfl⟩
  rwa [(img_eq h t e hv).2.1, (img_eq h t e hw).2.1, Complex.ofReal_re, Complex.ofReal_re] at h1

theorem img_cont (h : Zip.Drives a c) (t : ℝ≥0) (e : Side) : ContinuousOn (img a e t) (Ioi (Zip.outer a e t)) := by
  intro x hx
  obtain ⟨u, hu⟩ := alive h t e hx
  obtain ⟨δ, hδ, hlow⟩ := exists_two_mul_le_norm_of_isForwardSol t.coe_nonneg hu
  set E := Real.exp (2 / δ ^ 2 * t) with hE
  have hE0 : 0 < E := Real.exp_pos _
  refine Metric.continuousWithinAt_iff.2 fun ε hε => ⟨min (δ / E) (ε / E), by positivity, fun {y} hy hyx => ?_⟩
  obtain ⟨v, hv⟩ := alive h t e hy
  have h1 : ‖(y : ℂ) - x‖ < min (δ / E) (ε / E) := by
    rw [← Complex.ofReal_sub, Complex.norm_real]; exact hyx
  have h2 := norm_sub_le_of_isForwardSol (sdrv_cont h e) hu hv hδ t.coe_nonneg le_rfl hlow
    ((lt_div_iff₀ hE0).1 (h1.trans_le (min_le_left _ _))) t ⟨t.coe_nonneg, le_rfl⟩
  rw [(img_eq h t e hv).2.1, (img_eq h t e hu).2.1, ← Complex.ofReal_sub, Complex.norm_real] at h2
  exact h2.trans_lt ((lt_div_iff₀ hE0).1 (h1.trans_le (min_le_right _ _)))

theorem img_bound (h : Zip.Drives a c) (t : ℝ≥0) (e : Side) : ∃ C : ℝ, ∀ y > Zip.outer a e t, |y - img a e t y| ≤ C := by
  obtain ⟨C, hC⟩ := gBar_bound h t
  refine ⟨C, fun y hy => ?_⟩
  have h1 := hC ((e.sign * img a e t y : ℝ) : ℂ) (Complex.ofReal_im _).ge
  rw [gBar_img h t e hy, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← mul_sub, abs_mul] at h1
  have h3 : |e.sign| = 1 := by cases e <;> simp [Side.sign]
  rwa [h3, one_mul] at h1

theorem img_image (h : Zip.Drives a c) (t : ℝ≥0) (e : Side) :
    ∃ b, 0 ≤ b ∧ img a e t '' Ioi (Zip.outer a e t) = Ioi b := by
  set S := img a e t '' Ioi (Zip.outer a e t) with hS
  have hpos : ∀ p ∈ S, 0 ≤ p := by rintro _ ⟨y, hy, rfl⟩; exact (img_pos h t e hy).le
  have hne : S.Nonempty := (nonempty_Ioi).image _
  refine ⟨sInf S, Real.sInf_nonneg hpos, Subset.antisymm ?_ fun p hp => ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, hxy⟩ := exists_between (mem_Ioi.1 hy)
    exact (csInf_le ⟨0, hpos⟩ (mem_image_of_mem _ hx)).trans_lt (img_mono h t e hx hy hxy)
  · obtain ⟨_, ⟨y, hy, rfl⟩, h1⟩ := exists_lt_of_csInf_lt hne (mem_Ioi.1 hp)
    obtain ⟨C, hC⟩ := img_bound h t e
    set z := max (Zip.outer a e t + 1) (p + C)
    have hz : Zip.outer a e t < z := (lt_add_one _).trans_le (le_max_left _ _)
    have h2 : p ≤ img a e t z := by
      have := (abs_le.1 (hC z hz)).2
      have := le_max_right (Zip.outer a e t + 1) (p + C)
      linarith
    exact isPreconnected_Ioi.intermediate_value hy hz (img_cont h t e) ⟨h1.le, h2⟩

/-- **Beyond the outermost hit.** -/
theorem far_all (h : Zip.Drives a c) (t : ℝ≥0) (e : Side) :
    (∀ y, Zip.outer a e t < y → a.toDrive.exposed (e.sign * y) t ∧
      a.centered t ((e.sign * y : ℝ) : ℂ) = ((e.sign * img a e t y : ℝ) : ℂ) ∧ 0 < img a e t y ∧
      gBar a t ((e.sign * img a e t y : ℝ) : ℂ) = ((e.sign * y : ℝ) : ℂ) ∧
      Tendsto (a.unzip t) (𝓝[IGBlueprint.H] ((e.sign * img a e t y : ℝ) : ℂ)) (𝓝 ((e.sign * y : ℝ) : ℂ))) ∧
    StrictMonoOn (img a e t) (Ioi (Zip.outer a e t)) ∧ ContinuousOn (img a e t) (Ioi (Zip.outer a e t)) ∧
    ∃ b, 0 ≤ b ∧ img a e t '' Ioi (Zip.outer a e t) = Ioi b := by
  refine ⟨fun y hy => ?_, img_mono h t e, img_cont h t e, img_image h t e⟩
  obtain ⟨v, hv⟩ := alive h t e hy
  have h1 := img_eq h t e hv
  refine ⟨⟨_, h1.1⟩, h1.2.2, img_pos h t e hy, gBar_img h t e hy, ?_⟩
  rw [← gBar_img h t e hy]
  exact gBar_tendsto h t (Complex.ofReal_im _).ge

end MoT.S29N0
