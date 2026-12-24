import MoT.Sec22G8Def
import MoT.SrfBase

/-!
# 22.G8, part B: a chart of the far strip read backwards, and the test moved to the strip of the field

`Back f F ρ t₀ C`: `f` maps `farStrip` into `ℍ`; `F` is the inverse of `G = log f` for `Re ω > ρ`, holomorphic across both edges of the strip,
with uniform bounds. The test `ϕ(x-T) c(y)/π` becomes `moved ϕ T c F`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped Real

namespace MoT.S22G8
open Sec22

structure Back (f F : ℂ → ℂ) (ρ t₀ C : ℝ) : Prop where
  conf : Conf f farStrip hWin
  one : 1 ≤ t₀
  dF : DifferentiableOn ℂ F {ω | ρ < ω.re}
  near : ∀ ω : ℂ, ρ < ω.re → ‖deriv F ω - 1‖ ≤ 1 / 2
  snd : ∀ ω : ℂ, ρ < ω.re → ‖deriv (deriv F) ω‖ ≤ 2
  re : ∀ ω : ℂ, ρ < ω.re → |(F ω).re - ω.re| ≤ C
  im0 : ∀ ω : ℂ, ρ < ω.re → ω.im = 0 → (F ω).im = 0
  impi : ∀ ω : ℂ, ρ < ω.re → ω.im = π → (F ω).im = π
  maps : ∀ ω : ℂ, ρ < ω.re → ω.im ∈ Ioo 0 π → (F ω).im ∈ Ioo 0 π
  inv : ∀ ω : ℂ, ρ < ω.re → ω.im ∈ Ioo 0 π → f (F ω) = Complex.exp ω
  back : ∀ z : ℂ, t₀ < z.re → z.im ∈ Ioo 0 π → ∃ ω : ℂ, ρ < ω.re ∧ ω.im ∈ Ioo 0 π ∧ F ω = z

/-- The test `ϕ(x-T) c(y)/π` in the coordinate `ω`, `z = F ω`. -/
def moved (ϕ : ℝ → ℝ) (T : ℝ) (c : ℝ → ℝ) (F : ℂ → ℂ) (ω : ℂ) : ℝ :=
  ϕ ((F ω).re - T) * c (F ω).im / π * Complex.normSq (deriv F ω)

/-- Bounds of `ϕ` and its derivative. -/
theorem bump_bound {ϕ : ℝ → ℝ} (h : IsBump ϕ) : ∃ M : ℝ, 0 ≤ M ∧ (∀ x, |ϕ x| ≤ M) ∧ ∀ x, |deriv ϕ x| ≤ M := by
  have hs : HasCompactSupport ϕ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset (isClosed_tsupport ϕ)
    (h.supp.trans Ioo_subset_Icc_self)
  have hc : Continuous (deriv ϕ) := h.smooth.continuous_deriv (by simp)
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuous h.smooth.continuous
  obtain ⟨N, hN⟩ := hs.deriv.exists_bound_of_continuous hc
  exact ⟨max M N, ((norm_nonneg _).trans (hM 0)).trans (le_max_left _ _), fun x => (hM x).trans (le_max_left _ _),
    fun x => (hN x).trans (le_max_right _ _)⟩

/-- The two factors of the cutoff. -/
def cutL (n : ℕ) (y : ℝ) : ℝ := Real.smoothTransition ((n + 1) * y - 1)
def cutR (n : ℕ) (y : ℝ) : ℝ := Real.smoothTransition ((n + 1) * (π - y) - 1)

theorem edgeCut_eq (n : ℕ) (y : ℝ) : edgeCut n y = cutL n y * cutR n y := rfl

theorem mono_sT : Monotone Real.smoothTransition := by
  intro x y hxy
  unfold Real.smoothTransition
  have h1 := expNegInvGlue.monotone hxy
  have h2 := expNegInvGlue.monotone (show 1 - y ≤ 1 - x by linarith)
  have hx := expNegInvGlue.nonneg x
  have hy := expNegInvGlue.nonneg (1 - y)
  rw [div_le_div_iff₀ (Real.smoothTransition.pos_denom x) (Real.smoothTransition.pos_denom y)]
  nlinarith [mul_le_mul h1 h2 hy (expNegInvGlue.nonneg y)]

theorem smooth_cutL (n : ℕ) : ContDiff ℝ 1 (cutL n) := Real.smoothTransition.contDiff.comp (by fun_prop)
theorem smooth_cutR (n : ℕ) : ContDiff ℝ 1 (cutR n) := Real.smoothTransition.contDiff.comp (by fun_prop)
theorem cutL_mem (n : ℕ) (y : ℝ) : 0 ≤ cutL n y ∧ cutL n y ≤ 1 := ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
theorem cutR_mem (n : ℕ) (y : ℝ) : 0 ≤ cutR n y ∧ cutR n y ≤ 1 := ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
theorem mono_cutL (n : ℕ) : Monotone (cutL n) := fun x y h => mono_sT (by gcongr)
theorem anti_cutR (n : ℕ) : Antitone (cutR n) := fun x y h => mono_sT (by gcongr)

theorem edgeCut_mem (n : ℕ) (y : ℝ) : 0 ≤ edgeCut n y ∧ edgeCut n y ≤ 1 :=
  ⟨mul_nonneg (cutL_mem n y).1 (cutR_mem n y).1, (mul_le_mul (cutL_mem n y).2 (cutR_mem n y).2 (cutR_mem n y).1 zero_le_one).trans_eq (one_mul 1)⟩

theorem tendsto_edgeCut {y : ℝ} (hy : y ∈ Ioo 0 π) : Tendsto (fun n => edgeCut n y) atTop (𝓝 1) := by
  have h : ∀ {s : ℝ}, 0 < s → ∀ᶠ n : ℕ in atTop, Real.smoothTransition ((n + 1) * s - 1) = 1 := fun {s} hs => by
    obtain ⟨N, hN⟩ := exists_nat_ge (2 / s)
    filter_upwards [eventually_ge_atTop N] with n hn
    refine Real.smoothTransition.one_of_one_le ?_
    have h1 : 2 / s ≤ n := hN.trans (Nat.cast_le.2 hn)
    rw [div_le_iff₀ hs] at h1
    nlinarith
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h hy.1, h (sub_pos.2 hy.2)] with n h1 h2
  show 1 = _ * _
  rw [h1, h2, one_mul]

theorem edgeCut_zero {n : ℕ} {y : ℝ} (h : edgeCut n y ≠ 0) : y ∈ Icc (1 / ((n : ℝ) + 1)) (π - 1 / ((n : ℝ) + 1)) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have h1 : 0 < (n + 1) * y - 1 := by
    by_contra hc; exact h (by unfold edgeCut; rw [Real.smoothTransition.zero_of_nonpos (not_lt.1 hc), zero_mul])
  have h2 : 0 < (n + 1) * (π - y) - 1 := by
    by_contra hc; exact h (by unfold edgeCut; rw [Real.smoothTransition.zero_of_nonpos (not_lt.1 hc), mul_zero])
  refine ⟨(div_le_iff₀ hn).2 (by nlinarith), ?_⟩
  rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hn]; nlinarith

/-- The test of the statement is the function written there. -/
theorem secTest_apply {ϕ : ℝ → ℝ} (h : IsBump ϕ) {T : ℝ} (hT : 1 ≤ T) (n : ℕ) (z : ℂ) :
    secTest ϕ T n z = ϕ (z.re - T) * edgeCut n z.im / π := by
  set K : Set ℂ := Complex.re ⁻¹' ((fun x => x - T) ⁻¹' tsupport ϕ) ∩ Complex.im ⁻¹' Icc (1 / ((n : ℝ) + 1)) (π - 1 / ((n : ℝ) + 1))
  have hKc : IsClosed K := (((isClosed_tsupport ϕ).preimage (by fun_prop)).preimage Complex.continuous_re).inter
    (isClosed_Icc.preimage Complex.continuous_im)
  have hsub : K ⊆ Icc T (T + 1) ×ℂ Icc 0 π := fun w hw => by
    have h1 := h.supp hw.1
    have h2 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨by linarith [hw.2.1], by linarith [hw.2.2]⟩⟩
  have hK : IsCompact K := (isCompact_Icc.reProdIm isCompact_Icc).of_isClosed_subset hKc hsub
  have hts : tsupport (fun w : ℂ => ϕ (w.re - T) * edgeCut n w.im / π) ⊆ K := by
    refine closure_minimal (fun w hw => ?_) hKc
    have h1 : ϕ (w.re - T) * edgeCut n w.im ≠ 0 := fun h0 => hw (by simp only [h0, zero_div])
    exact ⟨subset_tsupport _ (left_ne_zero_of_mul h1), edgeCut_zero (right_ne_zero_of_mul h1)⟩
  refine Lib.N4_7Inv.asTest_apply_of _ ?_ (hK.of_isClosed_subset (isClosed_tsupport _) hts) (hts.trans fun w hw => ?_) z
  · have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun w : ℂ => ϕ (w.re - T) := h.smooth.comp (Complex.reCLM.contDiff.sub contDiff_const)
    have h2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (edgeCut n) :=
      (Real.smoothTransition.contDiff.comp (by fun_prop)).mul (Real.smoothTransition.contDiff.comp (by fun_prop))
    exact (h1.mul (h2.comp Complex.imCLM.contDiff)).div_const π
  · have h1 := h.supp hw.1
    have h2 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact ⟨by linarith [h1.1], by linarith [hw.2.1], by linarith [hw.2.2]⟩

end MoT.S22G8
