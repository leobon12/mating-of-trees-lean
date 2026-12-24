import MoT.Sk22Test
import MoT.S03S2A
import MoT.Pf.S22_G1l
import MoT.Sec22G8Def
import MoT.SrfGroup

/-!
# 22.G9, part A: the first piece normalized to diameter one (`31-comparison.tex` 1-43, 121-127)

Deterministic. `W` is the driver, `t` a capacity time, `A = fwdHull W t`, `φ = fwdMap W t` the centered map, `D = diam A`.
* `chart_ext`: if `[α, β]`, `α ≤ 0 ≤ β`, `α < β` is the support interval of `φ`, then `0 < D ≤ β - α ≤ 8 D`, and `z ↦ a φ(D z)` is an exterior chart
  (`Sec22.ExtChart`) of scale `a D`.
* `field_eq`: if `h₀` on `ℍ ∖ A` is `h₁` in the chart `a φ`, then far out in the strip `h₀(D e^z)` is `h₁` in the exterior chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real ComplexConjugate
open IGBlueprint
open QuantumZipper (fwdHull fwdMap)

local notation "𝓗" => QuantumZipper.H

namespace MoT.S22G9
open Sk22 Sec22

variable {W : ℝ → ℝ} {t α β : ℝ}

/-- The empty hull has no support interval. -/
theorem time_pos (hW : Continuous W) (hW0 : W 0 = 0) (ht : 0 ≤ t) (hS : IsSupport (fwdHull W t) (fwdMap W t) α β) : 0 < t := by
  refine lt_of_le_of_ne ht fun h => ?_
  subst h
  obtain ⟨hab, G, e, d, b, -⟩ := hS
  rw [QuantumZipper.RS.fwdHull_zero_eq_empty hW] at e d b
  simp only [closure_empty, image_empty, union_empty, compl_empty] at d b
  have hid : EqOn G id 𝓗 := fun z hz => by
    have hz' : z ≠ W 0 := by
      rintro rfl
      rw [hW0] at hz
      exact lt_irrefl (0 : ℝ) (by simp [QuantumZipper.H] at hz)
    rw [e ⟨hz, notMem_empty _⟩, QuantumZipper.B5.fwdMap_zero_time W hz', hW0, Complex.ofReal_zero, sub_zero]; rfl
  have hc : Continuous G := continuousOn_univ.1 d.continuousOn
  have h1 : EqOn G id (closure 𝓗) := hid.closure hc continuous_id
  have h2 : (α : ℂ) ∈ closure 𝓗 := by
    show (α : ℂ) ∈ closure {z : ℂ | 0 < z.im}
    rw [Complex.closure_setOfPred_lt_im]; simp
  have h3 := b.mapsTo (mem_univ (α : ℂ))
  rw [h1 h2] at h3
  exact h3 ⟨α, ⟨le_rfl, hab⟩, rfl⟩

theorem IsSupport.add {A : Set ℂ} {g : ℂ → ℂ} (h : IsSupport A g α β) (u : ℝ) : IsSupport A (fun z => g z + u) (α + u) (β + u) := by
  obtain ⟨h1, G, e, d, b, s⟩ := h
  refine ⟨by linarith, fun z => G z + u, fun z hz => by simp only [e hz], d.add_const _, ⟨fun z hz => ?_, ?_, fun w hw => ?_⟩, fun z hz => ?_⟩
  · rintro ⟨x, hx, hxz⟩
    refine b.mapsTo hz ⟨x - u, ⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_⟩
    push_cast; rw [hxz]; ring
  · intro z hz w hw hzw
    exact b.injOn hz hw (add_right_cancel hzw)
  · have hw' : w - u ∈ (((↑) : ℝ → ℂ) '' Icc α β)ᶜ := by
      rintro ⟨x, hx, hxw⟩
      refine hw ⟨x + u, ⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_⟩
      push_cast; rw [hxw]; ring
    obtain ⟨z, hz, hzw⟩ := b.surjOn hw'
    exact ⟨z, hz, by simp only [hzw]; ring⟩
  · simp only [s z hz, map_add, Complex.conj_ofReal]

/-- **The first piece normalized to diameter one.** -/
theorem chart_ext (hW : Continuous W) (hW0 : W 0 = 0) (ht : 0 ≤ t) (hα : α ≤ 0) (hβ : 0 ≤ β) (hαβ : α < β)
    (hS : IsSupport (fwdHull W t) (fwdMap W t) α β) :
    0 < Metric.diam (fwdHull W t) ∧ Metric.diam (fwdHull W t) ≤ β - α ∧ β - α ≤ 8 * Metric.diam (fwdHull W t) ∧
      (∀ z ∈ fwdHull W t, ‖z‖ ≤ Metric.diam (fwdHull W t)) ∧
      ∀ a : ℝ, ExtChart (a * Metric.diam (fwdHull W t)) fun z => a * fwdMap W t (Metric.diam (fwdHull W t) * z) := by
  have ht0 := time_pos hW hW0 ht hS
  obtain ⟨hA, hc, h0, hg, -⟩ := Pf.S22_G1l.loewner_hull hW hW0 ht0
  obtain ⟨α', β', h1, h2, h3, h4, h5⟩ := test_support_exists hA hc h0 hg
  obtain ⟨e1, e2⟩ := (IsSupport.add hS (W t)).unique h3
  set D := Metric.diam (fwdHull W t) with hD
  have hD8 : β - α ≤ 8 * D := by linarith
  have hD0 : 0 < D := by linarith
  have hbd := hA.2.1
  refine ⟨hD0, by linarith, hD8, fun z hz => ?_, fun a => ?_⟩
  · have := Metric.dist_le_diam_of_mem hbd.closure (subset_closure hz) h0
    rwa [Metric.diam_closure, dist_zero_right] at this
  -- the scaled driver
  have hD2 : 0 < D ^ 2 := by positivity
  set V : ℝ → ℝ := fun s => W (D ^ 2 * s) / D with hV
  have hVc : Continuous V := (hW.comp (continuous_const.mul continuous_id)).div_const _
  have hV0 : V 0 = 0 := by simp [hV, hW0]
  have hT : D ^ 2 * (t / D ^ 2) = t := mul_div_cancel₀ _ hD2.ne'
  have hT0 : 0 < t / D ^ 2 := by positivity
  obtain ⟨kA, kc, k0, kg, -⟩ := Pf.S22_G1l.loewner_hull hVc hV0 hT0
  have hm : ∀ z, z ∈ fwdHull V (t / D ^ 2) ↔ (D : ℂ) * z ∈ fwdHull W t := fun z => by
    have := QuantumZipper.LoewnerAlgebra.mem_fwdHull_scale_iff W hD0 hT0.le z
    rwa [hT] at this
  have hf : ∀ z, fwdMap V (t / D ^ 2) z = fwdMap W t (D * z) / D := fun z => by
    have := QuantumZipper.B3d.fwdMap_scale_of W hD0 hT0.le z
    rwa [hT] at this
  refine ⟨_, _, V (t / D ^ 2), kA, kc, k0, ?_, kg, ?_, fun z _ => ?_⟩
  · refine Metric.diam_le_of_forall_dist_le zero_le_one fun p hp q hq => ?_
    have := Metric.dist_le_diam_of_mem hbd ((hm p).1 hp) ((hm q).1 hq)
    rw [dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hD0.le, ← dist_eq_norm] at this
    exact le_of_mul_le_mul_left (by rwa [mul_one]) hD0
  · have hVt : V (t / D ^ 2) = W t / D := by simp only [hV, hT]
    rw [hVt, abs_div, abs_of_pos hD0, div_le_iff₀ hD0, abs_le]
    constructor <;> linarith
  · have hDc : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hD0.ne'
    simp only [hf, add_sub_cancel_right]
    push_cast; field_simp

/-- **The two readings of the field far out.** -/
theorem field_eq (γ : ℝ) {A : Set ℂ} {φ : ℂ → ℂ} {D a : ℝ} (hA : IsOpen (𝓗 \ A)) (hd : DifferentiableOn ℂ φ (𝓗 \ A)) (hi : InjOn φ (𝓗 \ A))
    (hm : MapsTo φ (𝓗 \ A) 𝓗) (hD : 0 < D) (ha : 0 < a) (hAD : ∀ z ∈ A, ‖z‖ ≤ D) {h₀ h₁ : HField}
    (h : restrictField (win (𝓗 \ A)) h₀ = chg γ (win (𝓗 \ A)) (fun z => a * φ z) h₁) :
    chg γ farStrip (fun z => (D : ℂ) * Complex.exp z) h₀ = chg γ farStrip (fun z => a * φ (D * Complex.exp z)) h₁ := by
  have hp : points (win (𝓗 \ A)) = 𝓗 \ A := hA.interior_eq
  have hH : points hWin = 𝓗 := by
    ext z; exact Iff.rfl
  have hle : win (𝓗 \ A) ≤ hWin := fun z hz => by
    have : z ∈ points (win (𝓗 \ A)) := hz
    rw [hp] at this
    show z ∈ points hWin
    rw [hH]; exact this.1
  have hc1 : Conf (fun z => (a : ℂ) * φ z) (win (𝓗 \ A)) hWin := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hp]; exact hd.const_mul _
    · rw [hp]; exact fun z hz w hw e => hi hz hw (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 ha.ne') e)
    · rw [hp, hH]
      intro z hz
      have : 0 < (φ z).im := hm hz
      show 0 < ((a : ℂ) * φ z).im
      rw [Complex.im_ofReal_mul]
      positivity
  have hc2 : Conf (fun z => (D : ℂ) * Complex.exp z) farStrip (win (𝓗 \ A)) := by
    refine ⟨(Complex.differentiable_exp.const_mul _).differentiableOn, fun z hz w hw e => ?_, fun z hz => ?_⟩
    · have e' := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hD.ne') e
      exact Complex.exp_inj_of_neg_pi_lt_of_le_pi (by linarith [hz.2.1, Real.pi_pos]) hz.2.2.le (by linarith [hw.2.1, Real.pi_pos]) hw.2.2.le e'
    · rw [hp]
      have hz' : 1 < z.re ∧ 0 < z.im ∧ z.im < π := hz
      constructor
      · show 0 < ((D : ℂ) * Complex.exp z).im
        rw [Complex.im_ofReal_mul, Complex.exp_im]
        have := Real.sin_pos_of_pos_of_lt_pi hz'.2.1 hz'.2.2
        positivity
      · intro hzA
        have h1 := hAD _ hzA
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hD.le, Complex.norm_exp] at h1
        have h2 : 1 < Real.exp z.re := Real.one_lt_exp_iff.2 (by linarith)
        nlinarith
  have k1 := chg_comp γ (S03S2.conf_incl hle) hc2 h₀
  rw [S03S2.chg_incl γ hle, h, chg_comp γ hc1 hc2] at k1
  exact k1.symm

end MoT.S22G9
