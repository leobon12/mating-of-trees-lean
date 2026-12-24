import MoT.S26J3E
import MoT.SkBJoin

/-!
# 26.J3: the mirror of the actual sample

`S26J3.n26_J3` : the sample seen in `z ↦ -z̄` is a sample with the same clock; its path is the old one with the coordinates exchanged,
each timed disk becomes its mirror image. The path: at each fixed time the increments are exchanged (`increment_mir`, at good times: 17.N17.6); both pairs of
lengths are continuous (Theorem 19.3), so they agree at all times.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S26J3

open MoT.Sfc MoT.Lev MoT.Sk26

variable {γ σ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} {ℓ : ℝ≥0 → Ω → ℝ≥0}

/-! ## The path -/

theorem ae_goodAt (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) (t : ℝ) : ∀ᵐ x ∂P, GoodAt (γ ^ 2) (quantumCurve γ (h x) (ξ x)) t := by
  have := hC.prob
  exact MoT.S17BR.n17_6_curve_check γ hγ P h ξ hC (fun _ => t) aemeasurable_const (indepFun_const_left _ _) _ (walks_mir γ hγ)

theorem coord_swap (i : Side) (p : ℝ × ℝ) : coord i p.swap = coord i.opp p := by cases i <;> rfl

/-- **The pair of lengths in the mirror**: the coordinates are exchanged. -/
theorem pair_mir (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) : ∀ᵐ x ∂P, ∀ t,
    lengthPair γ (pm (h x)) (mc (quantumCurve γ (h x) (ξ x))) t = (lengthPair γ (h x) (quantumCurve γ (h x) (ξ x)) t).swap := by
  obtain ⟨_, _, _, _, H⟩ := MoT.SkB.thm19_3 γ hγ
  obtain ⟨-, h1, h2, -⟩ := H P h ξ hC
  obtain ⟨-, h1', h2', -⟩ := H P _ _ (coupled_mir hγ hC)
  simp only [quantumCurve_mir] at h1' h2'
  filter_upwards [h1, h1', ae_all_iff.2 fun q : ℚ => h2 q, ae_all_iff.2 fun q : ℚ => h2' q, ae_goodAt hγ hC 0,
    ae_all_iff.2 fun q : ℚ => ae_goodAt hγ hC q] with x a1 a1' a2 a2' g0 g
  refine congrFun (Continuous.ext_on (Rat.denseRange_cast (𝕜 := ℝ)) a1'.1 (continuous_swap.comp a1.1) ?_)
  rintro _ ⟨q, rfl⟩
  refine coord_ext fun i => ?_
  rw [a2' q i, increment_mir g0 (g q), ← a2 q i.opp]
  exact (coord_swap i _).symm

/-! ## The planar Brownian motion and the ancestor-free set -/

theorem ancFree_swap (z : ℝ≥0 → ℝ × ℝ) : ancFree (fun t => (z t).swap) = ancFree z := by
  have e : ∀ s t, IsAnc (fun t => (z t).swap) s t ↔ IsAnc z s t := fun s t =>
    and_congr_right fun _ => forall₂_congr fun _ _ => and_comm
  ext t
  exact forall₂_congr fun s _ => not_congr (e s t)

theorem cov_ae {X X' Y Y' : Ω → ℝ} (h1 : X =ᵐ[P] X') (h2 : Y =ᵐ[P] Y') : cov[X, Y; P] = cov[X', Y'; P] := by
  unfold covariance
  rw [integral_congr_ae h1, integral_congr_ae h2]
  refine integral_congr_ae ?_
  filter_upwards [h1, h2] with x a b
  rw [a, b]

theorem bm_swap {ρ : ℝ} {Z Z' : ℝ≥0 → Ω → ℝ × ℝ} (hZ : IsPlanarBM σ ρ Z P) (e : ∀ᵐ x ∂P, ∀ t, Z' t x = (Z t x).swap) :
    IsPlanarBM σ ρ Z' P := by
  have e1 : ∀ t, (fun x => (Z' t x).1) =ᵐ[P] fun x => (Z t x).2 := fun t => by filter_upwards [e] with x h; rw [h]; rfl
  have e2 : ∀ t, (fun x => (Z' t x).2) =ᵐ[P] fun x => (Z t x).1 := fun t => by filter_upwards [e] with x h; rw [h]; rfl
  refine ⟨?_, fun t => ?_, fun t => ?_, fun s t => ?_, fun s t => ?_, fun s t => ?_, ?_⟩
  · have h1 : IsGaussianProcess (fun t x => (Z t x).swap) P := hZ.gauss.of_isGaussianProcess fun s =>
      ⟨{s}, (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ : ℝ × ℝ →L[ℝ] ℝ × ℝ).comp (ContinuousLinearMap.proj ⟨s, by simp⟩), fun ω => rfl⟩
    exact h1.congr fun t => by filter_upwards [e] with x h; exact (h t).symm
  · rw [integral_congr_ae (e1 t)]; exact hZ.mean₂ t
  · rw [integral_congr_ae (e2 t)]; exact hZ.mean₁ t
  · rw [cov_ae (e1 s) (e1 t)]; exact hZ.cov₂₂ s t
  · rw [cov_ae (e2 s) (e2 t)]; exact hZ.cov₁₁ s t
  · rw [cov_ae (e1 s) (e2 t), covariance_comm, hZ.cov₁₂ t s]
    congr 1
    unfold bmCov
    rw [abs_sub_comm (s : ℝ) t, add_comm |(t : ℝ)|]
  · filter_upwards [e, hZ.cont] with x h c
    have : path Z' x = fun t => (path Z x t).swap := funext h
    rw [this]; exact continuous_swap.comp c

/-! ## The statement -/

/-- **26.J3, the mirror**. -/
theorem n26_J3 (hγ : γ ∈ Ioo (√2) 2) (hS : Sample γ σ P h ξ ℓ) :
    ∃ (h' : Ω → PlaneField) (ξ' : Ω → Contour), Sample γ σ P h' ξ' ℓ ∧
      ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
        let η' := quantumCurve γ (h' x) (ξ' x)
        (∀ t, η'.η t = -star (η.η t)) ∧ (∀ t, futPath γ (h' x) η' t = (futPath γ (h x) η t).swap) ∧
          ∀ a b q, IsTimedDisk γ (h x) η a b q → IsTimedDisk γ (h' x) η' a b q.flip := by
  have hγ' : γ ∈ Ioo (0 : ℝ) 2 := ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩
  have hp := pair_mir hγ' hS.coupled
  have hf : ∀ᵐ x ∂P, ∀ t, futPath γ (pm (h x)) (quantumCurve γ (pm (h x)) (mc (ξ x))) t =
      (futPath γ (h x) (quantumCurve γ (h x) (ξ x)) t).swap := by
    filter_upwards [hp] with x a t
    rw [quantumCurve_mir]; exact a t
  have hanc : ∀ᵐ x ∂P, ancFree (futPath γ (pm (h x)) (quantumCurve γ (pm (h x)) (mc (ξ x)))) =
      ancFree (futPath γ (h x) (quantumCurve γ (h x) (ξ x))) := by
    filter_upwards [hf] with x a
    rw [funext a, ancFree_swap]
  refine ⟨fun x => pm (h x), fun x => mc (ξ x), ⟨coupled_mir hγ' hS.coupled, hS.pos, bm_swap hS.bm hf, hS.meas, ?_, ?_⟩, ?_⟩
  · filter_upwards [hanc, hS.clock] with x a b
    rw [a]; exact b
  · filter_upwards [hanc, hS.count] with x a b
    rw [a]; exact b
  · filter_upwards [hf] with x a
    refine ⟨fun t => ?_, a, fun u v q H => ?_⟩
    · rw [quantumCurve_mir]; rfl
    · rw [quantumCurve_mir]; exact disk_mir H

end MoT.S26J3
