import MoT.S26TR11P
import MoT.S26TRHA

/-!
# 26.Tr11, part Q: one sample

`sample_lim`: along a sequence on which the observables of the tagged beads converge to those of a disk `k₀`, the centred field of `k₀` has the area of the
selected component; the curves converge uniformly along a subsequence.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S26TR11

open MoT.Sfc MoT.Lev MoT.Pf.S24_N10 MoT.Sk24t MoT.Sk26 MoT.Sk26t

/-- The hypotheses of 24.L3 pass to a subsequence. -/
theorem ready_sub {M : ℕ} {ζ l : ℝ} {e : ℝ → ℝ × ℝ} {α : ℝ → ℂ} {σ τ un : ℕ → ℝ} {en : ℕ → ℝ → ℝ × ℝ} {β : ℕ → ℝ → ℂ}
    (H : Ready M ζ l e α σ τ un en β) {ν : ℕ → ℕ} (hν : StrictMono ν) :
    Ready M ζ l e α (fun n => σ (ν n)) (fun n => τ (ν n)) (fun n => un (ν n)) (fun n => en (ν n)) (fun n => β (ν n)) := by
  have ht := hν.tendsto_atTop
  exact ⟨H.pos, H.path, H.zero, H.jump, H.inside, H.below, H.curve, H.root, H.null, H.finite, fun n => H.curves _, H.start.comp ht, H.stop.comp ht,
    H.window.comp ht, fun n => H.paths _, fun n => H.same _, fun ε hε => ht.eventually (H.term ε hε), fun n => H.links _,
    fun c d h1 h2 h3 => ht.eventually (H.ends c d h1 h2 h3)⟩

variable {γ : ℝ}

theorem sample_lim (hγ : γ ∈ Ioo 0 2) {φ : ℕ → C(Sph, ℝ)} (hφ : DenseRange φ) {H : HField → ℝ} {g : ℕ → HField} {x R : ℕ → ℝ}
    (hg : ∀ n, Tame γ (g n)) (hx : ∀ n, 0 < x n) (hR : ∀ n, 0 < R n) {k₀ : HField} (h0 : Tame γ k₀)
    (hlim : Tendsto (fun n => tagObs γ φ H (R n) (atTag γ 1 (g n, x n))) atTop (𝓝 (diskObs γ φ k₀)))
    {h : PlaneField} {η : Contour} {a b : ℝ} {q : TDisk} (hq : IsTimedDisk γ h η a b q)
    {h' : ℕ → PlaneField} {η' : ℕ → Contour} {a' b' : ℕ → ℝ} {q' : ℕ → TDisk} (hq' : ∀ n, IsTimedDisk γ (h' n) (η' n) (a' n) (b' n) (q' n))
    (hf : ∀ n, ∃ c t : ℝ, 0 < c ∧ (q' n).1 = chg γ hWin (chart c t) (IGBlueprint.shift (g n) (2 / γ * Real.log (R n)⁻¹)))
    {M : ℕ} {l : ℝ} {e : ℝ → ℝ × ℝ} {σ τ un : ℕ → ℝ} {en : ℕ → ℝ → ℝ × ℝ}
    (HR : Ready M (b - a) l e q.curve σ τ un en fun n => (q' n).late (σ n)) (hst : ∀ n, τ n - σ n = b' n - a' n) :
    qArea γ (S26TR7.cen γ k₀) = qArea γ q.1 ∧
    (∃ ψ : ℕ → ℕ, StrictMono ψ ∧ TendstoUniformlyOn (fun k => (q' (ψ k)).late (σ (ψ k))) q.curve atTop (Icc 0 (b - a))) ∧
    (∀ f : C(Sph, ℝ), Tendsto (fun n => ∫ y, f (realPt y) ∂For.rootLen γ (q' n).1) atTop
      (𝓝 (∫ y, f (realPt y) ∂For.rootLen γ (S26TR7.cen γ k₀)))) ∧
    Tendsto (fun n => (R n)⁻¹ * (bankTotal γ (g n) .right).toReal) atTop (𝓝 (perimeter γ k₀)) ∧
    For.rootLen γ (S26TR7.cen γ k₀) univ = ENNReal.ofReal (perimeter γ k₀) := by
  choose c t hc hp using hf
  obtain ⟨h1, h2, h3, h4, h5⟩ := fields_lim hγ hφ hg hx hR hc h0 hlim hp fun n => (hq' n).centred
  have hhalf : IsHalfArea (qArea γ (S26TR7.cen γ k₀)) := by
    rw [h5]; exact isHalfArea_map h0.half (inv_pos.2 (medIm_pos h0.half))
  have hbal : IsBalanced (qArea γ (S26TR7.cen γ k₀)) := by
    rw [h5]; exact (existsUnique_chart _ h0.half).2.1
  obtain ⟨k1, k2⟩ := curves_lim hq HR (fun n => by
      show (q' n).curve (σ n - σ n) = 1
      rw [sub_self, S26TRH.curve_zero (hq' n) 0 le_rfl])
    (m := fun n => qArea γ (q' n).1) (fun n => (hq' n).area) (fun n g hg => integral_late (hq' n) (hst n) hg.measurable) hhalf hbal h1
  exact ⟨k1, k2, h2, h3, h4⟩

end MoT.S26TR11
