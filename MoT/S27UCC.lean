import MoT.S27CBD

/-!
# 27.U3a, part C: the rooted filling and the affine maps

`fill_aff`: the law of the rooted filling does not change under the affine maps which fix the root `∞` (49.2, last clause of `rooted`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S27UC

open MoT.For MoT.S27CB

variable {K : ℝ}

theorem rooted_fill (hK : narrow K) (s : Side) : rooted K s (rootFill K s) := (n49_2 K s hK).2.1

theorem measurable_fill (hK : narrow K) (s : Side) : Measurable (rootFill K s) := (rooted_fill hK s).1

theorem prob_root (hK : narrow K) (s : Side) : IsProbabilityMeasure (s.rootLaw K) := by
  have h := ((rooted_fill hK s).2.2.2.2.2.2.1 0).1
  have : IsProbabilityMeasure ((s.rootWord K).field K) := Lib.N15_8Fin.isProb_field _ _
  exact (Measure.isProbabilityMeasure_map_iff h.1).1 (h.2 ▸ this)

/-- The affine homeomorphism is the affine map of the library. -/
theorem aff_fun (a b : ℝ) (ha : 0 < a) : (aff a b ha : Sph → Sph) = IGBlueprint.translate b ∘ dilation a := by
  funext x
  rw [aff_eq]
  induction x using OnePoint.rec <;> rfl

/-- **The law of the rooted filling is affine invariant.** -/
theorem fill_aff (hK : narrow K) (s : Side) {a : ℝ} (b : ℝ) (ha : 0 < a) {g : Curve → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ u, g ((rootFill K s u).map (aff a b ha).symm) ∂s.rootLaw K = ∫⁻ u, g (rootFill K s u) ∂s.rootLaw K := by
  obtain ⟨hl, -⟩ := (N49_2Fin.lawStep K s hK).2 b a ha
  have h := (rooted_fill hK s).2.2.2.2.2.2.2.2 b a ha
  have h1 : ∀ᵐ u ∂s.rootLaw K, (rootFill K s u).map (aff a b ha).symm =
      rootFill K s (pullAdd hWin (localCoord (IGBlueprint.translate b ∘ dilation a)) 0 u) := by
    filter_upwards [h] with u hu
    have e : (rootFill K s (pullAdd hWin (localCoord (IGBlueprint.translate b ∘ dilation a)) 0 u)).map (aff a b ha) = rootFill K s u := by
      rw [aff_fun]; exact hu
    rw [← e, N17_3Fin.map_map_all, Homeomorph.self_trans_symm]
    exact N15_8Fin.map_ident _ fun _ => rfl
  rw [lintegral_congr_ae (h1.mono fun u hu => congrArg g hu)]
  conv_rhs => rw [← hl.2]
  exact (lintegral_map' (hg.comp (measurable_fill hK s)).aemeasurable hl.1).symm

end MoT.S27UC
