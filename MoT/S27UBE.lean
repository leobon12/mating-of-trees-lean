import IGBlueprint.Lib.N11_4SriLan
import IGBlueprint.S48Reverse
import IGBlueprint.S51Boundary
import IGBlueprint.S60Lap
import MoT.S19BRB
import MoT.S26TRAD
import MoT.S27UBC

/-!
# 27.U2, part E: almost every sample is good

`ae_rooted`: the past at a fixed time `r`, by re-rooting (17.N17.6), 19.N19.3 and 19.N19.5 at the root. `ae_good`: almost every sample is `Good`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S27UB

open MoT.Srf MoT.Sfc MoT.SkB MoT.Sk26 MoT.Lev MoT.S26TRA

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour}

/-- **The path from the root `r`**: seen from `r`, up to a similarity, the sample is a new coupling, whose path is the path of the increments. -/
theorem ae_seen (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) (r : ℝ) :
    ∃ (h' : Ω → PlaneField) (ξ' : Ω → Contour) (s : Ω → ℝ), Coupled γ P h' ξ' ∧
      ∀ᵐ x ∂P, Seen γ (h x) (quantumCurve γ (h x) (ξ x)) r (s x) (h' x) (quantumCurve γ (h' x) (ξ' x)) ∧
        ∀ u, lengthPair γ (h' x) (quantumCurve γ (h' x) (ξ' x)) u =
          lengthPair γ (h x) (quantumCurve γ (h x) (ξ x)) (r + u) - lengthPair γ (h x) (quantumCurve γ (h x) (ξ x)) r := by
  have := hC.prob
  obtain ⟨h', ξ', s, hC', -, hs, -, H⟩ := MoT.S17BR.n17_6_check γ hγ P h ξ hC (fun _ => r) aemeasurable_const (indepFun_const_left _ _)
  refine ⟨h', ξ', s, hC', ?_⟩
  have g0 := MoT.S17BR.n17_6_curve_check γ hγ P h ξ hC (fun _ => r) aemeasurable_const (indepFun_const_left _ _) (Eqv (γ ^ 2)) (ae_eqv hγ)
  filter_upwards [H, g0, ae_eqv_time hγ hC 1, ae_clockable hγ hC, ae_eqv_time hγ hC' 1, ae_eqv_zero hγ hC', ae_clockable hγ hC',
    ae_goodWalks hγ hC', MoT.S19BRB.n19_7_reroot γ hγ P h ξ hC (fun _ => r) aemeasurable_const (indepFun_const_left _ _) 0] with
    x h0 a0 a1 a3 b1 b2 b3 b4 hr
  set η := quantumCurve γ (h x) (ξ x)
  set η' := quantumCurve γ (h' x) (ξ' x)
  have hg : rerootField γ (h x) η r = chg γ ⊤ (fun z => (s x : ℂ)⁻¹ * z) (h' x) := congrArg Prod.fst h0
  have hc : reroot η r = dilate (s x) η' := congrArg Prod.snd h0
  refine ⟨⟨ne_of (hs x), hg, hc⟩, fun u => ?_⟩
  have hone : (retime (reroot η r) fun t => 1 * t) = reroot η r := by
    refine congrArg Contour.mk (funext fun t => ?_)
    show (reroot η r).η (1 * t) = _
    rw [one_mul]; rfl
  have a1' : ∀ᵐ t : ℝ, Eqv (γ ^ 2) (clocked volume (reroot (reroot η r) (1 * t))) := by
    filter_upwards [(measurePreserving_add_left (volume : Measure ℝ) r).quasiMeasurePreserving.ae a1] with t ht
    rw [reroot_reroot]
    rwa [one_mul] at ht ⊢
  have key : ∀ᵐ t : ℝ, ∀ i, increment γ (rerootField γ (h x) η r) (reroot η r) i 0 t = increment γ (h' x) η' i 0 t := by
    filter_upwards [a1', b1, b4, Measure.ae_ne volume (0 : ℝ)] with t c1 c2 c3 c4 i
    obtain ⟨S, h0S, htS, hG⟩ := c3
    rw [one_mul] at c2
    rw [hg]
    have h5 := increment_dilate (κ := 1) one_pos (hs x) (hone.trans hc) hG h0S htS c4 (fun u => by rw [reroot_reroot]; exact a3 _) b3
      (by rw [reroot_reroot, add_zero]; exact a0) b2 c1 c2 i
    rwa [hone] at h5
  have e : IsPair γ (rerootField γ (h x) η r) (reroot η r) = IsPair γ (h' x) η' := by
    funext z
    refine propext (and_congr_right fun _ => ⟨fun h1 => ?_, fun h1 => ?_⟩)
    · filter_upwards [h1, key] with t c1 c2 i using (c1 i).trans (c2 i)
    · filter_upwards [h1, key] with t c1 c2 i using (c1 i).trans (c2 i).symm
  have e2 : lengthPair γ (rerootField γ (h x) η r) (reroot η r) = lengthPair γ (h' x) η' := by unfold lengthPair; rw [e]
  rw [← e2]
  exact congrFun hr.2 u

end MoT.S27UB
