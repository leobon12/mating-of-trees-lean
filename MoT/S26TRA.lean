import MoT.S26TRAD
import MoT.S21BS
import MoT.Sk26Exp

/-!
# 26.Tr1, the decoder of the records

For each rational duration `Φ d` is the function of
`S21BS.n23_T8_at_check`; forwards at all scales: `right_case`; the reversed order: `rev_coupled`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S26TRA

open MoT.Sfc IGBlueprint.Lib

theorem n26_Tr1 : ∀ (γ : ℝ) (hγ : γ ∈ Ioo (√2) 2),
    ∃ Φ : ℚ → C(ℝ, ℝ × ℝ) → (ℚ × ℚ × ℚ → OnePoint ℂ), (∀ d, Measurable (Φ d)) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
        ∀ (e : Side) (c : ℝ), 0 < c → ∀ᵐ p ∂P.prod volume, let η := quantumCurve γ (h p.1) (ξ p.1)
          ∀ d : ℚ, 0 < d → ∀ Z : C(ℝ, ℝ × ℝ), (∀ t, Z t = MoT.Sk26.turnZ e c (lengthPair γ (h p.1) η) t) →
            SkB.recAt p.2 d (MoT.Sk26.turnC e c η).η = Φ d (SkB.incAt p.2 d Z) := by
  intro γ hγ'
  have hγ : γ ∈ Ioo 0 2 := ⟨(Real.sqrt_nonneg 2).trans_lt hγ'.1, hγ'.2⟩
  have hex : ∀ d : ℚ, ∃ Φ : C(ℝ, ℝ × ℝ) → (ℚ × ℚ × ℚ → OnePoint ℂ), Measurable Φ ∧ (0 < d → Decodes γ d Φ) := fun d => by
    by_cases hd : 0 < d
    · obtain ⟨Φ, h1, h2⟩ := MoT.S21BS.n23_T8_at_check γ hγ d (by exact_mod_cast hd)
      exact ⟨Φ, h1, fun _ => h2⟩
    · exact ⟨fun _ _ => OnePoint.infty, measurable_const, fun h => absurd h hd⟩
  choose Φ hΦ H using hex
  refine ⟨Φ, hΦ, ?_⟩
  intro Ω _ P h ξ hC e c hc
  have := hC.prob
  have hd : ∀ᵐ p ∂P.prod volume, ∀ d : ℚ, 0 < d → ∀ Z : C(ℝ, ℝ × ℝ),
      (∀ t, Z t = Sk26.turnZ e c (lengthPair γ (h p.1) (quantumCurve γ (h p.1) (ξ p.1))) t) →
        SkB.recAt p.2 d (Sk26.turnC e c (quantumCurve γ (h p.1) (ξ p.1))).η = Φ d (SkB.incAt p.2 d Z) := by
    rw [ae_all_iff]
    intro d
    by_cases hd : 0 < d
    swap
    · exact Eventually.of_forall fun p h => absurd h hd
    cases e
    · obtain ⟨hR, hq⟩ := rev_coupled hγ hC
      filter_upwards [right_case hγ (H d hd) hR hc, Measure.quasiMeasurePreserving_fst.ae hq,
        Measure.quasiMeasurePreserving_fst.ae (MoT.S19BRB.n19_7_moves γ hγ P h ξ hC 0 1 one_ne_zero)] with p k1 k2 k3 _ Z hZ
      have k4 := k3.2.2.2.1
      dsimp only at k1 k4
      rw [k2, k4] at k1
      have k5 := k1 Z fun t => hZ t
      have e1 : Sk26.turnC .left c (quantumCurve γ (h p.1) (ξ p.1)) =
          retime (retime (quantumCurve γ (h p.1) (ξ p.1)) fun t => -t) fun t => t / c ^ 2 := by
        refine congrArg Contour.mk (funext fun t => ?_)
        show (quantumCurve γ (h p.1) (ξ p.1)).η (-1 * t / c ^ 2) = (quantumCurve γ (h p.1) (ξ p.1)).η (-(t / c ^ 2))
        congr 1; ring
      rw [e1]; exact k5
    · filter_upwards [right_case hγ (H d hd) hC hc] with p k1 _ Z hZ
      have k5 := k1 Z fun t => hZ t
      have e1 : Sk26.turnC .right c (quantumCurve γ (h p.1) (ξ p.1)) = retime (quantumCurve γ (h p.1) (ξ p.1)) fun t => t / c ^ 2 := by
        refine congrArg Contour.mk (funext fun t => ?_)
        show (quantumCurve γ (h p.1) (ξ p.1)).η (1 * t / c ^ 2) = (quantumCurve γ (h p.1) (ξ p.1)).η (t / c ^ 2)
        rw [one_mul]
      rw [e1]; exact k5
  exact hd

end MoT.S26TRA
