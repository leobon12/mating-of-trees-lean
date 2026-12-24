import MoT.S34J1F

/-!
# Pieces 34.J1 and 35.S3b, part I: almost every sample is good; 34.J1

`ae_tame` collects 29.N1, 29.N3a, 29.N3b, 29.N4 and `chord_nice`. `cut_clock'` is 34.J1.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S34J1

open MoT.For MoT.Zip MoT.Sk28

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve}

/-- The contour clock and its inverse. -/
theorem clock_inv {x : HField × Curve} (h : ContourTime γ x (cTime γ x)) :
    (∀ u, cClock γ x (cTime γ x u) = u) ∧ (∀ t, cTime γ x (cClock γ x t) = t) ∧ StrictMono (cClock γ x) ∧ cClock γ x 0 = 0 := by
  have hs : Function.Surjective (cTime γ x) := fun y => by
    obtain ⟨b, hb⟩ := (h.top.eventually_ge_atTop y).exists
    obtain ⟨z, -, hz⟩ := intermediate_value_Icc (zero_le : (0 : ℝ≥0) ≤ b) h.cont.continuousOn ⟨by rw [h.zero]; exact zero_le, hb⟩
    exact ⟨z, hz⟩
  have h1 : ∀ u, cClock γ x (cTime γ x u) = u := Function.leftInverse_invFun h.mono.injective
  have h2 : ∀ t, cTime γ x (cClock γ x t) = t := Function.rightInverse_invFun hs
  exact ⟨h1, h2, fun s t hst => h.mono.lt_iff_lt.1 (by rwa [h2, h2]), by conv_lhs => rw [← h.zero, h1]⟩

theorem ae_chord (hγ : Range γ) (H : Setting γ P h c) : ∀ᵐ ω ∂P, ∃ a, Drives a (c ω) := by
  have := isProb_chord (K := ctr γ) (by linarith [(ctr_range hγ).1])
  refine HasLawOn.ae H.law (p := fun q => ∃ a, Drives a q.2) ?_
  exact Measure.quasiMeasurePreserving_snd.ae (ae_drives (ctr_range hγ).1)

/-- **Almost every sample is good.** -/
theorem ae_tame (hγ : Range γ) (H : Setting γ P h c) :
    ∀ᵐ ω ∂P, Tame γ (h ω, c ω) (cClock γ (h ω, c ω)) (cTime γ (h ω, c ω)) := by
  filter_upwards [ae_chord hγ H, (MoT.S29N1.contour_time hγ H).1, MoT.S29N3A.ae_sweeps hγ H, MoT.S29N3B.exterior_beads hγ H, MoT.S29N4.count hγ H, chord_nice hγ H] with ω h1 h2 h3 h4 h5 h6
  obtain ⟨f1, f2, f3, f4⟩ := clock_inv (Classical.epsilon_spec h2.exists)
  have hl : ∀ t, Tendsto (clockApp γ (h ω, c ω) t) (𝓝[>] 0) (𝓝 (cClock γ (h ω, c ω) t : ℝ)) := fun t =>
    (tendstoLocallyUniformlyOn_univ.2 h5).tendsto_at (mem_univ t)
  have hN : natClock γ (h ω, c ω) = cClock γ (h ω, c ω) := by
    funext t
    unfold natClock
    rw [(hl t).limUnder_eq, Real.toNNReal_coe]
  refine ⟨h1, f3, f4, f1, f2, hN, ?_, hl, fun U hU => ?_, h6⟩
  · funext u; unfold qnt; rw [hN]; exact invR_of f3 f1 u
  · by_cases ho : ∃ s, Outer (c ω) s (pt '' U)
    · obtain ⟨s, hs⟩ := ho
      obtain ⟨b, hb, -⟩ := h4.2 U hU s hs
      exact ⟨s, b, hb⟩
    · obtain ⟨e, b, hb, -⟩ := h3.2 U hU (not_exists.1 ho)
      exact ⟨e, b, hb⟩

/-- **34.J1.** -/
theorem cut_clock' : ∀ {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve} (hγ : Zip.Range γ) (H : Zip.Setting γ P h c),
    ∀ᵐ ω ∂P, ∀ u : ℝ≥0, let x := (h ω, c ω)
      let x' := Zip.cutNat γ x u
      let g := (Zip.capOf x.2).unzip (Zip.qnt γ x u)
      ((∀ t, Zip.natClock γ x (Zip.qnt γ x u + t) = u + Zip.natClock γ x' t) ∧ ∀ v, Zip.cutNat γ x' v = Zip.cutNat γ x (u + v)) ∧
      (∀ U', IsComp (IGBlueprint.H \ range (Zip.capOf x'.2).η) U' → IsComp (IGBlueprint.H \ range (Zip.capOf x.2).η) (g '' U') ∧
        Zip.closeNat γ x (g '' U') = u + Zip.closeNat γ x' U') ∧
      ∀ U, IsComp (IGBlueprint.H \ range (Zip.capOf x.2).η) U → u < Zip.closeNat γ x U →
        ∃ U', IsComp (IGBlueprint.H \ range (Zip.capOf x'.2).η) U' ∧ g '' U' = U := by
  intro γ Ω _ P h c hγ H
  filter_upwards [ae_tame hγ H] with ω hω u
  exact hω.cut u

end MoT.S34J1
