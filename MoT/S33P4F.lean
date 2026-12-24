import MoT.S29N4

/-!
# Piece 33.P4, part F: the clock, the list of a side, the two records of a side

`clock_iff`: quantum natural time is a homeomorphic clock (29.N1, 29.N4). `net_eq`: the process of the chord is the process of the records.
`side_facts`: `SideShape` and `GoodExt` for the exterior and the forest of the chord (28.1 with 33.P1b, 33.P3c).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S33P4

open MoT.For MoT.Zip MoT.Sk33 MoT.Sk28

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve}

/-! ## The clock -/

/-- Almost surely the clock is the contour time, and `t(u)` is its inverse. -/
theorem clock_iff (hγ : Range γ) (H : Setting γ P h c) :
    ∀ᵐ ω ∂P, natClock γ (h ω, c ω) = cClock γ (h ω, c ω) ∧ ∀ s u, natClock γ (h ω, c ω) s ≤ u ↔ s ≤ qnt γ (h ω, c ω) u := by
  filter_upwards [MoT.S29N4.count hγ H, (MoT.S29N1.contour_time hγ H).1] with ω h1 h2
  have hN : natClock γ (h ω, c ω) = cClock γ (h ω, c ω) := by
    funext t
    have : Tendsto (clockApp γ (h ω, c ω) t) (𝓝[>] 0) (𝓝 (cClock γ (h ω, c ω) t : ℝ)) :=
      (tendstoLocallyUniformlyOn_univ.2 h1).tendsto_at (mem_univ t)
    unfold natClock
    rw [this.limUnder_eq, Real.toNNReal_coe]
  have hT : ContourTime γ (h ω, c ω) (cTime γ (h ω, c ω)) := Classical.epsilon_spec h2.exists
  have hsur : Function.Surjective (cTime γ (h ω, c ω)) := fun y => by
    obtain ⟨b, hb⟩ := (hT.top.eventually_ge_atTop y).exists
    obtain ⟨z, -, hz⟩ := intermediate_value_Icc (zero_le : (0 : ℝ≥0) ≤ b) hT.cont.continuousOn ⟨by rw [hT.zero]; exact zero_le, hb⟩
    exact ⟨z, hz⟩
  have k1 : ∀ u, cClock γ (h ω, c ω) (cTime γ (h ω, c ω) u) = u := Function.leftInverse_invFun hT.mono.injective
  have k2 : ∀ t, cTime γ (h ω, c ω) (cClock γ (h ω, c ω) t) = t := Function.rightInverse_invFun hsur
  have k3 : ∀ s u, cClock γ (h ω, c ω) s ≤ u ↔ s ≤ cTime γ (h ω, c ω) u := fun s u => by
    rw [← hT.mono.le_iff_le, k2]
  refine ⟨hN, fun s u => ?_⟩
  have hq : qnt γ (h ω, c ω) u = cTime γ (h ω, c ω) u := by
    have hs : {t | u < natClock γ (h ω, c ω) t} = Ioi (cTime γ (h ω, c ω) u) := by
      ext t; rw [hN]; exact not_le.symm.trans ((not_congr (k3 t u)).trans not_le)
    rw [qnt_def, hs]; exact csInf_Ioi
  rw [hN, hq]; exact k3 s u

/-! ## The two records of a side -/

/-- For every list of the exterior beads: `SideShape` and `GoodExt`. -/
theorem side_facts (hγ : Range γ) (H : Setting γ P h c) (e : Side) :
    ∀ᵐ ω ∂P, ∀ r, plainBeads γ r = exterior γ e (one (h ω, c ω)) → SideShape γ e r (forestOf γ (h ω, c ω) e) ∧ GoodExt γ e r := by
  have h1 := (thm31_1_sides hγ H).1
  have hG := MoT.S33P1.good_ext_aux hγ e
  have : IsProbabilityMeasure (wedge γ (γ ^ 2 - 2)) := hG.1
  have h2 : HasLawOn P (fun ω => (exterior γ e (one (h ω, c ω)), forestOf γ (h ω, c ω) e)) ((wedge γ (γ ^ 2 - 2)).prod (forestLaw γ e)) := by
    cases e
    · exact HasLawOn.trans' h1 ⟨measurable_fst.aemeasurable, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
    · exact HasLawOn.trans' h1 ⟨measurable_snd.aemeasurable, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩
  filter_upwards [HasLawOn.ae h2 ((MoT.S33P3C.side_shape hγ e _ hG).and (Measure.quasiMeasurePreserving_fst.ae hG.2))] with ω hω r hr
  exact ⟨hω.1 r hr, hω.2 r hr⟩

end MoT.S33P4
