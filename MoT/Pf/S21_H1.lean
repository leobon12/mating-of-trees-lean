import MoT.Pf.S21_H1b
import MoT.JNHC
import MoT.SkBJoinBase

/-!
# 21.H1: two times of one cut which are related in the tree are in one block

On one event of probability one: 18.1 and 20.1 at the marks, the charts of the halves (19.1) and the blocks (19.N19.3) at the
listed and the rational cuts, and the property of a fixed time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S21_H1

open MoT MoT.Sfc MoT.Sec21H

/-- **21.H1**, with the common landing point in a chart of any given family. -/
theorem h21_1_in (γ : ℝ) (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (T : ℕ → ℝ) :
    ∀ᵐ x ∂P, ∀ a ∈ range T ∪ range ((↑) : ℚ → ℝ), ∀ (e : Side),
      let η := quantumCurve γ (h x) (ξ x)
      let Z := lengthPair γ (h x) η
      ∀ (Q : Region → SphereMap → Prop),
      (∀ U, IsComp (onSphere (win (halfImage η a e))) U → ∃ f b, Q U f ∧ BlockChart (outward η a e) U f b) →
      ∀ (i : Side) (u v : ℝ), 0 ≤ u → 0 ≤ v →
        (a + e.sign * u, a + e.sign * v) ∈ treeRel (fun t => coord i (Z t)) → halfSameIn η a e Q u v := by
  obtain ⟨σ, r, hσ, -, H⟩ := thm19_3 γ hγ
  have hBM := (H P h ξ hC).1
  obtain ⟨T', hT'⟩ : ∃ T' : ℕ → ℝ, range T' = range T ∪ range ((↑) : ℚ → ℝ) := by
    refine ⟨Sum.elim T ((↑) : ℚ → ℝ) ∘ (Denumerable.eqv (ℕ ⊕ ℚ)).symm, ?_⟩
    rw [(Denumerable.eqv (ℕ ⊕ ℚ)).symm.surjective.range_comp, Sum.elim_range]
  have : NeZero (volume : Measure (Fin 0 → ℝ)) := ⟨by
    rw [volume_pi, Measure.pi_of_empty]
    exact Measure.dirac_ne_zero⟩
  filter_upwards [MoT.Pf.S21_F0.classes_scalar hσ hBM, (MoT.SkB.lemma18_1 γ hγ P h ξ hC (TopologicalSpace.denseSeq ℂ) T' 0).1,
    MoT.JNH.thm20_1 γ hγ P h ξ hC (TopologicalSpace.denseSeq ℂ) (TopologicalSpace.denseRange_denseSeq ℂ),
    ae_all_iff.2 fun n => MoT.JNH.n19_3_blocks γ hγ P h ξ hC (T' n),
    ae_all_iff.2 fun n => ae_below_fixed hσ hBM (T' n), MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC]
    with x hF h18 h20 hbl hfix hq a ha e
  intro η Z Q hch i u v hu hv hr
  rw [← hT'] at ha
  obtain ⟨n, rfl⟩ := ha
  obtain ⟨s, hs⟩ := h18.exists
  obtain ⟨h3, -, hloc, -, -, -⟩ := hF i
  have hcore : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → T' n + e.sign * u < T' n + e.sign * v →
      (T' n + e.sign * u, T' n + e.sign * v) ∈ treeRel (fun t => coord i (Z t)) → halfSameIn η (T' n) e Q u v := by
    intro u v hu hv hlt hr
    have hu' : e.sign * (T' n + e.sign * u - T' n) = u := by rw [add_sub_cancel_left, sign_mul_sign]
    have hv' : e.sign * (T' n + e.sign * v - T' n) = v := by rw [add_sub_cancel_left, sign_mul_sign]
    have := core (z := fun j t => coord j (Z t)) (mk := TopologicalSpace.denseSeq ℂ) (a := T' n) hs
      (subset_union_left.trans subset_union_left) h20.1 h20.2 hq.2.1 hq.2.2.1
      (fun j => (hF j).2.2.2.1) i h3 hloc (hF i).2.2.2.2.1
      (Or.inl (Or.inr (mem_range_self n))) e (hfix n i) (Q := Q) hch
      (fun U hU s₁ s₂ h1 h1U h2 h2U => ((hbl n e).1 U hU).2.1 s₁ ⟨h1, h1U⟩ s₂ ⟨h2, h2U⟩)
      (hbl n e).2.2.2 hlt (hu'.symm ▸ hu) (hv'.symm ▸ hv) hr
    rwa [hu', hv'] at this
  rcases lt_trichotomy (T' n + e.sign * u) (T' n + e.sign * v) with hlt | heq | hgt
  · exact hcore u v hu hv hlt hr
  · left
    have := congrArg (fun t => e.sign * (t - T' n)) heq
    simpa only [add_sub_cancel_left, sign_mul_sign] using this
  · exact halfSameIn_comm (hcore v u hv hu hgt (treeRel_symm hr))

theorem h21_1 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (T : ℕ → ℝ) :
    ∀ᵐ x ∂P, ∀ a ∈ range T ∪ range ((↑) : ℚ → ℝ), ∀ (e : Side),
      let η := quantumCurve γ (h x) (ξ x)
      let Z := lengthPair γ (h x) η
      ∀ (i : Side) (u v : ℝ), 0 ≤ u → 0 ≤ v →
        (a + e.sign * u, a + e.sign * v) ∈ treeRel (fun t => coord i (Z t)) → halfSame η a e u v := by
  obtain ⟨T', hT'⟩ : ∃ T' : ℕ → ℝ, range T' = range T ∪ range ((↑) : ℚ → ℝ) := by
    refine ⟨Sum.elim T ((↑) : ℚ → ℝ) ∘ (Denumerable.eqv (ℕ ⊕ ℚ)).symm, ?_⟩
    rw [(Denumerable.eqv (ℕ ⊕ ℚ)).symm.surjective.range_comp, Sum.elim_range]
  have hchart : ∀ᵐ x ∂P, ∀ n, ∀ e : Side, ∀ U,
      IsComp (onSphere (win (halfImage (quantumCurve γ (h x) (ξ x)) (T' n) e))) U →
      ∃ f b, BlockChart (outward (quantumCurve γ (h x) (ξ x)) (T' n) e) U f b := by
    refine ae_all_iff.2 fun n => ?_
    obtain ⟨c, -, hc, -⟩ := MoT.SkB.prop19_1 γ hγ P h ξ hC (T' n)
    filter_upwards [hc] with x hx e U hU
    obtain ⟨V, h1, h2⟩ := hx e
    obtain ⟨j, ⟨hj, rfl⟩, -⟩ := h2 U hU
    obtain ⟨⟨l, p⟩, hp⟩ := Option.isSome_iff_exists.1 hj
    obtain ⟨-, -, f, y, y', hf, -, hb1, hb2, hb3, hb4⟩ := h1 j l p hp
    exact ⟨f, p.2 0, ⟨y, y', hf⟩, hb1, hb2, hb3, hb4⟩
  filter_upwards [h21_1_in γ hγ P h ξ hC T, hchart] with x hx hch a ha e
  intro η Z i u v hu hv hr
  obtain ⟨n, rfl⟩ : ∃ n, T' n = a := by rwa [← hT'] at ha
  rcases hx (T' n) ha e (fun _ _ => True)
    (fun U hU => let ⟨f, b, h1⟩ := hch n e U hU; ⟨f, b, trivial, h1⟩) i u v hu hv hr with h1 | ⟨V, f, b, -, h1⟩
  · exact Or.inl h1
  · exact Or.inr ⟨V, f, b, h1⟩

end MoT.Pf.S21_H1
