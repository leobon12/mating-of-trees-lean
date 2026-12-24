import MoT.Sk27Join
import MoT.S27O3N

/-!
# Proposition 27.3 for the actual sample, and Theorem 27.6 in full
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Full

open MoT.Sfc MoT.Lev MoT.For

variable {γ : ℝ}

/-- **Proposition 27.3 for the actual sample.** With one normalization `κ` of the clock, a function of `γ`: the forests with the paths `Z^s(T_v)` and the
actual disks of the gaps are independent forested lines, and they are the only pair which is welded into the half with its chord. -/
theorem prop27_3 (hγ : γ ∈ Ioo (√2) 2) : ∃ κ : ℝ≥0, 0 < κ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (σ : ℝ) (ℓ : ℝ≥0 → Ω → ℝ≥0),
      Sk26.Sample γ σ P h ξ ℓ →
        HasLawOn P (fun x => Sk27.halfPair γ κ (h x) (quantumCurve γ (h x) (ξ x)) (path ℓ x)) ((forestLaw γ .left).prod (forestLaw γ .right)) ∧
        ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
          let F := Sk27.halfForest γ (h x) η (Sk27.slow κ (path ℓ x))
          ∀ r, IsHalf γ (h x) η 0 .right r → IsWelded γ (outwards (Sk25.chorded r)) F ∧
            ∀ F', IsWelded γ (outwards (Sk25.chorded r)) F' → F' = F := by
  obtain ⟨κ, hκ, hl⟩ := MoT.S27CD.n27_C4 hγ
  exact ⟨κ, hκ, fun P h ξ σ ℓ hS => ⟨hl P h ξ σ ℓ hS, Sk27.sample_welded hγ hS hκ (hl P h ξ σ ℓ hS)⟩⟩

/-- **Theorem 27.6, both sentences.** Gluing at equal times gives the wedge with its chord; the two surfaces are independent and have one common law `Λ`;
the two surfaces determine the wedge and the directed chord. -/
theorem thm27_6 (hγ : γ ∈ Ioo (√2) 2) :
    let S := fun r => (lineSurf (forestsOf γ (outwards r) .left), lineSurf (forestsOf γ (outwards r) .right))
    let Λ := (forestLaw γ .right).map lineSurf
    (∀ᵐ r ∂critWedge γ, IsWelded γ (outwards r) (forestsOf γ (outwards r))) ∧ HasLawOn (critWedge γ) S (Λ.prod Λ) ∧
      Recovers (critWedge γ) S (beads γ) := by
  obtain ⟨h1, h2, -⟩ := Sk27.join27_3 γ hγ
  obtain ⟨m1, m2, e⟩ := S27O3.lemma27_5 γ hγ
  refine ⟨h1.mono fun r ⟨F, hF, hu⟩ => ?_, ?_, Sk27.join27_6 γ hγ⟩
  · rw [forestsOf_eq hF hu]; exact hF
  · have hm : Measurable fun q : Forest γ .left × Forest γ .right => (lineSurf q.1, lineSurf q.2) :=
      (measurable_lineSurf.comp measurable_fst).prodMk (measurable_lineSurf.comp measurable_snd)
    refine ⟨hm.comp_aemeasurable h2.1, ?_⟩
    have := AEMeasurable.map_map_of_aemeasurable hm.aemeasurable h2.1
    rw [h2.2] at this
    refine this.symm.trans ?_
    rw [show (fun q : Forest γ .left × Forest γ .right => (lineSurf q.1, lineSurf q.2)) = Prod.map lineSurf lineSurf from rfl,
      ← Measure.map_prod_map _ _ measurable_lineSurf measurable_lineSurf, e]

end MoT.Full
