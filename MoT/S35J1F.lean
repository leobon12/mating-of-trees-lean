import MoT.ZipCode

/-!
# 35.J1, part F: random codes

The σ-algebra of `Zip.SideCode` is the one of the pair (path, list). So measurability, equality of laws and independence of random codes
are read on these pairs. No injectivity of the pair is needed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S35J1

variable {γ : ℝ}

/-! ## Random codes -/

section Codes
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- A random code is a.e. measurable if its path and its list are. -/
theorem aemeasurable_code {f : Ω → Zip.SideCode γ} (hf : AEMeasurable (fun ω => ((f ω).path, (f ω).list)) P) : AEMeasurable f P := by
  obtain ⟨g, hg, he⟩ := hf
  obtain ⟨t, ht, htm, ht0⟩ := exists_measurable_superset_of_null (ae_iff.1 he)
  let s₀ : Zip.SideCode γ := ⟨0, fun _ => default⟩
  refine ⟨fun ω => if ω ∈ t then s₀ else f ω, measurable_comap_iff.2 ?_, ?_⟩
  · have h1 : ((fun s : Zip.SideCode γ => (s.path, s.list)) ∘ fun ω => if ω ∈ t then s₀ else f ω) =
        fun ω => if ω ∈ t then (s₀.path, s₀.list) else g ω := by
      funext ω
      by_cases h : ω ∈ t
      · simp only [Function.comp_apply, ite_eq_left h]
      · have h2 : ((f ω).path, (f ω).list) = g ω := by
          by_contra h3; exact h (ht h3)
        simp only [Function.comp_apply, ite_eq_right h, h2]
    rw [h1]
    exact Measurable.ite htm measurable_const hg
  · filter_upwards [compl_mem_ae_iff.2 ht0] with ω hω
    exact (ite_eq_right hω).symm

theorem ident_code {f f' : Ω → Zip.SideCode γ}
    (h : IdentDistrib (fun ω => ((f ω).path, (f ω).list)) (fun ω => ((f' ω).path, (f' ω).list)) P P) : IdentDistrib f f' P P := by
  have h1 := aemeasurable_code h.aemeasurable_fst
  have h2 := aemeasurable_code h.aemeasurable_snd
  refine ⟨h1, h2, ?_⟩
  ext A hA
  rw [Measure.map_apply_of_aemeasurable h1 hA, Measure.map_apply_of_aemeasurable h2 hA]
  obtain ⟨B, hB, rfl⟩ := hA
  exact h.measure_mem_eq hB

theorem indep_code {f f' : Ω → Zip.SideCode γ}
    (h : IndepFun (fun ω => ((f ω).path, (f ω).list)) (fun ω => ((f' ω).path, (f' ω).list)) P) : IndepFun f f' P := by
  rw [IndepFun_iff] at h ⊢
  rintro _ _ ⟨_, ⟨B, hB, rfl⟩, rfl⟩ ⟨_, ⟨B', hB', rfl⟩, rfl⟩
  exact h _ _ ⟨B, hB, rfl⟩ ⟨B', hB', rfl⟩

end Codes

/-- The code from its two sides. -/
def pairCode (s : Zip.SideCode γ × Zip.SideCode γ) : Zip.Code γ
  | .left => s.1
  | .right => s.2

theorem measurable_pairCode : Measurable (pairCode (γ := γ)) :=
  measurable_pi_iff.2 fun e => by
    cases e
    · exact measurable_fst
    · exact measurable_snd

end MoT.S35J1
