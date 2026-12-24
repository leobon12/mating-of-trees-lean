import MoT.Sec18N6
import MoT.Pf.S18_N5s
import MoT.Pf.S18_N5y
import MoT.Pf.S18_N6fix
import MoT.Pf.S18_N6t

/-!
# 18.N18.6: mergers and order

Assembly of the two parts of the statement: the clauses on mergers and order at the marks, the fixed times and almost
every finite family of further times, and the matching of the lengths on common tails.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real
open IGBlueprint

namespace MoT.Pf.S18_N6

open MoT.Sfc

/-- The order of the mergers at the marks, the fixed times and almost every finite family of further times: the merger
of the walks from the two first times comes no later on the first walk than the merger of the two outer walks. -/
theorem merger_order {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2) (P : Measure Ω)
    (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (z : ℕ → ℂ) (T : ℕ → ℝ) (n : ℕ) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    ∀ᵐ x ∂P, ∀ᵐ s : Fin n → ℝ,
      ∀ a ∈ markTimes (η x) z ∪ range T ∪ range s, ∀ u ∈ markTimes (η x) z ∪ range T ∪ range s,
        ∀ t ∈ markTimes (η x) z ∪ range T ∪ range s, a < u → u < t → ∀ i : Side,
          let A := walk (γ ^ 2) (η x) a i
          let B := walk (γ ^ 2) (η x) t i
          let C := walk (γ ^ 2) (η x) u i
          (A.merger C).1 ≤ (A.merger B).1 := by
  intro η
  filter_upwards [MoT.Pf.S18_N6fix.n18_6_fixed γ hγ P h ξ hC z T n] with x hx
  filter_upwards [hx] with s hs
  exact hs.2

/-- 18.N18.6 from the contacts of the common tails. -/
theorem n18_6_of {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (z : ℕ → ℂ) (T : ℕ → ℝ) (n : ℕ)
    (HT : ∀ᵐ x ∂P, ∀ᵐ s : Fin n → ℝ,
      let c := quantumCurve γ (h x) (ξ x)
      MoT.Pf.S18_N6t.TailContacts γ (h x) c (markTimes c z ∪ range T ∪ range s)) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    ∀ᵐ x ∂P, ∀ᵐ s : Fin n → ℝ, MergeGood γ (h x) (η x) (markTimes (η x) z ∪ range T ∪ range s) := by
  intro η
  have HF := MoT.Pf.S18_N6fix.n18_6_fixed γ hγ P h ξ hC z T n
  have HM : ∀ᵐ x ∂P, ∀ᵐ s : Fin n → ℝ,
      let c := quantumCurve γ (h x) (ξ x)
      MoT.Pf.S18_N6t.Merges γ c (markTimes c z ∪ range T ∪ range s) := by
    filter_upwards [HF] with x hx
    filter_upwards [hx] with s hs
    exact hs.1.merge
  filter_upwards [HF, MoT.Pf.S18_N6t.tails γ hγ P h ξ hC z T n HM HT] with x hx ht
  filter_upwards [hx, ht] with s hs hts
  exact ⟨hs.1.single, hs.1.frontier, hs.1.merge, hs.1.between, hs.1.through, hts, hs.1.low, hs.1.lowMerge⟩

/-- **18.N18.6.** -/
theorem n18_6 {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (z : ℕ → ℂ) (T : ℕ → ℝ) (n : ℕ) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    ∀ᵐ x ∂P, ∀ᵐ s : Fin n → ℝ, MergeGood γ (h x) (η x) (markTimes (η x) z ∪ range T ∪ range s) :=
  n18_6_of γ hγ P h ξ hC z T n
    (MoT.Pf.S18_N5s.tailNull γ hγ (MoT.Pf.S18_N5.gateNullChart hγ) P h ξ hC z T n)

end MoT.Pf.S18_N6
