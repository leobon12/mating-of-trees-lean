import MoT.SfcCone
import MoT.Pf.S18_N5a

/-!
# 18.N18.5, the reduction to the contacts seen from one side

`SideNull γ h A E` says what remains to be shown about a contact set `E` of the walk `A`: up to countably many times it is
the union of a set seen from the left and a set seen from the right, and each of them has no quantum length in the charts of
its side. `n18_5_of` derives the three clauses of N18.5 from this and from the existence of the lengths (N18.4).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT.Sfc

namespace MoT.Pf.S18_N5

/-- Countably many shore charts of the side `i` which read every time of `A` seen from that side. They depend on the curve
only, not on a field. -/
structure ReadCharts (A : Curve) (i : Side) (T : Set (SphereMap × Set ℝ × (ℝ → ℝ))) : Prop where
  countable : T.Countable
  chart : ∀ c ∈ T, ShoreChart A i c.1 c.2.1 c.2.2
  covers : seen A i ⊆ ⋃ c ∈ T, c.2.2 '' c.2.1

lemma exists_readCharts (A : Curve) (i : Side) : ∃ T, ReadCharts A i T := by
  let I := {c : SphereMap × Set ℝ × (ℝ → ℝ) // ShoreChart A i c.1 c.2.1 c.2.2}
  let V : I → Set ℝ := fun c => c.1.2.2 '' c.1.2.1
  obtain ⟨T, hT, hTV⟩ := TopologicalSpace.isOpen_iUnion_countable V fun c => isOpen_chart_image c.2
  refine ⟨Subtype.val '' T, hT.image _, ?_, ?_⟩
  · rintro _ ⟨c, -, rfl⟩; exact c.2
  · rintro t ⟨F, J, u, h, ht⟩
    have : t ∈ ⋃ c, V c := mem_iUnion.2 ⟨⟨(F, J, u), h⟩, ht⟩
    rw [← hTV] at this
    simp only [mem_iUnion] at this ⊢
    obtain ⟨c, hc, htc⟩ := this
    exact ⟨c.1, mem_image_of_mem _ hc, htc⟩

/-- The contact set `E` of `A` has no length in countably many side charts which read all of each side, up to countably
many times. -/
def SideNull (γ : ℝ) (h : PlaneField) (A : Curve) (E : Set ℝ) : Prop :=
  ∃ (Es : Side → Set ℝ) (C : Set ℝ), C.Countable ∧ E ⊆ Es .left ∪ Es .right ∪ C ∧ (∀ i, MeasurableSet (Es i)) ∧
    ∀ i, ∃ T, ReadCharts A i T ∧
      ∀ c ∈ T, qLenOn γ c.2.1 (chg γ hWin (localCoord c.1) h) (c.2.1 ∩ c.2.2 ⁻¹' Es i) = 0

lemma SideNull.null {γ : ℝ} {h : PlaneField} {A : Curve} {E : Set ℝ} {ν : Measure ℝ} (hE : SideNull γ h A E)
    (hν : IsCommonLength γ h A ν) (hat : ∀ a, ν {a} = 0) : ν E = 0 := by
  obtain ⟨Es, C, hC, hsub, hm, H⟩ := hE
  have h1 : ∀ i, ν (Es i) = 0 := fun i => by
    obtain ⟨T, hT, H0⟩ := H i
    have h0 : ν (⋃ c ∈ T, Es i ∩ c.2.2 '' c.2.1) = 0 :=
      (measure_biUnion_null_iff hT.countable).2 fun c hc => chart_apply (hν i) (hT.chart c hc) (hm i) (H0 c hc)
    refine measure_mono_null (t := (⋃ c ∈ T, Es i ∩ c.2.2 '' c.2.1) ∪ (seen A i)ᶜ) (fun t ht => ?_)
      (measure_union_null h0 (hν i).1)
    by_cases hs : t ∈ seen A i
    · left
      have := hT.covers hs
      simp only [mem_iUnion] at this ⊢
      obtain ⟨c, hc, htc⟩ := this
      exact ⟨c, hc, ht, htc⟩
    · exact Or.inr hs
  have h2 : ν C = 0 := by
    rw [← biUnion_of_singleton C]
    exact (measure_biUnion_null_iff hC).2 fun a _ => hat a
  exact measure_mono_null hsub (measure_union_null (measure_union_null (h1 _) (h1 _)) h2)

/-- For a fixed curve it is enough that in each single chart the contacts have no length for almost every field: the chart may
be fixed before the field, and no statement for all charts at once is used. -/
lemma SideNull.ae_of_charts {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {γ : ℝ} {h : Ω → PlaneField} {A : Curve}
    {E : Set ℝ} (Es : Side → Set ℝ) (C : Set ℝ) (hC : C.Countable) (hE : E ⊆ Es .left ∪ Es .right ∪ C)
    (hm : ∀ i, MeasurableSet (Es i))
    (H : ∀ i F J u, ShoreChart A i F J u →
      ∀ᵐ x ∂Q, qLenOn γ J (chg γ hWin (localCoord F) (h x)) (J ∩ u ⁻¹' Es i) = 0) :
    ∀ᵐ x ∂Q, SideNull γ (h x) A E := by
  choose T hT using fun i => exists_readCharts A i
  have key : ∀ i, ∀ᵐ x ∂Q, ∀ c ∈ T i,
      qLenOn γ c.2.1 (chg γ hWin (localCoord c.1) (h x)) (c.2.1 ∩ c.2.2 ⁻¹' Es i) = 0 := fun i =>
    (ae_ball_iff (hT i).countable).2 fun c hc => H i _ _ _ ((hT i).chart c hc)
  filter_upwards [key .left, key .right] with x hl hr
  refine ⟨Es, C, hC, hE, hm, fun i => ⟨T i, hT i, ?_⟩⟩
  cases i
  · exact hl
  · exact hr

/-- A property of the listed times and of almost every time holds at the listed times and at almost every finite tuple. -/
lemma ae_times {n : ℕ} {S : Set ℝ} {p : ℝ → Prop} (h0 : ∀ t ∈ S, p t) (h1 : ∀ᵐ t : ℝ, p t) :
    ∀ᵐ s : Fin n → ℝ, ∀ t ∈ S ∪ range s, p t := by
  have h2 : ∀ i : Fin n, ∀ᵐ s : Fin n → ℝ, p (s i) := fun i =>
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => (volume : Measure ℝ)) i).ae h1
  filter_upwards [ae_all_iff.2 h2] with s hs t ht
  rcases ht with ht | ⟨i, rfl⟩
  · exact h0 t ht
  · exact hs i

/-- The three clauses of N18.5 from the lengths and from the contacts seen from one side. -/
theorem n18_5_of {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (z : ℕ → ℂ) (n : ℕ)
    (HL : ∀ᵐ x ∂P, ∀ᵐ s : Fin n → ℝ,
      let c := quantumCurve γ (h x) (ξ x)
      ∀ t ∈ markTimes c z ∪ range s, ∀ i, let A := walk (γ ^ 2) c t i
        IsCommonLength γ (h x) A (wallLen γ (h x) A) ∧ (∀ a, wallLen γ (h x) A {a} = 0) ∧
          wallLen γ (h x) A {a ∈ unitInterval | A.run a ∈ A.multiple} = 0)
    (HO : ∀ᵐ x ∂P, ∀ᵐ s : Fin n → ℝ,
      let c := quantumCurve γ (h x) (ξ x)
      let S := markTimes c z ∪ range s
      ∀ u ∈ S, ∀ t ∈ S, ∀ i, let A := walk (γ ^ 2) c u i; let B := walk (γ ^ 2) c t i.opp
        SideNull γ (h x) A {a ∈ Ioo 0 1 | A.run a ∈ B.trace})
    (HS : ∀ᵐ x ∂P, ∀ᵐ s : Fin n → ℝ,
      let c := quantumCurve γ (h x) (ξ x)
      let S := markTimes c z ∪ range s
      ∀ u ∈ S, ∀ t ∈ S, u ≠ t → ∀ i, let A := walk (γ ^ 2) c u i; let B := walk (γ ^ 2) c t i
        SideNull γ (h x) A {a ∈ Ioo 0 (A.merger B).1 | A.run a ∈ B.trace}) :
    ∀ᵐ x ∂P, ∀ᵐ s : Fin n → ℝ,
      let c := quantumCurve γ (h x) (ξ x)
      let S := markTimes c z ∪ range s
      (∀ t ∈ S, ∀ i, let A := walk (γ ^ 2) c t i
        wallLen γ (h x) A {a ∈ unitInterval | A.run a ∈ A.multiple} = 0) ∧
      (∀ u ∈ S, ∀ t ∈ S, ∀ i, let A := walk (γ ^ 2) c u i; let B := walk (γ ^ 2) c t i.opp
        wallLen γ (h x) A {a ∈ Ioo 0 1 | A.run a ∈ B.trace} = 0) ∧
      (∀ u ∈ S, ∀ t ∈ S, u ≠ t → ∀ i, let A := walk (γ ^ 2) c u i; let B := walk (γ ^ 2) c t i
        wallLen γ (h x) A {a ∈ Ioo 0 (A.merger B).1 | A.run a ∈ B.trace} = 0) := by
  filter_upwards [HL, HO, HS] with x hL hO hS
  filter_upwards [hL, hO, hS] with s sL sO sS
  refine ⟨fun t ht i => (sL t ht i).2.2, fun u hu t ht i => ?_, fun u hu t ht hne i => ?_⟩
  · exact (sO u hu t ht i).null (sL u hu i).1 (sL u hu i).2.1
  · exact (sS u hu t ht hne i).null (sL u hu i).1 (sL u hu i).2.1

end MoT.Pf.S18_N5
