import MoT.SfcSides
import MoT.SfcLength

/-!
# 18.N18.5, helpers: from the side charts to the length of a walk, and the Fubini step

`paper/proof.tex`, "Measures tested against the other passage". Two facts which do not depend on the walks:

* a set of times of a directed curve has no length if, on one side, it has none in any shore chart of that side; countably
  many exceptional times do not matter, the length being diffuse;
* a random set which misses every specified point with probability one has mass zero for a random measure which is
  independent of it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT.Sfc

namespace MoT.Pf.S18_N5

/-- The times read by a shore chart form an open set. -/
theorem isOpen_chart_image {A : Curve} {i : Side} {F : SphereMap} {J : Set ℝ} {u : ℝ → ℝ} (h : ShoreChart A i F J u) :
    IsOpen (u '' J) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨a, b, hxab, hab⟩ := mem_nhds_iff_exists_Ioo_subset.1 (h.isOpen.mem_nhds hx)
  obtain ⟨c, hac, hcx⟩ := exists_between hxab.1
  obtain ⟨d, hxd, hdb⟩ := exists_between hxab.2
  have hcd : c ≤ d := (hcx.trans hxd).le
  have hI : Icc c d ⊆ J := fun y hy => hab ⟨hac.trans_le hy.1, hy.2.trans_lt hdb⟩
  have hc : ContinuousOn u (Icc c d) := h.cont.mono hI
  have hcJ : c ∈ J := hI ⟨le_rfl, hcd⟩
  have hdJ : d ∈ J := hI ⟨hcd, le_rfl⟩
  have hm := h.mono
  cases i
  · have hm' : StrictMonoOn u J := by simpa [Side.select] using hm
    refine mem_of_superset (Ioo_mem_nhds (hm' hcJ hx hcx) (hm' hx hdJ hxd)) ?_
    exact fun y hy => image_mono (Ioo_subset_Icc_self.trans hI) (intermediate_value_Ioo hcd hc hy)
  · have hm' : StrictAntiOn u J := by simpa [Side.select] using hm
    refine mem_of_superset (Ioo_mem_nhds (hm' hx hdJ hxd) (hm' hcJ hx hcx)) ?_
    exact fun y hy => image_mono (Ioo_subset_Icc_self.trans hI) (intermediate_value_Ioo' hcd hc hy)

/-- Countably many shore charts read all times seen from a side: a set which is null on each chart is null on `seen`. -/
theorem null_inter_seen {A : Curve} {i : Side} {ν : Measure ℝ} {E : Set ℝ}
    (H : ∀ F J u, ShoreChart A i F J u → ν (E ∩ u '' J) = 0) : ν (E ∩ seen A i) = 0 := by
  let I := {c : SphereMap × Set ℝ × (ℝ → ℝ) // ShoreChart A i c.1 c.2.1 c.2.2}
  let V : I → Set ℝ := fun c => c.1.2.2 '' c.1.2.1
  have hs : seen A i ⊆ ⋃ c, V c := by
    rintro t ⟨F, J, u, h, ht⟩
    exact mem_iUnion.2 ⟨⟨(F, J, u), h⟩, ht⟩
  obtain ⟨T, hT, hTV⟩ := TopologicalSpace.isOpen_iUnion_countable V fun c => isOpen_chart_image c.2
  have h0 : ν (⋃ c ∈ T, E ∩ V c) = 0 := (measure_biUnion_null_iff hT).2 fun c _ => H _ _ _ c.2
  refine measure_mono_null ?_ h0
  rintro t ⟨htE, ht⟩
  have := hs ht
  rw [← hTV] at this
  simp only [mem_iUnion] at this ⊢
  obtain ⟨c, hc, htc⟩ := this
  exact ⟨c, hc, htE, htc⟩

/-- The same for a length of the curve measured from the side `i`: times not seen from this side have no mass. -/
theorem null_of_charts {γ : ℝ} {h : PlaneField} {A : Curve} {i : Side} {ν : Measure ℝ}
    (hν : IsShoreLength γ h A i ν) {E : Set ℝ}
    (H : ∀ F J u, ShoreChart A i F J u → ν (E ∩ u '' J) = 0) : ν E = 0 := by
  refine measure_mono_null (t := (E ∩ seen A i) ∪ (seen A i)ᶜ) (fun t ht => ?_)
    (measure_union_null (null_inter_seen H) hν.1)
  by_cases hs : t ∈ seen A i
  · exact Or.inl ⟨ht, hs⟩
  · exact Or.inr hs

/-- What a shore length gives to a measurable set of times read by a chart is the length on the line of its preimage. -/
theorem chart_apply {γ : ℝ} {h : PlaneField} {A : Curve} {i : Side} {ν : Measure ℝ}
    (hν : IsShoreLength γ h A i ν) {F : SphereMap} {J : Set ℝ} {u : ℝ → ℝ} (hc : ShoreChart A i F J u) {E : Set ℝ}
    (hE : MeasurableSet E)
    (h0 : qLenOn γ J (chg γ hWin (localCoord F) h) (J ∩ u ⁻¹' E) = 0) : ν (E ∩ u '' J) = 0 := by
  have hJ : MeasurableSet J := hc.isOpen.measurableSet
  rw [← Measure.restrict_apply' (isOpen_chart_image hc).measurableSet, hν.2 F J u hc,
    Measure.map_apply_of_aemeasurable (hc.cont.aemeasurable hJ) hE, Measure.restrict_apply' hJ, inter_comm]
  exact h0

/-- **The reduction.** `E` has no length if it is, up to countably many times, the union of two measurable sets `E i` of
which `E i` is null for the length on the line in every shore chart of side `i`. -/
theorem null_of_sides {γ : ℝ} {h : PlaneField} {A : Curve} {ν : Measure ℝ} (hν : IsCommonLength γ h A ν)
    (hat : ∀ a, ν {a} = 0) {E C : Set ℝ} (Es : Side → Set ℝ) (hC : C.Countable)
    (hE : E ⊆ Es .left ∪ Es .right ∪ C) (hm : ∀ i, MeasurableSet (Es i))
    (H : ∀ i F J u, ShoreChart A i F J u →
      qLenOn γ J (chg γ hWin (localCoord F) h) (J ∩ u ⁻¹' Es i) = 0) : ν E = 0 := by
  have h1 : ∀ i, ν (Es i) = 0 := fun i =>
    null_of_charts (hν i) fun F J u hc => chart_apply (hν i) hc (hm i) (H i F J u hc)
  have h2 : ν C = 0 := by
    rw [← biUnion_of_singleton C]
    exact (measure_biUnion_null_iff hC).2 fun a _ => hat a
  exact measure_mono_null hE (measure_union_null (measure_union_null (h1 _) (h1 _)) h2)

/-- **The Fubini step.** A random set which misses every specified point has no mass for an independent random measure. -/
theorem ae_ae_null {α β X : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace X]
    (P : Measure α) (Q : Measure β) [SFinite P] [SFinite Q] (σ : Kernel α X) [IsSFiniteKernel σ]
    (S : Set (β × X)) (hS : MeasurableSet S) (hmiss : ∀ x : X, ∀ᵐ b ∂Q, (b, x) ∉ S) :
    ∀ᵐ a ∂P, ∀ᵐ b ∂Q, σ a (Prod.mk b ⁻¹' S) = 0 := by
  refine ae_of_all _ fun a => ?_
  have h1 : (Q.prod (σ a)) S = 0 := by
    rw [Measure.prod_apply_symm hS]
    have : ∀ x, Q ((fun b => (b, x)) ⁻¹' S) = 0 := fun x => by
      have := ae_iff.1 (hmiss x)
      simp only [not_not] at this
      exact this
    simp [this]
  exact Measure.measure_prod_null hS |>.1 h1

end MoT.Pf.S18_N5
