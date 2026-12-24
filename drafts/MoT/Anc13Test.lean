import MoT.Anc_11_6
import MoT.Anc_13_1
import MoT.Anc_13_3

/-!
# Tests of the anchors of Sections 11 and 13: they fit together

No `sorry` of its own. The first theorem uses the statement of 13.1 as a hypothesis, to compare statements.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Anc

/-- The gauge "length" read from the whole field is the bank length of `SrfMeas`. -/
theorem size_len_univ (γ : ℝ) (s : Side) (h : HField) (a : ℝ) :
    (Gauge.len s).size γ univ h a = bankLen γ h s (Ioc 0 a) := by
  have hm : Measurable fun x : ℝ => s.sign * x := measurable_const_mul _
  have h1 : {x : ℝ | x ≠ 0 ∧ (x : ℂ) ∈ (univ : Set ℂ)} = {0}ᶜ := by ext x; simp
  show qLenOn γ {x : ℝ | x ≠ 0 ∧ (x : ℂ) ∈ (univ : Set ℂ)} h _ = _
  rw [h1]
  unfold bankLen qLen
  rw [Measure.restrict_apply measurableSet_Ioc, inter_eq_left.2 fun x hx => hx.1,
    Measure.map_apply hm measurableSet_Ioc]
  rfl

/-- The scale is the place where the gauge is attained; the default value is used only if there is none. -/
theorem scaleOf_ofReal {m : ℝ} (hm : 0 < m) : scaleOf ENNReal.ofReal ⊤ (ENNReal.ofReal m) = m := by
  have h : {a : ℝ | 0 < a ∧ ENNReal.ofReal a < ⊤ ∧ ENNReal.ofReal a = ENNReal.ofReal m} = {m} := by
    ext a
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨h1, -, h2⟩
      exact (ENNReal.ofReal_eq_ofReal_iff h1.le hm.le).1 h2
    · rintro rfl
      exact ⟨hm, ENNReal.ofReal_lt_top, rfl⟩
  unfold scaleOf
  rw [h]; simp

theorem scaleOf_default (r : ℝ≥0∞) {m : ℝ≥0∞} (hm : m ≠ 0) : scaleOf (fun _ => 0) r m = 1 := by
  unfold scaleOf
  rw [ite_eq_right]
  rintro ⟨a, -, -, h⟩
  exact hm h.symm

/-- A chain with one bead is not thin. -/
theorem not_thinChain_single (γ : ℝ) (h : HField) : ¬ ThinChain γ (RawChain.single h) := by
  intro H
  refine H.infinite ((finite_singleton 0).subset fun i hi => ?_)
  by_contra hne
  have h0 : ¬ i = 0 := hne
  simp [RawChain.single, h0] at hi

/-- For `w ≥ k/2` the wedge itself represents `P_w`. -/
theorem represents_thick {γ w : ℝ} (h : auxLaw γ w = wedge γ w) : Represents γ w (rawWedge γ w) :=
  ⟨(measurable_plainBeads γ).aemeasurable, h.symm⟩

/-- 13.3 with this representation speaks about the cut wedge of DMS 1.2 and of 11.6. -/
theorem cutAux_rawWedge (γ a b : ℝ) : cutAux γ a b (rawWedge γ (a + b)) = cutWedge γ a b := rfl

/-- 13.1 contains 11.6. -/
theorem firstCut_of_13_1 {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w) :
    (HasLawOn (cutWedge γ w 2) (fun r => (sector γ 0 r, sector γ 1 r))
        ((wedge γ w).prod (wedge γ 2)) ∧ CutMatches γ (cutWedge γ w 2)) ∧
    HasLawOn (cutWedge γ 2 w) (fun r => (sector γ 0 r, sector γ 1 r))
        ((wedge γ 2).prod (wedge γ w)) ∧ CutMatches γ (cutWedge γ 2 w) := by
  obtain ⟨h1, -, h3, -⟩ := anc_13_1 hγ
  have h2 : γ ^ 2 / 2 ≤ 2 := by nlinarith [hγ.1, hγ.2]
  have h0 : 0 < w := lt_of_le_of_lt (by positivity) hw
  have h := h3 w h0
  rw [h1 w hw.le, h1 2 h2] at h
  exact ⟨h.2, h.1⟩

/-- 13.3 contains the last clause of 13.1 (cut of the wedge of weight two). -/
theorem secondSplit_of_13_3 {γ u : ℝ} (hγ : γ ∈ Ioo 0 2) (hu : u ∈ Ioo (0 : ℝ) 2) :
    HasLawOn (cutWedge γ u (2 - u)) (fun r => (sector γ 0 r, sector γ 1 r))
      ((auxLaw γ u).prod (auxLaw γ (2 - u))) := by
  have h2 : γ ^ 2 / 2 ≤ u + (2 - u) := by nlinarith [hγ.1, hγ.2]
  exact (anc_13_3 hγ hu.1 (sub_pos.2 hu.2)
    (represents_thick ((anc_13_1 hγ).1 _ h2))).1

end MoT.Anc
