import MoT.Sk24tDef
import MoT.S33P1Def
import MoT.S13P1A
import MoT.S04L6B

/-!
# 24.N13, part B: the lengths of the tagged field off the tag

`E0 = ℝ ∖ {0, e}`: here the mean of the tagged field is continuous, and `edgeLen γ E0` has the rule of additions. A length `qLen` which is not zero is a
limit, so on `E0` it is `edgeLen γ E0` (`qLen_off`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal

namespace MoT.S24N13

open MoT.Anc MoT.S03A2 MoT.S03A1B MoT.S03F3 MoT.S03S2 MoT.Sk24t

variable {γ : ℝ}

/-- The real line without the opening mark and the tag. -/
def E0 : Set ℝ := {0, Real.exp 1}ᶜ

theorem open_E0 : IsOpen E0 := (Set.toFinite _).isClosed.isOpen_compl

theorem E0_sub : E0 ⊆ {0}ᶜ := fun _ hx h => hx (Or.inl h)

/-- A length which is not zero is, off the tag, the length on `E0`. -/
theorem qLen_lim {h : HField} (h0 : qLen γ h ≠ 0) : Vg E0 (edgeSeq γ h) ((qLen γ h).restrict E0) := by
  have h1 : Vg {0}ᶜ (lenSeq γ h) (qLen γ h) := S13P1.limit_of_ne fun _ => h0
  rw [edgeSeq_half]
  exact h1.restrict open_E0 E0_sub

theorem qLen_off {h : HField} (h0 : qLen γ h ≠ 0) {B : Set ℝ} (hB : B ⊆ E0) : qLen γ h B = edgeLen γ E0 h B := by
  have h1 := qLen_lim h0
  rw [Vg.unique open_E0 (edgeLen_spec h1) h1, Measure.restrict_eq_self _ hB]

/-- An added constant multiplies the length. -/
theorem edge_shift {h : HField} {ν : Measure ℝ} (H : Vg E0 (edgeSeq γ h) ν) (c : ℝ) :
    edgeLen γ E0 (shift h c) = ENNReal.ofReal (Real.exp (γ / 2 * c)) • edgeLen γ E0 h := by
  have h1 : Vg E0 (edgeSeq γ h) (edgeLen γ E0 h) := edgeLen_spec H
  have h2 : Vg E0 (edgeSeq γ (shift h c)) (ENNReal.ofReal (Real.exp (γ / 2 * c)) • edgeLen γ E0 h) := by
    rw [edgeSeq_half] at h1 ⊢
    exact S10.limit_shift h1 c
  exact Vg.unique open_E0 (edgeLen_spec h2) h2

theorem shift_shift (h : HField) (a b : ℝ) : shift (shift h a) b = shift h (a + b) := by
  ext φ; rw [S03F1.shift_eval, S03F1.shift_eval, S03F1.shift_eval]; ring

theorem tag_shift (G : HField) (u : ℝ) : tagFld γ (cDr γ) 1 G u = shift (tagFld γ (cDr γ) 1 G 0) u := by
  unfold tagFld; rw [shift_shift, zero_add]

/-! ## The mean is continuous off the mark and the tag -/

theorem off_ne {z : ℂ} (hz : z ∈ points hWin ∪ onLine E0) : z ≠ 0 ∧ z - (Real.exp 1 : ℝ) ≠ 0 := by
  rcases hz with hz | ⟨x, hx, rfl⟩
  · refine ⟨half_nz hz, fun h => ?_⟩
    have h1 : 0 < z.im := hz
    rw [sub_eq_zero.1 h, Complex.ofReal_im] at h1
    exact lt_irrefl _ h1
  · refine ⟨fun h => hx (Or.inl (Complex.ofReal_eq_zero.1 h)), fun h => hx (Or.inr ?_)⟩
    exact Complex.ofReal_injective (sub_eq_zero.1 h)

theorem cont_log : ContinuousOn (fun z : ℂ => Real.log ‖z‖) (points hWin ∪ onLine E0) :=
  ContinuousOn.log continuous_norm.continuousOn fun _ hz => norm_ne_zero_iff.2 (off_ne hz).1

theorem cont_mean : ContinuousOn (tagMean γ (cDr γ) 1) (points hWin ∪ onLine E0) := by
  have h1 := cont_log
  have h2 : ContinuousOn (fun z : ℂ => Real.log ‖z - (Real.exp 1 : ℝ)‖) (points hWin ∪ onLine E0) :=
    ContinuousOn.log (Continuous.continuousOn (by fun_prop)) fun _ hz => norm_ne_zero_iff.2 (off_ne hz).2
  unfold tagMean
  exact (((((h1.abs.const_mul _).neg).sub (h1.const_mul _)).sub (h2.const_mul _)).add ((ContinuousOn.sup h1 continuousOn_const).const_mul _)).add
    continuousOn_const

theorem cont_X (X : C(ℝ, ℝ)) : ContinuousOn (fun z : ℂ => X (Real.log ‖z‖)) (points hWin ∪ onLine E0) :=
  X.continuous.comp_continuousOn cont_log

theorem loc_of {f : ℂ → ℝ} (hf : ContinuousOn f (points hWin ∪ onLine E0)) : LocallyIntegrableOn f (points hWin) :=
  (hf.mono subset_union_left).locallyIntegrableOn hWin.isOpen.measurableSet

/-! ## The field on the sample space `(X, Y)` -/

/-- The free field, `Y + X(log|z|)`. -/
def fr (q : C(ℝ, ℝ) × HField) : HField := q.2 + radFld hWin q.1

/-- The function which is added to the lateral field. -/
def ww (γ : ℝ) (X : C(ℝ, ℝ)) (z : ℂ) : ℝ := X (Real.log ‖z‖) + (tagMean γ (cDr γ) 1 z + Q γ * Real.log ‖z‖)

theorem fr_law : HasLawOn ((radLaw 2).prod (gaussField hWin latH)) fr freeH :=
  S04L4.pinned_law .strip (Or.inr ⟨rfl, rfl, rfl⟩)

theorem cont_ww (X : C(ℝ, ℝ)) : ContinuousOn (ww γ X) (points hWin ∪ onLine E0) :=
  (cont_X X).add (cont_mean.add (cont_log.const_mul _))

theorem fr_eq (q : C(ℝ, ℝ) × HField) : tagFld γ (cDr γ) 1 (fr q) 0 = latField γ q.2 + regular hWin (ww γ q.1) := by
  have h1 := loc_of (cont_X q.1)
  have h2 := loc_of (cont_mean (γ := γ))
  have h3 : LocallyIntegrableOn (fun z : ℂ => Q γ * Real.log ‖z‖) (points hWin) := loc_of (cont_log.const_mul _)
  have h4 : LocallyIntegrableOn (fun z : ℂ => -Q γ * Real.log ‖z‖) (points hWin) := loc_of (cont_log.const_mul _)
  have e1 : latField γ q.2 = q.2 + regular hWin fun z => -Q γ * Real.log ‖z‖ := by
    unfold latField radField
    congr 2; funext z; ring
  have e2 : ∀ h : HField, shift h 0 = h := fun h => by ext φ; rw [S03F1.shift_eval, zero_mul, add_zero]
  have e3 : regular hWin (ww γ q.1) = regular hWin (fun z => q.1 (Real.log ‖z‖)) +
      (regular hWin (tagMean γ (cDr γ) 1) + regular hWin fun z => Q γ * Real.log ‖z‖) := reg_add3 h1 h2 h3
  have e4 : (regular hWin fun z => -Q γ * Real.log ‖z‖) + regular hWin (fun z => Q γ * Real.log ‖z‖) = 0 := by
    rw [← reg_add h4 h3]
    exact Eq.trans (congrArg (regular hWin) (funext fun z => by ring)) (Lib.N25_2.regular_zero hWin)
  unfold tagFld fr radFld
  rw [e2, e1, e3]
  calc _ = q.2 + (regular hWin (fun z => q.1 (Real.log ‖z‖)) + regular hWin (tagMean γ (cDr γ) 1)) + 0 := by rw [add_zero, add_assoc]
    _ = _ := by rw [← e4]; abel

/-! ## The rule of additions on `E0` -/

theorem ae_weyl (hγ : γ ∈ Ioo 0 2) : ∀ᵐ Y ∂gaussField hWin latH, EdgeWeyl γ E0 (latField γ Y) := by
  have h0 : LocGFFEdge hWin E0 (gaussField hWin latH) := by
    obtain ⟨x, r, h1, h2, h3⟩ := edge_latH
    exact ⟨x, r, h1, E0_sub.trans h2, h3⟩
  rw [← Measure.map_id (μ := gaussField hWin latH)] at h0
  have h2 := locGFFEdge_add (u := fun _ => S04L6.uu (-Q γ) 0) open_E0 aemeasurable_id (fun z => measurable_const)
    (Eventually.of_forall fun _ => (S04L6.cont_uu _ _).mono fun z hz => (off_ne hz).1) h0
  simp only [id, ← S04L6.latField_eq] at h2
  exact ae_of_ae_map (S04L6.measurable_latField γ).aemeasurable (edge_class hγ _ _ _ (S33P1.flat_half open_E0) h2)

/-- **The length of the tagged field for `u = 0`**, off the tag, from the length of the lateral field. -/
theorem len_tag (hγ : γ ∈ Ioo 0 2) : ∀ᵐ Y ∂gaussField hWin latH, ∀ X : C(ℝ, ℝ),
    edgeLen γ E0 (tagFld γ (cDr γ) 1 (fr (X, Y)) 0) =
      ((qLen γ (latField γ Y)).restrict E0).withDensity fun x => ENNReal.ofReal (Real.exp (γ / 2 * ww γ X x)) := by
  filter_upwards [ae_weyl hγ, S04L6.ae_edge_H hγ] with Y hY hY' X
  have h1 : Vg {0}ᶜ (edgeSeq γ (latField γ Y)) (edgeLen γ {0}ᶜ (latField γ Y)) := hY'.self.lim
  rw [S33P1.edgeLen_zero] at h1
  have h2 := h1.restrict open_E0 E0_sub
  rw [fr_eq, hY.weyl _ (cont_ww X), Vg.unique open_E0 (edgeLen_spec h2) h2]

end MoT.S24N13
