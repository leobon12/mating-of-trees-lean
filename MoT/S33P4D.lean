import MoT.S33P4C
import MoT.S13C0D
import MoT.Sk33Def

/-!
# Piece 33.P4, part D: the lengths, and the sum over the beads (one sample, deterministic)

`one_sample`: the length of the original bank up to the outermost visit by the time `u` is the sum of the real banks of the beads which are
completed by the time `u`. Text: "this length is the sum of `d` over completed exterior beads".
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S33P4

open MoT.For MoT.S29N0 MoT.Zip MoT.Sk33 MoT.S28C1

variable {γ : ℝ} {a : Stage} {c : Curve} {e : Side} {p : Piece} {b : Sweep} {o : ℝ} {h : HField} {t : ℝ≥0}

/-! ## The lengths of one disk -/

theorem full_support {g G : HField} (hg : GoodBead γ g) (hm : RDisk.mk γ G = RDisk.mk γ g) {B : Set ℝ} (hB : IsOpen B) (hn : B.Nonempty) :
    0 < rootLen γ G B := by
  obtain ⟨α, β, hα, rfl⟩ := S35S4B.same_of_mk hm.symm
  have hc : Continuous fun x : ℝ => (x - β) / α := by fun_prop
  rw [hg.chart α β hα, Measure.map_apply hc.measurable hB.measurableSet]
  refine hg.diffuse.2 _ (subset_univ _) (hB.preimage hc) ?_
  obtain ⟨x, hx⟩ := hn
  exact ⟨α * x + β, by show (α * x + β - β) / α ∈ B; rwa [add_sub_cancel_right, mul_div_cancel_left₀ _ hα.ne']⟩

/-- Almost every point of the swept bank is visited inside; so there is such a point in every open set. -/
theorem swept_inside {g : HField} (hg : GoodBead γ g) (hm : RDisk.mk γ (bubbleField γ h b) = RDisk.mk γ g)
    (hs : ∀ᵐ y ∂rootLen γ (bubbleField γ h b), b.op < (along e y : ℝ) → a.η (b.T y) ∈ IGBlueprint.H) :
    ∀ B : Set ℝ, IsOpen B → B.Nonempty → ∃ x ∈ B, b.op < (along e x : ℝ) → a.η (b.T x) ∈ IGBlueprint.H := fun B hB hn => by
  by_contra hcon
  push Not at hcon
  have h1 : B ⊆ {y | ¬ (b.op < (along e y : ℝ) → a.η (b.T y) ∈ IGBlueprint.H)} := fun x hx hx' => (hcon x hx).2 (hx' (hcon x hx).1)
  exact (full_support hg hm hB hn).ne' (measure_mono_null h1 hs)

/-- The open bank of the sweep has the length of the real bank of the piece. -/
theorem openLen_eq (hd : Drives a c) (hE : Ext c e p) (hb : IsBubble a e (pt ⁻¹' p.U) b) (ho : b.op = (o : EReal))
    {α : ℝ} (hα : 0 < α) (hF : EqOn p.F (b.F ∘ atInfinity (affChart α (-e.sign * o))) (closure half))
    (hg : GoodBead γ (chg γ hWin (localCoord p.F) h)) :
    openLen γ e h b = bankD γ e (chg γ hWin (localCoord p.F) h) := by
  set G := chg γ hWin (localCoord p.F) h with hG
  set x₀ := -e.sign * o with hx₀
  have hU := (comp_plane hd hE.outer.1).1
  have hc2 : ChordChart b.F p.U (b.F (pt 0)) (b.F pole) := ⟨hU ▸ hb.chart, rfl, rfl⟩
  obtain ⟨-, f2, f3⟩ := S13C0.chart_fin hc2 hE.no_pole
  have hconf : Conf (localCoord b.F) hWin hWin := ⟨f2, f3.injOn, fun z hz => S13C0.pt_mem.1 (hE.sub (f3.mapsTo hz))⟩
  have h1 : G = chg γ hWin (affChart α x₀) (bubbleField γ h b) := by
    unfold bubbleField
    rw [chg_comp γ hconf (S35S4B.confOnto_aff x₀ hα).conf]
    exact S13C0.chg_congr h fun z hz => congrArg value (hF (subset_closure ⟨z, hz, rfl⟩))
  have h2 := S35S4B.same_symm hα h1
  have h3 : Measurable fun x : ℝ => (x - -(x₀ / α)) / α⁻¹ := by fun_prop
  have hs : e.sign * e.sign = 1 := sign_sq e
  have h4 : (fun x : ℝ => (x - -(x₀ / α)) / α⁻¹) ⁻¹' {y | ((along e y : ℝ) : EReal) ≤ b.op} = e.ray ∪ {0} := by
    ext x
    have e1 : (x - -(x₀ / α)) / α⁻¹ = α * x + x₀ := by field_simp; ring
    have e2 : -e.sign * (α * x + x₀) = o - α * (e.sign * x) := by rw [hx₀]; linear_combination o * hs
    show ((along e ((x - -(x₀ / α)) / α⁻¹) : ℝ) : EReal) ≤ b.op ↔ 0 < e.sign * x ∨ x = 0
    rw [ho, e1, EReal.coe_le_coe_iff]
    show -e.sign * (α * x + x₀) ≤ o ↔ _
    rw [e2, sub_le_self_iff, mul_nonneg_iff_of_pos_left hα, le_iff_lt_or_eq]
    refine or_congr Iff.rfl ⟨fun h0 => ?_, fun h0 => by rw [h0, mul_zero]⟩
    have := sign_cancel e x; rw [← h0, mul_zero] at this; exact this.symm
  have hm : MeasurableSet {y : ℝ | ((along e y : ℝ) : EReal) ≤ b.op} := by
    rw [ho]; simp only [EReal.coe_le_coe_iff, along]; exact measurableSet_le (by fun_prop) measurable_const
  unfold openLen bankD
  rw [h2, hg.chart _ _ (inv_pos.2 hα), Measure.map_apply h3 hm, h4, bankTotal_eq, ← hg.whole]
  congr 1
  exact le_antisymm ((measure_union_le _ _).trans (by rw [hg.diffuse.1, add_zero])) (measure_mono subset_union_left)

/-- The real bank of a piece is free of the chord. -/
theorem bank_free (hb : IsBubble a e (pt ⁻¹' p.U) b) (ho : b.op = (o : EReal))
    {α : ℝ} (hα : 0 < α) (hF : EqOn p.F (b.F ∘ atInfinity (affChart α (-e.sign * o))) (closure half)) {v : ℝ} (hv : v ∈ seen p e) :
    (v : ℂ) ∉ range a.η := by
  obtain ⟨x, hx, hv⟩ := hv
  have hs : e.sign * e.sign = 1 := sign_sq e
  have h1 : p.F (realPt (e.sign * x)) = b.F (realPt (α * (e.sign * x) + -e.sign * o)) :=
    (hF (N9_8.realPt_mem_closure_half _)).trans (congrArg b.F (congrArg pt (S35S4B.aff_real _ _ _)))
  have h2 : -e.sign * (α * (e.sign * x) + -e.sign * o) < o := by
    have : 0 < α * x := mul_pos hα hx
    linear_combination this + (o - α * x) * hs
  obtain ⟨y, -, hy, hn⟩ := hb.bank _ (ho ▸ along_lt.2.2 h2)
  rw [← h1, hv] at hy
  rw [realPt_inj hy]; exact hn

/-- The real bank of a piece ends at the point at which the disk is disconnected. -/
theorem bank_close (hE : Ext c e p) (hb : IsBubble a e (pt ⁻¹' p.U) b)
    {α x₀ : ℝ} (hF : EqOn p.F (b.F ∘ atInfinity (affChart α x₀)) (closure half)) {v : ℝ} (hv : v ∈ seen p e) :
    ∃ β, 0 ≤ β ∧ e.sign * v < β ∧ ((e.sign * β : ℝ) : ℂ) = a.η (closeCap a (pt ⁻¹' p.U)) := by
  obtain ⟨x, hx, hv⟩ := hv
  obtain ⟨⟨-, -, h1⟩, h0, h01, h2, -, -, hi, hf⟩ := hE.piece.2 e
  have h3 : p.F pole = pt (a.η (closeCap a (pt ⁻¹' p.U))) := (hF N4_5.pole_mem_closure_half).trans hb.root
  rw [ext_self] at h1 hf
  obtain ⟨y, my, hy⟩ := S13C0.ray_run e
  have h4 : p.b e ≠ 1 := fun h4 => by
    rw [h3, h4, S12E1.ray_one] at h1; exact OnePoint.coe_ne_infty _ h1
  have h5 : p.b e ∈ Ioo (0 : ℝ) 1 := ⟨h0.trans_lt h01, lt_of_le_of_ne h2 h4⟩
  have hu : p.u e x ∈ Ioo (p.a e) (p.b e) := hi ▸ mem_image_of_mem _ hx
  have h6 : p.u e x ∈ Ioo (0 : ℝ) 1 := ⟨h0.trans_lt hu.1, hu.2.trans_le h2⟩
  refine ⟨y (p.b e), (hy _ h5).1.le, ?_, ?_⟩
  · have h7 := hf x hx
    rw [(hy _ h6).2, hv] at h7
    rw [realPt_inj h7, sign_cancel]; exact my h6 h5 hu.2
  · rw [h3, (hy _ h5).2] at h1; exact (pt_inj h1).symm

end MoT.S33P4
