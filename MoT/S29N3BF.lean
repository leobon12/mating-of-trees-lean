import MoT.S29N3BE
import MoT.S34J1J

/-!
# Piece 29.N3b, part F: lengths on an exterior piece, and single visits of its glued bank (deterministic)

`z_ae`: the coordinate `z` is uniform for the length of a good bead. `z_swept`: beyond the opening mark it is the length of the free bank plus the length on
the glued bank. `Smp`: what is known on one sample for one side. `Smp.once_ae`: almost every point of the glued bank is visited once, inside `ℍ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S29N3B

open MoT.For MoT.Zip MoT.Sk28 MoT.Sk33 MoT.S28C1 MoT.S33P4 MoT.S33J1

variable {γ : ℝ} {g : HField} {e : Side}

/-! ## The length of a good bead -/

theorem along_opp (e : Side) (y : ℝ) : along e y = e.opp.sign * y := by rw [opp_sign]; rfl

theorem along_back (e : Side) (y : ℝ) : e.opp.sign * along e y = y := by rw [along_opp, sign_cancel]

theorem good_fin (hg : GoodBead γ g) : rootLen γ g univ < ⊤ := by
  have h1 : (univ : Set ℝ) ⊆ (Side.ray .left ∪ Side.ray .right) ∪ {0} := fun y _ => by
    simp only [Side.ray, Side.sign, mem_union, mem_ofPred_eq, mem_singleton_iff]
    rcases lt_trichotomy y 0 with h | h | h
    · left; left; linarith
    · right; exact h
    · left; right; linarith
  refine (measure_mono h1).trans_lt ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨(measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨?_, ?_⟩), ?_⟩))
  · rw [hg.whole, ← bankTotal_eq]; exact (hg.banks .left).2
  · rw [hg.whole, ← bankTotal_eq]; exact (hg.banks .right).2
  · rw [hg.diffuse.1]; exact ENNReal.zero_lt_top

theorem good_along (hg : GoodBead γ g) (e : Side) :
    IsFiniteMeasure ((rootLen γ g).map (along e)) ∧ diffuseSupport univ ((rootLen γ g).map (along e)) := by
  have := (⟨good_fin hg⟩ : IsFiniteMeasure (rootLen γ g))
  refine ⟨Measure.isFiniteMeasure_map _ _, fun x => ?_, fun B _ hB hne => ?_⟩
  · rw [Measure.map_apply (S34J1.along_cont e).measurable (measurableSet_singleton _)]
    obtain ⟨y, rfl⟩ := S34J1.along_surj e x
    exact measure_mono_null (fun z hz => S34J1.along_inj (mem_preimage.1 hz)) (hg.diffuse.1 y)
  · rw [Measure.map_apply (S34J1.along_cont e).measurable hB.measurableSet]
    obtain ⟨x, hx⟩ := hne
    obtain ⟨y, rfl⟩ := S34J1.along_surj e x
    exact hg.diffuse.2 _ (subset_univ _) (hB.preimage (S34J1.along_cont e)) ⟨y, hx⟩

/-- **The coordinate `z` is uniform.** -/
theorem z_ae (hg : GoodBead γ g) {Q : ℝ → Prop} (h : ∀ᵐ z ∂volume.restrict (Ioo 0 (perim γ g)), Q z) : ∀ᵐ y ∂rootLen γ g, Q (zCoord γ e g y) := by
  obtain ⟨h1, h2⟩ := good_along hg e
  have hf : zCoord γ e g = (fun x => ((rootLen γ g).map (along e) (Iic x)).toReal) ∘ along e := funext fun y => S34J1.zCoord_eq γ e g y
  have hm := (S34J1.dist_strict h2).monotone.measurable
  have h3 : (rootLen γ g).map (zCoord γ e g) = volume.restrict (Ioo 0 (perim γ g)) := by
    rw [hf, ← Measure.map_map hm (S34J1.along_cont e).measurable, S34J1.dist_map h2, S34J1.perim_eq γ e]
  rw [← h3] at h
  exact ae_of_ae_map (hf ▸ hm.comp (S34J1.along_cont e).measurable).aemeasurable h

/-- **The coordinate of a point of the glued bank.** -/
theorem z_swept (hg : GoodBead γ g) {w : ℝ} (hw : 0 < along e w) :
    zCoord γ e g w = bankD γ e g + (bankLen γ g e.opp (Ioc 0 (along e w))).toReal := by
  have hc := S34J1.along_cont e
  have e1 : {y | along e y ≤ along e w} = {y | along e y ≤ 0} ∪ along e ⁻¹' Ioc 0 (along e w) := by
    ext y
    simp only [mem_ofPred_eq, mem_union, mem_preimage, mem_Ioc]
    constructor
    · intro h
      rcases le_or_gt (along e y) 0 with h' | h'
      · exact .inl h'
      · exact .inr ⟨h', h⟩
    · rintro (h | h)
      · exact h.trans hw.le
      · exact h.2
  have hd : Disjoint {y | along e y ≤ 0} (along e ⁻¹' Ioc 0 (along e w)) := disjoint_left.2 fun y hy hy' => not_lt.2 hy hy'.1
  have h1 : rootLen γ g {y | along e y ≤ 0} = bankTotal γ g e := by
    rw [bankTotal_eq, ← hg.whole]
    refine le_antisymm ((measure_mono (fun y (hy : along e y ≤ 0) => ?_ : _ ⊆ e.ray ∪ {0})).trans ((measure_union_le _ _).trans
      (by rw [hg.diffuse.1, add_zero]))) (measure_mono fun y (hy : 0 < e.sign * y) => ?_)
    · have h2 : 0 ≤ e.sign * y := by have : -e.sign * y ≤ 0 := hy; linarith
      rcases h2.lt_or_eq with h3 | h3
      · exact .inl h3
      · right; have := sign_cancel e y; rw [← h3, mul_zero] at this; exact this.symm
    · show -e.sign * y ≤ 0; linarith
  have h2 : rootLen γ g (along e ⁻¹' Ioc 0 (along e w)) = bankLen γ g e.opp (Ioc 0 (along e w)) := by
    have hm : Measurable fun x : ℝ => e.opp.sign * x := measurable_const_mul _
    unfold bankLen
    rw [Measure.restrict_apply measurableSet_Ioc, inter_eq_left.2 Ioc_subset_Ioi_self, Measure.map_apply hm measurableSet_Ioc, hg.whole]
    congr 1; ext y; simp only [mem_preimage, along_opp]
  have hle : bankLen γ g e.opp (Ioc 0 (along e w)) ≠ ⊤ := ((measure_mono (subset_univ _)).trans_lt (hg.banks e.opp).2).ne
  unfold zCoord bankD
  rw [e1, measure_union hd (hc.measurable measurableSet_Ioc), h1, h2, ENNReal.toReal_add (hg.banks e).2.ne hle]

/-! ## One sample -/

/-- What is known on one sample for the side `e`. -/
structure Smp (γ : ℝ) (x : HField × Curve) (t : ℝ≥0 → ℝ≥0) (d : CutData) (φ : Side → Pos → Pos) (e : Side) (E : CutData) : Prop
    extends SideS γ x t d φ e E where
  good : GoodExt γ e E.out
  /-- the wall does not touch the ray of the other side -/
  miss : ∀ y ∈ e.opp.ray, realPt y ∉ (wall x.2 e).trace
  /-- 29.N2, a dense set of times -/
  times : ∀ a c : ℝ≥0, a < c → ∃ q ∈ Ioo a c, OneVisit (forestOf γ x) q
  /-- 29.N2, the line -/
  line : ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)), OneVisit (forestOf γ x) (Lev.lineTime (forestOf γ x e).path y)
  /-- the passage time does not jump at the end of a glued interval -/
  limit : ∀ i, (E.out i).isSome → ∀ u < Lev.lineTime (forestOf γ x e).path (gluedEnd γ e E.out i),
    ∃ y, 0 ≤ y ∧ y < gluedEnd γ e E.out i ∧ u < Lev.lineTime (forestOf γ x e).path y

variable {x : HField × Curve} {t : ℝ≥0 → ℝ≥0} {d E : CutData} {φ : Side → Pos → Pos} {i j : ℕ}

theorem Smp.before_fin (S : Smp γ x t d φ e E) (hi : (E.out i).isSome) : before γ E.out e.opp i < ⊤ :=
  (pos_zero.symm.le.trans (S31B4.bankPos_mono _ _ _ zero_le_one)).trans_lt (S.matched.1 i 1 hi one_pos)

theorem Smp.end_eq (S : Smp γ x t d φ e E) (hi : (E.out i).isSome) :
    gluedEnd γ e E.out i = (before γ E.out e.opp i).toReal + bankA γ e (fieldAt E.out i) := by
  unfold gluedEnd bankA
  rw [pos_sup, ENNReal.toReal_add (S.before_fin hi).ne ((S.good.bead i hi).banks e.opp).2.ne]

theorem Smp.pos_z (S : Smp γ x t d φ e E) (hi : (E.out i).isSome) {w : ℝ} (hw : 0 < along e w) :
    pos γ e E i (along e w) = (before γ E.out e.opp i).toReal + (zCoord γ e (fieldAt E.out i) w - bankD γ e (fieldAt E.out i)) := by
  have hg := S.good.bead i hi
  have hle : bankLen γ (fieldAt E.out i) e.opp (Ioc 0 (along e w)) ≠ ⊤ := ((measure_mono (subset_univ _)).trans_lt (hg.banks e.opp).2).ne
  rw [z_swept hg hw, add_sub_cancel_left]
  exact ENNReal.toReal_add (S.before_fin hi).ne hle

/-- The time of the bank point `w` of the chart, on the glued bank. -/
def sweepT (γ : ℝ) (x : HField × Curve) (t : ℝ≥0 → ℝ≥0) (e : Side) (E : CutData) (i : ℕ) (w : ℝ) : ℝ≥0 := t (bankTime γ x e E i (along e w))

theorem Smp.swept (S : Smp γ x t d φ e E) (hi : (E.out i).isSome) {w : ℝ} (hw : 0 < along e w) :
    (E.piece i).F (realPt w) = pt ((capOf x.2).η (sweepT γ x t e E i w)) := by
  rw [sweepT, S.point hi hw, along_back]

theorem Smp.swept_in (S : Smp γ x t d φ e E) (hi : (E.out i).isSome) {w : ℝ} (hw : 0 < along e w) :
    (capOf x.2).η (sweepT γ x t e E i w) ∈ IGBlueprint.H := by
  have h1 := ext_inside (S.entry hi).1 S.miss hw
  rw [along_back, S.swept hi hw] at h1
  obtain ⟨z, hz, e1⟩ := h1
  rwa [← S33P4.pt_inj e1]

/-- **Almost every point of the glued bank is visited once.** -/
theorem Smp.once_ae (S : Smp γ x t d φ e E) (hi : (E.out i).isSome) :
    ∀ᵐ w ∂rootLen γ (fieldAt E.out i), 0 < along e w → OnceAt (capOf x.2) (sweepT γ x t e E i w) := by
  have hg := S.good.bead i hi
  set c := (before γ E.out e.opp i).toReal
  set D := bankD γ e (fieldAt E.out i)
  let R : ℝ → Prop := fun y => ∀ q, (capOf x.2).η q = (capOf x.2).η (t (Lev.lineTime (forestOf γ x e).path y)) → q = t (Lev.lineTime (forestOf γ x e).path y)
  have h1 : ∀ᵐ y ∂volume, 0 < y → R y := by
    refine (ae_restrict_iff' measurableSet_Ioi).1 ?_
    filter_upwards [S.line, inner_ae S.glue e fun n y hn hy => S.matched.2.1 n y hn hy] with y h1 ⟨n, z, hz, h2⟩ q hq
    exact once_bank S.glue S.times h1 hz h2 hq
  have h2 : ∀ᵐ z ∂(volume : Measure ℝ), 0 < (c - D) + z → R ((c - D) + z) :=
    (measurePreserving_add_left volume (c - D)).quasiMeasurePreserving.ae h1
  filter_upwards [z_ae (e := e) hg (ae_restrict_of_ae h2)] with w h3 hw
  have h4 : pos γ e E i (along e w) = (c - D) + zCoord γ e (fieldAt E.out i) w := by rw [S.pos_z hi hw]; ring
  have h5 : 0 < pos γ e E i (along e w) := lt_of_le_of_lt ENNReal.toReal_nonneg (S.pos_lt hi (half_pos hw) hw (half_lt_self hw))
  refine ⟨S.swept_in hi hw, fun q hq => ?_⟩
  rw [← h4] at h3
  exact h3 h5 q hq

/-- A point of the glued bank which is visited once, in every interval. -/
theorem Smp.once_ex (S : Smp γ x t d φ e E) (hi : (E.out i).isSome) {y₁ y₂ : ℝ} (h1 : 0 < y₁) (h2 : y₁ < y₂) :
    ∃ w, along e w ∈ Ioo y₁ y₂ ∧ OnceAt (capOf x.2) (sweepT γ x t e E i w) := by
  by_contra hno
  push Not at hno
  have hc := S34J1.along_cont e
  obtain ⟨w, hw⟩ := S34J1.along_surj e ((y₁ + y₂) / 2)
  refine ((S.good.bead i hi).diffuse.2 (along e ⁻¹' Ioo y₁ y₂) (subset_univ _) (isOpen_Ioo.preimage hc) ⟨w, ?_⟩).ne'
    (measure_mono_null (t := {v | ¬ (0 < along e v → OnceAt (capOf x.2) (sweepT γ x t e E i v))})
      (fun v hv h => hno v hv (h (h1.trans hv.1))) (S.once_ae hi))
  rw [mem_preimage, hw]; constructor <;> linarith

end MoT.S29N3B
