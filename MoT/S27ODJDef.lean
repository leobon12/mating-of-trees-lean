import IGBlueprint.Lib.N74_3Fin
import IGBlueprint.Lib.N76_6Fin
import IGBlueprint.Lib.N78_MzkUnc
import IGBlueprint.S53Dual
import MoT.S27OBG
import MoT.S05M5B
import MoT.S29N3BE

/-! # Definitions and lemmas for `S27ODJ` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S27OD

open MoT.For MoT.Lev MoT.S27F6 MoT.S29N3B MoT.S33P5A MoT.Pf.S27_F1 MoT.S32L4
open MoT.S27OB (fo Fam)

variable {γ : ℝ} {s t : Side} {α : Type} [MeasurableSpace α]

/-! ## The place inside a bead -/

theorem measurable_some (i : ℕ) : MeasurableSet {ρ : RawChain HField | (ρ i).isSome} := by
  have h1 : Measurable fun o : Option (ℝ × HField) => o.elim false fun _ => true := S33P1.measurable_elim measurable_const _
  have h2 := (h1.comp (measurable_pi_apply (X := fun _ : ℕ => Option (ℝ × HField)) i)) (measurableSet_singleton true)
  convert h2 using 1
  ext ρ
  simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff, Function.comp]
  cases ρ i <;> simp

theorem measurable_lab (i : ℕ) : Measurable fun ρ : RawChain HField => lab ρ i := by
  have h1 : Measurable fun o : Option (ℝ × HField) => o.elim (0 : ℝ) Prod.fst := S33P1.measurable_elim measurable_fst _
  have h2 := h1.comp (measurable_pi_apply (X := fun _ : ℕ => Option (ℝ × HField)) i)
  convert h2 using 1
  funext ρ
  simp only [Function.comp, lab]
  cases ρ i <;> rfl

theorem measurable_fieldAt (i : ℕ) : Measurable fun ρ : RawChain HField => fieldAt ρ i := by
  have h1 : Measurable fun o : Option (ℝ × HField) => o.elim (0 : HField) Prod.snd := S33P1.measurable_elim measurable_snd _
  have h2 := h1.comp (measurable_pi_apply (X := fun _ : ℕ => Option (ℝ × HField)) i)
  convert h2 using 1
  funext ρ
  simp only [Function.comp, fieldAt]
  cases ρ i <;> rfl

theorem measurable_inside (γ : ℝ) (t : Side) {ρ : α → RawChain HField} {y : α → ℝ} (hρ : Measurable ρ) (hy : Measurable y) :
    MeasurableSet {a | ∃ i, Inside γ (ρ a) t i (y a)} := by
  have mt : ∀ i, Measurable fun ρ : RawChain HField => bankTotal γ (fieldAt ρ i) t := fun i => (S05M5.measurable_bank γ t).comp (measurable_fieldAt i)
  have mb : ∀ i, Measurable fun ρ : RawChain HField => before γ ρ t i := fun i =>
    Measurable.tsum fun j => Measurable.ite ((measurable_some j).inter (measurableSet_lt (measurable_lab j) (measurable_lab i))) (mt j) measurable_const
  have h := MeasurableSet.iUnion fun i => (hρ (measurable_some i)).inter ((measurableSet_lt ((mb i).comp hρ) hy.ennreal_ofReal).inter
    (measurableSet_lt hy.ennreal_ofReal (((mb i).comp hρ).add ((mt i).comp hρ))))
  convert h using 1
  ext a
  simp only [mem_iUnion]; rfl

/-! ## The forests of a record -/

theorem measurable_side (s : Side) : Measurable fun R : Rec γ => R.2 s :=
  (measurable_pi_apply s).comp measurable_snd

theorem measurable_fo (s : Side) : Measurable fun R : Rec γ => fo R.2 s := by
  have h1 : Measurable fun o : Option (Forest γ s) => o.elim default id := S33P1.measurable_elim measurable_id _
  have h2 := h1.comp (measurable_side (γ := γ) s)
  convert h2 using 1
  funext R
  show (R.2 s).getD default = (R.2 s).elim default id
  cases R.2 s <;> rfl

theorem measurable_here (s : Side) : MeasurableSet {R : Rec γ | (R.2 s).isSome} := by
  have h1 : Measurable fun o : Option (Forest γ s) => o.elim false fun _ => true := S33P1.measurable_elim measurable_const _
  have h2 := (h1.comp (measurable_side (γ := γ) s)) (measurableSet_singleton true)
  convert h2 using 1
  ext R
  show (R.2 s).isSome = true ↔ (R.2 s).elim false (fun _ => true) = true
  cases R.2 s <;> simp

theorem measurable_cadlag (s : Side) : MeasurableSet {G : Forest γ s | IsCadlag G.path} := by
  have h : Measurable fun F : Forest γ s => ((F.path, markMeasure (jumps F.path) F.disk), IsCadlag F.path) := comap_measurable _
  exact measurableSet_setOfPred.2 (measurable_snd.comp h)

theorem measurable_at (s : Side) (u : ℝ≥0) : Measurable fun G : Forest γ s => G.path u := by
  have h : Measurable fun F : Forest γ s => ((F.path, markMeasure (jumps F.path) F.disk), IsCadlag F.path) := comap_measurable _
  exact (measurable_pi_apply u).comp (measurable_fst.comp (measurable_fst.comp h))

/-- The paths, `-t` if not right continuous with left limits. -/
def cut (R : Rec γ) (s : Side) : ℝ≥0 → ℝ := if IsCadlag (fo R.2 s).path then (fo R.2 s).path else fun t => -(t : ℝ)

theorem cut_fam : Fam (cut : Rec γ → Side → ℝ≥0 → ℝ) where
  meas e u := by
    have h : Measurable fun R : Rec γ => if IsCadlag (fo R.2 e).path then (fo R.2 e).path u else -(u : ℝ) :=
      Measurable.ite (measurable_fo e (measurable_cadlag e)) ((measurable_at e u).comp (measurable_fo e)) measurable_const
    convert h using 1
    funext R
    unfold cut
    split_ifs <;> rfl
  cad R e := by
    unfold cut
    split_ifs with h
    · exact h
    · exact isGoodPath_neg.cadlag

/-- The records with background in `A` and all disks at inner points. -/
def Mark (A : Set (Chain (Bead γ))) (Φ : Chain (Bead γ) → RawChain HField) : Set (Rec γ) :=
  {R | R.1 ∈ A} ∩ ⋂ s : Side, ⋂ p : ℕ × ℕ, {R | p ∈ idx (cut R s) → ∃ i, Inside γ (Φ R.1) s.opp i (lineCoord (cut R s) (tmP p (cut R s)))}

theorem measurable_mark {A : Set (Chain (Bead γ))} {Φ : Chain (Bead γ) → RawChain HField} (hA : MeasurableSet A) (hΦ : Measurable Φ) :
    MeasurableSet (Mark A Φ) := by
  refine (measurable_fst hA).inter (MeasurableSet.iInter fun s => MeasurableSet.iInter fun p => ?_)
  have h1 := (cut_fam (γ := γ)).occ s p
  have h2 : MeasurableSet {R : Rec γ | ∃ i, Inside γ (Φ R.1) s.opp i (lineCoord (cut R s) (tmP p (cut R s)))} :=
    measurable_inside γ s.opp (hΦ.comp measurable_fst) (cut_fam.bas s (cut_fam.time s p))
  convert h1.compl.union h2 using 1
  ext R
  exact imp_iff_not_or

end MoT.S27OD
