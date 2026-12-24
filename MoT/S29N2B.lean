import MoT.S29N2A
import MoT.Pf.S27_F7
import MoT.S27F6

/-!
# Piece 29.N2, part B: one forest, and a time which is independent of it

* `Good F v`: the contour of `F` is at the time `v` at a point which it visits once, and which is not on the line.
* `good_indep`: independent sequences of times are good (clause 5 of 29.N2).
* `good_hit`: for two independent forests, the passages of the first below almost every level are good for the second.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S29N2

open MoT.For MoT.Zip

variable {γ : ℝ} {s s' : Side}

/-- The contour point of time `v` is visited once and is not on the line. -/
def Good (F : Forest γ s) (v : ℝ≥0) : Prop :=
  (∀ w, contourPt γ bare F w = contourPt γ bare F v → w = v) ∧ ¬ ∃ y : ℝ, 0 ≤ y ∧ contourPt γ bare F v = linePos γ bare F y

/-- The points of the filled forest at two times are equal iff the points of the looptree are. -/
def Same (F : Forest γ s) : Prop := ∀ t t', contourPt γ bare F t = contourPt γ bare F t' ↔ Lev.contour F.path t = Lev.contour F.path t'

theorem Same.good {F : Forest γ s} (h : Same F) {v : ℝ≥0} (h1 : ∀ w, Lev.contour F.path w = Lev.contour F.path v → w = v)
    (h2 : ∀ y : ℝ, 0 ≤ y → Lev.contour F.path v ≠ Lev.linePt F.path y) : Good F v :=
  ⟨fun w hw => h1 w ((h _ _).1 hw), fun ⟨y, hy, hy'⟩ => h2 y hy ((h _ _).1 hy')⟩

theorem ae_same (hγ : Range γ) : ∀ᵐ F ∂forestLaw γ s, Same F := (MoT.S27F6.ae_filled hγ).mono fun _ h => h.2.2

theorem measurable_fpath : Measurable (Forest.path : Forest γ s → ℝ≥0 → ℝ) := by
  have h : Measurable fun F : Forest γ s => ((F.path, Lev.markMeasure (Lev.jumps F.path) F.disk), IsCadlag F.path) := comap_measurable _
  exact h.fst.fst

/-- A stable process on the target of a map with a law. -/
theorem posStable_comp {Ω Z : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Z] {ν : Measure Z} {p a : ℝ}
    {X : ℝ≥0 → Z → ℝ} (hX : Lev.IsPosStable p a X ν) {f : Ω → Z} (hf : HasLawOn P f ν) : Lev.IsPosStable p a (fun t ω => X t (f ω)) P := by
  obtain ⟨hf1, rfl⟩ := hf
  have : IsProbabilityMeasure (P.map f) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hf1 MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hm : ∀ t, AEMeasurable (fun ω => X t (f ω)) P := fun t => (hX.meas t).comp_aemeasurable hf1
  have hmap : ∀ {B : Type} [MeasurableSpace B] {g : Z → B}, AEMeasurable g (P.map f) → (P.map f).map g = P.map fun ω => g (f ω) :=
    fun hg => AEMeasurable.map_map_of_aemeasurable hg hf1
  refine { meas := hm, zero := ae_of_ae_map hf1 hX.zero, indep := fun n t ht => ?_, stat := fun s t hst => ?_, cadlag := ae_of_ae_map hf1 hX.cadlag, laplace := fun t l hl => ?_ }
  · have h1 := hX.indep n t ht
    have h2 : ∀ i : Fin n, AEMeasurable (fun z => X (t i.succ) z - X (t i.castSucc) z) (P.map f) := fun i => (hX.meas _).sub (hX.meas _)
    rw [iIndepFun_iff_map_fun_eq_pi_map h2] at h1
    refine (iIndepFun_iff_map_fun_eq_pi_map (f := fun (i : Fin n) ω => X (t i.succ) (f ω) - X (t i.castSucc) (f ω))
      fun i => (hm _).sub (hm _)).2 ?_
    rw [hmap (aemeasurable_pi_iff.2 h2)] at h1
    refine h1.trans (congrArg Measure.pi (funext fun i => hmap (h2 i)))
  · exact ⟨(hm t).sub (hm s), hm _, (hmap (g := fun z => X t z - X s z) ((hX.meas t).sub (hX.meas s))).symm.trans
      ((hX.stat s t hst).map_eq.trans (hmap (hX.meas _)))⟩
  · rw [← hX.laplace t l hl, integral_map hf1]
    exact (Real.measurable_exp.comp_aemeasurable ((hX.meas t).const_mul _)).aestronglyMeasurable

/-- **Clause 5 of 29.N2.** -/
theorem good_indep (hγ : Range γ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (G : Ω → Forest γ s) (C : Ω → ℕ → ℝ≥0)
    (hG : HasLawOn P G (forestLaw γ s)) (hC : AEMeasurable C P) (hi : IndepFun G C P) : ∀ᵐ ω ∂P, ∀ n, 0 < C ω n → Good (G ω) (C ω n) := by
  have hp := index_range hγ
  have hX : Lev.IsPosStable (4 / γ ^ 2) 1 (fun t ω => (G ω).path t) P := posStable_comp (MoT.S27FO.path_isPosStable (s := s) hγ) hG
  have hm : ∀ n, Measurable fun ω => hC.mk C ω n := fun n => (measurable_pi_apply n).comp hC.measurable_mk
  have hi' : IndepFun (Lev.path fun t ω => (G ω).path t) (fun ω n => hC.mk C ω n) P :=
    (hi.congr (Filter.EventuallyEq.refl _ _) hC.ae_eq_mk).comp measurable_fpath measurable_id
  filter_upwards [hC.ae_eq_mk, MoT.Pf.S27_F7.f7_independent_times hp hX _ hm hi', MoT.Pf.S27_F7.f7_independent_times_off_line hp hX _ hm hi',
    ae_of_ae_map hG.1 (hG.2.symm ▸ ae_same (s := s) hγ)] with ω h1 h2 h3 h4 n hn
  rw [h1] at hn ⊢
  exact h4.good (h2 n hn) (h3 n hn)

/-- **The passages of one forest are good times of the other**, below almost every level. -/
theorem good_hit (hγ : Range γ) (q : ℝ≥0) : ∀ᵐ z ∂(forestLaw γ s).prod (forestLaw γ s'), ∀ᵐ a : ℝ,
    0 < hit z.1.path q a → Good z.2 (hit z.1.path q a) := by
  let g : Measure ℝ := gaussianReal 0 1
  have h1 : ∀ᵐ w ∂((forestLaw γ s).prod g).prod (forestLaw γ s'), 0 < hit w.1.1.path q w.1.2 → Good w.2 (hit w.1.1.path q w.1.2) := by
    have hm : Measurable fun w : Forest γ s × ℝ => hit w.1.path q w.2 :=
      measurable_hit (fun t => (measurable_pi_apply t).comp (measurable_fpath.comp measurable_fst)) measurable_snd q
    have hi : IndepFun (fun w : (Forest γ s × ℝ) × Forest γ s' => w.2) (fun w (_ : ℕ) => hit w.1.1.path q w.1.2)
        (((forestLaw γ s).prod g).prod (forestLaw γ s')) :=
      (indepFun_prod (μ := (forestLaw γ s).prod g) (ν := forestLaw γ s') (X := fun w (_ : ℕ) => hit w.1.path q w.2) (Y := id)
        (measurable_pi_iff.2 fun _ => hm) measurable_id).symm
    filter_upwards [good_indep hγ _ (fun w : (Forest γ s × ℝ) × Forest γ s' => w.2) (fun w (_ : ℕ) => hit w.1.1.path q w.1.2)
      ⟨measurable_snd.aemeasurable, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩
      (measurable_pi_iff.2 fun _ => hm.comp measurable_fst).aemeasurable hi] with w hw using hw 0
  have h2 : MeasurePreserving (fun w : (Forest γ s × Forest γ s') × ℝ => ((w.1.1, w.2), w.1.2)) (((forestLaw γ s).prod (forestLaw γ s')).prod g)
      (((forestLaw γ s).prod g).prod (forestLaw γ s')) :=
    ((measurePreserving_prodAssoc (forestLaw γ s) g (forestLaw γ s')).symm _).comp
      (((MeasurePreserving.id (forestLaw γ s)).prod Measure.measurePreserving_swap).comp
        (measurePreserving_prodAssoc (forestLaw γ s) (forestLaw γ s') g))
  filter_upwards [Measure.ae_ae_of_ae_prod (h2.quasiMeasurePreserving.ae h1)] with z hz
  exact (gaussianReal_absolutelyContinuous' 0 one_ne_zero).ae_le hz

end MoT.S29N2
