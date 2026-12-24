import MoT.S29N2B
import MoT.LevGood
import MoT.Sk28Def

/-!
# Piece 29.N2: single visits

Text `43-sweep.tex` lines 94 to 137.

Every passage time of a circle or of the line of one forest is the first passage below a level after one of countably many times
(`circle_hit`, `line_hit`), so Fubini over the level and independence give the claim for the other forest (`good_hit`). In the own forest: 27.F7
for the circles; for the line all but countably many positions are visited once (`line_bad`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S29N2

open MoT.For MoT.Zip MoT.Sk28

variable {γ : ℝ} {s s' : Side}

/-- A point which each of the two contours visits once is visited once by the common contour. -/
theorem oneVisit {F : (s : Side) → Forest γ s} {v : ℝ≥0} (h : ∀ s w, contourPt γ bare (F s) w = contourPt γ bare (F s) v → w = v) :
    OneVisit F v := by
  have key : ∀ a b, Relation.EqvGen (SameVisit F) a b → (a = v ↔ b = v) := by
    intro a b hab
    induction hab with
    | rel a b hab =>
      obtain ⟨e, he⟩ := hab
      exact ⟨fun h1 => h e b (by rw [← he, h1]), fun h1 => h e a (by rw [he, h1])⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  exact fun w hw => (key v w hw).1 rfl

theorem good_fixed (hγ : Range γ) {v : ℝ≥0} (hv : 0 < v) : ∀ᵐ F ∂forestLaw γ s, Good F v := by
  filter_upwards [MoT.Pf.S27_F7.f7_fixed_time (index_range hγ) (MoT.S27FO.path_isPosStable (s := s) hγ) v hv, ae_same (s := s) hγ] with F h1 h2
  exact h2.good h1.1 h1.2

/-- What the passage times of `F` are for `F` itself and for the other forest `F'`. -/
def Pass (F : Forest γ s) (F' : Forest γ s') : Prop :=
  (∀ r ∈ Lev.jumps F.path, ∀ᵐ u ∂volume.restrict (Ioo 0 (Lev.jump F.path r)),
    Good F (Lev.circleTime F.path r u) ∧ Good F' (Lev.circleTime F.path r u)) ∧
  ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)), (∀ w, contourPt γ bare F w = contourPt γ bare F (Lev.lineTime F.path y) → w = Lev.lineTime F.path y) ∧
    Good F' (Lev.lineTime F.path y)

theorem ae_pass (hγ : Range γ) : ∀ᵐ z ∂(forestLaw γ s).prod (forestLaw γ s'), Pass z.1 z.2 := by
  have hp := index_range hγ
  have hX := MoT.S27FO.path_isPosStable (s := s) hγ
  have h1 : ∀ᵐ F ∂forestLaw γ s, Same F ∧ Lev.IsGoodPath F.path ∧ _ :=
    (ae_same hγ).and ((MoT.S27F4.ae_isGoodPath hp one_pos hX).and (MoT.Pf.S27_F7.f7_circle_points hp hX))
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1, ae_all_iff.2 fun n => good_hit (s := s) (s' := s') hγ (den n),
    good_hit (s := s) (s' := s') hγ 0] with z hz h2 h3
  obtain ⟨hS, hg, hF⟩ := hz
  have hg : Lev.IsGoodPath z.1.path := hg
  have hc := hg.core
  refine ⟨fun r hr => ?_, ?_⟩
  · have h4 : ∀ᵐ u : ℝ, ∀ n, 0 < hit z.1.path (den n) (Function.leftLim z.1.path r + u) → Good z.2 (hit z.1.path (den n) (Function.leftLim z.1.path r + u)) :=
      ae_all_iff.2 fun n => (measurePreserving_add_left volume (Function.leftLim z.1.path r)).quasiMeasurePreserving.ae (h2 n)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self (hF r hr), ae_restrict_of_ae h4, ae_restrict_mem measurableSet_Ioo] with u k1 k2 hu
    refine ⟨hS.good k1.1 k1.2, ?_⟩
    obtain ⟨n, hn⟩ := circle_hit hg.cadlag hc hr hu
    have h5 : 0 < Lev.circleTime z.1.path r u := (S33J1.jump_pos hr).trans_le (S33J1.pass hc hr ⟨hu.1.le, hu.2.le⟩).le
    have := k2 n
    rw [← hn] at this
    exact this h5
  · have h4 : ∀ᵐ y : ℝ, 0 < hit z.1.path 0 (-y) → Good z.2 (hit z.1.path 0 (-y)) :=
      (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae h3
    filter_upwards [ae_restrict_of_ae h4, ae_restrict_of_ae ((line_bad hg.cadlag hg.zero hc).ae_notMem volume), ae_restrict_mem measurableSet_Ioi] with y k1 k2 hy
    have hy : 0 < y := hy
    rw [← line_hit hg.cadlag hc hy.le] at k1
    refine ⟨fun w hw => ?_, k1 (line_pos hg.zero hc hy)⟩
    by_contra hne
    exact k2 ⟨hy, w, (hS _ _).1 hw, hne⟩

theorem line_null (hγ : Range γ) : ∀ᵐ F ∂forestLaw γ s, volume {v : ℝ | 0 ≤ v ∧ ∃ y : ℝ, 0 ≤ y ∧ contourPt γ bare F v.toNNReal = linePos γ bare F y} = 0 := by
  filter_upwards [MoT.Pf.S27_F7.f7_line_times_null (index_range hγ) (MoT.S27FO.path_isPosStable (s := s) hγ), ae_same (s := s) hγ] with F h1 h2
  have h3 := Measure.preimage_null_of_map_null measurable_real_toNNReal.aemeasurable h1
  rw [Measure.restrict_apply' measurableSet_Ici] at h3
  refine measure_mono_null ?_ h3
  rintro v ⟨hv, y, hy, hy'⟩
  exact ⟨⟨y, hy, (h2 _ _).1 hy'⟩, hv⟩

/-- **29.N2, single visits.** -/
theorem single_visits : ∀ {γ : ℝ} (hγ : Range γ),
    let μ := (forestLaw γ .left).prod (forestLaw γ .right)
    (∀ v : ℝ≥0, 0 < v → ∀ᵐ q ∂μ, OneVisit (pairOf q) v ∧ ∀ s, ¬ OnLine (pairOf q) s v) ∧
    (∀ᵐ q ∂μ, ∀ s, ∀ r ∈ Lev.jumps (pairOf q s).path, ∀ᵐ u ∂volume.restrict (Ioo 0 (Lev.jump (pairOf q s).path r)),
      OneVisit (pairOf q) (Lev.circleTime (pairOf q s).path r u) ∧ ∀ s', ¬ OnLine (pairOf q) s' (Lev.circleTime (pairOf q s).path r u)) ∧
    (∀ᵐ q ∂μ, ∀ s, ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)),
      OneVisit (pairOf q) (Lev.lineTime (pairOf q s).path y) ∧ ¬ OnLine (pairOf q) s.opp (Lev.lineTime (pairOf q s).path y)) ∧
    (∀ᵐ q ∂μ, ∀ s, volume {v : ℝ | 0 ≤ v ∧ OnLine (pairOf q) s v.toNNReal} = 0) ∧
    ∀ (s : Side) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (G : Ω → Forest γ s) (C : Ω → ℕ → ℝ≥0),
      HasLawOn P G (forestLaw γ s) → AEMeasurable C P → IndepFun G C P →
      ∀ᵐ ω ∂P, ∀ n, 0 < C ω n → (∀ w, contourPt γ bare (G ω) w = contourPt γ bare (G ω) (C ω n) → w = C ω n) ∧
        ¬ ∃ y : ℝ, 0 ≤ y ∧ contourPt γ bare (G ω) (C ω n) = linePos γ bare (G ω) y := by
  intro γ hγ
  have hs : ∀ᵐ q ∂(forestLaw γ .left).prod (forestLaw γ .right), Pass q.2 q.1 :=
    (Measure.measurePreserving_swap (μ := forestLaw γ .left) (ν := forestLaw γ .right)).quasiMeasurePreserving.ae
      (p := fun z => Pass z.1 z.2) (ae_pass hγ)
  refine ⟨fun v hv => ?_, ?_, ?_, ?_, fun s Ω _ P _ G C hG hC hi => good_indep hγ P G C hG hC hi⟩
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (good_fixed (s := .left) hγ hv),
      Measure.quasiMeasurePreserving_snd.ae (good_fixed (s := .right) hγ hv)] with q h1 h2
    exact ⟨oneVisit (Side.rec h1.1 h2.1), Side.rec h1.2 h2.2⟩
  · filter_upwards [ae_pass (s := .left) (s' := .right) hγ, hs] with q h1 h2 s
    cases s
    · intro r hr
      filter_upwards [h1.1 r hr] with u k
      exact ⟨oneVisit (Side.rec k.1.1 k.2.1), Side.rec k.1.2 k.2.2⟩
    · intro r hr
      filter_upwards [h2.1 r hr] with u k
      exact ⟨oneVisit (Side.rec k.2.1 k.1.1), Side.rec k.2.2 k.1.2⟩
  · filter_upwards [ae_pass (s := .left) (s' := .right) hγ, hs] with q h1 h2 s
    cases s
    · filter_upwards [h1.2] with y k
      exact ⟨oneVisit (Side.rec k.1 k.2.1), k.2.2⟩
    · filter_upwards [h2.2] with y k
      exact ⟨oneVisit (Side.rec k.2.1 k.1), k.2.2⟩
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (line_null (s := .left) hγ),
      Measure.quasiMeasurePreserving_snd.ae (line_null (s := .right) hγ)] with q h1 h2
    exact Side.rec h1 h2

end MoT.S29N2
