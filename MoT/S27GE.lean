import MoT.S27GEA
import MoT.S29N2

/-!
# Piece 27.G4v: how often the chord visits the roots and the circle points

Text `40-forest.tex` lines 649 to 686, 793 to 821.

By `Welding.fibres` two times give the same point of the chord exactly when finitely many steps `SameVisit` join them (`eta_eq_iff`). The root of
the jump `v` is visited by its own contour at `v` and `τ_v(0)` only (27.F7), and by the contour of the other forest at each of these two times once,
since they are countably many times independent of it (`good_roots`). For the circles: `S29N2.ae_pass`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S27GE

open MoT.For MoT.Zip MoT.Sk28 MoT.S29N2

variable {γ : ℝ} {s s' : Side}

theorem mem_filled (F : Forest γ s) (t : ℝ≥0) : contourPt γ bare F t ∈ filled F := Or.inr (Or.inl (Or.inr ⟨s, F, t, by simp [only], rfl⟩))

/-- Two contour points, of any sides, have the same image exactly when steps `SameVisit` join their times. -/
theorem eta_eq_iff {m : RawChain (Dec hWin 1)} {F : (s : Side) → Forest γ s} {φ : Side → Pos → Pos} (h : Welding γ m F φ) (t w : ℝ≥0) (s : Side) :
    φ .left (contourPt γ bare (F .left) t) = φ s (contourPt γ bare (F s) w) ↔ Relation.EqvGen (SameVisit F) t w := by
  have hc : ∀ (s : Side) (t : ℝ≥0), φ s (contourPt γ bare (F s) t) = φ .left (contourPt γ bare (F .left) t) := by
    intro s t
    cases s
    · rfl
    · exact ((h.fibres (.left, _) (.right, _) (mem_filled _ t) (mem_filled _ t)).2 (.rel _ _ ⟨t, rfl, rfl⟩)).symm
  constructor
  · intro he
    have h1 := (h.fibres (.left, _) (s, _) (mem_filled _ t) (mem_filled _ w)).1 he
    have key : ∀ a b : Side × Pos, Relation.EqvGen (EqualTime F) a b → ∀ t w, a.2 = contourPt γ bare (F a.1) t → b.2 = contourPt γ bare (F b.1) w →
        Relation.EqvGen (SameVisit F) t w := by
      intro a b hab
      -- every point which is joined to another one is a contour point, or nothing happens
      have hstep : ∀ a b : Side × Pos, Relation.EqvGen (EqualTime F) a b →
          a = b ∨ ((∃ t, a.2 = contourPt γ bare (F a.1) t) ∧ ∃ w, b.2 = contourPt γ bare (F b.1) w) := by
        intro a b hab
        induction hab with
        | rel a b hab => obtain ⟨v, rfl, rfl⟩ := hab; exact Or.inr ⟨⟨v, rfl⟩, v, rfl⟩
        | refl => exact Or.inl rfl
        | symm _ _ _ ih => exact ih.imp Eq.symm And.symm
        | trans _ _ _ _ _ ih1 ih2 =>
          rcases ih1 with rfl | ih1
          · exact ih2
          · rcases ih2 with rfl | ih2
            · exact Or.inr ih1
            · exact Or.inr ⟨ih1.1, ih2.2⟩
      induction hab with
      | rel a b hab =>
        obtain ⟨v, rfl, rfl⟩ := hab
        exact fun t w ht hw => .trans _ v _ (.rel _ _ ⟨.left, ht.symm⟩) (.rel _ _ ⟨.right, hw⟩)
      | refl a => exact fun t w ht hw => .rel _ _ ⟨a.1, ht.symm.trans hw⟩
      | symm _ _ _ ih => exact fun t w ht hw => .symm _ _ (ih w t hw ht)
      | trans a b c hab hbc ih1 ih2 =>
        intro t w ht hw
        rcases hstep a b hab with rfl | h3
        · exact ih2 t w ht hw
        · obtain ⟨u, hu⟩ := h3.2
          exact .trans _ u _ (ih1 t u ht hu) (ih2 u w hu hw)
    exact key _ _ h1 t w rfl rfl
  · intro he
    rw [hc s w]
    induction he with
    | rel a b hab => obtain ⟨s', hs⟩ := hab; rw [← hc s' a, ← hc s' b, hs]
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- What the roots of `F` are for `F` itself and for the other forest `F'`. -/
def Roots (F : Forest γ s) (F' : Forest γ s') : Prop :=
  ∀ r ∈ Lev.jumps F.path, r < Lev.circleTime F.path r 0 ∧
    (∀ w w', w ∈ ({r, Lev.circleTime F.path r 0} : Set ℝ≥0) → contourPt γ bare F w = contourPt γ bare F w' →
      w' ∈ ({r, Lev.circleTime F.path r 0} : Set ℝ≥0)) ∧
    contourPt γ bare F (Lev.circleTime F.path r 0) = contourPt γ bare F r ∧
    ∀ w ∈ ({r, Lev.circleTime F.path r 0} : Set ℝ≥0), ∀ w', contourPt γ bare F' w' = contourPt γ bare F' w → w' = w

theorem ae_roots (hγ : Range γ) : ∀ᵐ z ∂(forestLaw γ s).prod (forestLaw γ s'), Roots z.1 z.2 := by
  have hp := index_range hγ
  have hX := MoT.S27FO.path_isPosStable (s := s) hγ
  have h1 : ∀ᵐ F ∂forestLaw γ s, Same F ∧ Lev.IsGoodPath F.path ∧ _ :=
    (ae_same hγ).and ((MoT.S27F4.ae_isGoodPath hp one_pos hX).and (Pf.S27_F7.f7_roots hp hX))
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1, good_roots (s := s) (s' := s') hγ] with z hz h2 r hr
  obtain ⟨hS, hg, hF⟩ := hz
  have hg : Lev.IsGoodPath z.1.path := hg
  obtain ⟨h3, h4⟩ := hF r hr
  have h3 : r ≠ Lev.circleTime z.1.path r 0 := h3
  have h4 : {t | Lev.contour z.1.path t = Lev.contour z.1.path r} = {r, Lev.circleTime z.1.path r 0} := h4
  have h5 : r < Lev.circleTime z.1.path r 0 :=
    lt_of_le_of_ne (S33J1.pass hg.core hr ⟨le_rfl, (show 0 < Lev.jump z.1.path r from hr).le⟩).le h3
  have h6 : ∀ w, w ∈ ({r, Lev.circleTime z.1.path r 0} : Set ℝ≥0) ↔ contourPt γ bare z.1 w = contourPt γ bare z.1 r := fun w => by
    rw [← h4, hS]; rfl
  refine ⟨h5, fun w w' hw he => (h6 _).2 (he.symm.trans ((h6 _).1 hw)), (h6 _).1 (Or.inr rfl), ?_⟩
  rintro w (rfl | rfl) w' hw'
  · exact (h2 _ hr).1.1 _ hw'
  · exact ((h2 _ hr).2 ((zero_le (a := r)).trans_lt h5)).1 _ hw'

/-- A set of times which no contour leaves contains everything joined to one of its points. -/
theorem eqvGen_mem {F : (s : Side) → Forest γ s} {A : Set ℝ≥0}
    (h : ∀ s, ∀ w ∈ A, ∀ w', contourPt γ bare (F s) w = contourPt γ bare (F s) w' → w' ∈ A) {a b : ℝ≥0} (hab : Relation.EqvGen (SameVisit F) a b) :
    a ∈ A ↔ b ∈ A := by
  induction hab with
  | rel a b hab => obtain ⟨s, hs⟩ := hab; exact ⟨fun ha => h s a ha b hs, fun hb => h s b hb a hs.symm⟩
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- **27.G4, visits.** -/
theorem g4_visits : ∀ (γ : ℝ) (hγ : γ ∈ Ioo (√2) 2),
    ∀ᵐ q ∂(forestLaw γ .left).prod (forestLaw γ .right),
      ∀ (m : RawChain (Dec hWin 1)) (φ : Side → Pos → Pos),
        Welding γ m (fun | .left => q.1 | .right => q.2) φ → ∀ s : Side,
          let F : (s : Side) → Forest γ s := fun | .left => q.1 | .right => q.2
          let η : ℝ≥0 → Pos := fun t => φ .left (contourPt γ bare (F .left) t)
          ∀ v ∈ Lev.jumps (F s).path,
            (v < Lev.circleTime (F s).path v 0 ∧
              {t | η t = φ s (contourPt γ bare (F s) v)} = {v, Lev.circleTime (F s).path v 0}) ∧
            ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) (Lev.jump (F s).path v)),
              {t | η t = φ s (contourPt γ bare (F s) (Lev.circleTime (F s).path v u))} =
                {Lev.circleTime (F s).path v u} := by
  intro γ hγ
  have hγ : Range γ := hγ
  have hs : ∀ᵐ q ∂(forestLaw γ .left).prod (forestLaw γ .right), Roots q.2 q.1 ∧ Pass q.2 q.1 :=
    (Measure.measurePreserving_swap (μ := forestLaw γ .left) (ν := forestLaw γ .right)).quasiMeasurePreserving.ae
      (p := fun z => Roots z.1 z.2 ∧ Pass z.1 z.2) ((ae_roots hγ).and (ae_pass hγ))
  filter_upwards [ae_roots (s := .left) (s' := .right) hγ, ae_pass (s := .left) (s' := .right) hγ, hs] with q r1 p1 h2 m φ hW s
  obtain ⟨r2, p2⟩ := h2
  intro F η v hv
  -- the two forests, in the order `s`, other side
  have hR : v < Lev.circleTime (F s).path v 0 ∧ contourPt γ bare (F s) (Lev.circleTime (F s).path v 0) = contourPt γ bare (F s) v ∧
      ∀ s', ∀ w ∈ ({v, Lev.circleTime (F s).path v 0} : Set ℝ≥0), ∀ w', contourPt γ bare (F s') w = contourPt γ bare (F s') w' →
        w' ∈ ({v, Lev.circleTime (F s).path v 0} : Set ℝ≥0) := by
    cases s
    · obtain ⟨a, b, c, d⟩ := r1 v hv
      exact ⟨a, c, Side.rec (fun w hw w' h => b w w' hw h) (fun w hw w' h => (d w hw w' h.symm) ▸ hw)⟩
    · obtain ⟨a, b, c, d⟩ := r2 v hv
      exact ⟨a, c, Side.rec (fun w hw w' h => (d w hw w' h.symm) ▸ hw) (fun w hw w' h => b w w' hw h)⟩
  have hP : ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) (Lev.jump (F s).path v)), OneVisit F (Lev.circleTime (F s).path v u) := by
    cases s
    · filter_upwards [p1.1 v hv] with u k using oneVisit (Side.rec k.1.1 k.2.1)
    · filter_upwards [p2.1 v hv] with u k using oneVisit (Side.rec k.2.1 k.1.1)
  refine ⟨⟨hR.1, ?_⟩, ?_⟩
  · ext t
    refine (eta_eq_iff hW t v s).trans ⟨fun h => (eqvGen_mem hR.2.2 h).2 (Or.inl rfl), ?_⟩
    rintro (rfl | rfl)
    · exact .refl _
    · exact .rel _ _ ⟨s, hR.2.1⟩
  · filter_upwards [hP] with u hu
    ext t
    refine (eta_eq_iff hW t _ s).trans ⟨fun h => hu t (.symm _ _ h), ?_⟩
    rintro rfl
    exact .refl _

end MoT.S27GE
