import MoT.S28C1H
import MoT.S28C1F

/-!
# Piece 28.C1: from the frame to the counterflow line

What holds almost surely in a frame for the walls `A` holds under the law of `c` for the walls read off `c`: `Seen.shape`, `Seen.meas_walls`,
`Seen.law_of`, `Seen.cond_of`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace MoT.S28C1

open IGBlueprint IGBlueprint.Lib MoT.For
open IGBlueprint.Lib.N17_1Fin (Front)
open IGBlueprint.Lib.N6_5 (changeEnds_changeEnds)

variable {K l r : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Curve} {A : Ω → Curve × Curve}

theorem adj_noSimple (hK : 4 < K) (hl : -2 < l) (hr : -2 < r) : ∀ᵐ c ∂adjLaw K l r, NoSimplePiece c :=
  ((n15_1 K hK).1 _ (N5_2.ready_of_legal (N7_1.legal_adj hl hr))).mono fun _ h => h.1

theorem walls_eq {L R c : Curve} (h : Front L R (c.map exchange)) : bothWalls c = swap L R :=
  Prod.ext (wall_left h) (wall_right h)

theorem measurable_swap : Measurable fun a : Curve × Curve => swap a.1 a.2 :=
  (N17_2Rev.measurable_changeEnds.comp measurable_snd).prodMk (N17_2Rev.measurable_changeEnds.comp measurable_fst)

theorem swap_swap (a : Curve × Curve) : swap (swap a.1 a.2).1 (swap a.1 a.2).2 = a :=
  Prod.ext (changeEnds_changeEnds a.1) (changeEnds_changeEnds a.2)

variable [StandardBorelSpace Ω] [IsProbabilityMeasure P]

/-- A property of the line may be tested in the frame. -/
theorem Seen.ae (S : Seen K l r P X A) {p : Curve → Prop} (h : ∀ᵐ ω ∂P, p (X ω)) : ∀ᵐ c ∂adjLaw K l r, p c := by
  have hX := S.law.1
  rw [← S.law.2, Measure.map_congr hX.ae_eq_mk]
  refine AeFactor.ae_map_of_ae hX.measurable_mk ?_
  filter_upwards [h, hX.ae_eq_mk] with ω h1 h2
  rwa [← h2]

omit [StandardBorelSpace Ω] [IsProbabilityMeasure P] in
theorem Seen.good (S : Seen K l r P X A) (hK : 4 < K) (hl : -2 < l) (hr : -2 < r) :
    ∀ᵐ ω ∂P, Front (A ω).1 (A ω).2 ((X ω).map exchange) ∧ NoSimplePiece (X ω) ∧ halfChord (X ω) := by
  have h1 : ∀ᵐ ω ∂P, NoSimplePiece (X ω) := by
    refine ae_of_ae_map S.law.1 ?_
    rw [S.law.2]; exact adj_noSimple hK hl hr
  filter_upwards [S.front, h1, S.chord] with ω a b c using ⟨a, b, c⟩

theorem Seen.shape (S : Seen K l r P X A) (hK : 4 < K) (hl : -2 < l) (hr : -2 < r) :
    ∀ᵐ c ∂adjLaw K l r, (∃ L R, Front L R (c.map exchange)) ∧ NoSimplePiece c ∧ halfChord c ∧ WallShape c :=
  S.ae ((S.good hK hl hr).mono fun _ h => ⟨⟨_, _, h.1⟩, h.2.1, h.2.2, shape_of h.1 h.2.1 h.2.2⟩)

omit [StandardBorelSpace Ω] [IsProbabilityMeasure P] in
theorem Seen.walls (S : Seen K l r P X A) : ∀ᵐ ω ∂P, bothWalls (X ω) = swap (A ω).1 (A ω).2 :=
  S.front.mono fun _ h => walls_eq h

/-- **The walls are measurable functions of the line.** -/
theorem Seen.meas_walls (S : Seen K l r P X A) : AEMeasurable bothWalls (adjLaw K l r) := by
  have hX := S.law.1
  have hA := S.meas
  have : Nonempty (Curve × Curve) := ⟨(Curve.const pole, Curve.const pole)⟩
  obtain ⟨g, h1, h2, -⟩ := AeFactor.ae_factor (P := P) (π := hX.mk X) (φ := fun ω => swap (hA.mk A ω).1 (hA.mk A ω).2) (ψ := bothWalls)
    hX.measurable_mk (measurable_swap.comp hA.measurable_mk) (by
      filter_upwards [S.walls, hX.ae_eq_mk, hA.ae_eq_mk] with ω a b c
      rw [← b, ← c, a])
  rw [← Measure.map_congr hX.ae_eq_mk, S.law.2] at h2
  exact ⟨g, h1, h2⟩

omit [StandardBorelSpace Ω] [IsProbabilityMeasure P] in
/-- The law of a function of the line and its walls. -/
theorem Seen.map_eq (S : Seen K l r P X A) {Z : Type} [MeasurableSpace Z] {H : Curve → Z} {H' : Ω → Z}
    (hH : AEMeasurable H (adjLaw K l r)) (h : ∀ᵐ ω ∂P, H (X ω) = H' ω) : (adjLaw K l r).map H = P.map H' := by
  have hX := S.law.1
  rw [← S.law.2] at hH ⊢
  rw [AEMeasurable.map_map_of_aemeasurable hH hX]
  exact Measure.map_congr h

theorem Seen.meas_end (S : Seen K l r P X A) (s : Side) : AEMeasurable (fun c => changeEnds (wall c s)) (adjLaw K l r) := by
  cases s
  · exact N17_2Rev.measurable_changeEnds.comp_aemeasurable (measurable_fst.comp_aemeasurable S.meas_walls)
  · exact N17_2Rev.measurable_changeEnds.comp_aemeasurable (measurable_snd.comp_aemeasurable S.meas_walls)

omit [StandardBorelSpace Ω] [IsProbabilityMeasure P] in
theorem Seen.endL (S : Seen K l r P X A) : ∀ᵐ ω ∂P, changeEnds (wall (X ω) .left) = (A ω).2 :=
  S.front.mono fun _ h => by rw [wall_left h, changeEnds_changeEnds]

omit [StandardBorelSpace Ω] [IsProbabilityMeasure P] in
theorem Seen.endR (S : Seen K l r P X A) : ∀ᵐ ω ∂P, changeEnds (wall (X ω) .right) = (A ω).1 :=
  S.front.mono fun _ h => by rw [wall_right h, changeEnds_changeEnds]

omit [StandardBorelSpace Ω] [IsProbabilityMeasure P] in
/-- The conditional law of one wall given the other one. -/
theorem Seen.cond_of (S : Seen K l r P X A) {F G : Curve → Curve} {F' G' : Ω → Curve} {Y : Type} [MeasurableSpace Y] {H : Ω → Y}
    (hF : AEMeasurable F (adjLaw K l r)) (hG : AEMeasurable G (adjLaw K l r)) (eF : ∀ᵐ ω ∂P, F (X ω) = F' ω)
    (eG : ∀ᵐ ω ∂P, G (X ω) = G' ω) {R : Curve → Measure (Curve × Y) → Prop} {R' : Curve → Measure Curve → Prop}
    (h : Conditional P F' (fun ω => (G' ω, H ω)) R) (hR : ∀ c μ, R c μ → R' c (μ.map Prod.fst)) :
    Conditional (adjLaw K l r) F G R' := by
  obtain ⟨M, hM, h1⟩ := h
  refine ⟨_, N17_1Fin.given_of_joint (N14_1.given_fst hM) hF hG
    (S.map_eq (hF.prodMk hG) (by filter_upwards [eF, eG] with ω a b; rw [a, b])), ?_⟩
  rw [S.map_eq hF eF]
  exact h1.mono fun c h => hR _ _ h

/-- The words of the pockets. -/
theorem second_right {k a b d : ℝ} {c : Curve} {μ : Measure Curve} (hk : 0 < k)
    (h : HolderLaw k (.adjacent a b) .right d c μ) : SecondWall k d b .right c μ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, fun p hp hs => ?_, h4⟩
  obtain ⟨v, hv, hl⟩ := h3 p hp hs
  have e : p.readsWord (.adjacent a b) (.adjacent d b) d := by
    refine ⟨N3_2.ordered_adj _ _, fun t ht => ?_, fun u hu => ?_⟩
    · rw [N5_3Fin.cum_adjacent _ _ _ ht, hs]; rfl
    · unfold Pocket.read
      rw [N5_3Fin.cum_adjacent _ _ _ (abs_nonneg u), N5_3Fin.cum_adjacent _ _ _ (abs_nonneg _), hs]; rfl
  rw [adjLaw, ← N6_5Fin.reads_chordal hk hv e]; exact hl

theorem second_left {k a b d : ℝ} {c : Curve} {μ : Measure Curve} (hk : 0 < k)
    (h : HolderLaw k (.adjacent a b) .left d c μ) : SecondWall k a d .left c μ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, fun p hp hs => ?_, h4⟩
  obtain ⟨v, hv, hl⟩ := h3 p hp hs
  have e : p.readsWord (.adjacent a b) (.adjacent a d) d := by
    refine ⟨N3_2.ordered_adj _ _, fun t ht => ?_, fun u hu => ?_⟩
    · rw [N5_3Fin.cum_adjacent _ _ _ ht, hs]; rfl
    · unfold Pocket.read
      rw [N5_3Fin.cum_adjacent _ _ _ (abs_nonneg u), N5_3Fin.cum_adjacent _ _ _ (abs_nonneg _), hs]; rfl
  rw [adjLaw, ← N6_5Fin.reads_chordal hk hv e]; exact hl

end MoT.S28C1
