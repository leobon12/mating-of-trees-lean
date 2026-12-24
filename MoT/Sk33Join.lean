import MoT.Sk33JoinA
import MoT.S33P4
import MoT.S33P5A
import MoT.Sk33JoinDef

/-!
# Section 33, the join, part 2: Lemma 33.1 and Proposition 33.2 from the pieces.

* `n33_1`: `Zip.lemma33_1`, from 33.M3.
* `n33_P3`: the lists of the two sides in *contour time*, for the chord (from 33.P1b, P3a, P3b, P3c, P5a and the numbered statement 28.1). It uses neither the
  clock nor 29.1; 29.N4 may use it.
* `n33_P5`: the two lists determine the surface with its path (from `n33_P3` and the inverse in the numbered statement 28.1).
* `n33_2`: `Zip.prop33_2`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk33

open MoT.Zip

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve}

theorem sideRec_law (hγ : Range γ) (H : Setting γ P h c) (e : Side) :
    HasLawOn P (fun ω => sideRec γ (h ω, c ω) e) ((wedge γ (γ ^ 2 - 2)).prod (For.forestLaw γ e)) := by
  have h1 := (thm31_1_sides hγ H).1
  cases e
  · exact HasLawOn.trans' h1 ⟨measurable_fst.aemeasurable, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
  · exact HasLawOn.trans' h1 ⟨measurable_snd.aemeasurable, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩

theorem sideRec_indep (hγ : Range γ) (H : Setting γ P h c) :
    IndepFun (fun ω => sideRec γ (h ω, c ω) .left) (fun ω => sideRec γ (h ω, c ω) .right) P := by
  have := H.prob
  have h1 := (thm31_1_sides hγ H).1
  have l := sideRec_law hγ H .left
  have r := sideRec_law hγ H .right
  rw [indepFun_iff_map_prod_eq_prod_map_map l.1 r.1, l.2, r.2]
  exact h1.2

/-- **33.P3 for the chord, in contour time** (47-orient.tex 200 to 297), and the inverse of one side. There are a list `N e` for each side and
one Borel map `Θ e` such that 1. `N e` has the law of the marked jump list of the stable process; 2. the two lists are independent; 3. almost
surely for every list `d` of the exterior beads `N e` is the list by disconnection `sideList`, `SideShape` holds, and `Θ e` gives back the
exterior chain and the forest. For the use in 29.N4 and 31.B2. -/
theorem n33_P3 (hγ : Range γ) (H : Setting γ P h c) :
    ∃ (N : Side → Ω → Measure (ℝ≥0 × ℝ × For.RDisk γ))
      (Θ : (e : Side) → Measure (ℝ≥0 × ℝ × For.RDisk γ) → Chain (Bead γ) × For.Forest γ e),
      (∀ e, Measurable (Θ e)) ∧
      (∀ e, IdentDistrib (N e) (fun F : For.Forest γ e => encList F) P (For.forestLaw γ e)) ∧
      IndepFun (N .left) (N .right) P ∧
      ∀ᵐ ω ∂P, ∀ e, (∃ d, IsExtList γ (h ω, c ω) e d) ∧ Θ e (N e ω) = sideRec γ (h ω, c ω) e ∧
        ∀ d, IsExtList γ (h ω, c ω) e d → N e ω = sideList γ e d.out (forestOf γ (h ω, c ω) e) ∧
          SideShape γ e d.out (forestOf γ (h ω, c ω) e) := by
  choose G hG hG' using fun e => MoT.S33P3A.side_list hγ e
  choose Θ hΘ hΘ' using fun e => MoT.S33P5A.read_back hγ e
  have hW := fun e => MoT.S33P1.good_ext_aux hγ e
  have law := fun e => sideRec_law hγ H e
  have ind := (sideRec_indep hγ H).comp (hG .left) (hG .right)
  refine ⟨fun e ω => G e (sideRec γ (h ω, c ω) e), Θ, hΘ, fun e => ?_, ind, ?_⟩
  · refine ⟨(hG e).comp_aemeasurable (law e).1, (MoT.S33P3B.side_law hγ e).aemeasurable_snd, ?_⟩
    rw [← (MoT.S33P3B.side_law hγ e).map_eq]
    refine (AEMeasurable.map_map_of_aemeasurable (hG e).aemeasurable (law e).1).symm.trans ?_
    rw [(law e).2, ← (raw_law γ e).2, AEMeasurable.map_map_of_aemeasurable (hG e).aemeasurable (raw_law γ e).1]
    refine Measure.map_congr ?_
    filter_upwards [HasLawOn.ae (raw_law γ e) (hG' e _ (hW e))] with q hq
    exact (hq q.1 rfl).symm
  · have a1 : ∀ᵐ ω ∂P, ∀ e, ∀ r, plainBeads γ r = (sideRec γ (h ω, c ω) e).1 →
        sideList γ e r (sideRec γ (h ω, c ω) e).2 = G e (sideRec γ (h ω, c ω) e) ∧
        SideShape γ e r (sideRec γ (h ω, c ω) e).2 ∧
        Θ e (sideList γ e r (sideRec γ (h ω, c ω) e).2) = sideRec γ (h ω, c ω) e := by
      have key : ∀ e, ∀ᵐ ω ∂P, ∀ r, plainBeads γ r = (sideRec γ (h ω, c ω) e).1 →
          sideList γ e r (sideRec γ (h ω, c ω) e).2 = G e (sideRec γ (h ω, c ω) e) ∧
          SideShape γ e r (sideRec γ (h ω, c ω) e).2 ∧
          Θ e (sideList γ e r (sideRec γ (h ω, c ω) e).2) = sideRec γ (h ω, c ω) e := fun e => by
        filter_upwards [HasLawOn.ae (law e) (hG' e _ (hW e)), HasLawOn.ae (law e) (MoT.S33P3C.side_shape hγ e _ (hW e)),
          HasLawOn.ae (law e) (hΘ' e _ (hW e))] with ω g1 g2 g3 r hr
        exact ⟨g1 r hr, g2 r hr, g3 r hr⟩
      filter_upwards [key .left, key .right] with ω l r e
      cases e
      · exact l
      · exact r
    filter_upwards [a1, ae_ext hγ H] with ω g1 g2 e
    obtain ⟨d, hd⟩ := (g2 e).1
    obtain ⟨k1, -, k3⟩ := g1 e d.out ((g2 e).2 d hd)
    refine ⟨⟨d, hd⟩, by rw [← k1]; exact k3, fun d' hd' => ?_⟩
    obtain ⟨j1, j2, -⟩ := g1 e d'.out ((g2 e).2 d' hd')
    exact ⟨j1.symm, j2⟩

/-- The two lists in quantum natural time are those of `n33_P3`, and everything that is true on one sample. -/
theorem ae_cutList (hγ : Range γ) (H : Setting γ P h c) :
    ∃ (Θ : (e : Side) → Measure (ℝ≥0 × ℝ × For.RDisk γ) → Chain (Bead γ) × For.Forest γ e), (∀ e, Measurable (Θ e)) ∧
      (∀ e, IdentDistrib (fun ω => cutList γ (h ω, c ω) e) (fun F : For.Forest γ e => encList F) P (For.forestLaw γ e)) ∧
      IndepFun (fun ω => cutList γ (h ω, c ω) .left) (fun ω => cutList γ (h ω, c ω) .right) P ∧
      ∀ᵐ ω ∂P, ∀ e, Θ e (cutList γ (h ω, c ω) e) = sideRec γ (h ω, c ω) e ∧
        cutList γ (h ω, c ω) e = Lev.markMeasure {u | Lev.jump (netPath γ (h ω, c ω) e) u < 0}
          (fun u => (-Lev.jump (netPath γ (h ω, c ω) e) u, markAt γ (h ω, c ω) e u)) ∧
        ∀ U b, IsBubble (capOf (c ω)) e U b → (b.op ≠ ⊥ ↔
          ∀ v < closeNat γ (h ω, c ω) U, netPath γ (h ω, c ω) e (closeNat γ (h ω, c ω) U) < netPath γ (h ω, c ω) e v) := by
  obtain ⟨N, Θ, hΘ, hN, hi, hae⟩ := n33_P3 hγ H
  have key : ∀ᵐ ω ∂P, ∀ e, N e ω = cutList γ (h ω, c ω) e ∧ Θ e (cutList γ (h ω, c ω) e) = sideRec γ (h ω, c ω) e ∧
        cutList γ (h ω, c ω) e = Lev.markMeasure {u | Lev.jump (netPath γ (h ω, c ω) e) u < 0}
          (fun u => (-Lev.jump (netPath γ (h ω, c ω) e) u, markAt γ (h ω, c ω) e u)) ∧
        ∀ U b, IsBubble (capOf (c ω)) e U b → (b.op ≠ ⊥ ↔
          ∀ v < closeNat γ (h ω, c ω) U, netPath γ (h ω, c ω) e (closeNat γ (h ω, c ω) U) < netPath γ (h ω, c ω) e v) := by
    filter_upwards [hae, MoT.S33J1.chord_match hγ H] with ω g1 g2 e
    obtain ⟨⟨d, hd⟩, k1, k2⟩ := g1 e
    obtain ⟨j1, j2, j3⟩ := g2 e
    obtain ⟨k3, k4⟩ := k2 d hd
    have hM := j3 d hd
    have hc : cutList γ (h ω, c ω) e = sideList γ e d.out (forestOf γ (h ω, c ω) e) := cutList_eq j1 j2 hM k4
    have hY : netPath γ (h ω, c ω) e = sideProc γ e d.out (forestOf γ (h ω, c ω) e) := by rw [netPath_eq, hc]; rfl
    refine ⟨k3.trans hc.symm, by rw [hc, ← k3]; exact k1, cutList_mark j1 j2 hM k4, fun U b hb => ⟨fun ho => ?_, fun hv ho => ?_⟩⟩
    · obtain ⟨i, hi, ht⟩ := (hM.all U b hb).2 ho
      rw [hY, ht]; exact k4.bead_min i hi
    · obtain ⟨v, hv', ht⟩ := (hM.all U b hb).1 ho
      obtain ⟨w, hw, hw'⟩ := k4.circle_min v hv'
      rw [hY, ht] at hv
      exact absurd (hv w hw) (not_lt.2 hw')
  have hNe : ∀ e, N e =ᵐ[P] fun ω => cutList γ (h ω, c ω) e := fun e => by filter_upwards [key] with ω hω using (hω e).1
  refine ⟨Θ, hΘ, fun e => ?_, hi.congr (hNe .left) (hNe .right), by filter_upwards [key] with ω hω e using (hω e).2⟩
  exact ⟨(hN e).aemeasurable_fst.congr (hNe e), (hN e).aemeasurable_snd, by rw [← Measure.map_congr (hNe e)]; exact (hN e).map_eq⟩

/-- **33.P5 for the chord** (47-orient.tex 323 to 338): the two lists determine the surface with its path. -/
theorem n33_P5 (hγ : Range γ) (H : Setting γ P h c) :
    Recovers P (fun ω => (cutList γ (h ω, c ω) .left, cutList γ (h ω, c ω) .right)) (fun ω => deco γ (h ω, c ω)) := by
  obtain ⟨Θ, hΘ, hN, -, hae⟩ := ae_cutList hγ H
  obtain ⟨-, Φ, hΦ, hΦ'⟩ := (MoT.Sk28.join28_1_forest γ 0 0 hγ (crit_nonpos hγ) (crit_nonpos hγ)).2.2.2
  have hf : ∀ s : Side, Measurable (For.forested (γ := γ) (s := s)) := fun s => For.measurable_forested
  refine ⟨(hN .left).aemeasurable_fst.prodMk (hN .right).aemeasurable_fst,
    fun q => head (Φ (For.forested (Θ .left q.1), For.forested (Θ .right q.2))),
    measurable_head.comp (hΦ.comp ((((hf .left).comp (hΘ .left)).comp measurable_fst).prodMk
      (((hf .right).comp (hΘ .right)).comp measurable_snd))), ?_⟩
  filter_upwards [hae, HasLawOn.ae (one_law hγ H) hΦ'] with ω g1 g2
  rw [(g1 .left).1, (g1 .right).1, ← head_beads γ (h ω, c ω), ← g2]
  rfl

/-- **Proposition 33.2.** -/
theorem n33_2 : ∀ {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve} (hγ : Range γ) (H : Setting γ P h c),
    let Y := fun (e : Side) (u : ℝ≥0) ω => netPath γ (h ω, c ω) e u
    (∀ e, Lev.IsPosStable (pIdx γ) 1 (fun u ω => -Y e u ω) P) ∧
    (∀ᵐ ω ∂P, ∀ e, cutList γ (h ω, c ω) e =
      Lev.markMeasure {u | Lev.jump (Lev.path (Y e) ω) u < 0} (fun u => (-Lev.jump (Lev.path (Y e) ω) u, markAt γ (h ω, c ω) e u))) ∧
    (∀ e, Lev.CondIndepMarks P (MeasurableSpace.comap (Lev.path (Y e)) MeasurableSpace.pi)
      (fun ω => {u | Lev.jump (Lev.path (Y e) ω) u < 0}) (fun u ω => markAt γ (h ω, c ω) e u)
      (fun u ω => For.rootedAt γ (-Lev.jump (Lev.path (Y e) ω) u))) ∧
    IndepFun (fun ω => cutList γ (h ω, c ω) .left) (fun ω => cutList γ (h ω, c ω) .right) P ∧
    (∀ᵐ ω ∂P, ∀ e U b, IsBubble (capOf (c ω)) e U b →
      (b.op ≠ ⊥ ↔ ∀ v < closeNat γ (h ω, c ω) U, Y e (closeNat γ (h ω, c ω) U) ω < Y e v ω)) ∧
    (∀ᵐ ω ∂P, ∀ e u, bankLen γ (h ω) e (Ioc 0 (outer (capOf (c ω)) e (qnt γ (h ω, c ω) u))) =
      ENNReal.ofReal (-Lev.infOn (Lev.path (Y e) ω) 0 u)) ∧
    Recovers P (fun ω => (cutList γ (h ω, c ω) .left, cutList γ (h ω, c ω) .right)) (fun ω => deco γ (h ω, c ω)) := by
  intro γ Ω _ P h c hγ H
  have := H.prob
  obtain ⟨Θ, -, hN, hi, hae⟩ := ae_cutList hγ H
  have hJ := fun e => MoT.S33J2.list_law hγ e (fun ω => cutList γ (h ω, c ω) e) (hN e)
  refine ⟨fun e => (hJ e).1, ?_, fun e => (hJ e).2 (fun u ω => markAt γ (h ω, c ω) e u) ?_, hi, ?_, MoT.S33P4.removed hγ H, n33_P5 hγ H⟩
  · filter_upwards [hae] with ω hω e using (hω e).2.1
  · filter_upwards [hae] with ω hω using (hω e).2.1
  · filter_upwards [hae] with ω hω e U b hb using (hω e).2.2 U b hb

end MoT.Sk33
