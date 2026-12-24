import IGBlueprint.S36Jordan
import IGBlueprint.Lib.N15_3Ret
import IGBlueprint.Lib.N15_3Side
import IGBlueprint.Lib.N15_1Gt4
import IGBlueprint.Lib.N15_6
import IGBlueprint.Lib.N6_3Keep
import IGBlueprint.Lib.N36_2FinTarEnd
import IGBlueprint.Lib.N2_9

/-!
# 19.N19.8 (F): one visit of a fixed boundary point, at parameters at least `8`

The chord is then the path of the field, and the single visit of node 15.3 applies. Its two
statements ask for `4 < K < 8`; their proofs only use `4 < K`, and are run again here.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace MoT.Pf.S19_N19_8fo

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.StageMarkov IGBlueprint.Lib.N15_3Meet IGBlueprint.Lib.N15_3R
open IGBlueprint.Lib.N15_3H IGBlueprint.Lib.N15_3S IGBlueprint.Lib.N1_1

/-- **The single visit on the right.** A positive point `x` of no mark, with cumulative
`w.cum .right x ∈ (-2, crit K]`, visited almost surely by a chord ending at the target, is
visited once almost surely, given Lemma bandcontacts and the access correspondence. -/
theorem visit_right4 {K : ℝ} (hK : 4 < K) {w : Word} (hw : w.ordered)
    (hc : ∀ᵐ c ∂chordal K w, c.finish = pole) {x : ℝ} (hx0 : 0 < x)
    (hfree : ∀ i, w.xR i ≠ x) (hcum : w.cum .right x ∈ Ioc (-2) (crit K))
    (hvis : ∀ᵐ c ∂chordal K w, x ∈ c.realTrace)
    (hband : ∀ w' : Word, w'.ready → (∀ s, w'.cum s 0 ∈ Ioo (-2) (avoid K)) →
      ∀ᵐ c ∂chordal K w', c.times (pt 0) = {0})
    (hSR : SingleReturn) :
    ∀ᵐ c ∂chordal K w, c.visits (realPt x) = 1 := by
  have hK0 : 0 < K := by linarith [hK]
  obtain ⟨n, hn, hlo, hhi⟩ := N15_3.exists_split hw.2.2.1 x
  have hw₂ := N15_3.ordered_insR hw hn hx0.le hlo (fun i h => (hhi i h).le)
  have hch := N15_3.chordal_insR hK0 hw hn hx0.le hlo (fun i h => (hhi i h).le)
  set w₂ := N15_3.insR w n x with hw₂def
  set j0 : Fin w₂.right.length := ⟨n, by rw [← N15_3.len_insR hn]; omega⟩ with hj0def
  have hj0 : w₂.xR j0 = x := N15_3.xR_ins_self hn x
  have hsolo : ∀ j, w₂.xR j = w₂.xR j0 → j = j0 := by
    intro j hj
    rcases N15_3.idx_insR hn x j with h | ⟨i, rfl⟩
    · exact h
    · rw [N15_3.xR_skip hn, hj0] at hj
      exact absurd hj (hfree i)
  have hcum₂ : w₂.cum .right (w₂.xR j0) = w.cum .right x := by
    rw [hj0]
    exact N15_3.cum_insR w hn x .right x
  rw [← hch] at hc hvis ⊢
  obtain ⟨ν, e, X, hR, -, -⟩ := StageLaw.exists_isStageLaw hK0 hw₂
  have hpm : Measurable fun ω => Curve.ofRaw (PathMeasurable.raw (X ω)) :=
    PathMeasurable.measurable_path'.comp hR.1
  rw [N6_3.chordal_eq_raw hK0 hw₂ hR] at hc hvis ⊢
  rw [ae_map_iff hpm.aemeasurable N15_3.measurableSet_finish_pole] at hc
  rw [ae_map_iff (p := fun c : Curve => x ∈ c.realTrace) hpm.aemeasurable
    (N15_3.measurableSet_mem_trace' (realPt x))] at hvis
  rw [ae_map_iff hpm.aemeasurable (measurableSet_visits_one _)]
  obtain ⟨F, Bm, hEv⟩ := hR.2.1
  set Q : Word → Prop := fun w' => ∀ s, w'.cum s 0 ∈ Ioo (-2) (avoid K) with hQdef
  have hQv : ∀ (a : Stage) (t0 : ℝ≥0), (a.reword w₂ t0).cum .left 0 = 0 →
      (a.reword w₂ t0).cum .right 0 = w₂.cum .right (w₂.xR j0) → Q (a.reword w₂ t0) := by
    intro a t0 hl hr s
    have havoid : (0 : ℝ) < avoid K := by unfold avoid; linarith [hK]
    cases s with
    | left => rw [hl]; exact ⟨by norm_num, havoid⟩
    | right =>
      rw [hr, hcum₂]
      refine ⟨hcum.1, lt_of_le_of_lt hcum.2 ?_⟩
      unfold crit avoid
      linarith
  -- the good set
  have hgood : ∀ᵐ ω ∂e.law, ∃ t0 : ℝ≥0, 0 < t0 ∧ (X ω).η t0 = (x : ℂ) ∧
      (∀ s, s < t0 → (X ω).η s ≠ (x : ℂ)) ∧ meetT w₂ j0 X ω = t0 ∧ Q ((X ω).reword w₂ t0) ∧
      (X ω).generated ∧ (X ω).toDrive.frozen w₂ ∧ (X ω).W 0 = 0 ∧ (X ω).life = ⊤ := by
    filter_upwards [hR.2.2, hEv.2.2.2.2.2, hc, hvis] with ω hfg hp hfin hv
    obtain ⟨hfr, hg⟩ := hfg
    have hl := N15_3.life_of_finish hg hfin
    obtain ⟨t, ht⟩ := N15_3.time_of_visit hg hl hv
    rw [← hj0] at ht
    obtain ⟨t0, hpos, ht0, hmin, hmeet, hcl, hcr⟩ :=
      meet_facts hw₂ hp hfr hg hl j0 (by rw [hj0]; exact hx0) hsolo ht
    rw [hj0] at ht0 hmin
    exact ⟨t0, hpos, ht0, hmin, hmeet, hQv _ _ hcl hcr, hg, hfr, hp.1, hl⟩
  have hM := ae_rpath_meet hK0 hR j0 Q measurableSet_noReturn
    (fun w' hw' hq => (hband w' hw' hq).mono fun c hc => noReturn_of_times hc) (by
      filter_upwards [hgood] with ω h t0 ht0 _ _
      obtain ⟨t1, -, -, -, hmeet, hq, -⟩ := h
      have : t1 = t0 := by exact_mod_cast hmeet.symm.trans ht0
      rw [← this]
      exact hq)
  filter_upwards [hgood, hM] with ω h hm
  obtain ⟨t0, hpos, ht0, hmin, hmeet, -, hg, hfr, hw0, hl⟩ := h
  have hlt : (t0 : ℝ≥0∞) < (X ω).life := by rw [hl]; exact ENNReal.coe_lt_top
  exact hSR w₂ (X ω) hg hfr hw0 hl x t0 hx0 ht0 hmin (hm t0 hmeet hpos hlt)

/-- **The single visit on the left**, by mirror symmetry. -/
theorem visit_left4 {K : ℝ} (hK : 4 < K) {w : Word} (hw : w.ordered)
    (hc : ∀ᵐ c ∂chordal K w, c.finish = pole) {x : ℝ} (hx0 : x < 0)
    (hfree : ∀ i, w.xL i ≠ x) (hcum : w.cum .left (-x) ∈ Ioc (-2) (crit K))
    (hvis : ∀ᵐ c ∂chordal K w, x ∈ c.realTrace)
    (hband : ∀ w' : Word, w'.ready → (∀ s, w'.cum s 0 ∈ Ioo (-2) (avoid K)) →
      ∀ᵐ c ∂chordal K w', c.times (pt 0) = {0})
    (hSR : SingleReturn) :
    ∀ᵐ c ∂chordal K w, c.visits (realPt x) = 1 := by
  have hK0 : 0 < K := by linarith [hK]
  have hsw := N15_3.chordal_swap hK0 hw
  have hinv : ∀ c, cmap iso_mirror (cmap iso_mirror c) = c := cmap_invol iso_mirror mirror_mirror
  have hm := measurable_cmap iso_mirror
  have hc' : ∀ᵐ c ∂chordal K w.swap, c.finish = pole := by
    rw [hsw]
    refine ae_map_invol hm hinv ?_
    filter_upwards [hc] with c h
    rw [N15_3.finish_cmap, h, mirror_pole]
  have hvis' : ∀ᵐ c ∂chordal K w.swap, -x ∈ c.realTrace := by
    rw [hsw]
    refine ae_map_invol hm hinv ?_
    filter_upwards [hvis] with c h
    have h1 : ({x} : Set ℝ) ⊆ c.realTrace := singleton_subset_iff.2 h
    exact N15_3.realTrace_cmap h1 (show - -x ∈ ({x} : Set ℝ) by rw [neg_neg]; rfl)
  have hfree' : ∀ i, w.swap.xR i ≠ -x := fun i h => by
    rw [N15_3.xR_swap, neg_inj] at h
    exact hfree _ h
  have hcum' : w.swap.cum .right (-x) ∈ Ioc (-2) (crit K) := by
    rw [N15_3.cum_swap_right]
    exact hcum
  have h := visit_right4 hK (N15_3.ordered_swap hw) hc' (neg_pos.2 hx0) hfree' hcum' hvis'
    hband hSR
  have hback : chordal K w = (chordal K w.swap).map (cmap iso_mirror) := by
    rw [hsw, Measure.map_map hm hm]
    have e : cmap iso_mirror ∘ cmap iso_mirror = id := funext hinv
    rw [e, Measure.map_id]
  rw [hback]
  refine ae_map_invol hm hinv ?_
  filter_upwards [h] with c hc
  rw [← mirror_realPt x, visits_cmap iso_mirror mirror_injective, hc]

/-- **Parameters at least `8`: one visit.** -/
theorem once_wide (K : ℝ) (hK : 8 ≤ K) (x : ℝ) (hx : x ≠ 0) :
    ∀ᵐ g ∂Word.bare.field K, (plainFill K g).visits (realPt x) = 1 := by
  have h4 : 4 < K := by linarith
  have h0 : 0 < K := by linarith
  have P := (IGBlueprint.n36_2 K h4).1
  have hFG := P.1
  have heq := P.2.2.2 hK
  have hlaw : (Word.bare.field K).map (graphPath K .bare) = chordal K .bare := by
    have h := IGBlueprint.Lib.N35_3.n35_3 K .bare h4 (N36_2Fin.bare_branching h4) half (pt 0) pole id
      N17_2Close.stripChart_id
    have hm : Measurable (graphPath K .bare) := h.1.1
    rw [← N4_1.paired_snd' h0 N1_3.ordered_bare, ← N15_6.paired_fst h0 N1_3.ordered_bare,
      AEMeasurable.map_map_of_aemeasurable hm.aemeasurable measurable_snd.aemeasurable]
    exact Measure.map_congr h.1.2
  have hm : Measurable (graphPath K .bare) := by
    have h := IGBlueprint.Lib.N35_3.n35_3 K .bare h4 (N36_2Fin.bare_branching h4) half (pt 0) pole id
      N17_2Close.stripChart_id
    exact h.1.1
  have hc : ∀ᵐ c ∂chordal K .bare, c.finish = pole := N6_3.ae_finish_legal h0 N36_2Fin.bare_legal
  have hvis : ∀ᵐ c ∂chordal K .bare, x ∈ c.realTrace := by
    rw [← hlaw, ae_map_iff (p := fun c : Curve => x ∈ c.realTrace) hm.aemeasurable
      (N15_3.measurableSet_mem_trace' (realPt x))]
    filter_upwards [hFG.2.2.1, heq] with g hg e
    show realPt x ∈ (graphPath K .bare g).trace
    rw [← e, hg.2.2.2.1]
    exact N2_9.realPt_mem_closure_half x
  have hband : ∀ w' : Word, w'.ready → (∀ s, w'.cum s 0 ∈ Ioo (-2) (avoid K)) →
      ∀ᵐ c ∂chordal K w', c.times (pt 0) = {0} :=
    fun w' hw' hq => (N15_1.chord_clauses_gt4 K h4 w' hw').mono fun c hc => (hc.2 hq).2.2
  have hcum : ∀ (s : Side) (r : ℝ), Word.bare.cum s r ∈ Ioc (-2) (crit K) := fun s r => by
    rw [N36_2Fin.bare_cum]
    exact ⟨by norm_num, by unfold crit; linarith⟩
  have hSR : SingleReturn := N15_3O.singleReturn_of N15_3Ret.firstReturn
  have h : ∀ᵐ c ∂chordal K .bare, c.visits (realPt x) = 1 := by
    rcases lt_or_gt_of_ne hx with hx0 | hx0
    · exact visit_left4 h4 N1_3.ordered_bare hc hx0 (fun i => Fin.elim0 i) (hcum _ _) hvis hband hSR
    · exact visit_right4 h4 N1_3.ordered_bare hc hx0 (fun i => Fin.elim0 i) (hcum _ _) hvis hband hSR
  rw [← hlaw] at h
  filter_upwards [ae_of_ae_map hm.aemeasurable h, heq] with g hg e
  rw [e]; exact hg

end MoT.Pf.S19_N19_8fo
