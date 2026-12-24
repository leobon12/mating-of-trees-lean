import MoT.S29N3BI
import MoT.S33J1FWords
import MoT.S29N3BF

/-!
# Piece 29.N3b, part J: almost every sample is as in `Smp`

`ae_miss`: the wall of side `e` does not touch the ray of the other side (12.G, node 5.1). `ae_visits`: 29.N2 for the two forests of the chord.
`ae_limit`: the passage times do not jump at the ends of the glued intervals (33.P2). `ae_smp`: all together.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S29N3B

open MoT.For MoT.Zip MoT.Sk28 MoT.Sk33

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve}

theorem prob_chord (hγ : Zip.Range γ) : IsProbabilityMeasure (adjLaw (ctr γ) 0 0) := isProb_chord (show 0 < ctr γ by linarith [(ctr_range hγ).1])

theorem curve_law (hγ : Zip.Range γ) (H : Setting γ P h c) : HasLawOn P c (adjLaw (dual (γ ^ 2)) 0 0) := by
  have := prob_chord hγ
  exact HasLawOn.trans' (g := Prod.snd) H.law ⟨measurable_snd.aemeasurable, by rw [Measure.map_snd_prod, measure_univ, one_smul]; rfl⟩

/-- **The wall does not touch the ray of the other side.** -/
theorem ae_miss (hγ : Zip.Range γ) (H : Setting γ P h c) : ∀ᵐ ω ∂P, ∀ e : Side, ∀ y ∈ e.opp.ray, realPt y ∉ (wall (c ω) e).trace := by
  obtain ⟨h0, h1, h2⟩ := sq_range hγ
  have hcr := S33J1.crit_nonpos hγ
  have hw := S28C2.walls_outward γ 0 0 (S33J1.range_mem hγ) hcr hcr
  have hs : sideW γ 0 = γ ^ 2 - 2 := by unfold sideW; ring
  have hsp : 0 < sideW γ 0 := by rw [hs]; linarith
  have hfl : flowing (γ ^ 2) := ⟨by linarith, h2⟩
  have hav : avoid (γ ^ 2) = γ ^ 2 / 2 - 2 := by unfold avoid; ring
  have hm : midW γ = 2 - γ ^ 2 / 2 := rfl
  have key : ∀ e : Side, ∀ᵐ ω ∂P, Disjoint (wall (c ω) e).trace e.opp.physicalRay := fun e => by
    cases e
    · exact HasLawOn.ae (HasLawOn.trans' (curve_law hγ H) (hw.1 hsp)) (S12G.ae_miss (s := .right) hfl (by rw [hs]; linarith)
        (by rw [hs, hm]; linarith) (by show avoid (γ ^ 2) ≤ midW γ + sideW γ 0 - 2; rw [hav, hs, hm]; linarith))
    · exact HasLawOn.ae (HasLawOn.trans' (curve_law hγ H) (hw.2.1 hsp)) (S12G.ae_miss (s := .left) hfl (by rw [hs, hm]; linarith)
        (by rw [hs]; linarith) (by show avoid (γ ^ 2) ≤ sideW γ 0 + midW γ - 2; rw [hav, hs, hm]; linarith))
  filter_upwards [key .left, key .right] with ω k1 k2 e y hy hy'
  cases e
  · exact disjoint_left.1 k1 hy' ⟨y, hy, rfl⟩
  · exact disjoint_left.1 k2 hy' ⟨y, hy, rfl⟩

/-- The two forests of the chord are independent forested lines. -/
theorem pair_law (hγ : Zip.Range γ) (H : Setting γ P h c) :
    HasLawOn P (fun ω => (forestOf γ (h ω, c ω) .left, forestOf γ (h ω, c ω) .right)) ((forestLaw γ .left).prod (forestLaw γ .right)) := by
  have h1 := (thm31_1_sides hγ H).1
  have hsnd : ∀ e, HasLawOn ((wedge γ (γ ^ 2 - 2)).prod (forestLaw γ e)) Prod.snd (forestLaw γ e) := fun e =>
    ⟨measurable_snd.aemeasurable, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩
  refine HasLawOn.trans' (g := Prod.map Prod.snd Prod.snd) h1 ⟨(measurable_snd.prodMap measurable_snd).aemeasurable, ?_⟩
  rw [← Measure.map_prod_map _ _ measurable_snd measurable_snd, (hsnd _).2, (hsnd _).2]

/-- The exterior chain and the forest of one side. -/
theorem side_law (hγ : Zip.Range γ) (H : Setting γ P h c) (e : Side) :
    HasLawOn P (fun ω => (exterior γ e (one (h ω, c ω)), forestOf γ (h ω, c ω) e)) ((wedge γ (γ ^ 2 - 2)).prod (forestLaw γ e)) := by
  have h1 := (thm31_1_sides hγ H).1
  cases e
  · exact HasLawOn.trans' (g := Prod.fst) h1 ⟨measurable_fst.aemeasurable, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
  · exact HasLawOn.trans' (g := Prod.snd) h1 ⟨measurable_snd.aemeasurable, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩

/-- **29.N2 for the forests of the chord.** -/
theorem ae_visits (hγ : Zip.Range γ) (H : Setting γ P h c) : ∀ᵐ ω ∂P, let x := (h ω, c ω)
    (∀ a b : ℝ≥0, a < b → ∃ q ∈ Ioo a b, OneVisit (forestOf γ x) q) ∧
      ∀ e, ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)), OneVisit (forestOf γ x) (Lev.lineTime (forestOf γ x e).path y) := by
  obtain ⟨h1, -, h3, -⟩ := MoT.S29N2.single_visits hγ
  have h1' : ∀ᵐ q ∂(forestLaw γ .left).prod (forestLaw γ .right), ∀ v : ℚ, 0 < (v : ℝ).toNNReal → OneVisit (pairOf q) (v : ℝ).toNNReal :=
    ae_all_iff.2 fun v => by
      by_cases hv : 0 < (v : ℝ).toNNReal
      · exact (h1 _ hv).mono fun q hq _ => hq.1
      · exact Eventually.of_forall fun q h => absurd h hv
  have hp : ∀ ω, pairOf (forestOf γ (h ω, c ω) .left, forestOf γ (h ω, c ω) .right) = forestOf γ (h ω, c ω) := fun ω => by
    funext s; cases s <;> rfl
  filter_upwards [HasLawOn.ae (pair_law hγ H) h1', HasLawOn.ae (pair_law hγ H) h3] with ω k1 k3
  rw [hp] at k1 k3
  refine ⟨fun a b hab => ?_, fun e => (k3 e).mono fun y hy => hy.1⟩
  obtain ⟨v, hv, hv'⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 hab)
  have h2 : a < (v : ℝ).toNNReal := Real.lt_toNNReal_iff_coe_lt.2 hv
  exact ⟨_, ⟨h2, (Real.toNNReal_lt_iff_lt_coe (a.2.trans hv.le)).2 hv'⟩, k1 v (zero_le.trans_lt h2)⟩

/-- The exterior can be listed, the lists give the exterior chain, and the lengths match along both walls (28.C4). -/
theorem ae_lists (hγ : Zip.Range γ) (H : Setting γ P h c) : ∀ᵐ ω ∂P, let x := (h ω, c ω)
    (∀ e, (∃ E, IsExtList γ x e E) ∧ ∀ E, IsExtList γ x e E → exterior γ e (one x) = plainBeads γ E.out) ∧
      ∀ (Es : Side → CutData) (d : CutData), (∀ s, IsExtList γ x s (Es s)) → d.Of γ half midWalls (one x) → ∀ s, Matched γ (Es s) s.opp d s := by
  have hcr := S33J1.crit_nonpos hγ
  obtain ⟨-, h1, h2, -⟩ := S28C4.n28_C4 γ 0 0 (S33J1.range_mem hγ) hcr hcr
  filter_upwards [HasLawOn.ae (one_law hγ H) h1, HasLawOn.ae (one_law hγ H) h2] with ω k1 k2 using ⟨k1.2.2, k2⟩

/-- **The passage times do not jump at the ends of the glued intervals.** -/
theorem ae_limit (hγ : Zip.Range γ) (H : Setting γ P h c) (e : Side) : ∀ᵐ ω ∂P, ∀ r, plainBeads γ r = exterior γ e (one (h ω, c ω)) →
    GoodExt γ e r ∧ ∀ i, (r i).isSome → ∀ u < Lev.lineTime (forestOf γ (h ω, c ω) e).path (gluedEnd γ e r i),
      ∃ y, 0 ≤ y ∧ y < gluedEnd γ e r i ∧ u < Lev.lineTime (forestOf γ (h ω, c ω) e).path y := by
  have hγ' := S33J1.range_mem hγ
  have := H.prob
  obtain ⟨B, hB, hB'⟩ := S33P1.exists_lift (S33P1.measurable_nb γ e.opp) (S33P1.nb_dil hγ' e.opp)
  have hL := side_law hγ H e
  have hC : HasLawOn P (fun ω => exterior γ e (one (h ω, c ω))) (wedge γ (γ ^ 2 - 2)) :=
    HasLawOn.trans' (g := Prod.fst) hL ⟨measurable_fst.aemeasurable, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
  have hF := S33J1.forest_law hγ H e
  have hX := S29N2.posStable_comp (MoT.S27FO.path_isPosStable (s := e) hγ) hF
  have hi : IndepFun (fun ω => exterior γ e (one (h ω, c ω))) (fun ω => forestOf γ (h ω, c ω) e) P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hC.1 hF.1, hC.2, hF.2]; exact hL.2
  have hgood := HasLawOn.ae hC (goodF_law hγ e)
  have hi' : IndepFun (fun ω => ends B (exterior γ e (one (h ω, c ω)))) (Lev.path fun t ω => (forestOf γ (h ω, c ω) e).path t) P :=
    hi.comp (measurable_ends hB) S29N2.measurable_fpath
  have hnull := S33P2.null_indep (index_range hγ) hX ((measurable_ends hB).comp_aemeasurable hC.1) hi' (by
    filter_upwards [hgood, ae_lists hγ H] with ω k1 k2
    obtain ⟨⟨E, hE⟩, k3⟩ := k2.1 e
    simp only [Function.comp_apply, k3 E hE]
    exact (ends_facts hγ' hB' (k1 _ (k3 E hE).symm)).1)
  filter_upwards [hnull, hgood, S33P2.ae_good (index_range hγ) hX] with ω k1 k2 k3 r hr
  have hx : Lev.IsGoodPath (forestOf γ (h ω, c ω) e).path := k3.1
  refine ⟨(k2 r hr).ext hγ', fun i hi u hu => ?_⟩
  have hM := (S33P2.clk k3.1 k3.2).null (S33P2.tau k3.1) (fun _ => rfl) k1
  simp only [Function.comp_apply, ← hr] at hM
  have hmem := (ends_facts hγ' hB' (k2 r hr)).2 i hi
  have hj := S33P2.no_jump k3.1 hM hmem
  have hpos : 0 < gluedEnd γ e r i := hmem.1
  have h1 := (S33P2.lineTime_mono hx).tendsto_leftLim (gluedEnd γ e r i)
  rw [show Function.leftLim (Lev.lineTime (forestOf γ (h ω, c ω) e).path) (gluedEnd γ e r i) = _ from hj] at h1
  obtain ⟨y, hy, hy'⟩ := ((h1.eventually (lt_mem_nhds hu)).and (Ioo_mem_nhdsLT hpos)).exists
  exact ⟨y, hy'.1.le, hy'.2, hy⟩

/-- **Almost every sample is as in `Smp`, on both sides.** -/
theorem ae_smp (hγ : Zip.Range γ) (H : Setting γ P h c) : ∀ᵐ ω ∂P, let x := (h ω, c ω)
    (∀ u, cClock γ x (cTime γ x u) = u) ∧ ∃ d φ, ∀ e, ∃ E, Smp γ x (cTime γ x) d φ e E := by
  filter_upwards [S33J1.ae_chord hγ H, S33J1.clock hγ H, ae_miss hγ H, ae_visits hγ H, ae_lists hγ H, ae_all_iff.2 fun e => ae_limit hγ H e]
    with ω h1 h2 h3 h4 h5 h6
  obtain ⟨d, φ, hG⟩ := S33J1.exists_glue (x := (h ω, c ω)) h1.2 h1.1 h2.1
  choose Es hEs using fun e => (h5.1 e).1
  refine ⟨h2.2.1, d, φ, fun e => ⟨Es e, ?_⟩⟩
  obtain ⟨k1, k2⟩ := h6 e _ ((h5.1 e).2 _ (hEs e)).symm
  exact { glue := hG, list := hEs e, matched := h5.2 Es d hEs hG.list e, good := k1, miss := h3 e, times := h4.1, line := h4.2 e, limit := k2 }

end MoT.S29N3B
