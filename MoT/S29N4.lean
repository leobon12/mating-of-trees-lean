import MoT.S29N4A
import MoT.S33J1F
import MoT.S29N3B
import MoT.S33P3B
import MoT.S33P3C

/-!
# Piece 29.N4: the count by perimeter tends to the contour time (text 43-sweep.tex 217 to 296, second assertion of 29.2)

On each side the disks, by contour time of disconnection, are the jumps of `-Y`, `Y` the process of the
records (`S29N4A.side_count`). By 33.P3a, P3b the list of the side has the law of the jump list of a forest, so `-Y` is the stable process (33.J2), and
its jumps are counted by 27.F8 (`S27F8.jumpClock`), locally uniformly in the contour time. Then compose with the homeomorphism `cClock` (29.N1) and take
the mean over the two sides, which have no common disk (29.N3c, `S33J1.one_side_det`).

The estimate of the text on the disks in progress is not needed, since the list is ordered by disconnection from the start.
Nothing here depends on 33.J1 or on `natClock`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S29N4

open MoT.For MoT.Zip MoT.Sk28 MoT.Sk33

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve}

/-! ## The two records of a side -/

theorem side_law (hγ : Range γ) (H : Setting γ P h c) (e : Side) :
    HasLawOn P (fun ω => (exterior γ e (one (h ω, c ω)), forestOf γ (h ω, c ω) e)) ((wedge γ (γ ^ 2 - 2)).prod (forestLaw γ e)) := by
  have h1 := (thm31_1_sides hγ H).1
  cases e
  · exact HasLawOn.trans' h1 ⟨measurable_fst.aemeasurable, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
  · exact HasLawOn.trans' h1 ⟨measurable_snd.aemeasurable, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩

theorem raw_law (γ : ℝ) (e : Side) :
    HasLawOn ((rawWedge γ (γ ^ 2 - 2)).prod (forestLaw γ e)) (Prod.map (plainBeads γ) id) ((wedge γ (γ ^ 2 - 2)).prod (forestLaw γ e)) := by
  refine ⟨((measurable_plainBeads γ).prodMap measurable_id).aemeasurable, ?_⟩
  rw [← Measure.map_prod_map _ _ (measurable_plainBeads γ) measurable_id, Measure.map_id]
  rfl

/-- **The clock of one side**: for every list of the exterior the records are good, and the jumps of `-Y` count the contour time. -/
theorem ae_side (hγ : Range γ) (H : Setting γ P h c) (e : Side) :
    ∀ᵐ ω ∂P, ∀ r, plainBeads γ r = exterior γ e (one (h ω, c ω)) →
      SideShape γ e r (forestOf γ (h ω, c ω) e) ∧ GoodExt γ e r ∧
      TendstoLocallyUniformly (fun (δ : ℝ) (t : ℝ≥0) => pIdx γ / Lev.cStable (pIdx γ) * δ ^ pIdx γ *
        ({u | u ≤ t ∧ δ < Lev.jump (fun s => -sideProc γ e r (forestOf γ (h ω, c ω) e) s) u}.ncard : ℝ)) (fun t => (t : ℝ)) (𝓝[>] 0) := by
  have := H.prob
  have law := side_law hγ H e
  have hW := S33P1.good_ext hγ e
  obtain ⟨G, hG, hG'⟩ := MoT.S33P3A.side_list hγ e
  let L : Ω → Measure (ℝ≥0 × ℝ × RDisk γ) := fun ω => G (exterior γ e (one (h ω, c ω)), forestOf γ (h ω, c ω) e)
  have hL : IdentDistrib L (fun F : Forest γ e => encList F) P (forestLaw γ e) := by
    refine ⟨hG.comp_aemeasurable law.1, (MoT.S33P3B.side_law hγ e).aemeasurable_snd, ?_⟩
    rw [← (MoT.S33P3B.side_law hγ e).map_eq]
    refine (AEMeasurable.map_map_of_aemeasurable hG.aemeasurable law.1).symm.trans ?_
    rw [law.2, ← (raw_law γ e).2, AEMeasurable.map_map_of_aemeasurable hG.aemeasurable (raw_law γ e).1]
    refine Measure.map_congr ?_
    filter_upwards [HasLawOn.ae (raw_law γ e) (hG' _ hW)] with q hq
    exact (hq q.1 rfl).symm
  have hX := (MoT.S33J2.list_law hγ e L hL).1
  have hQ : ∀ᵐ q ∂(wedge γ (γ ^ 2 - 2)).prod (forestLaw γ e), ∀ r, plainBeads γ r = q.1 → GoodExt γ e r :=
    Measure.quasiMeasurePreserving_fst.ae hW.2
  filter_upwards [HasLawOn.ae law (hG' _ hW), HasLawOn.ae law (MoT.S33P3C.side_shape hγ e _ hW), HasLawOn.ae law hQ, MoT.S27F8.jumpClock (index_range hγ) hX]
    with ω h1 h2 h3 h4 r hr
  refine ⟨h2 r hr, h3 r hr, ?_⟩
  have h5 : Lev.path (fun (u : ℝ≥0) ω => -downPath γ (L ω) u) ω = fun s => -sideProc γ e r (forestOf γ (h ω, c ω) e) s := by
    funext s
    show -downPath γ (L ω) s = -downPath γ (sideList γ e r (forestOf γ (h ω, c ω) e)) s
    rw [h1 r hr]
  rw [h5] at h4
  exact h4

/-- **The disks of the forests and the beads of the exteriors can be read in every chart** (as `S33J1.ae_nice`, whose file uses 29.N4). -/
theorem ae_nice (hγ : Range γ) (H : Setting γ P h c) :
    ∀ᵐ ω ∂P, S33J1.NiceDisks γ (h ω, c ω) ∧
      ∀ e r, plainBeads γ r = exterior γ e (one (h ω, c ω)) → ∀ i, (r i).isSome → S34J1.Full2 γ (fieldAt r i) := by
  have hγ' := S33J1.range_mem hγ
  have hs : SFinite (diskSeed γ) := by have := MoT.GEN.isProb_diskSeed hγ'; infer_instance
  have hs' : SFinite (diskField γ 2) := by unfold diskField; infer_instance
  obtain ⟨A, a1, a2, a3, a4, a5⟩ := S34J1.exists_full (μ := diskField γ 2 + diskSeed γ) hγ'
    (ae_add_measure_iff.2 ⟨S34J1.field_full2 hγ, S34J1.seed_full2 hγ⟩)
  obtain ⟨b1, b2⟩ := ae_add_measure_iff.1 a3
  have h1 : ∀ᵐ ω ∂P, ∀ e, (∀ r, plainBeads γ r = exterior γ e (one (h ω, c ω)) → ∀ i, (r i).isSome → fieldAt r i ∈ A) ∧
      ∀ v, S34J1.diskSet γ A a4 ((forestOf γ (h ω, c ω) e).disk v) ∨ (forestOf γ (h ω, c ω) e).disk v = default := by
    refine ae_all_iff.2 fun e => ?_
    refine HasLawOn.ae (side_law hγ H e) (p := fun q => (∀ r, plainBeads γ r = q.1 → ∀ i, (r i).isSome → fieldAt r i ∈ A) ∧
      ∀ v, S34J1.diskSet γ A a4 (q.2.disk v) ∨ q.2.disk v = default) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (S34J1.wedge_ae hγ a1 a4 b1),
      Measure.quasiMeasurePreserving_snd.ae (S34J1.forest_ae hγ e a1 a4 a5 b2)] with q hq1 hq2
    exact ⟨hq1, hq2⟩
  filter_upwards [h1] with ω k1
  refine ⟨fun e v g hg hp => ?_, fun e r hr i hi => a2 _ ((k1 e).1 r hr i hi)⟩
  rcases (k1 e).2 v with h2 | h2
  · rw [← hg] at h2
    have h3 : g ∈ A := h2
    exact (a2 _ h3).nice hγ'
  · rw [← hg, S34J1.mk_default hγ'.1] at h2
    obtain ⟨c', rfl⟩ := h2
    unfold perim at hp
    rw [S34J1.rootLen_const hγ'.1] at hp
    simp at hp

/-! ## The mean over the two sides -/

/-- The mean of two locally uniform limits, after a change of time. -/
theorem mean_limit {f g k : ℝ → ℝ≥0 → ℝ} {N : ℝ≥0 → ℝ≥0} (hN : Continuous N)
    (hf : TendstoLocallyUniformly f (fun t => (t : ℝ)) (𝓝[>] 0)) (hg : TendstoLocallyUniformly g (fun t => (t : ℝ)) (𝓝[>] 0))
    (hk : ∀ ε, 0 < ε → ∀ q, k ε q = (f ε (N q) + g ε (N q)) / 2) :
    TendstoLocallyUniformly k (fun q => (N q : ℝ)) (𝓝[>] 0) := by
  rw [Metric.tendstoLocallyUniformly_iff] at hf hg ⊢
  intro δ hδ q
  obtain ⟨A, hA, hA'⟩ := hf δ hδ (N q)
  obtain ⟨B, hB, hB'⟩ := hg δ hδ (N q)
  refine ⟨N ⁻¹' (A ∩ B), hN.continuousAt.preimage_mem_nhds (inter_mem hA hB), ?_⟩
  filter_upwards [hA', hB', self_mem_nhdsWithin] with ε h1 h2 h3 q' hq'
  have k1 := h1 _ hq'.1
  have k2 := h2 _ hq'.2
  rw [Real.dist_eq, abs_lt] at k1 k2 ⊢
  rw [hk ε h3]
  constructor <;> linarith [k1.1, k1.2, k2.1, k2.2]

/-- **29.N4. The count by perimeter tends to the contour time**, almost surely, locally uniformly in the capacity time. -/
theorem count : ∀ {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve} (hγ : Range γ) (H : Setting γ P h c),
    ∀ᵐ ω ∂P, TendstoLocallyUniformly (fun ε t => clockApp γ (h ω, c ω) t ε) (fun t => (cClock γ (h ω, c ω) t : ℝ)) (𝓝[>] 0) := by
  intro γ Ω _ P h c hγ H
  have hg := S33J1.range_mem hγ
  have hcr := S33J1.crit_nonpos hγ
  obtain ⟨-, k2, -⟩ := MoT.S28C4.n28_C4 γ 0 0 hg hcr hcr
  filter_upwards [S33J1.ae_chord hγ H, S33J1.ae_smp hγ H, ae_nice hγ H, HasLawOn.ae (one_law hγ H) k2, ae_all_iff.2 (ae_side hγ H),
    MoT.S29N3A.ae_sweeps hγ H, MoT.S29N3B.exterior_beads hγ H] with ω h1 h2 h3 h4 h5 h6 h7
  obtain ⟨d₀, φ, S⟩ := h2
  choose d hd using fun e => (h4.2.2 e).1
  have hr := fun e => ((h4.2.2 e).2 (d e) (hd e)).symm
  have hY := fun e => (h5 e (d e).out (hr e)).1
  have hX : ∀ e, S33J1.ExtS γ (h ω, c ω) (cClock γ (h ω, c ω)) e (d e) := fun e =>
    ⟨h1.2, h1.1, hd e, (h5 e (d e).out (hr e)).2.1, h3.2 e (d e).out (hr e), h7.1 e, fun U hU hO => h7.2 U hU e hO, S.mono⟩
  have hN : Continuous (cClock γ (h ω, c ω)) := S.mono.monotone.continuous_of_surjective fun u => ⟨_, S.left u⟩
  refine mean_limit hN (h5 .left _ (hr .left)).2.2 (h5 .right _ (hr .right)).2.2 fun ε hε q => ?_
  obtain ⟨f1, c1⟩ := side_count hg S h3.1 (hX .left) (hY .left) q hε
  obtain ⟨f2, c2⟩ := side_count hg S h3.1 (hX .right) (hY .right) q hε
  have hU : {U : Set ℂ | IsComp (IGBlueprint.H \ range (capOf (c ω)).η) U ∧ closeCap (capOf (c ω)) U ≤ q ∧ ε < compPerim γ (h ω) U} =
      {U | (∃ b, IsBubble (capOf (c ω)) .left U b) ∧ closeCap (capOf (c ω)) U ≤ q ∧ ε < compPerim γ (h ω) U} ∪
      {U | (∃ b, IsBubble (capOf (c ω)) .right U b) ∧ closeCap (capOf (c ω)) U ≤ q ∧ ε < compPerim γ (h ω) U} := by
    ext U
    constructor
    · rintro ⟨hU, h8⟩
      have : ∃ e b, IsBubble (capOf (c ω)) e U b := by
        by_cases ho : ∃ s, Outer (c ω) s (pt '' U)
        · obtain ⟨s, hs⟩ := ho
          obtain ⟨b, hb, -⟩ := h7.2 U hU s hs
          exact ⟨s, b, hb⟩
        · obtain ⟨e, b, hb, -⟩ := h6.2 U hU (not_exists.1 ho)
          exact ⟨e, b, hb⟩
      obtain ⟨e, b, hb⟩ := this
      cases e
      · exact .inl ⟨⟨b, hb⟩, h8⟩
      · exact .inr ⟨⟨b, hb⟩, h8⟩
    · rintro (⟨⟨b, hb⟩, h8⟩ | ⟨⟨b, hb⟩, h8⟩) <;> exact ⟨hb.comp, h8⟩
  have hdis : Disjoint {U | (∃ b, IsBubble (capOf (c ω)) .left U b) ∧ closeCap (capOf (c ω)) U ≤ q ∧ ε < compPerim γ (h ω) U}
      {U | (∃ b, IsBubble (capOf (c ω)) .right U b) ∧ closeCap (capOf (c ω)) U ≤ q ∧ ε < compPerim γ (h ω) U} :=
    disjoint_left.2 fun U ⟨⟨b, hb⟩, _⟩ ⟨⟨b', hb'⟩, _⟩ => by cases S33J1.one_side_det S hb hb'
  have hc : cutCount γ (h ω, c ω) q ε = _ + _ := (congrArg Set.ncard hU).trans ((ncard_union_eq hdis f1 f2).trans (congrArg₂ (· + ·) c1 c2))
  unfold clockApp
  rw [hc]
  push_cast
  ring

end MoT.S29N4
