import MoT.S35Z2AE
import MoT.S35J1

/-!
# Piece 35.Z2a, part F: the upper surface is a Borel function of the code

`ae_cutList`: almost surely the list of a side gives back the exterior chain and the forest of this side, and is the marked jump list of the
process of the side. `exists_upper`: a Borel map from the codes which gives the upper surface with its chord.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S35Z2A

open MoT.Zip MoT.Sk33 MoT.S33P4

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve}

/-- The two records of a side of the chord: exterior chain and forest. -/
def sideRec (γ : ℝ) (x : HField × Curve) (e : Side) : Chain (Bead γ) × For.Forest γ e := (For.exterior γ e (one x), forestOf γ x e)

theorem sideRec_law (hγ : Range γ) (H : Setting γ P h c) (e : Side) :
    HasLawOn P (fun ω => sideRec γ (h ω, c ω) e) ((wedge γ (γ ^ 2 - 2)).prod (For.forestLaw γ e)) := by
  have h1 := (thm31_1_sides hγ H).1
  cases e
  · exact HasLawOn.trans' h1 ⟨measurable_fst.aemeasurable, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
  · exact HasLawOn.trans' h1 ⟨measurable_snd.aemeasurable, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩

theorem ae_ext (hγ : Range γ) (H : Setting γ P h c) :
    ∀ᵐ ω ∂P, ∀ e, (∃ d, IsExtList γ (h ω, c ω) e d) ∧
      ∀ d, IsExtList γ (h ω, c ω) e d → plainBeads γ d.out = For.exterior γ e (one (h ω, c ω)) := by
  filter_upwards [HasLawOn.ae (one_law hγ H) (MoT.Sk28.join_ae_counter_cut (MoT.S33P4.range_mem hγ) (MoT.S33P4.crit_nonpos hγ) (MoT.S33P4.crit_nonpos hγ))] with ω hω e
  exact ⟨(hω.2 e).1, fun d hd => ((hω.2 e).2 d hd).symm⟩

/-- One side is read from its list, which is the marked jump list of its process. -/
theorem ae_cutList (hγ : Range γ) (e : Side) :
    ∃ Θ : Measure (ℝ≥0 × ℝ × For.RDisk γ) → Chain (Bead γ) × For.Forest γ e, Measurable Θ ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve}, Setting γ P h c →
      ∀ᵐ ω ∂P, Θ (cutList γ (h ω, c ω) e) = sideRec γ (h ω, c ω) e ∧
        cutList γ (h ω, c ω) e = Lev.markMeasure {u | Lev.jump (netPath γ (h ω, c ω) e) u < 0}
          (fun u => (-Lev.jump (netPath γ (h ω, c ω) e) u, markAt γ (h ω, c ω) e u)) := by
  obtain ⟨Θ, hΘ, hΘ'⟩ := MoT.S33P5A.read_back hγ e
  refine ⟨Θ, hΘ, fun {Ω _ P h c} H => ?_⟩
  have hW := MoT.S33P1.good_ext_aux hγ e
  have law := sideRec_law hγ H e
  filter_upwards [HasLawOn.ae law (MoT.S33P3C.side_shape hγ e _ hW), HasLawOn.ae law (hΘ' _ hW), ae_ext hγ H, MoT.S33J1.chord_match hγ H] with ω g1 g2 g3 g4
  obtain ⟨d, hd⟩ := (g3 e).1
  have hr := (g3 e).2 d hd
  obtain ⟨j1, j2, j3⟩ := g4 e
  have hS : SideShape γ e d.out (forestOf γ (h ω, c ω) e) := g1 d.out hr
  have k := g2 d.out hr
  exact ⟨by rw [cutList_eq j1 j2 (j3 d hd) hS]; exact k, cutList_mark j1 j2 (j3 d hd) hS⟩

/-! ## The list of the chord in the code -/

/-- The part of a list at positive times. -/
def posPart (N : Measure (ℝ × ℝ × For.RDisk γ)) : Measure (ℝ≥0 × ℝ × For.RDisk γ) :=
  (N.restrict {p | 0 < p.1}).map fun p => (p.1.toNNReal, p.2)

theorem measurable_posMap : Measurable fun p : ℝ × ℝ × For.RDisk γ => (p.1.toNNReal, p.2) :=
  measurable_fst.real_toNNReal.prodMk measurable_snd

theorem measurable_posPart : Measurable (posPart (γ := γ)) :=
  (Measure.measurable_map _ measurable_posMap).comp (Measure.measurable_of_measurable_coe _ fun B hB => by
    have hS : MeasurableSet {p : ℝ × ℝ × For.RDisk γ | 0 < p.1} := measurableSet_lt measurable_const measurable_fst
    simp only [Measure.restrict_apply hB]
    exact Measure.measurable_coe (hB.inter hS))

/-- At positive times the code has the marked jumps of the process of the chord. -/
theorem posPart_code {x : HField × Curve} {e : Side} {F : For.Forest γ e.opp} (hY : IsCadlag (netPath γ x e)) :
    posPart (sideCode γ x e F).list = Lev.markMeasure {u | Lev.jump (netPath γ x e) u < 0}
      fun u => (-Lev.jump (netPath γ x e) u, markAt γ x e u) := by
  set y := netPath γ x e with hy
  have h0 : ∀ v : ℝ≥0, Lev.jump y v < 0 → 0 < v := fun v hv => pos_iff_ne_zero.2 fun h => by
    rw [h, S35J1.jump_at_zero] at hv; exact lt_irrefl _ hv
  have hj : ∀ v : ℝ≥0, 0 < v → Lev.jump (sideCode γ x e F).path (v : ℝ) = Lev.jump y v := fun v hv => S35J1.jump_pos hY hv
  ext B hB
  have hN : MeasurableSet {p : ℝ × ℝ × For.RDisk γ | 0 < p.1} := measurableSet_lt measurable_const measurable_fst
  have hS := (measurable_posMap hB).inter hN
  unfold posPart Lev.markMeasure
  rw [Measure.map_apply measurable_posMap hB, Measure.restrict_apply (measurable_posMap hB), SideCode.list, Measure.sum_apply _ hS,
    Measure.sum_apply _ hB]
  let j : {u : ℝ≥0 | Lev.jump y u < 0} → falls (sideCode γ x e F).path := fun v =>
    ⟨((v : ℝ≥0) : ℝ), show Lev.jump (sideCode γ x e F).path ((v : ℝ≥0) : ℝ) < 0 by rw [hj v (h0 v v.2)]; exact v.2⟩
  have hinj : Function.Injective j := fun v w h => Subtype.ext (NNReal.coe_injective
    (congrArg (fun q : falls (sideCode γ x e F).path => (q : ℝ)) h))
  rw [← hinj.tsum_eq]
  · refine tsum_congr fun v => ?_
    have hv : 0 < (v : ℝ≥0) := h0 v v.2
    have hm : (sideCode γ x e F).mark ((v : ℝ≥0) : ℝ) = markAt γ x e v := by
      show (if 0 ≤ ((v : ℝ≥0) : ℝ) then markAt γ x e ((v : ℝ≥0) : ℝ).toNNReal else _) = _
      rw [ite_eq_left (show (0 : ℝ) ≤ ((v : ℝ≥0) : ℝ) from (v : ℝ≥0).2), Real.toNNReal_coe]
    rw [Measure.dirac_apply' _ hS, Measure.dirac_apply' _ hB]
    have e1 : (((j v : ℝ)).toNNReal, -Lev.jump (sideCode γ x e F).path (j v : ℝ), (sideCode γ x e F).mark (j v : ℝ)) =
        ((v : ℝ≥0), -Lev.jump y v, markAt γ x e v) := by
      show ((((v : ℝ≥0) : ℝ)).toNNReal, -Lev.jump (sideCode γ x e F).path ((v : ℝ≥0) : ℝ), (sideCode γ x e F).mark ((v : ℝ≥0) : ℝ)) = _
      rw [Real.toNNReal_coe, hj v hv, hm]
    rw [← e1]
    by_cases h : (((j v : ℝ)).toNNReal, -Lev.jump (sideCode γ x e F).path (j v : ℝ), (sideCode γ x e F).mark (j v : ℝ)) ∈ B
    · rw [indicator_of_mem h, indicator_of_mem]
      · rfl
      · exact ⟨h, NNReal.coe_pos.2 hv⟩
    · rw [indicator_of_notMem h, indicator_of_notMem fun h' => h h'.1]
  · intro r hr
    rw [Function.mem_support, Measure.dirac_apply' _ hS] at hr
    have h1 : 0 < (r : ℝ) := (mem_of_indicator_ne_zero hr).2
    have h2 : (((r : ℝ).toNNReal : ℝ≥0) : ℝ) = r := Real.coe_toNNReal _ h1.le
    refine ⟨⟨(r : ℝ).toNNReal, ?_⟩, Subtype.ext h2⟩
    show Lev.jump y _ < 0
    rw [← hj _ (Real.toNNReal_pos.2 h1), h2]; exact r.2

/-- A path on the line with left limits gives such a path on the half-line. -/
theorem cadlag_half {y : ℝ → ℝ} (hy : IsCadlag y) : IsCadlag fun v : ℝ≥0 => y v := by
  have hc : ∀ v : ℝ≥0, Tendsto (fun w : ℝ≥0 => (w : ℝ)) (𝓝 v) (𝓝 (v : ℝ)) := fun v => NNReal.continuous_coe.tendsto v
  refine ⟨fun v => ?_, fun v => ?_⟩
  · refine (hy.1 (v : ℝ)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨(hc v).mono_left nhdsWithin_le_nhds, ?_⟩)
    filter_upwards [self_mem_nhdsWithin] with w hw using NNReal.coe_lt_coe.2 hw
  · obtain ⟨l, hl⟩ := hy.2 (v : ℝ)
    refine ⟨l, hl.comp (tendsto_nhdsWithin_iff.2 ⟨(hc v).mono_left nhdsWithin_le_nhds, ?_⟩)⟩
    filter_upwards [self_mem_nhdsWithin] with w hw using NNReal.coe_lt_coe.2 hw

theorem cadlag_net {x : HField × Curve} {e : Side} {F : For.Forest γ e.opp} (h : IsCadlag (sideCode γ x e F).path) :
    IsCadlag (netPath γ x e) := by
  have h1 := cadlag_half h
  have e1 : (fun v : ℝ≥0 => (sideCode γ x e F).path v) = netPath γ x e := funext fun v => by
    show (if 0 ≤ (v : ℝ) then netPath γ x e (v : ℝ).toNNReal else _) = _
    rw [ite_eq_left (show (0 : ℝ) ≤ (v : ℝ) from v.2), Real.toNNReal_coe]
  rwa [e1] at h1

/-- **The upper surface with its chord is read from the code.** -/
theorem exists_upper (hγ : Range γ) : ∃ U : Code γ → DBead γ 1, Measurable U ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve} {F : (e : Side) → Ω → For.Forest γ e.opp},
      Full γ P h c F → ∀ᵐ ω ∂P, U (codeOf γ (h ω, c ω) fun e => F e ω) = deco γ (h ω, c ω) := by
  choose Θ hΘ hΘ' using fun e => ae_cutList hγ e
  obtain ⟨-, Φ, hΦ, hΦ'⟩ := (MoT.Sk28.join28_1_forest γ 0 0 hγ (MoT.S33P4.crit_nonpos hγ) (MoT.S33P4.crit_nonpos hγ)).2.2.2
  have hl : ∀ e, Measurable fun s : Code γ => posPart (s e).list := fun e => by
    have hc : Measurable fun s : SideCode γ => (s.path, s.list) := comap_measurable _
    exact measurable_posPart.comp ((measurable_snd.comp hc).comp (measurable_pi_apply e))
  have hs : ∀ e : Side, Measurable fun s : Code γ => For.forested (Θ e (posPart (s e).list)) := fun e =>
    For.measurable_forested.comp ((hΘ e).comp (hl e))
  refine ⟨fun s => head (Φ (For.forested (Θ .left (posPart (s .left).list)), For.forested (Θ .right (posPart (s .right).list)))),
    measurable_head.comp (hΦ.comp ((hs .left).prodMk (hs .right))), fun {Ω _ P h c F} H => ?_⟩
  have key : ∀ e, ∀ᵐ ω ∂P, Θ e (posPart (codeOf γ (h ω, c ω) (fun e => F e ω) e).list) = sideRec γ (h ω, c ω) e := fun e => by
    filter_upwards [hΘ' e H.setting, (MoT.S35J1.code_law hγ H).2.1] with ω g1 g2
    have g3 : IsCadlag (sideCode γ (h ω, c ω) e (F e ω)).path := by
      have := (g2 e).2.1
      cases e <;> exact this
    show Θ e (posPart (sideCode γ (h ω, c ω) e (F e ω)).list) = _
    rw [posPart_code (cadlag_net g3), ← g1.2]; exact g1.1
  filter_upwards [key .left, key .right, HasLawOn.ae (one_law hγ H.setting) hΦ'] with ω g1 g2 g3
  rw [g1, g2, ← head_beads γ (h ω, c ω), ← g3]
  rfl

end MoT.S35Z2A
