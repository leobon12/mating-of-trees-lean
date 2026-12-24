import MoT.S27ISDef
import MoT.S27O3N
import MoT.S27OBB
import MoT.S27OCC

/-!
# S27IS, part D: the two placements with line and roots (Lemma 27.5)

`twin_lined`: the map of `S27O3.Twin.same` keeps the length coordinate of the line and the roots. `couple`: a joint law of the two placements under which
the two forested lines are almost surely the same surface with line and roots.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Classical

namespace MoT.S27IS

open MoT.Lev MoT.For MoT.S27F6 MoT.S27OA MoT.S27O3

variable {γ : ℝ} {s s' : Side} {F : Forest γ s} {F' : Forest γ s'} {E E' : ℝ≥0 → ℝ≥0}

/-- The position `y` of the line has all projections at the roots. -/
theorem line_at (H : Reg F) {y : ℝ} (hy : 0 ≤ y) : linePos γ bare F y = (y, fun _ => pt 0, fun _ _ => pole) := S27OC.line_flat H hy

theorem Ps_line (y : ℝ) : Ps F F' E' (y, fun _ => pt 0, fun _ _ => pole) = (y, fun _ => pt 0, fun _ _ => pole) := by
  refine Prod.ext rfl (Prod.ext rfl (funext fun e => funext fun r => ?_))
  show Function.update (fun _ _ => pole) s' (fun r => if r ∈ jumps F'.path then pole else pole) e r = pole
  by_cases he : e = s'
  · subst he; simp
  · rw [Function.update_of_ne he]

theorem twin_lined (T : Twin F F' E E') (H : Reg F) (H' : Reg F') (hd : ∀ t, t ∈ closure (jumps F.path)) (hd' : ∀ t, t ∈ closure (jumps F'.path)) :
    SameLined F F' := by
  let Φ : filled F ≃ₜ filled F' :=
    { toFun := fun p => ⟨Ps F F' E' p, T.mapsTo H H' hd p.2⟩
      invFun := fun p => ⟨Ps F' F E p, T.symm.mapsTo H' H hd' p.2⟩
      left_inv := fun p => Subtype.ext (T.left_inv H p.2)
      right_inv := fun p => Subtype.ext (T.symm.left_inv H' p.2)
      continuous_toFun := ((Ps_cont F F' E').comp continuous_subtype_val).subtype_mk _
      continuous_invFun := ((Ps_cont F' F E).comp continuous_subtype_val).subtype_mk _ }
  let ε : {v // v ∈ jumps F.path} ≃ {v // v ∈ jumps F'.path} :=
    { toFun := fun v => ⟨E v, (T.maps v v.2).1⟩
      invFun := fun v => ⟨E' v, (T.maps' v v.2).1⟩
      left_inv := fun v => Subtype.ext (T.maps v v.2).2
      right_inv := fun v => Subtype.ext (T.maps' v v.2).2 }
  let I := Equiv.ofBijective _ (ix_bij F)
  let I' := Equiv.ofBijective _ (ix_bij F')
  have hI : ∀ v, ((I.symm.trans ε).trans I') (ix F v) = ix F' (ε v) := fun v => by
    show I' (ε (I.symm (I v))) = _
    rw [I.symm_apply_apply]; rfl
  refine ⟨Φ, (I.symm.trans ε).trans I', ⟨Subtype.ext (Ps_origin (F := F)), fun i => ⟨id, confOnto_id, ?_, fun z hz => ?_⟩⟩, fun y hy => ?_, fun v hv => ?_⟩
  · obtain ⟨v, rfl⟩ := I.surjective i
    rw [chg_id]
    refine (ix_field F v).trans (Eq.trans ?_ (congrArg (glued γ bare (only s' F')).field (hI v)).symm)
    exact (congrArg RDisk.rep (T.disk v v.2).symm).trans (ix_field F' (ε v)).symm
  · obtain ⟨v, rfl⟩ := I.surjective i
    refine (congrArg Φ (ix_chart F v hz)).trans (Eq.trans ?_ (congrArg (fun j => (glued γ bare (only s' F')).chart j z) (hI v)).symm)
    refine Eq.trans ?_ (ix_chart F' (ε v) hz).symm
    exact Subtype.ext (T.disk_pt v.2 (pt z))
  · refine ⟨contour_sub H _, ?_⟩
    show Ps F F' E' (linePos γ bare F y) = _
    rw [line_at H hy, line_at H' hy, Ps_line]
  · refine ⟨E v, (T.maps v hv).1, ⟨_, _, hI ⟨v, hv⟩⟩, disk_sub H hv (mem_image_of_mem _ S27OB.pole_mem), ?_⟩
    exact T.disk_pt hv pole

/-- **The two placements on one probability space**: almost surely the same surface with line and roots. -/
theorem couple (hγ : γ ∈ Ioo (√2) 2) : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (X : Ω → Forest γ .left) (Y : Ω → Forest γ .right), HasLawOn P X (forestLaw γ .left) ∧ HasLawOn P Y (forestLaw γ .right) ∧
      ∀ᵐ ω ∂P, Proper (X ω) ∧ Proper (Y ω) ∧ SameLined (X ω) (Y ω) := by
  have hs : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have ho : StandardBorelSpace (Option (ℝ × ℝ × HField)) := IGBlueprint.Lib.N79_1Std.option_standard
  have hR : StandardBorelSpace RawForest := inferInstanceAs (StandardBorelSpace (ℕ → Option (ℝ × ℝ × HField)))
  obtain ⟨K, hK, D, -, hD, hdisk⟩ := MoT.S27FO.l1_hasMarks hγ
  have hp := index_range hγ
  have hX := (MoT.S27FO.l1_path hγ).2
  have hB := smp_ae hp hX hD
  have hT : ∀ s : Side, AEMeasurable (toForest γ s) (rawForest γ) := fun s => MoT.Pf.S27_L1.aemeasurable_toForest hγ
  let Gd (s : Side) (r : RawForest) : Prop := Reg (toForest γ s r) ∧ (toForest γ s r).Good ∧ Bands (rawPath (4 / γ ^ 2) r) ∧
    ∀ v ∈ jumps (rawPath (4 / γ ^ 2) r), (toForest γ s r).disk v = RDisk.mk γ (D v r)
  have hG : ∀ s, ∀ᵐ r ∂rawForest γ, Gd s r := fun s => by
    filter_upwards [ae_of_ae_map (hT s) (ae_reg (s := s) hγ), ae_of_ae_map (hT s) (ae_good (s := s) hγ), hB, hdisk] with r a b c d
    exact ⟨a, b, c.2, fun v hv => d v hv s⟩
  obtain ⟨ρ, h1, h2, h3⟩ := exists_couple (stable0 hp hX hD).symm
  have hρ : IsProbabilityMeasure ρ := ⟨by
    rw [← preimage_univ (f := Prod.fst), ← Measure.map_apply measurable_fst .univ, h1, measure_univ]⟩
  have key : ∀ {s : Side} {f : RawForest × RawForest → RawForest}, Measurable f → ρ.map f = rawForest γ →
      HasLawOn ρ (fun x => toForest γ s (f x)) (forestLaw γ s) := fun {s f} hf h => by
    have k : AEMeasurable (toForest γ s) (ρ.map f) := by rw [h]; exact hT s
    refine ⟨k.comp_measurable hf, ?_⟩
    have := AEMeasurable.map_map_of_aemeasurable k hf.aemeasurable
    rw [h] at this; exact this.symm
  refine ⟨RawForest × RawForest, inferInstance, ρ, hρ, _, _, key measurable_fst h1, key measurable_snd h2, ?_⟩
  filter_upwards [h3, ae_of_ae_map measurable_fst.aemeasurable (h1 ▸ hG .left), ae_of_ae_map measurable_snd.aemeasurable (h2 ▸ hG .right)]
    with x he ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩
  refine ⟨(wellFormed a1 (dense_of a2)).forest _ _ (only_self (toForest γ .left x.1)), (wellFormed b1 (dense_of b2)).forest _ _ (only_self (toForest γ .right x.2)), ?_⟩
  exact twin_lined (twin_of (d := fun v => D v x.1) (d' := fun v => D v x.2) a1 b1 a3 b3 a4 b4 he) a1 b1 (dense_of a2) (dense_of b2)

theorem measurable_lined (s : Side) : Measurable (lined : Forest γ s → LinedSurf γ) :=
  measurable_iff_le_map.2 (iInf_le (fun s : Side => MeasurableSpace.map (lined : Forest γ s → LinedSurf γ) inferInstance) s)

end MoT.S27IS
