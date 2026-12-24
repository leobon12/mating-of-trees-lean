import MoT.S34J1DDef

/-!
# Section 27, two obligations of `ForOpen`

`Sk27.ae_rootLen` and `Sk27.rootLen_chart` for `γ ∈ (√2, 2)`, the range of all users. In `ForOpen` they are stated for `γ ∈ (0, 2)`; the proof goes through
24.5 (`S33P1.prop24_5`), which is stated for this range only. `S33P1.ae_nice` has almost every perimeter; a constant carries it to every perimeter.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk27

open MoT.Anc MoT.For MoT.S03A1B

variable {γ : ℝ} {h : HField}

/-- A constant multiplies the length. -/
theorem rootLen_shift (H : EdgeEvent γ univ h) (c : ℝ) :
    rootLen γ (IGBlueprint.shift h c) = ENNReal.ofReal (Real.exp (γ / 2 * c)) • rootLen γ h := by
  have h1 : QuantumZipper.IsVagueLimitOnR univ (edgeSeq γ (IGBlueprint.shift h c)) (ENNReal.ofReal (Real.exp (γ / 2 * c)) • edgeLen γ univ h) :=
    vague_smul edgeSeq_shift H.lim.1 H.lim.2.1 H.lim.2.2
  have h2 := S33P1.edgeLen_univ γ (IGBlueprint.shift h c)
  rw [← h2, ← S33P1.edgeLen_univ γ h]
  exact S03A2.Vg.unique isOpen_univ (S03A2.edgeLen_spec h1) h1

theorem nice_shift (H : S33P1.Nice γ h) (c : ℝ) : S33P1.Nice γ (IGBlueprint.shift h c) := by
  have e := rootLen_shift H.ev c
  have hc : ENNReal.ofReal (Real.exp (γ / 2 * c)) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  refine ⟨shift_edge H.ev c, ?_, fun x => ?_, fun p q hpq => ?_⟩
  · rw [e]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top H.fin
  · rw [e, Measure.smul_apply, H.atom, smul_zero]
  · rw [e]; exact ENNReal.mul_pos hc (H.supp p q hpq).ne'

/-- The perimeter of the seed is positive. -/
theorem seed_pos (hγ : γ ∈ Ioo 0 2) : ∀ᵐ h ∂diskSeed γ, 0 < perimeter γ h := by
  have h1 : diskSeed γ ≪ maxZero γ (wedgeDrift γ 2) := S04C3.norm_ac
  refine h1.ae_le ?_
  filter_upwards [((MoT.S04C1.tails hγ).2.1 _ (S34J1.drift_pos hγ)).2.1] with h hh
  exact ENNReal.toReal_pos ((hh.2.2 .left).1.trans_le le_self_add).ne' (ENNReal.add_lt_top.2 ⟨(hh.2.2 _).2, (hh.2.2 _).2⟩).ne

/-- The disks of two perimeters differ by a constant. -/
theorem diskAt_shift (hγ : γ ∈ Ioo 0 2) {l l' : ℝ} (hl : 0 < l) (hl' : 0 < l') :
    diskAt γ 2 l = (diskAt γ 2 l').map fun h => IGBlueprint.shift h ((γ / 2)⁻¹ * Real.log (l / l')) := by
  have hm : ∀ l, Measurable (resize γ l) := fun l => (S34J1.measurable_resize γ).comp measurable_prodMk_left
  have hs : Measurable fun h : HField => IGBlueprint.shift h ((γ / 2)⁻¹ * Real.log (l / l')) := S04C3.meas_shift measurable_id measurable_const
  rw [diskAt_eq_resize, diskAt_eq_resize, Measure.map_map hs (hm l')]
  refine Measure.map_congr ?_
  filter_upwards [seed_pos hγ] with h hh
  show IGBlueprint.shift h _ = IGBlueprint.shift (IGBlueprint.shift h _) _
  rw [S04C3.shift_shift, ← mul_add, ← Real.log_mul (div_pos hl' hh).ne' (div_pos hl hl').ne']
  congr 3
  field_simp

/-- **Every perimeter**: the disk has a good length on the whole line, of mass `l`. -/
theorem disk_nice (hγ : γ ∈ Ioo (√2) 2) {l : ℝ} (hl : 0 < l) :
    ∀ᵐ h ∂diskAt γ 2 l, S33P1.Nice γ h ∧ rootLen γ h univ = ENNReal.ofReal l := by
  have hγ' : γ ∈ Ioo 0 2 := S33P1.range_mem hγ
  obtain ⟨l', hl', hR⟩ := S34J1.ex_of_ae ((ae_restrict_iff' measurableSet_Ioi).1 (S33P1.ae_reg hγ')) one_pos
  have h0 : 0 < l' := hl'.1
  set c := (γ / 2)⁻¹ * Real.log (l / l') with hc
  let e : HField ≃ᵐ HField :=
    { toFun := fun h => IGBlueprint.shift h c
      invFun := fun h => IGBlueprint.shift h (-c)
      left_inv := fun h => by show IGBlueprint.shift (IGBlueprint.shift h c) (-c) = h; rw [S04C3.shift_shift, add_neg_cancel, S34J1.shift_zero']
      right_inv := fun h => by show IGBlueprint.shift (IGBlueprint.shift h (-c)) c = h; rw [S04C3.shift_shift, neg_add_cancel, S34J1.shift_zero']
      measurable_toFun := S04C3.meas_shift measurable_id measurable_const
      measurable_invFun := S04C3.meas_shift measurable_id measurable_const }
  rw [diskAt_shift hγ' hl h0]
  refine (e.measurableEmbedding.ae_map_iff (μ := diskAt γ 2 l')).2 ?_
  filter_upwards [S33P1.ae_nice hγ h0 (hR h0)] with h hh
  refine ⟨nice_shift hh.1 c, ?_⟩
  show rootLen γ (IGBlueprint.shift h c) univ = _
  have hg : γ / 2 ≠ 0 := by linarith [hγ'.1]
  rw [rootLen_shift hh.1.ev, Measure.smul_apply, hh.2, smul_eq_mul, ← ENNReal.ofReal_mul (Real.exp_pos _).le, hc, mul_inv_cancel_left₀ hg,
    Real.exp_log (div_pos hl h0), div_mul_cancel₀ _ h0.ne']

/-- **`Sk27.ae_rootLen` on the range of the text.** -/
theorem ae_rootLen (hγ : γ ∈ Ioo (√2) 2) {l : ℝ} (hl : 0 < l) :
    ∀ᵐ h ∂diskAt γ 2 l, QuantumZipper.IsVagueLimitOnR univ (lenSeq γ h) (rootLen γ h) ∧ rootLen γ h univ = ENNReal.ofReal l ∧
      diffuseSupport univ (rootLen γ h) ∧ rootLen γ h = qLen γ h := by
  filter_upwards [disk_nice hγ hl] with h hh
  refine ⟨?_, hh.2, ⟨hh.1.atom, fun B _ hB hn => hh.1.pos hB hn⟩, hh.1.whole⟩
  have h1 := hh.1.ev.lim
  rw [S33P1.edgeLen_univ] at h1
  have e : edgeSeq γ h = lenSeq γ h := edgeSeq_half γ h
  rwa [e] at h1

end MoT.Sk27
