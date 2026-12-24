import MoT.Sk31Def
import MoT.Pf.S27_F1c

/-!
# Piece 31.B2b, part A: the compensated sum of a list, and of the shifted list

`proj N` forgets the marks. `comp_eq`: `Zip.compPath` is the compensated sum `Phi` of 27.F1. `phi_shift`: the sum of the list after `u` is the
increment after `u`. `Reg`: the event on which this can be used at the times `u + q`, `q` rational; it is Borel.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S31B2B

open MoT.Lev MoT.Sk31
open MoT.Pf.S27_F1 (un un_pos Sn Phi mm Sn_window setLInt_shiftM measurable_size measurable_Sn measurable_setLInt)

variable {S 𝓓 : Type} [MeasurableSpace S] [MeasurableSpace 𝓓]

/-! ## Sums of point masses -/

theorem measurable_back (u : ℝ≥0) : Measurable fun q : ℝ≥0 × S => (q.1 - u, q.2) := (measurable_fst.sub_const u).prodMk measurable_snd

theorem measurableSet_late (u : ℝ≥0) : MeasurableSet {q : ℝ≥0 × S | u < q.1} := measurableSet_lt measurable_const measurable_fst

theorem shift_sum {ι : Type*} (u : ℝ≥0) (f : ι → ℝ≥0 × S) :
    shiftList u (Measure.sum fun i => Measure.dirac (f i)) =
      Measure.sum fun i : {i // u < (f i).1} => Measure.dirac ((f i).1 - u, (f i).2) := by
  ext A hA
  have h1 := measurable_back (S := S) u hA
  unfold shiftList
  rw [Measure.map_apply (measurable_back u) hA, Measure.restrict_apply h1, Measure.sum_apply _ (h1.inter (measurableSet_late u)), Measure.sum_apply _ hA]
  refine Eq.trans (tsum_subtype_eq_of_support_subset (s := {i | u < (f i).1}) fun i hi => ?_).symm (tsum_congr fun i => ?_)
  · by_contra h2
    refine hi ((Measure.dirac_apply' _ (h1.inter (measurableSet_late u))).trans ?_)
    exact indicator_of_notMem (fun h3 => h2 h3.2) _
  · rw [Measure.dirac_apply' _ (h1.inter (measurableSet_late u)), Measure.dirac_apply' _ hA]
    by_cases h2 : ((f i).1 - u, (f i).2) ∈ A
    · have h3 : f i ∈ (fun q : ℝ≥0 × S => (q.1 - u, q.2)) ⁻¹' A ∩ {q | u < q.1} := ⟨h2, i.2⟩
      rw [indicator_of_mem h2, indicator_of_mem h3]; rfl
    · rw [indicator_of_notMem h2, indicator_of_notMem fun h3 => h2 h3.1]

/-- The times and sizes of a list. -/
def proj (N : Measure (ℝ≥0 × ℝ × 𝓓)) : Measure (ℝ≥0 × ℝ) := N.map fun q => (q.1, q.2.1)

theorem measurable_drop : Measurable fun q : ℝ≥0 × ℝ × 𝓓 => (q.1, q.2.1) := by fun_prop

theorem measurable_proj : Measurable (proj : Measure (ℝ≥0 × ℝ × 𝓓) → _) := Measure.measurable_map _ measurable_drop

theorem proj_sum {ι : Type*} (f : ι → ℝ≥0 × ℝ × 𝓓) :
    proj (Measure.sum fun i => Measure.dirac (f i)) = Measure.sum fun i => Measure.dirac ((f i).1, (f i).2.1) := by
  ext A hA
  unfold proj
  rw [Measure.map_apply measurable_drop hA, Measure.sum_apply _ (measurable_drop hA), Measure.sum_apply _ hA]
  refine tsum_congr fun i => ?_
  rw [Measure.dirac_apply' _ (measurable_drop hA), Measure.dirac_apply' _ hA]; rfl

theorem proj_shift (u : ℝ≥0) (N : Measure (ℝ≥0 × ℝ × 𝓓)) : proj (shiftList u N) = shiftList u (proj N) := by
  unfold proj shiftList
  rw [Measure.map_map measurable_drop (measurable_back u), Measure.restrict_map measurable_drop (measurableSet_late u),
    Measure.map_map (measurable_back u) measurable_drop]
  rfl

/-! ## The compensated sum -/

theorem comp_eq (p : ℝ) (N : Measure (ℝ≥0 × ℝ × 𝓓)) (t : ℝ≥0) : Zip.compPath p N t = Phi 1 p (proj N) t := by
  unfold Zip.compPath Phi
  congr 1
  funext n
  have hs : {q : ℝ≥0 × ℝ × 𝓓 | q.1 ≤ t ∧ (1 / 2 : ℝ) ^ n < q.2.1} = (fun q : ℝ≥0 × ℝ × 𝓓 => (q.1, q.2.1)) ⁻¹' (Iic t ×ˢ Ioi (un n)) := by
    ext q; rfl
  have hA : MeasurableSet (Iic t ×ˢ Ioi (un n) : Set (ℝ≥0 × ℝ)) := measurableSet_Iic.prod measurableSet_Ioi
  have h1 : ∫ q in {q : ℝ≥0 × ℝ × 𝓓 | q.1 ≤ t ∧ (1 / 2 : ℝ) ^ n < q.2.1}, q.2.1 ∂N =
      (∫⁻ x in Iic t ×ˢ Ioi (un n), ENNReal.ofReal x.2 ∂proj N).toReal := by
    rw [hs, integral_eq_lintegral_of_nonneg_ae]
    · unfold proj
      rw [setLIntegral_map hA measurable_size measurable_drop]
    · refine (ae_restrict_iff' (measurable_drop hA)).2 (.of_forall fun q hq => ?_)
      exact (un_pos n).le.trans (le_of_lt hq.2)
    · exact (by fun_prop : Measurable fun q : ℝ≥0 × ℝ × 𝓓 => q.2.1).aestronglyMeasurable
  rw [h1]
  unfold Sn mm un
  rw [one_mul]

/-- Up to every time the sum of the sizes above every level is finite. -/
def Fin (ν : Measure (ℝ≥0 × ℝ)) : Prop := ∀ (n : ℕ) (t : ℝ≥0), ∫⁻ x in Iic t ×ˢ Ioi (un n), ENNReal.ofReal x.2 ∂ν ≠ ⊤

/-- The compensated sums converge at the time `t`. -/
def Conv (p : ℝ) (ν : Measure (ℝ≥0 × ℝ)) (t : ℝ≥0) : Prop := ∃ l, Tendsto (fun n => Sn 1 p ν n t) atTop (𝓝 l)

theorem phi_shift {p : ℝ} {ν : Measure (ℝ≥0 × ℝ)} (hf : Fin ν) {u t : ℝ≥0} (h1 : Conv p ν u) (h2 : Conv p ν (u + t)) :
    Phi 1 p (shiftList u ν) t = Phi 1 p ν (u + t) - Phi 1 p ν u := by
  obtain ⟨l, hl⟩ := h1
  obtain ⟨m, hm⟩ := h2
  have e : shiftList u ν = MoT.Pf.S27_F1.shiftM u ν := by
    unfold shiftList MoT.Pf.S27_F1.shiftM
    congr 2
    ext q; simp
  unfold Phi
  rw [hl.limUnder_eq, hm.limUnder_eq]
  refine ((hm.sub hl).congr fun n => ?_).limUnder_eq
  rw [Sn_window hf n le_self_add, e]
  unfold Sn
  rw [setLInt_shiftM, add_tsub_cancel_left]

/-- The event used for the list of a side. -/
def Reg (p : ℝ) (u : ℝ≥0) : Set (Measure (ℝ≥0 × ℝ)) := {ν | Fin ν ∧ ∀ q : ℚ≥0, Conv p ν (u + (q : ℝ≥0))}

theorem measurableSet_reg (p : ℝ) (u : ℝ≥0) : MeasurableSet (Reg p u) := by
  have h1 : MeasurableSet {ν : Measure (ℝ≥0 × ℝ) | Fin ν} := by
    have e : {ν : Measure (ℝ≥0 × ℝ) | Fin ν} = ⋂ n : ℕ, ⋂ k : ℕ, {ν | ∫⁻ x in Iic (k : ℝ≥0) ×ˢ Ioi (un n), ENNReal.ofReal x.2 ∂ν ≠ ⊤} := by
      ext ν
      simp only [mem_iInter, mem_ofPred_eq]
      refine ⟨fun h n k => h n k, fun h n t => ?_⟩
      obtain ⟨k, hk⟩ := exists_nat_ge t
      exact ne_top_of_le_ne_top (h n k) (lintegral_mono_set (prod_mono (Iic_subset_Iic.2 hk) le_rfl))
    rw [e]
    exact .iInter fun n => .iInter fun k => (measurable_setLInt (measurableSet_Iic.prod measurableSet_Ioi)) (measurableSet_singleton ⊤).compl
  have h2 : MeasurableSet {ν : Measure (ℝ≥0 × ℝ) | ∀ q : ℚ≥0, Conv p ν (u + (q : ℝ≥0))} := by
    rw [ofPred_forall]
    exact .iInter fun q => measurableSet_exists_tendsto fun n => measurable_Sn 1 p n _
  exact h1.inter h2

theorem exists_rat {a b : ℝ≥0} (h : a < b) : ∃ q : ℚ≥0, a < (q : ℝ≥0) ∧ (q : ℝ≥0) < b := by
  obtain ⟨q, h0, h1, h2⟩ := (NNReal.lt_iff_exists_rat_btwn a b).1 h
  lift q to ℚ≥0 using h0
  have e : ((q : ℚ≥0) : ℝ≥0) = Real.toNNReal ((q : ℚ) : ℝ) := by
    apply NNReal.coe_injective
    rw [Real.coe_toNNReal _ (by positivity)]
    push_cast; rfl
  exact ⟨q, by rw [e]; exact h1, by rw [e]; exact h2⟩

/-- Two functions which are right continuous are equal if they agree at the rational times. -/
theorem eq_of_rat {f g : ℝ≥0 → ℝ} (hf : ∀ t, ContinuousWithinAt f (Ioi t) t) (hg : ∀ t, ContinuousWithinAt g (Ioi t) t)
    (h : ∀ q : ℚ≥0, f (q : ℝ≥0) = g (q : ℝ≥0)) : f = g := by
  funext t
  have h1 : ∃ᶠ s in 𝓝[>] t, f s = g s := by
    rw [frequently_iff]
    intro U hU
    obtain ⟨b, hb, hb'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hU
    obtain ⟨q, h1, h2⟩ := exists_rat (show t < b from hb)
    exact ⟨q, hb' ⟨h1, h2⟩, h q⟩
  by_contra hne
  have h2 : ∀ᶠ s in 𝓝[>] t, f s - g s ≠ 0 := ((hf t).sub (hg t)).eventually_ne (sub_ne_zero.2 hne)
  obtain ⟨s, h3, h4⟩ := (h1.and_eventually h2).exists
  exact h4 (sub_eq_zero.2 h3)

end MoT.S31B2B
