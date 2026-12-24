import MoT.Sk31Def
import MoT.Pf.S27_F1a
import MoT.Pf.S27_F1c

/-! # Definitions and lemmas for `S31B5BA` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S31B5B

open MoT.Zip MoT.Sk31
open MoT.Pf.S27_F1 (Sn Phi un un_pos mm IntSt PiSt shiftM)

/-! ## Lists without marks -/

section Lists
variable {𝓓 : Type} [MeasurableSpace 𝓓]

theorem measurable_unmark : Measurable fun q : ℝ≥0 × ℝ × 𝓓 => (q.1, q.2.1) := measurable_fst.prodMk (measurable_fst.comp measurable_snd)

/-- The times and the sizes of a list. -/
def pr (N : Measure (ℝ≥0 × ℝ × 𝓓)) : Measure (ℝ≥0 × ℝ) := N.map fun q => (q.1, q.2.1)

theorem measurable_pr : Measurable (pr (𝓓 := 𝓓)) := Measure.measurable_map _ measurable_unmark

theorem pr_mark (J : Set ℝ≥0) (y : ℝ≥0 → ℝ) (m : ℝ≥0 → 𝓓) :
    pr (Lev.markMeasure J fun v => (y v, m v)) = Lev.markMeasure J y := by
  refine Measure.ext fun A hA => ?_
  unfold pr Lev.markMeasure
  rw [Measure.map_apply measurable_unmark hA, Measure.sum_apply _ (measurable_unmark hA), Measure.sum_apply _ hA]
  refine tsum_congr fun v => ?_
  rw [Measure.dirac_apply' _ (measurable_unmark hA), Measure.dirac_apply' _ hA]
  rfl

theorem pr_shift (u : ℝ≥0) (N : Measure (ℝ≥0 × ℝ × 𝓓)) : pr (shiftList u N) = shiftM u (pr N) := by
  have h1 : Measurable fun q : ℝ≥0 × ℝ × 𝓓 => (q.1 - u, q.2) := (measurable_fst.sub_const u).prodMk measurable_snd
  have h2 : MeasurableSet (Ioi u ×ˢ (univ : Set ℝ)) := measurableSet_Ioi.prod .univ
  unfold pr shiftList shiftM
  rw [Measure.map_map measurable_unmark h1, Measure.restrict_map measurable_unmark h2,
    Measure.map_map (MoT.Pf.S27_F1.measurable_shift_point u) measurable_unmark]
  have h3 : {q : ℝ≥0 × ℝ × 𝓓 | u < q.1} = (fun q : ℝ≥0 × ℝ × 𝓓 => (q.1, q.2.1)) ⁻¹' (Ioi u ×ˢ (univ : Set ℝ)) := by
    ext q; simp
  rw [h3]
  rfl

/-- The process of a list is a function of the times and sizes. -/
theorem compPath_eq (p : ℝ) (N : Measure (ℝ≥0 × ℝ × 𝓓)) (t : ℝ≥0) : compPath p N t = Phi 1 p (pr N) t := by
  unfold compPath Phi
  refine congrArg (fun F : ℕ → ℝ => limUnder atTop F) (funext fun n => ?_)
  have hA : MeasurableSet (Iic t ×ˢ Ioi (un n)) := measurableSet_Iic.prod measurableSet_Ioi
  have hs : {q : ℝ≥0 × ℝ × 𝓓 | q.1 ≤ t ∧ (1 / 2 : ℝ) ^ n < q.2.1} = (fun q : ℝ≥0 × ℝ × 𝓓 => (q.1, q.2.1)) ⁻¹' (Iic t ×ˢ Ioi (un n)) := by
    ext q; simp [un]
  have h1 : ∫ q in {q : ℝ≥0 × ℝ × 𝓓 | q.1 ≤ t ∧ (1 / 2 : ℝ) ^ n < q.2.1}, q.2.1 ∂N =
      (∫⁻ x in Iic t ×ˢ Ioi (un n), ENNReal.ofReal x.2 ∂pr N).toReal := by
    unfold pr
    rw [setLIntegral_map hA MoT.Pf.S27_F1.measurable_size measurable_unmark, ← hs, integral_eq_lintegral_of_nonneg_ae]
    · refine (ae_restrict_iff' (hs ▸ measurable_unmark hA)).2 (.of_forall fun q hq => ?_)
      exact ((un_pos n).trans hq.2).le
    · exact (measurable_fst.comp measurable_snd).aestronglyMeasurable
  rw [h1]
  unfold Sn mm un
  rw [one_mul]

/-- The compensated sums of the list are finite and converge at all times. -/
structure Conv (p : ℝ) (ν : Measure (ℝ≥0 × ℝ)) : Prop where
  fin : ∀ (n : ℕ) (t : ℝ≥0), ∫⁻ x in Iic t ×ˢ Ioi (un n), ENNReal.ofReal x.2 ∂ν ≠ ⊤
  lim : ∀ t, Tendsto (fun n => Sn 1 p ν n t) atTop (𝓝 (Phi 1 p ν t))

/-- **The process of the list after `u`.** -/
theorem comp_shift {p : ℝ} {N : Measure (ℝ≥0 × ℝ × 𝓓)} (h : Conv p (pr N)) (u t : ℝ≥0) :
    compPath p (shiftList u N) t = compPath p N (u + t) - compPath p N u := by
  rw [compPath_eq, compPath_eq, compPath_eq, pr_shift]
  refine (((h.lim (u + t)).sub (h.lim u)).congr fun n => ?_).limUnder_eq
  rw [MoT.Pf.S27_F1.Sn_window h.fin n le_self_add]
  unfold Sn
  rw [MoT.Pf.S27_F1.setLInt_shiftM, add_tsub_cancel_left]

end Lists

/-! ## Jumps -/

theorem jump_neg {x : ℝ≥0 → ℝ} (hx : IsCadlag fun t => -x t) (t : ℝ≥0) : Lev.jump (fun t => -x t) t = -Lev.jump x t := by
  unfold Lev.jump
  rcases eq_or_neBot (𝓝[<] t) with h | h
  · rw [leftLim_eq_of_eq_bot _ h, leftLim_eq_of_eq_bot _ h]; ring
  · have h1 := MoT.Pf.S27_F1.tendsto_left hx t
    have h2 : Function.leftLim x t = -Function.leftLim (fun t => -x t) t :=
      leftLim_eq_of_tendsto (h1.neg.congr fun s => neg_neg _)
    rw [h2]; ring

/-- A point of a list of marks. -/
theorem mark_pos {J : Set ℝ≥0} {y : ℝ≥0 → ℝ} {s : ℝ≥0} (hs : s ∈ J) {ε : ℝ} (hy : ε < y s) :
    1 ≤ Lev.markMeasure J y ({s} ×ˢ Ioi ε) := by
  have hA : MeasurableSet (({s} : Set ℝ≥0) ×ˢ Ioi ε) := (measurableSet_singleton s).prod measurableSet_Ioi
  unfold Lev.markMeasure
  rw [Measure.sum_apply _ hA]
  refine le_trans ?_ (ENNReal.le_tsum ⟨s, hs⟩)
  exact (Measure.dirac_apply_of_mem (show ((s : ℝ≥0), y s) ∈ ({s} : Set ℝ≥0) ×ˢ Ioi ε from ⟨rfl, hy⟩)).ge

theorem mark_le (J : Set ℝ≥0) (y : ℝ≥0 → ℝ) (s : ℝ≥0) (A : Set ℝ) (hA : MeasurableSet A) :
    Lev.markMeasure J y ({s} ×ˢ A) ≤ 1 := by
  have hA' : MeasurableSet (({s} : Set ℝ≥0) ×ˢ A) := (measurableSet_singleton s).prod hA
  unfold Lev.markMeasure
  rw [Measure.sum_apply _ hA']
  by_cases hs : s ∈ J
  · rw [tsum_eq_single (⟨s, hs⟩ : J)]
    · exact prob_le_one
    · intro v hv
      rw [Measure.dirac_apply' _ hA', indicator_of_notMem]
      exact fun h => hv (Subtype.ext h.1)
  · rw [ENNReal.tsum_eq_zero.2]
    · exact zero_le_one
    · intro v
      rw [Measure.dirac_apply' _ hA', indicator_of_notMem]
      exact fun h => hs (h.1 ▸ v.2)

theorem int_add {p : ℝ} (hp : 1 < p ∧ p < 2) : IntSt 1 p + IntSt 1 p = IntSt 2 p := by
  have h : PiSt 1 p + PiSt 1 p = PiSt 2 p := by
    unfold PiSt
    have hm : Measurable fun z : ℝ => ENNReal.ofReal (1 * Lev.cStable p * z ^ (-1 - p)) := by fun_prop
    rw [← withDensity_add_left hm]
    refine withDensity_congr_ae ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun z (hz : 0 < z) => ?_))
    have h0 : 0 ≤ 1 * Lev.cStable p * z ^ (-1 - p) :=
      mul_nonneg (by rw [one_mul]; exact (MoT.Pf.S27_F1.cStable_pos hp).le) (Real.rpow_nonneg hz.le _)
    show ENNReal.ofReal _ + ENNReal.ofReal _ = ENNReal.ofReal _
    rw [← ENNReal.ofReal_add h0 h0]
    congr 1; ring
  unfold IntSt
  rw [← Measure.prod_add, h]

/-! ## The two lists of the chord -/

variable {γ : ℝ} {x : HField × Curve} {e : Side}

/-- The time of a disk is a jump of the process. -/
theorem time_jump {y : ℝ≥0 → ℝ} {m : ℝ≥0 → For.RDisk γ}
    (h : cutList γ x e = Lev.markMeasure {u | Lev.jump y u < 0} fun u => (-Lev.jump y u, m u)) {U : Set ℂ} {b : Sweep}
    (hb : IsBubble (capOf x.2) e U b) : Lev.jump y (closeNat γ x U) < 0 := by
  have hA : MeasurableSet (({closeNat γ x U} : Set ℝ≥0) ×ˢ (univ : Set (ℝ × For.RDisk γ))) := (measurableSet_singleton _).prod .univ
  have h1 : cutList γ x e ({closeNat γ x U} ×ˢ univ) ≠ 0 := by
    unfold cutList
    rw [Measure.sum_apply _ hA]
    intro h0
    have h2 := ENNReal.tsum_eq_zero.1 h0 ⟨U, b, hb⟩
    rw [Measure.dirac_apply_of_mem (show entry γ x U _ ∈ ({closeNat γ x U} : Set ℝ≥0) ×ˢ univ from ⟨rfl, mem_univ _⟩)] at h2
    exact one_ne_zero h2
  by_contra hj
  refine h1 ?_
  rw [h]
  unfold Lev.markMeasure
  rw [Measure.sum_apply _ hA, ENNReal.tsum_eq_zero]
  intro v
  rw [Measure.dirac_apply' _ hA, indicator_of_notMem]
  intro hv
  have : (v : ℝ≥0) = closeNat γ x U := hv.1
  exact hj (this ▸ v.2)

/-- What is used of the two lists of one sample, for a fixed time `u`. -/
structure Sides (γ : ℝ) (x : HField × Curve) (u : ℝ≥0) : Prop where
  conv : ∀ e, Conv (pIdx γ) (pr (cutList γ x e))
  /-- no disk is disconnected at the fixed time `u` -/
  fixed : ∀ e U b, IsBubble (capOf x.2) e U b → closeNat γ x U ≠ u
  /-- two disks of different sides are not disconnected at the same time -/
  apart : ∀ e e' U U' b b', IsBubble (capOf x.2) e U b → IsBubble (capOf x.2) e' U' b' → closeNat γ x U = closeNat γ x U' → e = e'

end MoT.S31B5B
