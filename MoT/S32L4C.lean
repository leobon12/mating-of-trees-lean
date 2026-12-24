import MoT.S32L4B
import MoT.Sec02Def
import MoT.Pf.S27_F1a

/-!
# 32.L4, part C: the words of part B are jointly measurable, and the law of the reversed path

`Q01` is the countable set of the rational fractions of an interval; along them the supremum and the infimum of a right continuous path on
`[a,b]` are read.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S32L4

open MoT.Lev MoT.Sk31 MoT.S32L1A

/-- The rational fractions of an interval. -/
abbrev Q01 : Type := {q : ℚ≥0 // (q : ℝ≥0) ≤ 1}

instance : Nonempty Q01 := ⟨⟨0, by simp⟩⟩

variable {y : ℝ≥0 → ℝ}

/-- Values on `[a,b]` are approached along the rational fractions. -/
theorem exists_frac (h : IsCadlag y) {a b u : ℝ≥0} (hu : u ∈ Icc a b) {V : Set ℝ} (hV : V ∈ 𝓝 (y u)) :
    ∃ q : Q01, y (a + (b - a) * (q : ℚ≥0)) ∈ V := by
  rcases hu.2.eq_or_lt with rfl | hub
  · refine ⟨⟨1, by simp⟩, ?_⟩
    simpa [add_tsub_cancel_of_le hu.1] using mem_of_mem_nhds hV
  · have h1 : ∀ᶠ v in 𝓝[≥] u, y v ∈ V := (continuousWithinAt_Ioi_iff_Ici.1 (h.isRightContinuous u)).tendsto hV
    obtain ⟨c, hc, hc'⟩ := (mem_nhdsGE_iff_exists_Ico_subset).1 h1
    have hab : 0 < b - a := tsub_pos_of_lt (hu.1.trans_lt hub)
    have h2 : (u - a) / (b - a) < (min c b - a) / (b - a) := by
      refine div_lt_div_of_pos_right ?_ hab
      exact (tsub_lt_tsub_iff_right hu.1).2 (lt_min hc hub)
    obtain ⟨q, hq1, hq2⟩ := exists_nnrat_btwn h2
    rw [div_lt_iff₀ hab] at hq1
    rw [lt_div_iff₀ hab] at hq2
    have h3 : u < a + (b - a) * q := by rw [mul_comm]; exact (tsub_lt_iff_left hu.1).1 hq1
    have h4 : a + (b - a) * q < min c b := by rw [mul_comm]; exact lt_tsub_iff_left.1 hq2
    refine ⟨⟨q, ?_⟩, hc' ⟨h3.le, h4.trans_le (min_le_left _ _)⟩⟩
    have h5 : (q : ℝ≥0) * (b - a) < 1 * (b - a) := by
      rw [one_mul]; exact hq2.trans_le (tsub_le_tsub_right (min_le_right _ _) _)
    exact (lt_of_mul_lt_mul_right h5 zero_le).le

theorem frac_mem {a b : ℝ≥0} (hab : a ≤ b) (q : Q01) : a + (b - a) * (q : ℚ≥0) ∈ Icc a b :=
  ⟨le_self_add, (add_le_add_right (mul_le_of_le_one_right zero_le q.2) a).trans_eq (add_tsub_cancel_of_le hab)⟩

theorem supOn_eq (h : IsCadlag y) (s : ℝ≥0) : supOn y s = ⨆ q : Q01, y (s * (q : ℚ≥0)) := by
  have hm : ∀ q : Q01, s * (q : ℚ≥0) ≤ s := fun q => mul_le_of_le_one_right zero_le q.2
  have hb : BddAbove (range fun q : Q01 => y (s * (q : ℚ≥0))) := ⟨supOn y s, by rintro _ ⟨q, rfl⟩; exact le_supOn h (hm q)⟩
  refine le_antisymm (supOn_le fun u hu => le_of_forall_lt fun c hc => ?_) (ciSup_le fun q => le_supOn h (hm q))
  obtain ⟨q, hq⟩ := exists_frac h (a := 0) (b := s) ⟨zero_le, hu⟩ (Ioi_mem_nhds hc)
  rw [zero_add, tsub_zero] at hq
  exact lt_of_lt_of_le hq (le_ciSup hb q)

theorem infOn_eq (h : IsCadlag y) {a b : ℝ≥0} (hab : a ≤ b) : infOn y a b = ⨅ q : Q01, y (a + (b - a) * (q : ℚ≥0)) := by
  have hb : BddBelow (range fun q : Q01 => y (a + (b - a) * (q : ℚ≥0))) :=
    ⟨infOn y a b, by rintro _ ⟨q, rfl⟩; exact infOn_le h (frac_mem hab q)⟩
  refine le_antisymm (le_ciInf fun q => infOn_le h (frac_mem hab q)) (le_infOn hab fun u hu => le_of_forall_gt fun c hc => ?_)
  obtain ⟨q, hq⟩ := exists_frac h hu (Iio_mem_nhds hc)
  exact lt_of_le_of_lt (ciInf_le hb q) hq

/-! ## Joint measurability -/

variable {α : Type*} [MeasurableSpace α] {Z : α → ℝ≥0 → ℝ}

/-- The value at a measurable time is measurable. -/
theorem meas_eval (hZ : ∀ u, Measurable fun a => Z a u) (hc : ∀ a, IsCadlag (Z a)) {τ : α → ℝ≥0} (hτ : Measurable τ) :
    Measurable fun a => Z a (τ a) := by
  have h1 : Measurable fun a => (⟨Z a, hc a⟩ : CadPath ℝ) := (measurable_pi_iff.2 hZ).subtype_mk
  exact measurable_cadEval.comp (h1.prodMk hτ)

theorem meas_supOn (hZ : ∀ u, Measurable fun a => Z a u) (hc : ∀ a, IsCadlag (Z a)) {τ : α → ℝ≥0} (hτ : Measurable τ) :
    Measurable fun a => supOn (Z a) (τ a) := by
  simp only [supOn_eq (hc _)]
  exact Measurable.iSup fun q => meas_eval hZ hc (hτ.mul_const _)

theorem meas_infOn (hZ : ∀ u, Measurable fun a => Z a u) (hc : ∀ a, IsCadlag (Z a)) {τ σ : α → ℝ≥0} (hτ : Measurable τ)
    (hσ : Measurable σ) (hle : ∀ a, τ a ≤ σ a) : Measurable fun a => infOn (Z a) (τ a) (σ a) := by
  simp only [infOn_eq (hc _) (hle _)]
  exact Measurable.iInf fun q => meas_eval hZ hc (hτ.add ((hσ.sub hτ).mul_const _))

theorem leftLim_zero : Function.leftLim y 0 = y 0 := by
  have := Pf.S27_F1.jump_zero (x := y)
  rw [jump, sub_eq_zero] at this
  exact this.symm

theorem meas_leftLim (hZ : ∀ u, Measurable fun a => Z a u) (hc : ∀ a, IsCadlag (Z a)) {τ : α → ℝ≥0} (hτ : Measurable τ) :
    Measurable fun a => Function.leftLim (Z a) (τ a) := by
  have hm : ∀ n : ℕ, Measurable fun a => Z a (τ a - (1 / ((n : ℝ≥0) + 1))) := fun n => meas_eval hZ hc (hτ.sub_const _)
  refine measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.2 fun a => ?_)
  rcases eq_or_ne (τ a) 0 with h0 | h0
  · simp only [h0, zero_tsub, leftLim_zero]
    exact tendsto_const_nhds
  · have h1 : Tendsto (fun n : ℕ => τ a - (1 / ((n : ℝ≥0) + 1))) atTop (𝓝[<] (τ a)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun n => tsub_lt_self (pos_iff_ne_zero.2 h0) (by positivity)⟩
      have h2 : Tendsto (fun n : ℕ => 1 / ((n : ℝ≥0) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using (tendsto_const_nhds (x := τ a)).sub h2
    exact ((hc a).tendsto_nhdsLT_leftLim (τ a)).comp h1

theorem meas_aboveInf (hZ : ∀ u, Measurable fun a => Z a u) (hc : ∀ a, IsCadlag (Z a)) {τ : α → ℝ≥0} (hτ : Measurable τ) :
    Measurable fun a => aboveInf (Z a) (τ a) :=
  (meas_eval hZ hc hτ).sub (meas_infOn hZ hc measurable_const hτ fun _ => zero_le)

theorem meas_backAt (hZ : ∀ u, Measurable fun a => Z a u) (hc : ∀ a, IsCadlag (Z a)) (hn : ∀ a, Nice (Z a)) {τ : α → ℝ≥0}
    (hτ : Measurable τ) : Measurable fun a => backAt (Z a) (τ a) := by
  refine measurable_pi_iff.2 fun s => ?_
  simp only [backAt_eq (hc _) (hn _)]
  have h1 := meas_infOn hZ hc (measurable_const (a := (0 : ℝ≥0))) hτ fun _ => zero_le
  exact Measurable.ite (measurableSet_lt h1 (meas_infOn hZ hc (hτ.sub_const s) hτ fun _ => tsub_le_self))
    ((meas_leftLim hZ hc (hτ.sub_const s)).sub h1) measurable_const

theorem meas_cut (hZ : ∀ u, Measurable fun a => Z a u) (hc : ∀ a, IsCadlag (Z a)) {b : α → ℝ} (hb : Measurable b) :
    Measurable fun a => cut (Z a) (b a) :=
  measurable_pi_iff.2 fun s => Measurable.ite (measurableSet_lt (meas_supOn hZ hc measurable_const) hb) (hb.sub (hZ s)) measurable_const

end MoT.S32L4
