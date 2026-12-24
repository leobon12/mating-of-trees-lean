import MoT.S24N6CC
import MoT.Pf.S24_N6a

/-!
# 24.N6b1, part E: the tag on one path, as an integral over the beads

`Y ∫_0^1 G(data) du` is the sum over the entries of the prefix of the integrals of `G` against their right lengths (`sum_formula`); with the weight `e^{-X}` this is
the integrand of `Pf.S24_N6a.chain_prefix_tilt` for the point measure `pts r` of the list with labels in `ℝ≥0` (`path_formula`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S24N6C

open MoT.Lev MoT.Sk24 MoT.POIA MoT.Pf.S24_N6a

/-- The values of the tag data. -/
abbrev Val : Type := (Dec hWin 1 × ℝ) × (Measure (ℝ × Dec hWin 1) × Measure (ℝ × Dec hWin 1))

/-- The entries `n` of the prefix up to `s`. -/
def inPre (r : Lst) (s : ℝ) (n : ℕ) : Prop := occ r n ∧ lab r n < s

section Sum

variable {γ : ℝ} {r : Lst} {s : ℝ≥0}

theorem bankLen_neg (γ : ℝ) (h : HField) : bankLen γ h .right (Iic 0) = 0 := by
  rw [bankLen, Measure.restrict_apply measurableSet_Iic, Iic_inter_Ioi, Ioc_self, measure_empty]

/-- One bead: the uniform point of its interval is a point from its right length. -/
theorem one_bead {h : HField} (hf : bankTotal γ h .right ≠ ⊤) (b : ℝ) {f : ℝ → ℝ≥0∞} (hm : Measurable f) :
    ∫⁻ y in Ioo b (b + (bankTotal γ h .right).toReal), f (quant (bankLen γ h .right) (y - b)) = ∫⁻ x, f x ∂bankLen γ h .right := by
  have : IsFiniteMeasure (bankLen γ h .right) := ⟨hf.lt_top⟩
  have hq : Measurable (quant (bankLen γ h .right)) := (measurable_quant γ).comp (measurable_const.prodMk measurable_id)
  have e1 := lintegral_sub_right_eq_self (μ := (volume : Measure ℝ))
    ((Ioo 0 (bankTotal γ h .right).toReal).indicator fun t => f (quant (bankLen γ h .right) t)) b
  rw [lintegral_indicator measurableSet_Ioo] at e1
  conv_rhs => rw [← map_quant (bankLen_neg γ h) hq, lintegral_map hm hq]
  refine Eq.trans ?_ e1
  rw [← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun y => ?_
  have e2 : y ∈ Ioo b (b + (bankTotal γ h .right).toReal) ↔ y - b ∈ Ioo 0 (bankTotal γ h .right).toReal := by
    simp only [mem_Ioo]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  by_cases hy : y ∈ Ioo b (b + (bankTotal γ h .right).toReal)
  · rw [indicator_of_mem hy, indicator_of_mem (e2.1 hy)]
  · rw [indicator_of_notMem hy, indicator_of_notMem fun h' => hy (e2.2 h')]

/-- **The tag as a sum over the beads.** -/
theorem sum_formula (hl : ∀ n m, occ r n → occ r m → lab r n = lab r m → n = m) (hs : ∀ m, lab r m ≠ s) (hf : tot γ .right r s ≠ ⊤)
    (h0 : 0 < (tot γ .right r s).toReal) {G : Val → ℝ≥0∞} (hG : Measurable G) {D : ℝ → Val}
    (hD : ∀ u n, ((r, s), u) ∈ hit γ n → D u = val γ n ((r, s), u)) :
    ENNReal.ofReal (tot γ .right r s).toReal * ∫⁻ u in Icc (0 : ℝ) 1, G (D u) = ∑' n, if inPre r s n then
      ∫⁻ x, G ((entry r n, x), (part r 0 (lab r n), part r (lab r n) s)) ∂bankLen γ (entry r n).1 .right else 0 := by
  set Y := (tot γ .right r s).toReal with hY
  have h1 := uniform_scale h0 fun y => G (D (y / Y))
  simp only [mul_div_cancel_right₀ _ h0.ne'] at h1
  have hb : below (occ r) (lab r) (len γ .right r) s = ENNReal.ofReal Y := by
    rw [hY, ENNReal.ofReal_toReal hf]; exact (upto_eq_below hs).symm
  rw [h1, cover hl hb, lintegral_sum_measure]
  refine tsum_congr fun n => ?_
  by_cases hn : inPre r s n
  · rw [ite_eq_left hn, ite_eq_left (show occ r n ∧ lab r n < s from hn)]
    have hu : upto (occ r) (lab r) (len γ .right r) (lab r n) ≠ ⊤ :=
      ne_top_of_le_ne_top (hb ▸ ENNReal.ofReal_ne_top) (upto_le_below hn.2)
    have he : upto (occ r) (lab r) (len γ .right r) (lab r n) = beg γ r n + len γ .right r n := upto_eq hl hn.1
    have hbt : beg γ r n ≠ ⊤ := ne_top_of_le_ne_top hu (he ▸ le_self_add)
    have hlt : len γ .right r n ≠ ⊤ := ne_top_of_le_ne_top hu (he ▸ le_add_self)
    have e : seg (occ r) (lab r) (len γ .right r) n = Ioo (beg γ r n).toReal ((beg γ r n).toReal + (bankTotal γ (entry r n).1 .right).toReal) := by
      rw [seg, he, ENNReal.toReal_add hbt hlt]; rfl
    have hm : Measurable fun x => G ((entry r n, x), (part r 0 (lab r n), part r (lab r n) s)) :=
      hG.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)
    rw [← one_bead (γ := γ) hlt (beg γ r n).toReal hm, ← e]
    refine setLIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
    have hy' : y / Y * Y = y := div_mul_cancel₀ y h0.ne'
    have hh : ((r, s), y / Y) ∈ hit γ n := ⟨hn.1, hn.2, hs, by
      show y / Y * Y ∈ _
      rw [hy']; exact hy⟩
    show G (D (y / Y)) = _
    rw [hD _ n hh, val]
    show G ((_, quant _ (y / Y * Y - _)), _) = _
    rw [hy']
  · rw [ite_eq_right hn, ite_eq_right (show ¬(occ r n ∧ lab r n < s) from hn), lintegral_zero_measure]

end Sum

/-! ## The list as a point measure with labels in `ℝ≥0` -/

/-- The point measure of the list, labels in `ℝ≥0`. -/
def pts (r : Lst) : Measure (ℝ≥0 × Dec hWin 1) := (pointMeasure r).map fun p => (p.1.toNNReal, p.2)

/-- Labels as real numbers. -/
def up (m : Measure (ℝ≥0 × Dec hWin 1)) : Measure (ℝ × Dec hWin 1) := m.map fun p => ((p.1 : ℝ), p.2)

theorem measurable_down : Measurable fun p : ℝ × Dec hWin 1 => (p.1.toNNReal, p.2) := (measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd
theorem measurable_lift : Measurable fun p : ℝ≥0 × Dec hWin 1 => ((p.1 : ℝ), p.2) := measurable_fst.coe_nnreal_real.prodMk measurable_snd

theorem measurable_up : Measurable up := Measure.measurable_map _ measurable_lift

theorem pts_eq (r : Lst) : pts r = pointMeasure fun n => (r n).map fun p => (p.1.toNNReal, p.2) :=
  (S04C2B.pointMeasure_map r measurable_down).symm

section Points

variable {r : Lst} (hp : ∀ n, occ r n → 0 < lab r n)
include hp

theorem lintegral_pts (s : ℝ≥0) {f : ℝ≥0 × Dec hWin 1 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p in {p | p.1 < s}, f p ∂pts r = ∑' n, if inPre r s n then f ((lab r n).toNNReal, entry r n) else 0 := by
  rw [← lintegral_indicator (measurableSet_lab s), pts_eq, S04C2B.lintegral_pointMeasure _ (hf.indicator (measurableSet_lab s))]
  refine tsum_congr fun n => ?_
  cases h : r n with
  | none => simp [inPre, occ, h]
  | some p =>
    have h0 : occ r n := by simp [occ, h]
    have h1 := hp n h0
    have el : lab r n = p.1 := by simp [lab, h]
    have ee : entry r n = p.2 := by simp [entry, h]
    rw [el] at h1
    simp only [Option.map_some, Option.elim_some, inPre, h0, true_and, el, ee, Set.indicator, mem_ofPred_eq]
    exact if_congr (Real.toNNReal_lt_iff_lt_coe h1.le) rfl rfl

theorem up_before (a : ℝ≥0) : up (chainBefore (pts r) a) = part r 0 a := by
  rw [chainBefore, pts_eq, ← S04C2B.pointMeasure_filter _ (measurableSet_lab a), up, ← S04C2B.pointMeasure_map _ measurable_lift, part]
  congr 1
  funext n
  unfold between
  cases h : r n with
  | none => rfl
  | some p =>
    have h1 : 0 < p.1 := by have := hp n (by simp [occ, h]); simpa [lab, h] using this
    by_cases h2 : p.1 < a
    · have h3 : p.1.toNNReal < a := (Real.toNNReal_lt_iff_lt_coe h1.le).2 h2
      simp [h1, h2, h3, h1.le]
    · have h3 : ¬p.1.toNNReal < a := fun h4 => h2 ((Real.toNNReal_lt_iff_lt_coe h1.le).1 h4)
      simp [h2, h3]

theorem up_between (a s : ℝ≥0) : up (chainBetween (pts r) a s) = part r a s := by
  have hm : MeasurableSet {p : ℝ≥0 × Dec hWin 1 | a < p.1 ∧ p.1 < s} :=
    (measurable_fst measurableSet_Ioi).inter (measurable_fst measurableSet_Iio)
  rw [chainBetween, pts_eq, ← S04C2B.pointMeasure_filter _ hm, ← S04C2B.pointMeasure_map _ (measurable_shift a), up,
    ← S04C2B.pointMeasure_map _ measurable_lift, part]
  congr 1
  funext n
  unfold between
  cases h : r n with
  | none => rfl
  | some p =>
    have h1 : 0 < p.1 := by have := hp n (by simp [occ, h]); simpa [lab, h] using this
    have e1 : a < p.1.toNNReal ↔ (a : ℝ) < p.1 := Real.lt_toNNReal_iff_coe_lt
    have e2 : p.1.toNNReal < s ↔ p.1 < s := Real.toNNReal_lt_iff_lt_coe h1.le
    by_cases h2 : (a : ℝ) < p.1 ∧ p.1 < s
    · have h3 : ((p.1.toNNReal - a : ℝ≥0) : ℝ) = p.1 - a := by
        rw [NNReal.coe_sub (e1.2 h2.1).le, Real.coe_toNNReal _ h1.le]
      simp [e1, e2, h2, h3]
    · simp [e1, e2, h2]

end Points

/-! ## The integrand of the prefix formula -/

/-- The left length, the weight of the tilt. -/
def leftLen (γ : ℝ) (b : Dec hWin 1) : ℝ≥0 := (bankTotal γ b.1 .left).toNNReal

theorem measurable_leftLen (γ : ℝ) : Measurable (leftLen γ) := ((measurable_bank γ .left).comp measurable_fst).ennreal_toNNReal

/-- `F(before, bead, after) = ∫ G((bead, x), (before, after)) ν(dx)`, `ν` the right length of the bead. -/
def Fun (κ : Kernel HField ℝ) (G : Val → ℝ≥0∞) (m : Measure (ℝ≥0 × Dec hWin 1)) (b : Dec hWin 1) (m' : Measure (ℝ≥0 × Dec hWin 1)) : ℝ≥0∞ :=
  ∫⁻ x, G ((b, x), (up m, up m')) ∂κ b.1

theorem measurable_Fun (κ : Kernel HField ℝ) [IsSFiniteKernel κ] {G : Val → ℝ≥0∞} (hG : Measurable G) :
    Measurable fun q : Measure (ℝ≥0 × Dec hWin 1) × Dec hWin 1 × Measure (ℝ≥0 × Dec hWin 1) => Fun κ G q.1 q.2.1 q.2.2 := by
  let κ' : Kernel (Measure (ℝ≥0 × Dec hWin 1) × Dec hWin 1 × Measure (ℝ≥0 × Dec hWin 1)) ℝ := κ.comap (fun q => q.2.1.1) measurable_snd.fst.fst
  have h : Measurable fun q : (Measure (ℝ≥0 × Dec hWin 1) × Dec hWin 1 × Measure (ℝ≥0 × Dec hWin 1)) × ℝ =>
      G ((q.1.2.1, q.2), (up q.1.1, up q.1.2.2)) :=
    hG.comp ((measurable_fst.snd.fst.prodMk measurable_snd).prodMk
      ((measurable_up.comp measurable_fst.fst).prodMk (measurable_up.comp measurable_fst.snd.snd)))
  exact Measurable.lintegral_kernel_prod_right' (κ := κ') h

end MoT.S24N6C
