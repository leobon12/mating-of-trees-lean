import MoT.Sk26Def
import MoT.S24JA

/-!
# 26.Tr6, part B: the integral over the gap measure

`val b δ Φ` is the contribution `1{l > δ} l Φ(l, q)` of a mark `q` with the coordinate `l` of its end point on the axis `b`. By the polar form of the
gap measure, `n(val b δ Φ) = c c_p / ((p-1) δ^{p-1}) · limInt Φ` (`int_val`): the intensity `l^{-1-p} dl` with the weight `l`, normalized on `(δ,∞)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S26TR6

open MoT.Sfc MoT.Lev MoT.Sk26 MoT.Pf.S02_C0
open MoT.S02C9 (Mk endp measurable_crJ)
open MoT.Sk02x (axPt axPt_mem)

variable {σ ρ : ℝ}

/-- The axis of the colour `j`. -/
abbrev ax (j : Side) : Bool := j.select true false

theorem coord_eq (j : Side) (z : ℝ × ℝ) : coord j z = cr (ax j) z := by cases j <;> rfl

theorem cr_axPt (b b' : Bool) (l : ℝ) : cr b (axPt b' l) = if b' = b then l else 0 := by cases b <;> cases b' <;> rfl

/-- `1{l > δ} l Φ(l, q)`, `l` the coordinate `b` of the end point of `q`. -/
def val (b : Bool) (δ : ℝ) (Φ : ℝ × Mk → ℝ≥0∞) : Mk → ℝ≥0∞ :=
  {q : Mk | δ < cr b (endp q)}.indicator fun q => ENNReal.ofReal (cr b (endp q)) * Φ (cr b (endp q), q)

theorem measurable_val (b : Bool) (δ : ℝ) {Φ : ℝ × Mk → ℝ≥0∞} (hΦ : Measurable Φ) : Measurable (val b δ Φ) :=
  ((measurable_crJ b).ennreal_ofReal.mul (hΦ.comp ((measurable_crJ b).prodMk measurable_id))).indicator
    (measurableSet_lt measurable_const (measurable_crJ b))

theorem ae_endp (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (b : Bool) {l : ℝ} (hl : 0 < l) : ∀ᵐ q ∂coneExc σ ρ (axPt b l), endp q = axPt b l :=
  (S24J.coneExc_spec hσ hρ (axPt_mem b hl)).stop.mono fun q hq => hq q.2 le_rfl

/-- The integral of `val` over the excursions of size `l`. -/
theorem int_exc (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (b b' : Bool) {δ l : ℝ} (hδ : 0 < δ) (hl : 0 < l) {Φ : ℝ × Mk → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ q, val b δ Φ q ∂coneExc σ ρ (axPt b' l) =
      if b' = b ∧ δ < l then ENNReal.ofReal l * ∫⁻ q, Φ (l, q) ∂coneExc σ ρ (axPt b l) else 0 := by
  split_ifs with h
  · obtain ⟨rfl, h2⟩ := h
    rw [← lintegral_const_mul (f := fun q : Mk => Φ (l, q)) _ (hΦ.comp measurable_prodMk_left)]
    refine lintegral_congr_ae ((ae_endp hσ hρ b' hl).mono fun q hq => ?_)
    have e : cr b' (endp q) = l := by rw [hq, cr_axPt, ite_eq_left rfl]
    have hx : q ∈ {q : Mk | δ < cr b' (endp q)} := by rw [mem_ofPred_eq, e]; exact h2
    simp only [val]
    rw [indicator_of_mem hx, e]
  · refine (lintegral_congr_ae ((ae_endp hσ hρ b' hl).mono fun q hq => ?_)).trans lintegral_zero
    refine indicator_of_notMem (s := {q : Mk | δ < cr b (endp q)}) (fun hx => ?_) _
    rw [mem_ofPred_eq] at hx
    rw [hq, cr_axPt] at hx
    split_ifs at hx with hb
    · exact h ⟨hb, hx⟩
    · exact hx.not_gt hδ

/-- **The integral over the gap measure.** -/
theorem int_val (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hp : 1 < expo ρ) {n : Measure Mk} {c : ℝ} (hc : 0 < c * cStable (expo ρ))
    (hn : ∀ f : Mk → ℝ≥0∞, Measurable f → ∫⁻ q, f q ∂n = ∑ b, ∫⁻ l in Ioi (0 : ℝ), ENNReal.ofReal (c * cStable (expo ρ) * l ^ (-1 - expo ρ)) *
      ∫⁻ q, f q ∂coneExc σ ρ (axPt b l))
    (j : Side) {δ : ℝ} (hδ : 0 < δ) {Φ : ℝ × Mk → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ q, val (ax j) δ Φ q ∂n = ENNReal.ofReal (c * cStable (expo ρ) / ((expo ρ - 1) * δ ^ (expo ρ - 1))) * limInt σ ρ j δ Φ := by
  set p := expo ρ with hpd
  set C := c * cStable p with hC
  have hD : 0 < (p - 1) * δ ^ (p - 1) := mul_pos (by linarith) (Real.rpow_pos_of_pos hδ _)
  have h1 : ∀ b', b' ≠ ax j → ∫⁻ l in Ioi (0 : ℝ), ENNReal.ofReal (C * l ^ (-1 - p)) * ∫⁻ q, val (ax j) δ Φ q ∂coneExc σ ρ (axPt b' l) = 0 :=
    fun b' hb => (setLIntegral_congr_fun measurableSet_Ioi fun l hl => by
      rw [int_exc hσ hρ _ _ hδ hl hΦ, ite_eq_right fun h => hb h.1, mul_zero]).trans lintegral_zero
  rw [hn _ (measurable_val _ _ hΦ), Finset.sum_eq_single (ax j) (fun b' _ hb => h1 b' hb) fun h => absurd (Finset.mem_univ _) h, limInt,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have h2 : ∀ l ∈ Ioi (0 : ℝ), ENNReal.ofReal (C * l ^ (-1 - p)) * ∫⁻ q, val (ax j) δ Φ q ∂coneExc σ ρ (axPt (ax j) l) =
      (Ioi δ).indicator (fun l => ENNReal.ofReal (C / ((p - 1) * δ ^ (p - 1))) *
        (ENNReal.ofReal ((p - 1) * δ ^ (p - 1) * l ^ (-p)) * ∫⁻ q, Φ (l, q) ∂coneExc σ ρ (jumpVec j l))) l := fun l hl => by
    have hl0 : (0 : ℝ) < l := hl
    rw [int_exc hσ hρ _ _ hδ hl hΦ]
    by_cases h : δ < l
    · rw [ite_eq_left ⟨rfl, h⟩, indicator_of_mem (show l ∈ Ioi δ from h), ← mul_assoc, ← mul_assoc,
        ← ENNReal.ofReal_mul (mul_pos hc (Real.rpow_pos_of_pos hl0 _)).le, ← ENNReal.ofReal_mul (div_pos hc hD).le]
      congr 2
      have e : l ^ (-1 - p) * l = l ^ (-p) := by
        rw [← Real.rpow_add_one hl0.ne']; congr 1; ring
      have hp1 : p - 1 ≠ 0 := by linarith
      rw [mul_assoc, e]
      field_simp
    · rw [ite_eq_right fun h' => h h'.2, mul_zero, indicator_of_notMem (show l ∉ Ioi δ from h)]
  rw [setLIntegral_congr_fun measurableSet_Ioi h2, setLIntegral_indicator measurableSet_Ioi, inter_eq_left.2 (Ioi_subset_Ioi hδ.le)]

/-- The limit law is a probability. -/
theorem limInt_one (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hp : 1 < expo ρ) (j : Side) {δ : ℝ} (hδ : 0 < δ) : limInt σ ρ j δ 1 = 1 := by
  set p := expo ρ with hpd
  have h1 : limInt σ ρ j δ 1 = ∫⁻ l in Ioi δ, ENNReal.ofReal ((p - 1) * δ ^ (p - 1) * l ^ (-p)) :=
    setLIntegral_congr_fun measurableSet_Ioi fun l hl => by
      have := (S24J.coneExc_spec hσ hρ (axPt_mem (ax j) (hδ.trans hl))).prob
      show _ * ∫⁻ q, (1 : ℝ × Mk → ℝ≥0∞) (l, q) ∂coneExc σ ρ (axPt (ax j) l) = _
      simp [hpd]
  have hi : IntegrableOn (fun l : ℝ => (p - 1) * δ ^ (p - 1) * l ^ (-p)) (Ioi δ) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) hδ).const_mul _
  rw [h1, ← ofReal_integral_eq_lintegral_ofReal hi ?_, integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hδ]
  · have h1 : δ ^ (p - 1) * δ ^ (-p + 1) = 1 := by rw [← Real.rpow_add hδ]; simp
    have h2 : (p - 1) * δ ^ (p - 1) * (-δ ^ (-p + 1) / (-p + 1)) = δ ^ (p - 1) * δ ^ (-p + 1) := by
      have : -p + 1 ≠ 0 := by linarith
      field_simp
      ring
    rw [h2, h1, ENNReal.ofReal_one]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with l hl
    have : 0 < l := hδ.trans hl
    have : 0 < p - 1 := by linarith
    positivity

end MoT.S26TR6
