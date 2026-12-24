import MoT.S24N8AA
import MoT.S04B2H
import MoT.Pf.S24_N7

/-!
# 24.N7 (c), part B: the half path after a uniform time

The excursion with its maximum, seen from a place chosen by Lebesgue measure, and only to the right of this place, where the value is larger than `r`:
seen from the first hit of `r` (4.B2) the path after the hit is Brownian motion with drift `-a`, so by the Markov property at a fixed time and `green`
the value has the density `a⁻¹ e^{-ax}` and the rest is Brownian motion with drift `-a`. This is `Λ_a` to the right of zero.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S24N8A

open MoT.Anc MoT.S04B2 MoT.S04L1 MoT.Pf.S24_N7

/-- The excursion as a point of the path space. -/
def pth (a : ℝ) (q : TwoSided × ℝ) : C(ℝ, ℝ) := two q.2 (cp 2 a q.1.2.2, cp 2 a q.1.2.1)

theorem pth_apply (a : ℝ) (q : TwoSided × ℝ) (x : ℝ) :
    pth a q x = q.2 - cp 2 a q.1.2.2 x.toNNReal - cp 2 a q.1.2.1 (-x).toNNReal := rfl

theorem measurable_pth (a : ℝ) : Measurable (pth a) := by
  refine ContinuousMap.measurable_iff_eval.2 fun x => ?_
  have h (t : ℝ≥0) : Measurable fun b : Fin 3 → HalfPath => cp 2 a b t := (continuous_eval_const t).measurable.comp (measurable_cp 2 a)
  exact (measurable_snd.sub ((h _).comp measurable_fst.snd.snd)).sub ((h _).comp measurable_fst.snd.fst)

theorem pth_le (a : ℝ) (q : TwoSided × ℝ) (x : ℝ) : pth a q x ≤ q.2 := by
  have h1 : 0 ≤ cp 2 a q.1.2.2 x.toNNReal := condPos_nonneg _ _ _ _
  have h2 : 0 ≤ cp 2 a q.1.2.1 (-x).toNNReal := condPos_nonneg _ _ _ _
  rw [pth_apply]; linarith

instance (a : ℝ) : SFinite (excM 2 a) := by unfold excM; infer_instance

theorem exc_pth {a : ℝ} (ha : 0 < a) : ∀ᵐ q ∂excM 2 a, exc 2 a q = pth a q := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_twoSided two_pos ha)] with ⟨b, m⟩ h
  exact exc_eq h.2.2.1 h.2.2.2

theorem measurable_shift2 : Measurable fun p : C(ℝ, ℝ) × ℝ => shiftC p.2 p.1 := by
  refine ContinuousMap.measurable_iff_eval.2 fun x => ?_
  have h : Continuous fun p : C(ℝ, ℝ) × ℝ => p.1 (x + p.2) := by fun_prop
  exact h.measurable

theorem shift_shift (s c : ℝ) (X : C(ℝ, ℝ)) : shiftC s (shiftC c X) = shiftC (s + c) X := by
  ext t
  show X (t + s + c) = X (t + (s + c))
  rw [add_assoc]

/-- The path to the right of zero. -/
def half (X : C(ℝ, ℝ)) : HalfPath := ⟨fun t => X t, by fun_prop⟩

theorem measurable_half : Measurable half :=
  ContinuousMap.measurable_iff_eval.2 fun t => (continuous_eval_const (t : ℝ)).measurable

/-- A function of the half path, on the event that the value is larger than `r`. -/
def cut (r : ℝ) (G : HalfPath → ℝ≥0∞) (X : C(ℝ, ℝ)) : ℝ≥0∞ := if r < X 0 then G (half X) else 0

variable {G : HalfPath → ℝ≥0∞}

theorem measurable_cut (r : ℝ) (hG : Measurable G) : Measurable (cut r G) :=
  Measurable.ite (measurableSet_lt measurable_const (continuous_eval_const (0 : ℝ)).measurable) (hG.comp measurable_half) measurable_const

/-- Its integral over all shifts. -/
def ish (r : ℝ) (G : HalfPath → ℝ≥0∞) (X : C(ℝ, ℝ)) : ℝ≥0∞ := ∫⁻ s, cut r G (shiftC s X)

theorem measurable_ish (r : ℝ) (hG : Measurable G) : Measurable (ish r G) :=
  ((measurable_cut r hG).comp measurable_shift2).lintegral_prod_right'

theorem ish_shift (r c : ℝ) (X : C(ℝ, ℝ)) : ish r G (shiftC c X) = ish r G X := by
  unfold ish
  simp only [shift_shift]
  exact lintegral_add_right_eq_self (fun s => cut r G (shiftC s X)) c

/-- The kernel after the Markov property. -/
def ker (a r : ℝ) (G : HalfPath → ℝ≥0∞) (p : ℝ × HalfPath) : ℝ≥0∞ := if 0 < p.1 then G (lin 2 (-a) (r + p.1) p.2) else 0

theorem measurable_ker (a r : ℝ) (hG : Measurable G) : Measurable (ker a r G) := by
  refine Measurable.ite (measurableSet_lt measurable_const measurable_fst) ?_ measurable_const
  exact hG.comp ((measurable_lin 2 (-a)).comp ((measurable_fst.const_add r).prodMk measurable_snd))

/-- One path from the first hit: only the time after the hit counts. -/
theorem ish_down {a : ℝ} (r : ℝ) {b : TwoSided} (h1 : cp 2 a b.2.1 0 = 0) (h0 : b.1 0 = 0) :
    ish r G (two r (fd 2 a b)) = ∫⁻ s in Ioi (0 : ℝ), ker a r G (√2 * b.1 s.toNNReal - a * s, incr s.toNNReal b.1) := by
  have hr : ∀ x : ℝ, 0 ≤ x → two r (fd 2 a b) x = r + √2 * b.1 x.toNNReal - a * x := fun x hx => by
    rw [two_right (p := fd 2 a b) h1 hx]
    show r - (0 + √2 * -b.1 x.toNNReal + a * (x.toNNReal : ℝ)) = _
    rw [Real.coe_toNNReal x hx]; ring
  unfold ish
  rw [← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun s => ?_
  have e0 : shiftC s (two r (fd 2 a b)) 0 = two r (fd 2 a b) s := by
    show two r (fd 2 a b) (0 + s) = _
    rw [zero_add]
  by_cases hs : 0 < s
  · rw [indicator_of_mem (mem_Ioi.2 hs)]
    unfold cut ker
    rw [e0, hr s hs.le]
    by_cases h : 0 < √2 * b.1 s.toNNReal - a * s
    · rw [ite_eq_left (by linarith : r < r + √2 * b.1 s.toNNReal - a * s), ite_eq_left (show 0 < (√2 * b.1 s.toNNReal - a * s, incr s.toNNReal b.1).1 from h)]
      congr 1
      ext t
      show two r (fd 2 a b) (t + s) = r + (√2 * b.1 s.toNNReal - a * s) + √2 * (b.1 (s.toNNReal + t) - b.1 s.toNNReal) + -a * (t : ℝ)
      have e : ((t : ℝ) + s).toNNReal = s.toNNReal + t := by
        rw [Real.toNNReal_add t.coe_nonneg hs.le, Real.toNNReal_coe, add_comm]
      rw [hr _ (by have := t.2; linarith), e]; ring
    · rw [ite_eq_right (by linarith : ¬ r < r + √2 * b.1 s.toNNReal - a * s), ite_eq_right (show ¬ 0 < (√2 * b.1 s.toNNReal - a * s, incr s.toNNReal b.1).1 from h)]
  · rw [indicator_of_notMem (by simpa using hs)]
    have hz : (fd 2 a b).1 0 = 0 := by
      show 0 + √2 * -b.1 0 + a * ((0 : ℝ≥0) : ℝ) = 0
      simp [h0]
    have h2 : two r (fd 2 a b) s ≤ r := by
      rw [two_left (p := fd 2 a b) hz (not_lt.1 hs)]
      have : 0 ≤ (fd 2 a b).2 (-s).toNNReal := condPos_nonneg _ _ _ _
      linarith
    unfold cut
    rw [e0, ite_eq_right (not_lt.2 h2)]

/-- The right side: the density `a⁻¹ e^{-ax}` on `(r, ∞)`, then Brownian motion with drift. -/
def rgt (a r : ℝ) (G : HalfPath → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ x, (if r < x then ∫⁻ w, G (lin 2 (-a) x w) ∂Lev.wiener else 0) ∂expLift a

theorem lift_half {a : ℝ} (r : ℝ) (hG : Measurable G) : ∫⁻ X, cut r G X ∂liftLaw a = rgt a r G := by
  have hc := measurable_cut r hG
  have hm := meas_chi (tri a)
  have h1 : ∀ u, ∫⁻ w, cut r G (chi (tri a) (u, w)) ∂muW = if r < u then ∫⁻ w, G (lin 2 (-a) u w) ∂Lev.wiener else 0 := fun u => by
    have hu : Measurable fun w => cut r G (chi (tri a) (u, w)) := hc.comp (hm.comp measurable_prodMk_left)
    unfold muW
    rw [lintegral_map hu meas_gc]
    have hb : ∀ᵐ z ∂W2, cut r G (chi (tri a) (u, gc z)) = if r < u then G (lin 2 (-a) u z.1) else 0 := by
      filter_upwards [W2_zero] with z hz
      have h0 : ∀ t : ℝ≥0, gc z t = z.1 t := fun t => by
        rw [gc_apply (hz.1.trans hz.2.symm)]
        unfold val
        rw [ite_eq_left t.coe_nonneg]
        exact congrArg _ (Real.toNNReal_coe)
      have e0 : chi (tri a) (u, gc z) 0 = u := by
        show u + √2 * gc z ((0 : ℝ≥0) : ℝ) + -(a * |(0 : ℝ)|) = u
        rw [h0, hz.1]; simp
      have e1 : half (chi (tri a) (u, gc z)) = lin 2 (-a) u z.1 := by
        ext t
        show u + √2 * gc z t + -(a * |(t : ℝ)|) = u + √2 * z.1 t + -a * t
        rw [h0, abs_of_nonneg t.coe_nonneg]; ring
      unfold cut
      rw [e0, e1]
    rw [lintegral_congr_ae hb]
    split_ifs with h
    · have hG' : Measurable fun w => G (lin 2 (-a) u w) := hG.comp (measurable_lin_right 2 (-a) u)
      rw [← wiener_eq]
      exact (measurePreserving_fst (μ := MoT.wiener) (ν := MoT.wiener)).lintegral_comp hG'
    · simp
  have hcm : Measurable fun p => cut r G (chi (tri a) p) := hc.comp hm
  rw [liftLaw_eq, lintegral_map hc hm, lintegral_prod _ hcm.aemeasurable]
  exact lintegral_congr h1

/-- **The excursion measure times the shift, to the right of zero, above `r`.** -/
theorem exc_half {a : ℝ} (ha : 0 < a) (r : ℝ) (hG : Measurable G) : ∫⁻ q, ish r G (pth a q) ∂excM 2 a = rgt a r G := by
  have hI := measurable_ish r hG
  have hS : MeasurableSet {q : TwoSided × ℝ | r ≤ q.2} := measurableSet_le measurable_const measurable_snd
  have s1 : ∫⁻ q, ish r G (pth a q) ∂excM 2 a = ∫⁻ q in {q | r ≤ q.2}, ish r G (pth a q) ∂excM 2 a := by
    rw [← lintegral_indicator hS]
    refine lintegral_congr fun q => ?_
    by_cases h : r ≤ q.2
    · rw [indicator_of_mem (show q ∈ {q : TwoSided × ℝ | r ≤ q.2} from h)]
    · rw [indicator_of_notMem (show q ∉ {q : TwoSided × ℝ | r ≤ q.2} from h)]
      refine (lintegral_congr fun s => ?_).trans lintegral_zero
      exact ite_eq_right (not_lt.2 ((pth_le a q _).trans (not_le.1 h).le))
  have s2 : ∫⁻ q in {q | r ≤ q.2}, ish r G (pth a q) ∂excM 2 a = ∫⁻ q in {q | r ≤ q.2}, ish r G (ch 2 a r q) ∂excM 2 a := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_first_hit two_pos ha r, ae_restrict_of_ae (exc_pth ha)] with q h1 h2
    rw [← h1.2.2.1, h2, ← ish_shift r (firstTime (pth a q) r) (pth a q)]
    congr 1
    ext x
    rw [toR_apply (by fun_prop)]
    show pth a q (x + _) = _
    rw [add_comm]
  have hR : (twoSided.map fun b => toR (firstDown 2 a r b)) = twoSided.map fun b => two r (fd 2 a b) := by
    refine Measure.map_congr ?_
    filter_upwards [ae_twoSided two_pos ha] with b hb using toR_firstDown r hb.1 hb.2.2.1
  have hmt : Measurable fun b => two r (fd 2 a b) := (continuous_two r).measurable.comp (mp_fd 2 a).measurable
  have hK := measurable_ker a r hG
  let F : ℝ → HalfPath → ℝ≥0∞ := fun s w => ker a r G (√2 * w s.toNNReal - a * s, incr s.toNNReal w)
  have hF : Measurable fun p : HalfPath × ℝ => F p.2 p.1 := by
    refine hK.comp (Measurable.prodMk ?_ ?_)
    · have h : Continuous fun p : HalfPath × ℝ => √2 * p.1 p.2.toNNReal - a * p.2 := by fun_prop
      exact h.measurable
    · refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
      have h : Continuous fun p : HalfPath × ℝ => p.1 (p.2.toNNReal + t) - p.1 p.2.toNNReal := by fun_prop
      exact h.measurable
  have hF1 : Measurable fun w : HalfPath => ∫⁻ s in Ioi (0 : ℝ), F s w := hF.lintegral_prod_right'
  have s3 : ∫⁻ b, ish r G (two r (fd 2 a b)) ∂twoSided = ∫⁻ w, (∫⁻ s in Ioi (0 : ℝ), F s w) ∂Lev.wiener := by
    have e : ∀ᵐ b ∂twoSided, ish r G (two r (fd 2 a b)) = ∫⁻ s in Ioi (0 : ℝ), F s b.1 := by
      filter_upwards [ae_twoSided two_pos ha] with b hb using ish_down r hb.2.2.1 hb.1
    rw [lintegral_congr_ae e, ← wiener_eq]
    exact (measurePreserving_fst (μ := MoT.wiener)).lintegral_comp hF1
  let H : ℝ → ℝ≥0∞ := fun y => ∫⁻ w, ker a r G (y, w) ∂Lev.wiener
  have hH : Measurable H := hK.lintegral_prod_right'
  have s4 : ∀ s ∈ Ioi (0 : ℝ), ∫⁻ w, F s w ∂Lev.wiener = ∫⁻ z, H (√2 * z - a * s) ∂gaussianReal 0 s.toNNReal := fun s _ => by
    have h : Measurable fun p : ℝ × HalfPath => ker a r G (√2 * p.1 - a * s, p.2) :=
      hK.comp (((measurable_fst.const_mul _).sub_const _).prodMk measurable_snd)
    exact lintegral_eval_incr s.toNNReal h
  have h0 : ∀ y ≤ 0, H y = 0 := fun y hy => by
    show ∫⁻ w, ker a r G (y, w) ∂Lev.wiener = 0
    exact (lintegral_congr fun w => ite_eq_right (show ¬ 0 < (y, w).1 from not_lt.2 hy)).trans lintegral_zero
  rw [s1, s2, ← lintegral_map hI (measurable_ch 2 a r), map_ch two_pos ha, lintegral_smul_measure, hR, lintegral_map hI hmt, s3,
    lintegral_lintegral_swap hF.aemeasurable, setLIntegral_congr_fun measurableSet_Ioi s4, green ha hH h0, smul_eq_mul]
  have hd : Measurable fun x : ℝ => ENNReal.ofReal (a⁻¹ * Real.exp (-(a * x))) := by fun_prop
  have hr : Measurable fun x : ℝ => if r < x then ∫⁻ w, G (lin 2 (-a) x w) ∂Lev.wiener else 0 :=
    Measurable.ite (measurableSet_lt measurable_const measurable_id) (hG.comp (measurable_lin 2 (-a))).lintegral_prod_right' measurable_const
  unfold rgt expLift
  rw [lintegral_withDensity_eq_lintegral_mul _ hd hr, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator measurableSet_Ioi]
  refine Eq.trans ?_ (lintegral_add_left_eq_self (μ := volume) _ r)
  refine lintegral_congr fun y => ?_
  simp only [Pi.mul_apply]
  by_cases hy : 0 < y
  · rw [indicator_of_mem (mem_Ioi.2 hy), ite_eq_left (by linarith : r < r + y), ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      mul_left_comm, ← Real.exp_add]
    congr 1
    · congr 3; ring
    · exact lintegral_congr fun w => ite_eq_left (show 0 < (y, w).1 from hy)
  · rw [indicator_of_notMem (by simpa using hy), ite_eq_right (by linarith : ¬ r < r + y), mul_zero]

end MoT.S24N8A
