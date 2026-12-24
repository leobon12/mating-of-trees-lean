import MoT.Num.N24_10Gap
import MoT.Num.N24_10Flow

/-!
# 24.10: the time at which the branch is cut

If the two ends of the disk are near to each other, seen from the target `u`, the angle between the tip and the mark of the branch to `u` starts near `0` or near
`2π`. `cut_exists`: then there is a stopping time of the branch, with high probability before a visible motion of the driver, at which this angle has a fixed value.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped Real NNReal ENNReal

namespace MoT.Num.N24_10

open IGBlueprint.Lib.N49_1Fin (RT gp Fine measurable_RT known_of)
open IGBlueprint.Lib.N49_2Fin (hitT hit_det meas_hit)

/-- The gap, or its complement. -/
def sgap (b : Bool) (w v : ℝ) : ℝ := bif b then v - w else 2 * π - (v - w)

/-- **The stopping time.** If the gap to `u`, or its complement (`b` says which one), starts below the level `x`, there is a stopping time `T` of the branch to `u` at which it is equal to `x` and
until which the evolution is short, up to an event of probability `ε`; `x` does not depend on `u`. -/
theorem cut_exists {K : ℝ} (hK : K ∈ Ioo (4 : ℝ) 8) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ x : ℝ, 0 < x ∧ x ≤ 1 ∧ ∀ b : Bool, ∀ u ∈ H, sgap b (2 * u.arg) (2 * π) < x → ∃ T : HField → ℝ≥0, radialStop (N36_2Fin.J K) (RT K u) 1 T ∧
      (N36_2Fin.J K) {g | ¬ (Fine u (RT K u g) ∧ Short (RT K u g).W (T g) s ∧ gp (RT K u g) (T g) = sgap b 0 x)} ≤ ε := by
  have hK4 : 0 < K - 4 := sub_pos.2 hK.1
  set a := (K - 4) / 2 with ha
  have ha0 : 0 < a := by positivity
  set c := |K - 6| / 2 / a with hc
  have hc0 : 0 ≤ c := by positivity
  set n := s / (8 * (1 + 2 * c)) with hn
  have hn0 : 0 < n := by positivity
  have hn1 : n * (1 + 2 * c) = s / 8 := by rw [hn]; field_simp
  have hn2 : n ≤ 1 / 8 := by nlinarith [mul_nonneg hn0.le hc0]
  obtain ⟨t₁, ht₁, hsm⟩ := noise_small hK hn0 hε
  set t₀ : ℝ≥0 := min t₁ (min 1 (Real.toNNReal (s ^ 2 / 32))) with ht₀
  have ht0 : 0 < t₀ := lt_min ht₁ (lt_min one_pos (Real.toNNReal_pos.2 (by positivity)))
  have ht0' : (0 : ℝ) < t₀ := NNReal.coe_pos.2 ht0
  have ht1 : t₀ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hts : (t₀ : ℝ) ≤ s ^ 2 / 32 := by
    have : t₀ ≤ (Real.toNNReal (s ^ 2 / 32)) := (min_le_right _ _).trans (min_le_right _ _)
    exact (Real.le_toNNReal_iff_coe_le (by positivity)).1 this
  set x := min n (a * t₀ / 8) with hx
  have hx0 : 0 < x := lt_min hn0 (by positivity)
  have hxn : x ≤ n := min_le_left _ _
  have hxt : x ≤ a * t₀ / 8 := min_le_right _ _
  have hx1 : x ≤ 1 := by linarith
  refine ⟨x, hx0, hx1, fun b u hu hub => ?_⟩
  set y₀ := sgap b (2 * u.arg) (2 * π) with hy₀
  let Y : HField → ℝ≥0 → ℝ := fun g t => sgap b ((RT K u g).W t) ((RT K u g).V 1 t)
  have hF := N49_1Fin.fineStep n35_3 K hK u hu
  have hK0 : 0 < K := by linarith [hK.1]
  have hm := measurable_RT (K := K) hK0 hu
  have hYm : ∀ t, Measurable fun g => Y g t - y₀ := fun t => by
    have h1 : Measurable fun g => (RT K u g).V 1 t - (RT K u g).W t := ((N35_2Fin.measurable_V _ t).comp hm).sub ((N35_2Fin.measurable_W t).comp hm)
    cases b
    · exact (measurable_const.sub h1).sub_const _
    · exact h1.sub_const _
  have hYc : ∀ g, Fine u (RT K u g) → Continuous (Y g) := fun g h => by
    have h1 : Continuous fun t => (RT K u g).V 1 t - (RT K u g).W t := (h.cV _).sub h.cW
    cases b
    · exact continuous_const.sub h1
    · exact h1
  have hY0 : ∀ g, Fine u (RT K u g) → Y g 0 = y₀ := fun g h => by
    have h1 : (RT K u g).V 1 0 - (RT K u g).W 0 = _ := N50_2Fin.LastZ.gp_zero h
    simp only [Y, y₀, sgap]
    rw [h1]
  let T : HField → ℝ≥0 := fun g => hitT (fun t => Y g t - y₀) (x - y₀)
  have hℓ : 0 < x - y₀ := sub_pos.2 hub
  have hTm : AEMeasurable T (N36_2Fin.J K) :=
    meas_hit hYm (hF.mono fun g h => ⟨(hYc g h).sub continuous_const, sub_eq_zero.2 (hY0 g h)⟩) hℓ
  refine ⟨T, ⟨hTm, fun t z htz => ?_⟩, ?_⟩
  · have hob : Measurable fun g => oneMark (RT K u g) 1 z := by
      refine Measurable.of_eval fun w => ?_
      exact ((N35_2Fin.measurable_W (min z w)).comp hm).prodMk ((N35_2Fin.measurable_V 1 (min z w)).comp hm)
    refine known_of hob (hTm.nullMeasurable measurableSet_Iic) (G := fun g => Fine u (RT K u g)) hF (fun g hg => ?_) fun g g' hg hg' e h => ?_
    · have h1 : Continuous fun w : ℝ≥0 => min z w := continuous_const.min continuous_id
      exact (hg.cW.comp h1).prodMk ((hg.cV _).comp h1)
    · refine hit_det ((hYc g hg).sub continuous_const) ((hYc g' hg').sub continuous_const) (sub_eq_zero.2 (hY0 g hg)) (sub_eq_zero.2 (hY0 g' hg')) hℓ
        (fun w hw => ?_) h
      have h1 := congrFun e w
      simp only [oneMark, min_eq_right (hw.trans htz.le), Prod.mk.injEq] at h1
      show sgap b ((RT K u g).W w) ((RT K u g).V 1 w) - y₀ = sgap b ((RT K u g').W w) ((RT K u g').V 1 w) - y₀
      rw [h1.1, h1.2]
  · refine (measure_mono fun g hg => ?_).trans (hsm u hu)
    rintro ⟨hf, hno⟩
    refine hg ⟨hf, ?_⟩
    set r := RT K u g with hr
    -- the equation of the gap
    have hnse : ∀ t, nse K r t = r.W t - r.W 0 + (K - 6) / 2 * cotInt (gp r) t := fun t => by
      unfold nse; rw [hf.mark t]; ring
    have hgap : ∀ t, gp r t = gp r 0 + a * cotInt (gp r) t - nse K r t := fun t => by
      have h0 : cotInt (gp r) 0 = 0 := intervalIntegral.integral_same
      rw [hnse]
      show r.V 1 t - r.W t = r.V 1 0 - r.W 0 + _ - _
      rw [hf.mark t, hf.mark 0, h0, ha]; ring
    have hgc : Continuous (gp r) := (hf.cV 1).sub hf.cW
    have hlev : 2 * x * (x + n) < a * t₀ := by
      have : 0 < a * t₀ := by positivity
      nlinarith
    have hno' : ∀ t ≤ t₀, |nse K r t| ≤ n := fun t ht => hno t (ht.trans (min_le_left _ _))
    have key : T g < t₀ ∧ Y g (T g) = x ∧ ∀ t ≤ T g, |cotInt (gp r) t| ≤ (x + n) / a := by
      have e0 := hY0 g hf
      simp only [T]
      rw [← e0]
      have hub' : Y g 0 < x := e0 ▸ hub
      cases b
      · have h := level_det (Y := fun t => 2 * π - gp r t) (N := nse K r) (a := a) (n := n) (x := x) (t₀ := t₀) (continuous_const.sub hgc)
          (fun t => ⟨by linarith [(hf.gap t).2], by linarith [(hf.gap t).1]⟩) (fun t => N21_3.noCollisionTime_reflect (hf.free t)) ha0
          (fun t => by rw [N21_1Pair.cotInt_reflect, hgap t]; ring) hno' hx1 hub' ht1 hlev
        refine ⟨h.1, h.2.1, fun t ht => ?_⟩
        have h1 := h.2.2 t ht
        rw [N21_1Pair.cotInt_reflect] at h1
        rw [← abs_neg, abs_of_nonneg h1.1]; exact h1.2
      · have h := level_det (Y := gp r) (N := fun t => - nse K r t) (a := a) (n := n) (x := x) (t₀ := t₀) hgc hf.gap hf.free ha0
          (fun t => by rw [hgap t]; ring) (fun t ht => by rw [abs_neg]; exact hno' t ht) hx1 hub' ht1 hlev
        exact ⟨h.1, h.2.1, fun t ht => by rw [abs_of_nonneg (h.2.2 t ht).1]; exact (h.2.2 t ht).2⟩
    refine ⟨⟨hf.cW, hs, hs1, (NNReal.coe_le_coe.2 key.1.le).trans hts, fun t ht => ?_⟩, ?_⟩
    · refine (N25_1Fin.norm_cis_sub_le _ _).trans ?_
      have h1 := hno' t (ht.trans key.1.le)
      rw [hnse] at h1
      have h2 : |r.W t - r.W 0| ≤ n + |K - 6| / 2 * |cotInt (gp r) t| := by
        have e : r.W t - r.W 0 = (r.W t - r.W 0 + (K - 6) / 2 * cotInt (gp r) t) - (K - 6) / 2 * cotInt (gp r) t := by ring
        rw [e]
        refine (abs_sub _ _).trans (add_le_add h1 (le_of_eq ?_))
        rw [abs_mul, abs_div, abs_two]
      have h3 : |K - 6| / 2 * |cotInt (gp r) t| ≤ c * (x + n) := by
        refine (mul_le_mul_of_nonneg_left (key.2.2 t ht) (by positivity)).trans (le_of_eq ?_)
        rw [hc]; ring
      nlinarith [mul_le_mul_of_nonneg_left hxn hc0]
    · have h1 := key.2.1
      cases b
      · have : 2 * π - gp r (T g) = x := h1
        show _ = 2 * π - (x - 0)
        linarith
      · show gp r (T g) = x - 0
        rw [sub_zero]; exact h1

end MoT.Num.N24_10
