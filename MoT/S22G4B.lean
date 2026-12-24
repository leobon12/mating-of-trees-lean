import MoT.Sk22Def
import MoT.Pf.S22_G3

/-!
# 22.G4, part B: the bank length of the first-hit field below a level, and the distance of the bank point

`len_band`: on a band where the radial part is at least `-r` the length is at least `e^{-γ r/2}` times the length of the lateral field.
`measurable_bankDist`: the distance `x_{δ,i}` is a Borel function of the field. `dist_le`: the discrete form of
`E (1 ∧ x)^λ = λ ∫ e^{-λt} P(x > e^{-t}) dt`, with Markov's inequality built in.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S22G4

open Anc Sk22 Pf.S22_G3

/-- The band at log radius `x` on the bank. -/
def bnd (x : ℝ) : Set ℝ := Icc (Real.exp x) (Real.exp (x + 1))

theorem measurable_bankLen (γ : ℝ) (s : Side) : Measurable fun h : HField => bankLen γ h s := by
  have h1 : Measurable (edgeLen γ {0}ᶜ : HField → Measure ℝ) := ((S03A2M.choice_borel γ).2 hWin {0}ᶜ flat).1
  have h2 : (fun h : HField => bankLen γ h s) =
      fun h => ((edgeLen γ {0}ᶜ h).map fun x => s.sign * x).restrict (Ioi 0) := by
    funext h
    rw [edgeLen_half]; rfl
  rw [h2]
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  simp only [Measure.restrict_apply hB, Measure.map_apply (measurable_const_mul s.sign) (hB.inter measurableSet_Ioi)]
  exact (Measure.measurable_coe ((hB.inter measurableSet_Ioi).preimage (measurable_const_mul _))).comp h1

theorem measurable_len (γ : ℝ) (s : Side) {B : Set ℝ} (hB : MeasurableSet B) : Measurable fun h : HField => bankLen γ h s B :=
  (Measure.measurable_coe hB).comp (measurable_bankLen γ s)

/-- **The radial part on a band.** -/
theorem len_band {γ : ℝ} (hγ : 0 < γ) {Y : HField} (hY : EdgeRule γ hWin {0}ᶜ Y) {X : ℝ → ℝ} (hX : Continuous X) (s : Side) {x r : ℝ}
    (hr : ∀ y ∈ Icc x (x + 1), -r ≤ X y) :
    ENNReal.ofReal (Real.exp (-(γ / 2 * r))) * bankLen γ (latField γ Y) s (bnd x) ≤ bankLen γ (radField γ X Y) s (bnd x) := by
  have hid : EdgeChart id hWin hWin {0}ᶜ {0}ᶜ id :=
    ⟨⟨differentiable_id.differentiableOn, Function.injective_id.injOn, mapsTo_id _⟩, flat,
      fun t ht => ⟨ht, tendsto_id.mono_left nhdsWithin_le_nhds⟩⟩
  have hsub : bandSet s x ⊆ {0}ᶜ := bandSet_sub s x
  have hE : ∀ h : HField, bankLen γ h s (bnd x) = edgeLen γ {0}ᶜ h (bandSet s x) := fun h => by
    unfold bankLen qLen bandSet bnd
    have hI : Icc (Real.exp x) (Real.exp (x + 1)) ⊆ Ioi 0 := fun t ht => lt_of_lt_of_le (Real.exp_pos x) ht.1
    rw [edgeLen_half, Measure.restrict_apply measurableSet_Icc, inter_eq_left.2 hI, Measure.map_apply (measurable_const_mul _) measurableSet_Icc]
  have hmem : ∀ z ∈ points hWin ∪ onLine {0}ᶜ, z ∈ ({0}ᶜ : Set ℂ) := by
    rintro z (hz | ⟨t, ht, rfl⟩)
    · exact win_ne hz
    · exact Complex.ofReal_ne_zero.2 ht
  have hlog : ContinuousOn (fun z : ℂ => Real.log ‖z‖) (points hWin ∪ onLine {0}ᶜ) :=
    continuous_norm.continuousOn.log fun z hz => norm_ne_zero_iff.2 (hmem z hz)
  have hu : ContinuousOn (fun z : ℂ => X (Real.log ‖z‖) - Q γ * Real.log ‖z‖) (points hWin ∪ onLine {0}ᶜ) :=
    (hX.comp_continuousOn hlog).sub (continuousOn_const.mul hlog)
  have h1 := (hY _ hu _ _ _ _ hid).2.2 _ hsub (measurableSet_bandSet s x)
  have h2 := (hY _ (points_sub γ) _ _ _ _ hid).2.2 _ hsub (measurableSet_bandSet s x)
  rw [chg_id, image_id] at h1 h2
  rw [hE, hE, latField_eq, h2, radField, h1, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' (measurableSet_bandSet s x) fun t ht => ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have hs : |s.sign| = 1 := by cases s <;> simp [Side.sign]
  have habs : ‖(t : ℂ)‖ = s.sign * t := by
    have h3 : (0 : ℝ) ≤ s.sign * t := le_trans (Real.exp_pos x).le ht.1
    rw [Complex.norm_real, Real.norm_eq_abs, ← abs_of_nonneg h3, abs_mul, hs, one_mul]
  have h4 : 0 < ‖(t : ℂ)‖ := by rw [habs]; exact lt_of_lt_of_le (Real.exp_pos x) ht.1
  have h5 := hr (Real.log ‖(t : ℂ)‖) ⟨(Real.le_log_iff_exp_le h4).2 (by rw [habs]; exact ht.1),
    (Real.log_le_iff_le_exp h4).2 (by rw [habs]; exact ht.2)⟩
  have h6 := mul_le_mul_of_nonneg_left h5 (half_pos hγ).le
  simp only [corrFun]
  linarith

/-- The same for the inverse power. -/
theorem inv_band {γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u) {Y : HField} (hY : EdgeRule γ hWin {0}ᶜ Y) {X : ℝ → ℝ} (hX : Continuous X) (s : Side)
    {x : ℝ} {K : ℝ≥0∞} (hK : ∀ y ∈ Icc x (x + 1), ENNReal.ofReal (Real.exp (γ * u / 2 * -X y)) ≤ K) :
    bankLen γ (radField γ X Y) s (bnd x) ^ (-u) ≤ K * bankLen γ (latField γ Y) s (bnd x) ^ (-u) := by
  obtain ⟨y, hy, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (by linarith : x ≤ x + 1)) hX.continuousOn
  have h := len_band hγ hY hX s (x := x) (r := -X y) fun z hz => by rw [neg_neg]; exact hmin hz
  set k : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(γ / 2 * -X y))) with hk
  have hk0 : k ≠ 0 := by rw [hk]; exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have hkt : k ≠ ⊤ := ENNReal.ofReal_ne_top
  have hku : k ^ (-u) ≤ K := by
    refine le_trans (le_of_eq ?_) (hK y hy)
    rw [hk, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
    congr 2; ring
  refine le_trans (b := (k * bankLen γ (latField γ Y) s (bnd x)) ^ (-u)) ?_ (le_trans (le_of_eq ?_) (mul_le_mul_left hku _))
  · rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
    exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow h hu.le)
  · by_cases ht : bankLen γ (latField γ Y) s (bnd x) = ⊤
    · rw [ht, ENNReal.mul_top hk0, ENNReal.top_rpow_of_neg (neg_neg_of_pos hu), mul_zero]
    · exact ENNReal.mul_rpow_of_ne_top hkt ht _

/-! ## The distance -/

theorem measurable_bankDist (γ : ℝ) (i : Side) (δ : ℝ) : Measurable fun h : HField => bankDist γ h i δ := by
  have hm (x : ℝ) : MeasurableSet {h : HField | ENNReal.ofReal δ ≤ bankLen γ h i (Ioc 0 x)} :=
    measurableSet_le measurable_const (measurable_len γ i measurableSet_Ioc)
  have hup : ∀ (h : HField) {x y : ℝ}, x ≤ y → ENNReal.ofReal δ ≤ bankLen γ h i (Ioc 0 x) → ENNReal.ofReal δ ≤ bankLen γ h i (Ioc 0 y) :=
    fun h x y hxy hx => hx.trans (measure_mono (Ioc_subset_Ioc_right hxy))
  refine measurable_of_Iio fun a => ?_
  have e : (fun h : HField => bankDist γ h i δ) ⁻¹' Iio a =
      (⋃ q : {q : ℚ // (0 : ℝ) < q ∧ (q : ℝ) < a}, {h : HField | ENNReal.ofReal δ ≤ bankLen γ h i (Ioc 0 ((q : ℚ) : ℝ))}) ∪
      ({_h : HField | 0 < a} ∩ ⋂ n : ℕ, {h : HField | ENNReal.ofReal δ ≤ bankLen γ h i (Ioc 0 ((n : ℝ) + 1))}ᶜ) := by
    ext h
    simp only [mem_preimage, mem_Iio, mem_union, mem_iUnion, mem_inter_iff, mem_iInter, mem_compl_iff, mem_ofPred_eq]
    have hbdd : BddBelow {x : ℝ | 0 < x ∧ ENNReal.ofReal δ ≤ bankLen γ h i (Ioc 0 x)} := ⟨0, fun x hx => hx.1.le⟩
    constructor
    · intro hlt
      by_cases hne : {x : ℝ | 0 < x ∧ ENNReal.ofReal δ ≤ bankLen γ h i (Ioc 0 x)}.Nonempty
      · obtain ⟨x, hx, hxa⟩ := (csInf_lt_iff hbdd hne).1 hlt
        obtain ⟨q, h1, h2⟩ := exists_rat_btwn hxa
        exact Or.inl ⟨⟨q, hx.1.trans h1, h2⟩, hup h h1.le hx.2⟩
      · rw [not_nonempty_iff_eq_empty] at hne
        refine Or.inr ⟨?_, fun n hn => ?_⟩
        · unfold bankDist at hlt
          rwa [hne, Real.sInf_empty] at hlt
        · exact (hne ▸ (⟨by positivity, hn⟩ : (n : ℝ) + 1 ∈ {x : ℝ | 0 < x ∧ ENNReal.ofReal δ ≤ bankLen γ h i (Ioc 0 x)}) :
            (n : ℝ) + 1 ∈ (∅ : Set ℝ)).elim
    · rintro (⟨q, hq⟩ | ⟨ha, hn⟩)
      · exact lt_of_le_of_lt (csInf_le hbdd ⟨q.2.1, hq⟩) q.2.2
      · have hne : {x : ℝ | 0 < x ∧ ENNReal.ofReal δ ≤ bankLen γ h i (Ioc 0 x)} = ∅ := by
          refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
          obtain ⟨n, hxn⟩ := exists_nat_gt x
          exact hn n (hup h (hxn.le.trans (by linarith)) hx.2)
        unfold bankDist
        rwa [hne, Real.sInf_empty]
  rw [e]
  exact (MeasurableSet.iUnion fun q => hm _).union ((MeasurableSet.const _).inter (MeasurableSet.iInter fun n => (hm _).compl))

/-- If the point at length `δ` is farther than `e^{-m}`, then the band below `e^{-m}` is shorter than `δ`. -/
theorem band_lt {γ : ℝ} {h : HField} {i : Side} {δ x : ℝ} (hx : Real.exp (x + 1) < bankDist γ h i δ) :
    bankLen γ h i (bnd x) < ENNReal.ofReal δ := by
  have hsub : bnd x ⊆ Ioc 0 (Real.exp (x + 1)) := fun t ht => ⟨lt_of_lt_of_le (Real.exp_pos x) ht.1, ht.2⟩
  refine lt_of_le_of_lt (measure_mono hsub) (not_le.1 fun hle => not_le.2 hx ?_)
  exact csInf_le ⟨0, fun y hy => hy.1.le⟩ ⟨Real.exp_pos _, hle⟩

/-- **The discrete layer cake**, with Markov's inequality. -/
theorem dist_le {γ lam u : ℝ} (hlam : 0 < lam) (hu : 0 < u) (h : HField) (i : Side) {δ : ℝ} (hδ : 0 < δ) :
    ENNReal.ofReal (min 1 (bankDist γ h i δ) ^ lam) ≤
      ∑' m : ℕ, ENNReal.ofReal (Real.exp (-(lam * m))) * (ENNReal.ofReal (δ ^ u) * bankLen γ h i (bnd (-((m : ℝ) + 1) - 1)) ^ (-u)) := by
  set x := bankDist γ h i δ with hxd
  have hx0 : 0 ≤ x := Real.sInf_nonneg fun y hy => hy.1.le
  rcases hx0.eq_or_lt with h0 | hpos
  · rw [← h0, min_eq_right zero_le_one, Real.zero_rpow hlam.ne', ENNReal.ofReal_zero]
    exact zero_le
  set y := min 1 x with hy
  have hy0 : 0 < y := lt_min one_pos hpos
  have hly : 0 ≤ -Real.log y := neg_nonneg.2 (Real.log_nonpos hy0.le (min_le_left _ _))
  set m : ℕ := ⌊-Real.log y⌋₊ with hm
  have h1 : (m : ℝ) ≤ -Real.log y := Nat.floor_le hly
  have h2 : -Real.log y < m + 1 := Nat.lt_floor_add_one _
  refine le_trans ?_ (ENNReal.le_tsum m)
  have h3 : y ^ lam ≤ Real.exp (-(lam * m)) := by
    rw [Real.rpow_def_of_pos hy0]
    exact Real.exp_le_exp.2 (by nlinarith)
  have h4 : Real.exp (-((m : ℝ) + 1) - 1 + 1) < x := by
    refine lt_of_lt_of_le ?_ (min_le_right 1 x)
    rw [← hy, ← Real.lt_log_iff_exp_lt hy0]
    linarith
  have h5 := band_lt h4
  set L := bankLen γ h i (bnd (-((m : ℝ) + 1) - 1)) with hL
  have h6 : 1 ≤ ENNReal.ofReal (δ ^ u) * L ^ (-u) := by
    rw [← ENNReal.ofReal_rpow_of_pos hδ]
    by_cases hL0 : L = 0
    · rw [hL0, ENNReal.zero_rpow_of_neg (neg_neg_of_pos hu), ENNReal.mul_top]
      · exact le_top
      · exact (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hδ) ENNReal.ofReal_ne_top).ne'
    · have hLt : L ≠ ⊤ := h5.ne_top
      have h7 : L ^ u * L ^ (-u) = 1 := by rw [← ENNReal.rpow_add _ _ hL0 hLt, add_neg_cancel, ENNReal.rpow_zero]
      rw [← h7]
      exact mul_le_mul_left (ENNReal.rpow_le_rpow h5.le hu.le) _
  calc ENNReal.ofReal (y ^ lam) ≤ ENNReal.ofReal (Real.exp (-(lam * m))) * 1 := by
        rw [mul_one]; exact ENNReal.ofReal_le_ofReal h3
    _ ≤ _ := mul_le_mul_right h6 _

end MoT.S22G4
