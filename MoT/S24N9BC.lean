import MoT.S33P1C

/-!
# 24.N9b, part C: from the disk measure to one perimeter

`to_size`: the disk measure on perimeters in `[1,2]`, each field shifted to the perimeter `l`, is a finite multiple of `diskAt γ 2 l`. So an identity
for the disk measure with arbitrary functions of the length gives the identity for every `l > 0` at once.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S24N9B

open MoT.S33P1

variable {γ : ℝ}

theorem meas_per (γ : ℝ) : Measurable (perimeter γ) := S04C3.meas_perimeter γ

/-- 4.C3a for the ordinary disk, with the moment condition proved. -/
theorem sizes (hγ : γ ∈ Ioo 0 2) :
    (∀ l : ℝ, 0 < l → ∀ᵐ h ∂diskAt γ 2 l, perimeter γ h = l) ∧ AEMeasurable (diskAt γ 2) (volume.restrict (Ioi 0)) ∧
    ∃ w : ℝ → ℝ≥0∞, Measurable w ∧ 0 < ∫⁻ l in Icc (1 : ℝ) 2, w l ∧ ∫⁻ l in Icc (1 : ℝ) 2, w l < ⊤ ∧
      diskField γ 2 = ((volume.restrict (Ioi 0)).withDensity w).bind (diskAt γ 2) := by
  have h0 : 0 < γ := hγ.1
  have hW : γ ^ 2 / 2 < 2 := by nlinarith [hγ.1, hγ.2]
  have hc := drift_pos hγ
  set a := 2 * wedgeDrift γ 2 / γ with ha
  have ha0 : 0 < a := by positivity
  have ha1 : a < 4 / γ ^ 2 := by
    have : a = 4 / γ ^ 2 - 1 := by rw [ha]; unfold wedgeDrift; field_simp; ring
    linarith
  have hE : 0 < ∫⁻ h, ENNReal.ofReal (perimeter γ h) ^ a ∂Anc.maxZero γ (wedgeDrift γ 2) ∧
      ∫⁻ h, ENNReal.ofReal (perimeter γ h) ^ a ∂Anc.maxZero γ (wedgeDrift γ 2) < ⊤ := by
    have e : ∫⁻ h, ENNReal.ofReal (perimeter γ h) ^ a ∂Anc.maxZero γ (wedgeDrift γ 2) =
        ∫⁻ h, (bankTotal γ h .left + bankTotal γ h .right) ^ a ∂Anc.maxZero γ (wedgeDrift γ 2) := by
      refine lintegral_congr_ae ?_
      filter_upwards [((S04C1.tails hγ).2.1 _ hc).2.1] with h hh
      show ENNReal.ofReal (perimeter γ h) ^ a = _
      rw [perimeter, ENNReal.ofReal_toReal (ENNReal.add_lt_top.2 ⟨(hh.2.2 _).2, (hh.2.2 _).2⟩).ne]
    rw [e]
    rcases le_or_gt a 1 with h1 | h1
    · exact ((S04C1.tails hγ).2.2 _ hc).2.1 a ⟨ha0, h1⟩
    · exact (S04C3.moments hγ hc h1 ha1).2.1
  obtain ⟨h1, h2, h3⟩ := (S04C3.disk hγ hW).1 hE.2
  set E := ∫⁻ h, ENNReal.ofReal (perimeter γ h) ^ a ∂Anc.maxZero γ (wedgeDrift γ 2) with hEd
  refine ⟨fun l hl => (h1 l hl).2, h2, _, by fun_prop, ?_, ?_, h3⟩
  · have h4 : ∫⁻ _ in Icc (1 : ℝ) 2, E * ENNReal.ofReal (a * 2 ^ (-a - 1)) ≤ ∫⁻ l in Icc (1 : ℝ) 2, E * ENNReal.ofReal (a * l ^ (-a - 1)) := by
      refine setLIntegral_mono' measurableSet_Icc fun l hl => ?_
      gcongr E * ENNReal.ofReal (a * ?_)
      exact Real.rpow_le_rpow_of_nonpos (one_pos.trans_le hl.1) hl.2 (by linarith)
    refine lt_of_lt_of_le ?_ h4
    rw [setLIntegral_const, Real.volume_Icc]
    refine ENNReal.mul_pos (ENNReal.mul_pos hE.1.ne' (ENNReal.ofReal_pos.2 (by positivity)).ne').ne' ?_
    norm_num
  · have h4 : ∫⁻ l in Icc (1 : ℝ) 2, E * ENNReal.ofReal (a * l ^ (-a - 1)) ≤ ∫⁻ _ in Icc (1 : ℝ) 2, E * ENNReal.ofReal a := by
      refine setLIntegral_mono' measurableSet_Icc fun l hl => ?_
      gcongr E * ENNReal.ofReal ?_
      exact mul_le_of_le_one_right ha0.le (Real.rpow_le_one_of_one_le_of_nonpos hl.1 (by linarith))
    refine h4.trans_lt ?_
    rw [setLIntegral_const, Real.volume_Icc]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top hE.2 ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top

/-- One on `[1,2]`. -/
def win (x : ℝ) : ℝ≥0∞ := (Icc (1 : ℝ) 2).indicator (fun _ => 1) x

theorem measurable_win : Measurable win := measurable_const.indicator measurableSet_Icc

theorem win_ne (x : ℝ) : win x ≠ ⊤ := by
  unfold win; by_cases h : x ∈ Icc (1 : ℝ) 2 <;> simp [h]

/-- The constant which carries the perimeter `x` to `l`. -/
def lift (γ l x : ℝ) : ℝ := 2 / γ * Real.log (l / x)

theorem measurable_lift (γ l : ℝ) : Measurable (lift γ l) := by unfold lift; fun_prop

theorem meas_lifted (γ l : ℝ) {Φ : HField → ℝ≥0∞} (hΦ : Measurable Φ) :
    Measurable fun p : ℝ × HField => win p.1 * Φ (shift p.2 (lift γ l p.1)) :=
  (measurable_win.comp measurable_fst).mul (hΦ.comp (S04C3.meas_shift measurable_snd ((measurable_lift γ l).comp measurable_fst)))

/-- **From the disk measure to one perimeter.** -/
theorem to_size (hγ : γ ∈ Ioo 0 2) : ∃ m : ℝ≥0∞, m ≠ 0 ∧ m ≠ ⊤ ∧ ∀ l : ℝ, 0 < l → ∀ Φ : HField → ℝ≥0∞, Measurable Φ →
    ∫⁻ h, win (perimeter γ h) * Φ (shift h (lift γ l (perimeter γ h))) ∂diskField γ 2 = m * ∫⁻ h, Φ h ∂diskAt γ 2 l := by
  have hW : γ ^ 2 / 2 < 2 := by nlinarith [hγ.1, hγ.2]
  obtain ⟨h1, h2, w, hw, hw0, hw1, hD⟩ := sizes hγ
  refine ⟨_, hw0.ne', hw1.ne, fun l hl Φ hΦ => ?_⟩
  have hs := (S04C3.disk hγ hW).2
  have msh : ∀ c : ℝ, Measurable fun h : HField => shift h c := fun c => S04C3.meas_shift measurable_id measurable_const
  have hf : Measurable fun h => win (perimeter γ h) * Φ (shift h (lift γ l (perimeter γ h))) :=
    (meas_lifted γ l hΦ).comp ((meas_per γ).prodMk measurable_id)
  rw [hD, Measure.lintegral_bind (h2.mono_ac (withDensity_absolutelyContinuous _ _)) hf.aemeasurable]
  have key : ∀ x : ℝ, 0 < x →
      ∫⁻ h, win (perimeter γ h) * Φ (shift h (lift γ l (perimeter γ h))) ∂diskAt γ 2 x = win x * ∫⁻ h, Φ h ∂diskAt γ 2 l := fun x hx => by
    have e1 : ∫⁻ h, win (perimeter γ h) * Φ (shift h (lift γ l (perimeter γ h))) ∂diskAt γ 2 x = ∫⁻ h, win x * Φ (shift h (lift γ l x)) ∂diskAt γ 2 x :=
      lintegral_congr_ae ((h1 x hx).mono fun h hh => by simp only; rw [hh])
    have m2 : Measurable fun h => Φ (shift h (lift γ l x)) := hΦ.comp (msh _)
    rw [e1, lintegral_const_mul' _ _ (win_ne x), hs x hx, hs l hl, lintegral_map m2 (msh _), lintegral_map hΦ (msh _)]
    congr 1
    refine lintegral_congr fun h => ?_
    rw [S04C3.shift_shift, lift, ← mul_add, ← Real.log_mul hx.ne' (div_pos hl hx).ne', mul_div_cancel₀ _ hx.ne']
  have hac := withDensity_absolutelyContinuous (volume.restrict (Ioi (0 : ℝ))) w
  rw [lintegral_congr_ae (hac.ae_le ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => key x hx)), lintegral_mul_const _ measurable_win]
  congr 1
  rw [lintegral_withDensity_eq_lintegral_mul _ hw measurable_win, ← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ Icc (1 : ℝ) 2
  · have hx' : x ∈ Ioi (0 : ℝ) := one_pos.trans_le hx.1
    simp [win, hx, hx']
  · by_cases hx' : x ∈ Ioi (0 : ℝ) <;> simp [win, hx, hx']

end MoT.S24N9B
