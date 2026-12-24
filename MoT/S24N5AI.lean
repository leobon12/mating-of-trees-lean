import MoT.S24N5AG
import MoT.S24N17D
import MoT.S24N5AF

/-!
# 24.N5a, part I: the law before the limit, on the reference space of part F

`late`: the window of the scaled path on survival. `prelim`: the scaled data have the density `K · Dn` with respect to `dz ⊗ Mt`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev MoT.Sk24
open scoped NNReal ENNReal Real

namespace MoT.S24N5A

open MoT.S02C10B MoT.Pf.S02_C3 MoT.Pf.S02_C2i MoT.Pf.S02_C0

/-- The density before the limit. -/
def Dn (θ : ℝ) (u v : ℝ≥0) (m : ℝ≥0 × PathC) (z : ℂ) : ℝ≥0∞ :=
  if v < m.1 then ENNReal.ofReal (coneKernel θ ((m.1 : ℝ) - v) (m.2 (v - u)) z) else ENNReal.ofReal (entrance (π / θ) m.1 z)

lemma measurable_ker₃ (θ : ℝ) : Measurable fun q : ℝ × ℂ × ℂ => coneKernel θ q.1 q.2.1 q.2.2 := by
  unfold coneKernel
  refine Measurable.mul (by fun_prop) (Measurable.tsum fun j => ?_)
  have := measurable_besselI (((j : ℝ) + 1) * (π / θ))
  fun_prop

lemma measurable_Dn (θ : ℝ) (u v : ℝ≥0) : Measurable fun q : (ℝ≥0 × PathC) × ℂ => Dn θ u v q.1 q.2 := by
  have h1 : Measurable fun q : (ℝ≥0 × PathC) × ℂ => ((q.1.1 : ℝ) - v, (q.1.2 (v - u), q.2)) :=
    ((measurable_coe_nnreal_real.comp measurable_fst.fst).sub_const _).prodMk (((measurable_evalC _).comp measurable_fst.snd).prodMk measurable_snd)
  have h2 : Measurable fun q : (ℝ≥0 × PathC) × ℂ => ((q.1.1 : ℝ), q.2) := (measurable_coe_nnreal_real.comp measurable_fst.fst).prodMk measurable_snd
  exact Measurable.ite (measurableSet_lt measurable_const measurable_fst.fst) ((measurable_ker₃ θ).comp h1).ennreal_ofReal
    ((S24N17.measurable_entrance₂ (π / θ)).comp h2).ennreal_ofReal

/-- The factor of the scaling. -/
def Kc (p : ℝ) (R : ℝ≥0) : ℝ≥0∞ := ((R ^ 2 : ℝ≥0) : ℝ≥0∞) * (ENNReal.ofReal ((R : ℝ) ^ 2) * ENNReal.ofReal ((R : ℝ) ^ (-p - 2)))

section Pot

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  {E : Ω → Set ℝ≥0} {β : ℝ} {ℓ : ℝ≥0 → Ω → ℝ≥0} {C : ℝ≥0} {u v R : ℝ≥0}

lemma scl_scl (hR : 0 < R) (x : PathC) : scl R⁻¹ (scl R x) = x := by
  ext t
  change (((R⁻¹ : ℝ≥0) : ℝ) : ℂ) * (((R : ℝ) : ℂ) * x (t / R⁻¹ ^ 2 / R ^ 2)) = x t
  have h1 : t / R⁻¹ ^ 2 / R ^ 2 = t := by field_simp
  have h2 : ((R : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (NNReal.coe_pos.2 hR).ne'
  rw [h1, NNReal.coe_inv, Complex.ofReal_inv, inv_mul_cancel_left₀ h2]

/-- The scaled path on the window, from the path on `[R²u, T]`. -/
lemma window_scaled (hR : 0 < R) {q : Ω × ℝ≥0} (hc : Continuous (path Z q.1)) (huv : u ≤ v) (hq : R ^ 2 * v < q.2) :
    window (scaledPath σ ρ Z R q) u (v - u) = stopC (v - u) (scl R⁻¹ (window (backPath σ ρ (path Z q.1) q.2) (R ^ 2 * u) (q.2 - R ^ 2 * u))) := by
  have hb : Continuous (backPath σ ρ (path Z q.1) q.2) := continuous_back hc _
  have hs : Continuous (scaledPath σ ρ Z R q) := (hb.comp (by fun_prop : Continuous fun u : ℝ≥0 => R ^ 2 * u)).div_const _
  ext t
  rw [S24N5B.window_apply hs]
  change backPath σ ρ (path Z q.1) q.2 (R ^ 2 * (u + min t (v - u))) / ((R : ℝ) : ℂ) =
    (((R⁻¹ : ℝ≥0) : ℝ) : ℂ) * window (backPath σ ρ (path Z q.1) q.2) (R ^ 2 * u) (q.2 - R ^ 2 * u) (min t (v - u) / R⁻¹ ^ 2)
  have h1 : min t (v - u) / R⁻¹ ^ 2 = R ^ 2 * min t (v - u) := by field_simp
  have h2 : R ^ 2 * min t (v - u) ≤ q.2 - R ^ 2 * u := by
    refine le_tsub_of_add_le_left ?_
    calc R ^ 2 * u + R ^ 2 * min t (v - u) ≤ R ^ 2 * u + R ^ 2 * (v - u) := by gcongr; exact min_le_right _ _
      _ = R ^ 2 * v := by rw [← mul_add, add_tsub_cancel_of_le huv]
      _ ≤ q.2 := hq.le
  rw [h1, S24N5B.window_apply hb, min_eq_left h2, ← mul_add, NNReal.coe_inv, Complex.ofReal_inv, div_eq_inv_mul]

/-- **The window on survival.** -/
theorem late (hρ : -1 < ρ ∧ ρ < 1) (hℓ : IsLocalTime 𝓕 E Z β ℓ P) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P) (h3 : HasN3 P σ ρ Z ℓ C)
    (hu : 0 < u) (huv : u < v) (hR : 0 < R) {F : ℂ × (ℝ≥0 × PathC) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ q in {q : Ω × ℝ≥0 | R ^ 2 * v < q.2}, F (whiten σ ρ (-Z q.2 q.1) / (R : ℝ), (q.2 / R ^ 2, window (scaledPath σ ρ Z R q) u (v - u))) ∂recPot P ℓ =
      C * (Kc (expo ρ) R * ∫⁻ t in Ioi v, (∫⁻ w, (∫⁻ z in Lev.sector (angle ρ), ENNReal.ofReal (coneKernel (angle ρ) ((t : ℝ) - v) (w (v - u)) z) *
        F (z, (t, w))) ∂pathM (angle ρ) u (v - u)) ∂leb) := by
  have hθ := angle_mem hρ
  have hR2 : 0 < R ^ 2 := by positivity
  have hR' : (0 : ℝ) < R := hR
  set s := R ^ 2 * u with hsd
  have hs : 0 < s := mul_pos hR2 hu
  have hsv : s ≤ R ^ 2 * v := mul_le_mul_right huv.le _
  -- the test function
  set Φ₀ : ℝ≥0 × PathC → ℝ≥0∞ := fun q => F (q.2 (q.1 - s) / (R : ℝ), (q.1 / R ^ 2, stopC (v - u) (scl R⁻¹ q.2))) with hΦ₀
  have hΦ₀m : Measurable Φ₀ := by
    have hev : Continuous fun q : ℝ≥0 × PathC => q.2 (q.1 - s) := by fun_prop
    exact hF.comp ((hev.measurable.div_const _).prodMk ((measurable_fst.div_const _).prodMk
      ((measurable_stopC _).comp ((measurable_scl _).comp measurable_snd))))
  have hL : MeasurableSet {q : ℝ≥0 × PathC | R ^ 2 * v < q.1} := measurableSet_lt measurable_const measurable_fst
  have h := n3_rec hℓ hZ h𝓕 h3 hs (hΦ₀m.indicator hL)
  have hS : MeasurableSet {q : Ω × ℝ≥0 | R ^ 2 * v < q.2} := measurableSet_lt measurable_const measurable_snd
  have e1 : ∫⁻ q in {q : Ω × ℝ≥0 | R ^ 2 * v < q.2}, F (whiten σ ρ (-Z q.2 q.1) / (R : ℝ), (q.2 / R ^ 2, window (scaledPath σ ρ Z R q) u (v - u))) ∂recPot P ℓ =
      ∫⁻ q in {q : Ω × ℝ≥0 | s < q.2}, {q : ℝ≥0 × PathC | R ^ 2 * v < q.1}.indicator Φ₀
        (q.2, window (backPath σ ρ (path Z q.1) q.2) s (q.2 - s)) ∂recPot P ℓ := by
    have hsub : {q : Ω × ℝ≥0 | R ^ 2 * v < q.2} ∩ {q : Ω × ℝ≥0 | s < q.2} = {q : Ω × ℝ≥0 | R ^ 2 * v < q.2} :=
      inter_eq_left.2 fun q hq => lt_of_le_of_lt hsv hq
    rw [show (fun q : Ω × ℝ≥0 => {q : ℝ≥0 × PathC | R ^ 2 * v < q.1}.indicator Φ₀ (q.2, window (backPath σ ρ (path Z q.1) q.2) s (q.2 - s))) =
      {q : Ω × ℝ≥0 | R ^ 2 * v < q.2}.indicator fun q => Φ₀ (q.2, window (backPath σ ρ (path Z q.1) q.2) s (q.2 - s)) from rfl,
      setLIntegral_indicator hS, hsub]
    refine setLIntegral_congr_fun_ae hS ?_
    filter_upwards [ae_good hℓ hZ] with q hq hq2
    have h4 : s < q.2 := lt_of_le_of_lt hsv hq2
    rw [hΦ₀]
    simp only
    rw [window_scaled hR hq.1 huv.le hq2, S24N5B.window_apply (continuous_back hq.1 _), min_self, add_tsub_cancel_of_le h4.le, back_end hq.2]
  rw [e1, h]
  refine congrArg (HMul.hMul (C : ℝ≥0∞)) ?_
  -- scaling of the time
  rw [← lintegral_indicator measurableSet_Ioi, lint_leb_scale hR2, Kc, mul_assoc]
  refine congrArg (HMul.hMul ((R ^ 2 : ℝ≥0) : ℝ≥0∞)) ?_
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
  refine lintegral_congr fun t => ?_
  by_cases ht : t ∈ Ioi v
  swap
  · rw [indicator_of_notMem ht, mul_zero]
    have ht' : ¬ R ^ 2 * v < R ^ 2 * t := fun h => ht (lt_of_mul_lt_mul_left' h)
    by_cases h5 : R ^ 2 * t ∈ Ioi s
    · rw [indicator_of_mem h5]
      refine (lintegral_congr fun y => ?_).trans lintegral_zero
      have e6 : (fun x : PathC => {q : ℝ≥0 × PathC | R ^ 2 * v < q.1}.indicator Φ₀ (R ^ 2 * t, x)) = fun _ => 0 := by
        funext x; exact indicator_of_notMem (s := {q : ℝ≥0 × PathC | R ^ 2 * v < q.1}) ht' _
      rw [e6, killedInt_eq]
      simp
    · rw [indicator_of_notMem h5]
  have ht0 : u ≤ t := huv.le.trans (le_of_lt ht)
  have htv : R ^ 2 * v < R ^ 2 * t := mul_lt_mul_of_pos_left ht hR2
  rw [indicator_of_mem ht, indicator_of_mem (show R ^ 2 * t ∈ Ioi s from lt_of_le_of_lt hsv htv)]
  have e6 : (fun x : PathC => {q : ℝ≥0 × PathC | R ^ 2 * v < q.1}.indicator Φ₀ (R ^ 2 * t, x)) = fun x => Φ₀ (R ^ 2 * t, x) := by
    funext x; exact indicator_of_mem (s := {q : ℝ≥0 × PathC | R ^ 2 * v < q.1}) htv _
  have e7 : R ^ 2 * t - s = R ^ 2 * (t - u) := by rw [hsd, mul_tsub]
  have hsum : t - u = (v - u) + (t - v) := by rw [add_comm]; exact (tsub_add_tsub_cancel (le_of_lt ht) huv.le).symm
  have hΨ : Measurable fun x : PathC => Φ₀ (R ^ 2 * t, x) := hΦ₀m.comp (measurable_const.prodMk measurable_id)
  have hG : Measurable fun x : PathC × ℂ => F (x.2, (t, x.1)) := hF.comp (measurable_snd.prodMk (measurable_const.prodMk measurable_fst))
  rw [e6, lint_sector_scale hθ hR', mul_assoc]
  refine congrArg (HMul.hMul (ENNReal.ofReal ((R : ℝ) ^ 2))) ?_
  have e8 : ∀ y, ENNReal.ofReal (entrance (expo ρ) s (((R : ℝ) : ℂ) * y)) * killedInt (angle ρ) (R ^ 2 * t - s) (((R : ℝ) : ℂ) * y) (fun x => Φ₀ (R ^ 2 * t, x)) =
      ENNReal.ofReal ((R : ℝ) ^ (-expo ρ - 2)) * (ENNReal.ofReal (entrance (expo ρ) u y) * killedInt (angle ρ) (v - u) y fun x =>
        ∫⁻ z in Lev.sector (angle ρ), ENNReal.ofReal (coneKernel (angle ρ) (t - v : ℝ≥0) (x (v - u)) z) * F (z, (t, x))) := fun y => by
    have a1 : (s : ℝ) = (R : ℝ) ^ 2 * u := by rw [hsd]; push_cast; rfl
    rw [a1, entrance_scale _ hR' (NNReal.coe_nonneg u), ENNReal.ofReal_mul (by positivity), e7, killedInt_scale hθ hR _ _ hΨ, mul_assoc]
    refine congrArg _ (congrArg _ ?_)
    refine Eq.trans ?_ (killedInt_markov hθ y (v - u) (tsub_pos_of_lt ht) hG)
    rw [← hsum]
    refine congrArg (killedInt (angle ρ) (t - u) y) (funext fun x => ?_)
    simp only [hΦ₀]
    rw [scl_scl hR, e7, mul_div_cancel_left₀ _ hR2.ne']
    change F ((((R : ℝ) : ℂ) * x (R ^ 2 * (t - u) / R ^ 2)) / ((R : ℝ) : ℂ), _) = _
    rw [mul_div_cancel_left₀ _ hR2.ne', mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hR'.ne')]
  simp only [e8]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine congrArg _ ((lintegral_pathM hθ u (v - u) (measurable_kerInt _ hG _)).trans ?_)
  rw [NNReal.coe_sub (le_of_lt ht)]

/-- **Survival to at most `R²v`**: only the time and the end point are seen. -/
theorem early' (hρ : -1 < ρ ∧ ρ < 1) (hℓ : IsLocalTime 𝓕 E Z β ℓ P) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P) (h3 : HasN3 P σ ρ Z ℓ C)
    (hR : 0 < R) {F : ℂ × ℝ≥0 → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ q in {q : Ω × ℝ≥0 | 0 < q.2} \ {q : Ω × ℝ≥0 | R ^ 2 * v < q.2}, F (whiten σ ρ (-Z q.2 q.1) / (R : ℝ), q.2 / R ^ 2) ∂recPot P ℓ =
      C * (Kc (expo ρ) R * ∫⁻ t in Iic v, (∫⁻ z in Lev.sector (angle ρ), ENNReal.ofReal (entrance (expo ρ) t z) * F (z, t)) ∂leb) := by
  have hθ := angle_mem hρ
  have hR2 : 0 < R ^ 2 := by positivity
  have hR' : (0 : ℝ) < R := hR
  set G : ℝ≥0 × ℂ → ℝ≥0∞ := {q : ℝ≥0 × ℂ | q.1 ≤ R ^ 2 * v}.indicator fun q => F (q.2 / (R : ℝ), q.1 / R ^ 2) with hG
  have hGm : Measurable G := (hF.comp ((measurable_snd.div_const _).prodMk (measurable_fst.div_const _))).indicator
    (measurableSet_le measurable_fst measurable_const)
  have h := early hρ hℓ hZ h𝓕 h3 hGm
  have hS : MeasurableSet {q : Ω × ℝ≥0 | q.2 ≤ R ^ 2 * v} := measurableSet_le measurable_snd measurable_const
  have e1 : ∫⁻ q in {q : Ω × ℝ≥0 | 0 < q.2}, G (q.2, whiten σ ρ (-Z q.2 q.1)) ∂recPot P ℓ =
      ∫⁻ q in {q : Ω × ℝ≥0 | 0 < q.2} \ {q : Ω × ℝ≥0 | R ^ 2 * v < q.2}, F (whiten σ ρ (-Z q.2 q.1) / (R : ℝ), q.2 / R ^ 2) ∂recPot P ℓ := by
    rw [show (fun q : Ω × ℝ≥0 => G (q.2, whiten σ ρ (-Z q.2 q.1))) = {q : Ω × ℝ≥0 | q.2 ≤ R ^ 2 * v}.indicator
      fun q => F (whiten σ ρ (-Z q.2 q.1) / (R : ℝ), q.2 / R ^ 2) from rfl, setLIntegral_indicator hS]
    congr 2
    ext q
    simp only [mem_inter_iff, mem_ofPred_eq, Set.mem_sdiff, not_lt]
    exact and_comm
  rw [← e1, h]
  refine congrArg (HMul.hMul (C : ℝ≥0∞)) ?_
  rw [← lintegral_indicator measurableSet_Ioi, lint_leb_scale hR2, Kc, mul_assoc]
  refine congrArg (HMul.hMul ((R ^ 2 : ℝ≥0) : ℝ≥0∞)) ?_
  rw [← lintegral_indicator measurableSet_Iic, ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
  refine lintegral_congr_ae ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (Pf.S02_B3.leb_singleton 0)] with t ht0
  have ht0' : 0 < t := pos_iff_ne_zero.2 ht0
  rw [indicator_of_mem (show R ^ 2 * t ∈ Ioi (0 : ℝ≥0) from mul_pos hR2 ht0')]
  by_cases ht : t ∈ Iic v
  · rw [indicator_of_mem ht, lint_sector_scale hθ hR', mul_assoc]
    refine congrArg (HMul.hMul (ENNReal.ofReal ((R : ℝ) ^ 2))) ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun z => ?_
    have a1 : ((R ^ 2 * t : ℝ≥0) : ℝ) = (R : ℝ) ^ 2 * t := by push_cast; rfl
    have a2 : G (R ^ 2 * t, ((R : ℝ) : ℂ) * z) = F (z, t) := by
      rw [hG, indicator_of_mem (show (R ^ 2 * t, ((R : ℝ) : ℂ) * z) ∈ {q : ℝ≥0 × ℂ | q.1 ≤ R ^ 2 * v} from
        (mul_le_mul_right (show t ≤ v from ht) (R ^ 2) : R ^ 2 * t ≤ R ^ 2 * v))]
      simp only
      rw [mul_div_cancel_left₀ _ hR2.ne', mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hR'.ne')]
    rw [a1, a2, entrance_scale _ hR' (NNReal.coe_nonneg t), ENNReal.ofReal_mul (by positivity), mul_assoc]
  · rw [indicator_of_notMem ht, mul_zero]
    refine (lintegral_congr fun z => ?_).trans lintegral_zero
    rw [hG, indicator_of_notMem (show (R ^ 2 * t, z) ∉ {q : ℝ≥0 × ℂ | q.1 ≤ R ^ 2 * v} from fun h => ht (le_of_mul_le_mul_left h hR2)), mul_zero]

/-- **The law before the limit**: end point, time and window have the density `Dn`, up to a constant. -/
theorem prelim (hρ : -1 < ρ ∧ ρ < 1) (hℓ : IsLocalTime 𝓕 E Z β ℓ P) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P) (h3 : HasN3 P σ ρ Z ℓ C)
    (hu : 0 < u) (huv : u < v) (hR : 0 < R) {F : ℂ × (ℝ≥0 × PathC) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ q in {q : Ω × ℝ≥0 | 0 < q.2}, F (whiten σ ρ (-Z q.2 q.1) / (R : ℝ), (q.2 / R ^ 2, lastW u v (scaledPath σ ρ Z R q) (q.2 / R ^ 2))) ∂recPot P ℓ =
      C * (Kc (expo ρ) R * ∫⁻ m, (∫⁻ z in Lev.sector (angle ρ), Dn (angle ρ) u v m z * F (z, m)) ∂Mt (angle ρ) u v) := by
  have hθ := angle_mem hρ
  have hR2 : 0 < R ^ 2 := by positivity
  have hS : MeasurableSet {q : Ω × ℝ≥0 | R ^ 2 * v < q.2} := measurableSet_lt measurable_const measurable_snd
  have h0 : MeasurableSet {q : Ω × ℝ≥0 | 0 < q.2} := measurableSet_lt measurable_const measurable_snd
  have hin : {q : Ω × ℝ≥0 | 0 < q.2} ∩ {q : Ω × ℝ≥0 | R ^ 2 * v < q.2} = {q : Ω × ℝ≥0 | R ^ 2 * v < q.2} :=
    inter_eq_right.2 fun q hq => (lt_of_le_of_lt zero_le (show R ^ 2 * v < q.2 from hq) : 0 < q.2)
  have hm : Measurable fun m : ℝ≥0 × PathC => ∫⁻ z in Lev.sector (angle ρ), Dn (angle ρ) u v m z * F (z, m) :=
    Measurable.lintegral_prod_right' (f := fun x : (ℝ≥0 × PathC) × ℂ => Dn (angle ρ) u v x.1 x.2 * F (x.2, x.1))
      ((measurable_Dn _ u v).mul (hF.comp measurable_swap))
  have e1 := late hρ hℓ hZ h𝓕 h3 hu huv hR hF
  have hF0 : Measurable fun q : ℂ × ℝ≥0 => F (q.1, (q.2, 0)) := hF.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  have e2 := early' (v := v) hρ hℓ hZ h𝓕 h3 hR hF0
  rw [lint_Mt _ hu hθ hm, mul_add, mul_add, ← lintegral_inter_add_sdiff _ _ hS, hin, add_comm]
  refine congrArg₂ _ ?_ ?_
  · refine Eq.trans ?_ (e2.trans ?_)
    · refine setLIntegral_congr_fun (h0.diff hS) fun q hq => ?_
      have hq' : ¬ v < q.2 / R ^ 2 := by
        rw [lt_div_iff₀' hR2]; exact hq.2
      simp only
      rw [lastW, ite_eq_right hq']
    · refine congrArg _ (congrArg _ (setLIntegral_congr_fun measurableSet_Iic fun t ht => ?_))
      simp only [Dn, not_lt.2 (show t ≤ v from ht), ite_false]
      rfl
  · refine Eq.trans ?_ (e1.trans ?_)
    · refine setLIntegral_congr_fun hS fun q hq => ?_
      have hq' : v < q.2 / R ^ 2 := by
        rw [lt_div_iff₀' hR2]; exact hq
      rw [lastW, ite_eq_left hq']
    · refine congrArg _ (congrArg _ (setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_))
      simp only [Dn, show v < t from ht, ite_true]

end Pot

end MoT.S24N5A
