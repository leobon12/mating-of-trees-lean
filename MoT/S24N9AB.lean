import MoT.S24N9AA
import MoT.S03F1
import MoT.Sk24tDef

/-!
# 24.N9a, part B: the change of pin, and the symmetry of the measure with three marks

`repin`: `∫ e^{su} du E F(G + m + u)`, `G` pinned on the unit semicircle, is up to a constant the same with `G` pinned by a test `φ` of mass one and the
mean `m - s (potential of φ)`. `J_turn`: the measure of 24.N8 (`a = d`, `v = 0`) is invariant under `z ↦ 1 - z̄`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S24N9A

open MoT.Anc MoT.For MoT.S03F1 MoT.S03A12 MoT.Sk24t MoT.S03A5

/-- The pinned kernel of `ℍ`. -/
abbrev kerS : ℂ → ℂ → ℝ := pinKer kerH semi

/-- `2 log⁺|z| + 2 log⁺|w|`. -/
def plusS (z w : ℂ) : ℝ := 2 * (Real.posLog ‖z‖ + Real.posLog ‖w‖)

theorem kerS_eq (z w : ℂ) : kerS z w = kerH z w + plusS z w := semi_pin.2 z w

theorem cont_pos : Continuous fun z : ℂ => Real.posLog ‖z‖ := Real.continuous_posLog.comp continuous_norm

theorem ker_kerS : Ker hWin fun z w => kerH z w + cutK hWin plusS z w :=
  ker_add (ker_kerH hWin) (fun z _ w _ => by unfold plusS; ring) (by unfold Cont2 plusS; have := cont_pos; fun_prop)

theorem int_kerH (φ : HTest) (z : ℂ) : Integrable fun w => kerH w z * φ w :=
  ((int_kerC φ z).add (int_kerC φ (star z))).congr (ae_of_all _ fun w => by simp only [Pi.add_apply, kerH_eq]; ring)

theorem cont_potH (φ : HTest) : Continuous (potL kerH φ) := by
  have e : potL kerH φ = fun z => potL kerC φ z + potL kerC φ (star z) := by
    funext z
    unfold potL
    rw [← integral_add (int_kerC φ z) (int_kerC φ (star z))]
    exact integral_congr_ae (ae_of_all _ fun w => by simp only [kerH_eq]; ring)
  rw [e]
  exact (continuous_potC φ).add ((continuous_potC φ).comp continuous_star)

/-- The potential of a multiple of a test of mass one, for the pinned kernel. -/
theorem potS_eq {φ : HTest} (h1 : ∫ z, φ z = 1) (c : ℝ) (z : ℂ) :
    potL kerS (c • φ : HTest) z = c * (potL kerH φ z + 2 * Real.posLog ‖z‖) + c * (2 * ∫ w, Real.posLog ‖w‖ * φ w) := by
  have i1 := int_kerH φ z
  have i2 : Integrable fun w => Real.posLog ‖w‖ * φ w := (integrable_mul_cont φ cont_pos).congr (ae_of_all _ fun w => mul_comm _ _)
  have i3 := integrable_test φ
  have e : ∀ w, kerS w z * (c • φ : HTest) w = c * (kerH w z * φ w + 2 * (Real.posLog ‖w‖ * φ w) + 2 * Real.posLog ‖z‖ * φ w) := fun w => by
    show kerS w z * (c * φ w) = _
    rw [kerS_eq]; unfold plusS; ring
  unfold potL
  simp only [e]
  rw [integral_const_mul, integral_add (f := fun w => kerH w z * φ w + 2 * (Real.posLog ‖w‖ * φ w)) (i1.add (i2.const_mul 2)) (i3.const_mul _),
    integral_add i1 (i2.const_mul 2), integral_const_mul, integral_const_mul, h1]
  ring

instance : IsProbabilityMeasure freeH := by unfold freeH; infer_instance

theorem gauss_freeH : IsGaussField hWin kerS freeH := isGaussField_pin .half semi_pin.1

theorem gauss_pin {φ : HTest} (h1 : ∫ z, φ z = 1) : IsGauss hWin (pinT kerH φ) freeH fun G => shift G (-(G φ)) :=
  free_pin_smooth .half φ h1 ((isGauss_id.2 gauss_freeH).free (ker_kerH hWin) (good_of_pin .half semi_pin.1))

theorem meas_sh {S : Type} [MeasurableSpace S] {f : S → HField} {t : S → ℝ} (hf : Measurable f) (ht : Measurable t) :
    Measurable fun s => shift (f s) (t s) := by
  refine Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_
  simp only [shift_eval]
  exact ((measurable_eval φ).comp hf).add (ht.mul_const _)

theorem meas_add_reg {S : Type} [MeasurableSpace S] {f : S → HField} (hf : Measurable f) (k : HField) : Measurable fun s => f s + k := by
  refine Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_
  exact ((measurable_eval φ).comp hf).add measurable_const

/-- The constant is moved to the pairing with `φ`. -/
theorem repin_left (s : ℝ) (r : HField) (φ : HTest) {F : HField → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ u : ℝ, ex (s * u) * ∫⁻ G, F (shift (G + r) u) ∂freeH =
      ∫⁻ v : ℝ, ex (s * v) * ∫⁻ G, ex (G ((-s) • φ : HTest)) * F (shift (shift G (-(G φ)) + r) v) ∂freeH := by
  have hms' : Measurable fun u : ℝ => ex (s * u) := measurable_ex.comp (measurable_const_mul s)
  have hφ := measurable_eval φ
  have mA : Measurable fun q : ℝ × HField => ex (s * q.1) * F (shift (q.2 + r) q.1) :=
    (hms'.comp measurable_fst).mul (hF.comp (meas_sh (meas_add_reg measurable_snd _) measurable_fst))
  have mB : Measurable fun q : HField × ℝ => ex (s * q.2) * (ex (q.1 ((-s) • φ : HTest)) * F (shift (shift q.1 (-(q.1 φ)) + r) q.2)) :=
    (hms'.comp measurable_snd).mul ((measurable_ex.comp ((measurable_eval _).comp measurable_fst)).mul
      (hF.comp (meas_sh (meas_add_reg (meas_sh measurable_fst (hφ.comp measurable_fst).neg) _) measurable_snd)))
  have e1 : ∀ G : HField, ∫⁻ u : ℝ, ex (s * u) * F (shift (G + r) u) =
      ∫⁻ v : ℝ, ex (s * v) * (ex (G ((-s) • φ : HTest)) * F (shift (shift G (-(G φ)) + r) v)) := fun G => by
    rw [← lintegral_sub_right_eq_self (fun u : ℝ => ex (s * u) * F (shift (G + r) u)) (G φ)]
    refine lintegral_congr fun v => ?_
    have a1 : ex (s * (v - G φ)) = ex (s * v) * ex (G ((-s) • φ : HTest)) := by
      rw [← ex_add, map_smul, smul_eq_mul]; congr 1; ring
    have a2 : shift (G + r) (v - G φ) = shift (shift G (-(G φ)) + r) v := by
      refine S03S2.fext fun ψ => ?_
      simp only [shift_eval, S03S2.add_app]; ring
    rw [a1, a2, mul_assoc]
  have p1 : ∀ u : ℝ, ex (s * u) * ∫⁻ G, F (shift (G + r) u) ∂freeH = ∫⁻ G, ex (s * u) * F (shift (G + r) u) ∂freeH :=
    fun u => (lintegral_const_mul' _ _ (ex_ne_top _)).symm
  have p2 : ∀ v : ℝ, ex (s * v) * ∫⁻ G, ex (G ((-s) • φ : HTest)) * F (shift (shift G (-(G φ)) + r) v) ∂freeH =
      ∫⁻ G, ex (s * v) * (ex (G ((-s) • φ : HTest)) * F (shift (shift G (-(G φ)) + r) v)) ∂freeH :=
    fun u => (lintegral_const_mul' _ _ (ex_ne_top _)).symm
  simp only [p1, p2]
  rw [lintegral_lintegral_swap mA.aemeasurable, lintegral_congr e1]
  exact lintegral_lintegral_swap mB.aemeasurable

/-- The shift by the potential, inside the pinned field. -/
theorem repin_point {k m : ℂ → ℝ} (hk : ContinuousOn k (points hWin)) (hm : ContinuousOn m (points hWin)) (φ : HTest) (G : HField) (v : ℝ) :
    shift (shift (G + regular hWin k) (-((G + regular hWin k) φ)) + regular hWin m) v =
      shift (shift G (-(G φ)) + regular hWin fun z => k z + m z) (v - ∫ z, k z * φ z) := by
  have lk := hk.locallyIntegrableOn hWin.isOpen.measurableSet (μ := volume)
  have lm := hm.locallyIntegrableOn hWin.isOpen.measurableSet (μ := volume)
  have lkm := (hk.add hm).locallyIntegrableOn hWin.isOpen.measurableSet (μ := volume)
  refine S03S2.fext fun ψ => ?_
  have a1 : regular hWin (fun z => k z + m z) ψ = regular hWin k ψ + regular hWin m ψ := by
    rw [S03F4.regular_eval lk, S03F4.regular_eval lm, ← integral_add (S03F4.integrable_mul_test lk ψ) (S03F4.integrable_mul_test lm ψ)]
    refine (S03F4.regular_eval lkm ψ).trans (integral_congr_ae (ae_of_all _ fun z => ?_))
    exact add_mul _ _ _
  have a2 : regular hWin k φ = ∫ z, k z * φ z := S03F4.regular_eval lk φ
  simp only [shift_eval, S03S2.add_app, a1, a2]; ring

theorem cont_potS {φ : HTest} (h1 : ∫ z, φ z = 1) (c : ℝ) : ContinuousOn (potL kerS (c • φ : HTest)) (points hWin) := by
  have e : potL kerS (c • φ : HTest) = _ := funext fun z => potS_eq h1 c z
  rw [e]
  have := cont_potH φ
  have := cont_pos
  fun_prop

/-- **Change of the pin.** -/
theorem repin (s : ℝ) {m : ℂ → ℝ} (hm : ContinuousOn m (points hWin)) {φ : HTest} (h1 : ∫ z, φ z = 1) :
    ∃ C : ℝ≥0∞, ∀ F : HField → ℝ≥0∞, Measurable F →
      ∫⁻ u : ℝ, ex (s * u) * ∫⁻ G, F (shift (G + regular hWin m) u) ∂freeH =
        C * ∫⁻ v : ℝ, ex (s * v) * ∫⁻ g, F (shift (g + regular hWin fun z => potL kerS ((-s) • φ : HTest) z + m z) v)
          ∂gaussField hWin (pinT kerH φ) := by
  have hk := cont_potS h1 (-s)
  obtain ⟨c, hc⟩ := tilt_shift ker_kerS (fun z hz w hw => by rw [kerS_eq, cutK, ite_eq_left ⟨hz, hw⟩]) gauss_freeH ((-s) • φ)
    (hk.locallyIntegrableOn hWin.isOpen.measurableSet)
  generalize potL kerS ((-s) • φ : HTest) = k at hk hc ⊢
  set κ : ℝ := ∫ z, k z * φ z with hκ
  have hφ := measurable_eval φ
  have hl := (gauss_pin h1).map_eq
  refine ⟨ex c * ex (s * κ), fun F hF => ?_⟩
  have step : ∀ v : ℝ, ∫⁻ G, ex (G ((-s) • φ : HTest)) * F (shift (shift G (-(G φ)) + regular hWin m) v) ∂freeH =
      ex c * ∫⁻ g, F (shift (g + regular hWin fun z => k z + m z) (v - κ)) ∂gaussField hWin (pinT kerH φ) := fun v => by
    have mH : Measurable fun G : HField => F (shift (shift G (-(G φ)) + regular hWin m) v) :=
      hF.comp (meas_sh (meas_add_reg (meas_sh measurable_id hφ.neg) _) measurable_const)
    have mν : Measurable fun g : HField => F (shift (g + regular hWin fun z => k z + m z) (v - κ)) :=
      hF.comp (meas_sh (meas_add_reg measurable_id _) measurable_const)
    have mT : Measurable fun G : HField => shift G (-(G φ)) := meas_sh measurable_id hφ.neg
    rw [hc _ mH, ← hl, lintegral_map mν mT]
    congr 1
    exact lintegral_congr fun G => congrArg F (repin_point hk hm φ G v)
  rw [repin_left s _ φ hF, ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top (ex_ne_top _) (ex_ne_top _)), ← lintegral_add_right_eq_self _ κ]
  refine lintegral_congr fun v => ?_
  rw [step, add_sub_cancel_right, mul_add, ex_add]
  ring

/-! ## The three marks -/

theorem half_ne {z : ℂ} (hz : z ∈ points hWin) : z ≠ 0 ∧ z - 1 ≠ 0 := by
  have h : 0 < z.im := hz
  refine ⟨fun e => ?_, fun e => ?_⟩
  · rw [e] at h; simp at h
  · have := congrArg Complex.im e
    simp at this
    exact h.ne' this

/-- The mean of 24.N8 for `a = d`, `v = 0`: three equal logarithms. -/
theorem mean_eq {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (z : ℂ) :
    tagMean γ (dDr γ) 0 z = -γ * Real.log ‖z‖ - γ * Real.log ‖z - 1‖ + (γ / 2 - dDr γ) * (2 * Real.posLog ‖z‖) := by
  have h0 : γ ≠ 0 := hγ.1.ne'
  have hQ : Q γ = dDr γ + γ := by unfold dDr wedgeDrift Q QuantumZipper.Qc; field_simp; ring
  unfold tagMean
  rw [hQ, Real.exp_zero, Complex.ofReal_one, Real.posLog, max_self, mul_zero, add_zero, max_comm 0]
  rcases le_total 0 (Real.log ‖z‖) with h | h
  · rw [abs_of_nonneg h, max_eq_left h]; ring
  · rw [abs_of_nonpos h, max_eq_right h]; ring

theorem cont_mean {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : ContinuousOn (tagMean γ (dDr γ) 0) (points hWin) := by
  have a : ContinuousOn (fun z : ℂ => Real.log ‖z‖) (points hWin) :=
    continuous_norm.continuousOn.log fun z hz => norm_ne_zero_iff.2 (half_ne hz).1
  have b : ContinuousOn (fun z : ℂ => Real.log ‖z - 1‖) (points hWin) :=
    (continuous_id.sub continuous_const).norm.continuousOn.log fun z hz => norm_ne_zero_iff.2 (half_ne hz).2
  have c := cont_pos.continuousOn (s := points hWin)
  refine ContinuousOn.congr ?_ fun z _ => mean_eq hγ z
  exact ((continuousOn_const.mul a).sub (continuousOn_const.mul b)).add (continuousOn_const.mul (continuousOn_const.mul c))

/-- The measure of 24.N8 for `a = d`, `v = 0`, applied to a function of the field. -/
def J (γ : ℝ) (F : HField → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp ((γ / 2 - dDr γ) * u)) * ∫⁻ G, F (tagFld γ (dDr γ) 0 G u) ∂freeH

/-- **The field with three equal logarithms is invariant under `z ↦ 1 - z̄`**, with constant one. -/
theorem J_turn {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {F : HField → ℝ≥0∞} (hF : Measurable F) : J γ (fun h => F (turn γ h)) = J γ F := by
  obtain ⟨φ, h1, h2⟩ := exists_test
  obtain ⟨C, hC⟩ := repin (γ / 2 - dDr γ) (cont_mean hγ) h1
  set n : ℂ → ℝ := fun z => potL kerS ((-(γ / 2 - dDr γ)) • φ : HTest) z + tagMean γ (dDr γ) 0 z with hn
  have en : ∀ z, n z = -(γ / 2 - dDr γ) * potL kerH φ z - γ * Real.log ‖z‖ - γ * Real.log ‖z - 1‖ +
      -(γ / 2 - dDr γ) * (2 * ∫ w, Real.posLog ‖w‖ * φ w) := fun z => by
    simp only [hn, potS_eq h1, mean_eq hγ]; ring
  have hc : ContinuousOn n (points hWin) := by
    refine ContinuousOn.add ?_ (cont_mean hγ)
    have : potL kerS ((-(γ / 2 - dDr γ)) • φ : HTest) = _ := funext fun z => potS_eq h1 _ z
    rw [this]
    have := cont_potH φ
    have := cont_pos
    fun_prop
  have hs : ∀ z ∈ points hWin, n (rho z) = n z := fun z _ => by
    rw [en, en, potL_rho h2, norm_rho, norm_rho_sub]; ring
  refine (hC _ (hF.comp (measurable_turn γ))).trans (Eq.trans ?_ (hC _ hF).symm)
  congr 1
  refine lintegral_congr fun v => ?_
  congr 1
  have mν : Measurable fun g : HField => F (shift (g + regular hWin n) v) := hF.comp (meas_sh (meas_add_reg measurable_id _) measurable_const)
  have hl := law_turn γ h2 (isGaussField_of_exists (gauss_pin h1))
  calc ∫⁻ g, F (turn γ (shift (g + regular hWin n) v)) ∂gaussField hWin (pinT kerH φ)
      = ∫⁻ g, F (shift (turn γ g + regular hWin n) v) ∂gaussField hWin (pinT kerH φ) := by simp only [turn_shift γ hc hs]
    _ = ∫⁻ g, F (shift (g + regular hWin n) v) ∂(gaussField hWin (pinT kerH φ)).map (turn γ) := (lintegral_map mν (measurable_turn γ)).symm
    _ = _ := by rw [hl]

end MoT.S24N9A
