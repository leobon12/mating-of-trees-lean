import MoT.Num.N30_TiltChange

/-!
# The Laplace transform of the measure (eq:palmordinary)

`cam`: Cameron-Martin in the first cell, with Fatou's lemma along the cells, gives one inequality. `qe_lap`: the inequalities for `ψ` and `-ψ` together give
`Qe (e^{J(ψ)} g(η)) = e^{kap ψ + c K_σ ψ(0)} Qe (g(η))` for each test `ψ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.N30

open MoT.S29N0 MoT.S03F1
open MoT.S03A5 (ex ex_add ex_zero ex_ne_top ex_mono measurable_ex)

variable {γ CA : ℝ} {ρ : ℂ → ℝ} {x : HField × Curve}

theorem ex_cont : Continuous ex := ENNReal.continuous_ofReal.comp Real.continuous_exp

/-- The integrand after the time `t`, where the change is near its limit `K`. -/
def Yf (γ : ℝ) (ρ : ℂ → ℝ) (ψ : HTest) (a K η : ℝ) (g : Curve → ℝ≥0∞) (x : HField × Curve) (t : ℝ≥0) : ℝ≥0∞ :=
  if |Ud γ ρ ψ a x t - K| ≤ η then ex (a * capJ γ ρ x t ψ) * g (Zip.cutAt γ x t).2 else 0

theorem yf_fun (hρ : IsSigma ρ) (ψ : HTest) (a K η : ℝ) {g : Curve → ℝ≥0∞} (hg : Measurable g) : Fun (Yf γ ρ ψ a K η g) :=
  Measurable.ite (((ud_meas hρ ψ a).sub_const K).abs measurableSet_Iic)
    ((measurable_ex.comp ((meas_capJ γ ρ ψ).const_mul a)).mul (hg.comp (meas_cut γ).snd)) measurable_const

theorem ud_shift (hρ : IsSigma ρ) (hγ : Zip.Range γ) (G : Good γ x) (ψ : HTest) (a : ℝ) (t : ℝ≥0) :
    Ud γ ρ ψ a (addF x (pt1 ρ ψ)) t = Ud γ ρ ψ a x t := by
  rw [ud_eq hρ G, ud_eq hρ (good_add hγ G (pt1_cont hρ ψ).continuousOn)]; rfl

/-- The shifted integral over a cell. -/
theorem cell_shift (hγ : Zip.Range γ) (hρ : IsSigma ρ) (hCA : 0 < CA) (h : Nice γ CA x) (ψ : HTest) (a K η : ℝ) {g : Curve → ℝ≥0∞} (hg : Measurable g) (δ : ℝ≥0) :
    tint γ CA ρ (Yf γ ρ ψ a K η g) δ (addF x (pt1 ρ ψ)) ≤
      ex (K + η) * tint γ CA ρ (fun x t => ex (a * (th γ ρ t x).1 ψ) * g (th γ ρ t x).2) δ x := by
  have hφ := pt1_cont hρ ψ
  obtain ⟨h1, h2⟩ := h.add hγ hCA hφ.continuousOn
  have hm1 : Measurable fun t => Yf γ ρ ψ a K η g (addF x (pt1 ρ ψ)) t * wgt γ ρ (addF x (pt1 ρ ψ)) t :=
    (fun_sec (yf_fun hρ ψ a K η hg) h1.1.chd).mul (fun_sec (meas_wgt γ ρ) h1.1.chd)
  have hm2 : Measurable fun t => ENNReal.ofReal (Real.exp (cN γ * pt1 ρ ψ (tip x.2 t))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ((hφ.comp (tip_cont h.1)).measurable.const_mul _))
  unfold tint
  rw [h2]
  unfold dens
  rw [restrict_withDensity measurableSet_Ioc, lintegral_withDensity_eq_lintegral_mul _ hm2 hm1, ← lintegral_const_mul' _ _ (ex_ne_top _)]
  refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
  simp only [Pi.mul_apply, th_pos ht.1]
  unfold Yf
  rw [ud_shift hρ hγ h.1]
  split_ifs with hU
  · have h3 : Ud γ ρ ψ a x t ≤ K + η := by linarith [(abs_le.1 hU).2]
    show ex (cN γ * pt1 ρ ψ (tip x.2 t)) * (ex (a * capJ γ ρ (addF x (pt1 ρ ψ)) t ψ) * g (Zip.cutAt γ x t).2 * ex (-(cN γ * capC γ ρ (addF x (pt1 ρ ψ)) t))) ≤
      ex (K + η) * (ex (a * capJ γ ρ x t ψ) * g (Zip.cutAt γ x t).2 * ex (-(cN γ * capC γ ρ x t)))
    calc _ = ex (cN γ * pt1 ρ ψ (tip x.2 t) + a * capJ γ ρ (addF x (pt1 ρ ψ)) t ψ + -(cN γ * capC γ ρ (addF x (pt1 ρ ψ)) t)) * g (Zip.cutAt γ x t).2 := by
          rw [ex_add, ex_add]; ring
      _ = ex (Ud γ ρ ψ a x t + a * capJ γ ρ x t ψ + -(cN γ * capC γ ρ x t)) * g (Zip.cutAt γ x t).2 := by
          congr 2; unfold Ud; ring
      _ ≤ ex (K + η + a * capJ γ ρ x t ψ + -(cN γ * capC γ ρ x t)) * g (Zip.cutAt γ x t).2 := by
          refine mul_le_mul_left (ex_mono ?_) _
          linarith
      _ = _ := by rw [ex_add, ex_add]; ring
  · simp

/-- **The inequality.** -/
theorem cam (hγ : Zip.Range γ) (hρ : IsSigma ρ) (hCA : 0 < CA) (ψ : HTest) (a : ℝ) {g : Curve → ℝ≥0∞} (hg : Measurable g) :
    Qe γ CA ρ (fun y => ex ((1 + a) * y.1 ψ) * g y.2) ≤
      ex (kap γ ρ ψ + (cN γ * pt1 ρ ψ 0 + a * pair (Ks ρ) ψ ψ)) * Qe γ CA ρ (fun y => ex (a * y.1 ψ) * g y.2) := by
  set K := cN γ * pt1 ρ ψ 0 + a * pair (Ks ρ) ψ ψ with hK
  set F : HField × Curve → ℝ≥0∞ := fun y => ex (a * y.1 ψ) * g y.2 with hF
  have hFm : Measurable F := (measurable_ex.comp (((Lib.N25_2.measurable_eval ψ).comp measurable_fst).const_mul a)).mul (hg.comp measurable_snd)
  -- with an error
  have main : ∀ η : ℝ, 0 < η → Qe γ CA ρ (fun y => ex ((1 + a) * y.1 ψ) * g y.2) ≤ ex (kap γ ρ ψ + K + η) * Qe γ CA ρ F := fun η hη => by
    have hY := yf_fun (γ := γ) hρ ψ a K η hg
    have hE : Fun fun (x : HField × Curve) (_ : ℝ≥0) => ex (x.1 ψ) := measurable_ex.comp ((Lib.N25_2.measurable_eval ψ).comp measurable_fst.fst)
    have h1 := fatou hγ hρ hCA (Ψ := fun _ x t => ex (x.1 ψ) * Yf γ ρ ψ a K η g x t) (fun _ => hE.mul hY)
      (Φ := fun x t => ex ((1 + a) * (th γ ρ t x).1 ψ) * g (th γ ρ t x).2) (by
        filter_upwards [ae_nice hγ hρ hCA] with x hx t ht _
        rw [th_pos ht]
        have h2 := ud_lim hγ hρ hx.1 ψ a ht
        have h3 : Tendsto (fun n => ex (capJ γ ρ x (left n t) ψ + a * capJ γ ρ x t ψ) * g (Zip.cutAt γ x t).2) atTop
            (𝓝 (ex (capJ γ ρ x t ψ + a * capJ γ ρ x t ψ) * g (Zip.cutAt γ x t).2)) :=
          ENNReal.Tendsto.mul_const ((ex_cont.tendsto _).comp ((capJ_left hx.1 ρ ψ ht).add_const _)) (Or.inl (S03A5.ex_ne_zero _))
        have h4 : ex ((1 + a) * (theta γ ρ t x).1 ψ) * g (theta γ ρ t x).2 = ex (capJ γ ρ x t ψ + a * capJ γ ρ x t ψ) * g (Zip.cutAt γ x t).2 := by
          show ex ((1 + a) * capJ γ ρ x t ψ) * _ = _
          congr 2; ring
        rw [h4, ← h3.liminf_eq]
        refine le_of_eq (liminf_congr ?_)
        filter_upwards [left_pos ht, Metric.tendsto_nhds.1 h2 η hη] with n hn h5
        rw [Real.dist_eq] at h5
        have h6 := (theta_theta hρ hx.1 (left n t) (t - left n t)).1
        rw [add_tsub_cancel_of_le (left_le' n t)] at h6
        have h7 : capJ γ ρ (theta γ ρ (left n t) x) (t - left n t) = capJ γ ρ x t := congrArg Prod.fst h6
        have h8 : (Zip.cutAt γ (theta γ ρ (left n t) x) (t - left n t)).2 = (Zip.cutAt γ x t).2 := by
          have h9 := congrArg Prod.snd h6
          exact h9
        rw [th_pos hn]
        unfold Yf
        rw [ite_eq_left h5.le, h7, h8, ex_add, mul_assoc]; rfl)
    refine h1.trans (liminf_le_of_frequently_le' (Eventually.frequently ?_))
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hT := tint_meas hγ hρ hCA hY (1 / n : ℝ≥0)
    have h9 : ∀ x, tint γ CA ρ (fun x t => ex (x.1 ψ) * Yf γ ρ ψ a K η g x t) (1 / n) x = ex (x.1 ψ) * tint γ CA ρ (Yf γ ρ ψ a K η g) (1 / n) x := fun x => by
      unfold tint
      simp only [mul_assoc]
      exact lintegral_const_mul' _ _ (ex_ne_top _)
    simp only [h9]
    rw [tilt_pair hγ hρ ψ hT, qe_cell hγ hρ hCA hFm hn]
    calc (n : ℝ≥0∞) * (ex (kap γ ρ ψ) * ∫⁻ x, tint γ CA ρ (Yf γ ρ ψ a K η g) (1 / n) (addF x (pt1 ρ ψ)) ∂pairLaw γ ρ)
        ≤ n * (ex (kap γ ρ ψ) * (ex (K + η) * ∫⁻ x, tint γ CA ρ (fun x t => F (th γ ρ t x)) (1 / n) x ∂pairLaw γ ρ)) := by
          gcongr
          rw [← lintegral_const_mul' _ _ (ex_ne_top _)]
          exact lintegral_mono_ae ((ae_nice hγ hρ hCA).mono fun x hx => cell_shift hγ hρ hCA hx ψ a K η hg _)
      _ = _ := by rw [add_assoc (kap γ ρ ψ) K η, ex_add (kap γ ρ ψ)]; ring
  -- the error goes to zero
  have h2 : Tendsto (fun j : ℕ => ex (kap γ ρ ψ + K + 1 / ((j : ℝ) + 1)) * Qe γ CA ρ F) atTop (𝓝 (ex (kap γ ρ ψ + K + 0) * Qe γ CA ρ F)) :=
    ENNReal.Tendsto.mul_const ((ex_cont.tendsto _).comp (tendsto_one_div_add_atTop_nhds_zero_nat.const_add _)) (Or.inl (S03A5.ex_ne_zero _))
  rw [add_zero] at h2
  exact ge_of_tendsto' h2 fun j => main _ (by positivity)

theorem pt1_neg (ψ : HTest) (z : ℂ) : pt1 ρ (-ψ) z = -pt1 ρ ψ z := by
  have := pt1_smul (ρ := ρ) (-1) ψ z
  rwa [neg_one_smul, neg_one_mul] at this

theorem pair_neg (ψ : HTest) : pair (Ks ρ) (-ψ : HTest) (-ψ : HTest) = pair (Ks ρ) ψ ψ := by
  have := pair_smul (Ks ρ) (-1) ψ
  rwa [neg_one_smul, neg_one_sq, one_mul] at this

/-- **The Laplace transform.** -/
theorem qe_lap (hγ : Zip.Range γ) (hρ : IsSigma ρ) (hCA : 0 < CA) (ψ : HTest) {g : Curve → ℝ≥0∞} (hg : Measurable g) :
    Qe γ CA ρ (fun y => ex (y.1 ψ) * g y.2) = ex (kap γ ρ ψ + cN γ * pt1 ρ ψ 0) * Qe γ CA ρ (fun y => g y.2) := by
  have h1 := cam hγ hρ hCA ψ 0 hg
  simp only [add_zero, one_mul, zero_mul, ex_zero] at h1
  refine le_antisymm h1 ?_
  have h2 := cam hγ hρ hCA (-ψ) (-1) hg
  have h3 : ∀ y : HField × Curve, -1 * y.1 (-ψ) = y.1 ψ := fun y => by rw [map_neg]; ring
  simp only [add_neg_cancel, zero_mul, ex_zero, one_mul, h3] at h2
  have h4 : kap γ ρ (-ψ) + (cN γ * pt1 ρ (-ψ) 0 + -1 * pair (Ks ρ) (-ψ : HTest) (-ψ : HTest)) = -(kap γ ρ ψ + cN γ * pt1 ρ ψ 0) := by
    unfold kap
    rw [pt1_neg, pair_neg, map_neg]; ring
  rw [h4] at h2
  refine (mul_le_mul_right h2 _).trans (le_of_eq ?_)
  rw [← mul_assoc, ← ex_add, add_neg_cancel, ex_zero, one_mul]

end MoT.N30
