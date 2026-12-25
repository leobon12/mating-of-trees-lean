import MoT.Num.N30_SmallTime
import MoT.Num.N30_LeftCont

/-!
# The mean over the unit interval is a mean over one small cell

`Qe F = E ∫_(0,1] F(θ_t x) e^{-c C_t} m(dt)` is the integral of `F` against (eq:palmordinary). `qe_cell`: it is `n E ∫_(0,1/n]`, exactly, for every `n`. `fatou`: a
bound of `Qe` by the lower limit of integrals over the first cell. `qe_fin`: with the linear bound of the clock of a small time, `Qe 1 < ∞`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.N30

open MoT.S29N0
open MoT.S03A5 (ex ex_add ex_zero ex_ne_top ex_mono measurable_ex)

variable {γ CA : ℝ} {ρ : ℂ → ℝ} {x : HField × Curve}

/-! ## The left ends -/

theorem left_le' (n : ℕ) (t : ℝ≥0) : left n t ≤ t := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · unfold left; simp
  rcases (zero_le : 0 ≤ t).eq_or_lt with rfl | ht
  · unfold left; simp
  · exact (left_le hn ht).1.le

theorem left_lim {t : ℝ≥0} (ht : 0 < t) : Tendsto (fun n => left n t) atTop (𝓝 t) := by
  have h1 : Tendsto (fun n : ℕ => t - 1 / (n : ℝ≥0)) atTop (𝓝 (t - 0)) :=
    ((continuous_const.sub continuous_id).tendsto _).comp (by simpa using tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
  rw [tsub_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ (Eventually.of_forall fun n => left_le' n t)
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact tsub_le_iff_right.2 (left_le hn ht).2

theorem left_pos {t : ℝ≥0} (ht : 0 < t) : ∀ᶠ n in atTop, 0 < left n t := (left_lim ht).eventually (lt_mem_nhds ht)

theorem meas_left (n : ℕ) : Measurable (left n) := by
  unfold left
  exact ((measurable_from_nat (f := fun k : ℕ => ((k - 1 : ℕ) : ℝ≥0))).comp (Nat.measurable_ceil.comp (measurable_const.mul measurable_id))).div_const _

/-- `J_s(φ) → J_t(φ)`, `C_s → C_t` along the left ends. -/
theorem capC_left (G : Good γ x) (ρ : ℂ → ℝ) {t : ℝ≥0} (ht : 0 < t) : Tendsto (fun n => capC γ ρ x (left n t)) atTop (𝓝 (capC γ ρ x t)) :=
  (left_field γ G.drv (fun n => left_le' n t) (left_lim ht) x.1 (rhoT ρ)).sub_const _

theorem capJ_left (G : Good γ x) (ρ : ℂ → ℝ) (φ : HTest) {t : ℝ≥0} (ht : 0 < t) :
    Tendsto (fun n => capJ γ ρ x (left n t) φ) atTop (𝓝 (capJ γ ρ x t φ)) := by
  unfold capJ
  simp only [Lib.N21_2Fin.shift_apply]
  exact (left_field γ G.drv (fun n => left_le' n t) (left_lim ht) x.1 φ).add ((capC_left G ρ ht).neg.mul_const _)

/-! ## The shift for all times -/

theorem th_pos {s : ℝ≥0} (hs : 0 < s) : th γ ρ s x = theta γ ρ s x := by unfold th; rw [ite_eq_right hs.ne']

theorem cut_chd (h : x.2 ∈ Chords) (s : ℝ≥0) : (Zip.cutAt γ x s).2 ∈ Chords := (cut_cut γ h s 0).1

theorem th_chd (h : x.2 ∈ Chords) (s : ℝ≥0) : (th γ ρ s x).2 ∈ Chords := by
  unfold th; split_ifs
  · exact h
  · exact cut_chd (γ := γ) h s

theorem th_th (hρ : IsSigma ρ) (G : Good γ x) (s u : ℝ≥0) : th γ ρ u (th γ ρ s x) = th γ ρ (s + u) x := by
  rcases (zero_le : 0 ≤ s).eq_or_lt with rfl | hs
  · unfold th; simp
  rcases (zero_le : 0 ≤ u).eq_or_lt with rfl | hu
  · unfold th; simp
  rw [th_pos hu, th_pos hs, th_pos (add_pos hs hu), (theta_theta hρ G s u).1]

theorem meas_th (γ : ℝ) (ρ : ℂ → ℝ) : Measurable fun p : (HField × Chords) × ℝ≥0 => th γ ρ p.2 (p.1.1, (p.1.2 : Curve)) := by
  unfold th
  exact Measurable.ite (measurable_snd (measurableSet_singleton 0)) (measurable_fst.fst.prodMk (measurable_subtype_coe.comp measurable_fst.snd)) (meas_theta γ ρ)

theorem fun_th {F : HField × Curve → ℝ≥0∞} (hF : Measurable F) : Fun fun x t => F (th γ ρ t x) := hF.comp (meas_th γ ρ)

/-- The functional of the cell, as a functional. -/
theorem fun_left {Ψ : HField × Curve → ℝ≥0 → ℝ≥0∞} (hΨ : Fun Ψ) (n : ℕ) : Fun fun x t => Ψ (th γ ρ (left n t) x) (t - left n t) := by
  have h1 : Measurable fun p : (HField × Chords) × ℝ≥0 => (p.1, left n p.2) := measurable_fst.prodMk ((meas_left n).comp measurable_snd)
  have h2 : Measurable fun p : (HField × Chords) × ℝ≥0 => th γ ρ (left n p.2) (p.1.1, (p.1.2 : Curve)) := (meas_th γ ρ).comp h1
  have h3 : Measurable fun p : (HField × Chords) × ℝ≥0 =>
      (((th γ ρ (left n p.2) (p.1.1, (p.1.2 : Curve))).1, (⟨_, th_chd p.1.2.2 _⟩ : Chords)), p.2 - left n p.2) :=
    (h2.fst.prodMk (h2.snd.subtype_mk)).prodMk (measurable_snd.sub ((meas_left n).comp measurable_snd))
  exact hΨ.comp h3

/-! ## Fatou for the cells -/

theorem liminf_mulc (u : ℕ → ℝ≥0∞) (a : ℝ≥0∞) : liminf u atTop * a ≤ liminf (fun n => u n * a) atTop := by
  have h := ENNReal.le_liminf_mul (u := u) (v := fun _ => a) (f := atTop)
  rw [liminf_const] at h
  exact h

theorem fatou (hγ : Zip.Range γ) (hρ : IsSigma ρ) (hCA : 0 < CA) {Ψ : ℕ → HField × Curve → ℝ≥0 → ℝ≥0∞} (hΨ : ∀ n, Fun (Ψ n))
    {Φ : HField × Curve → ℝ≥0 → ℝ≥0∞}
    (h : ∀ᵐ x ∂pairLaw γ ρ, ∀ t, 0 < t → t ≤ 1 → Φ x t ≤ liminf (fun n => Ψ n (th γ ρ (left n t) x) (t - left n t)) atTop) :
    ∫⁻ x, tint γ CA ρ Φ 1 x ∂pairLaw γ ρ ≤ liminf (fun n : ℕ => n * ∫⁻ x, tint γ CA ρ (Ψ n) (1 / n) x ∂pairLaw γ ρ) atTop := by
  have h1 : ∀ᵐ x ∂pairLaw γ ρ, tint γ CA ρ Φ 1 x ≤ liminf (fun n => tint γ CA ρ (fun x t => Ψ n (th γ ρ (left n t) x) (t - left n t)) 1 x) atTop := by
    filter_upwards [h, ae_nice hγ hρ hCA] with x hx hn
    refine le_trans ?_ (lintegral_liminf_le fun n => (fun_sec (fun_left (ρ := ρ) (hΨ n) n) hn.1.chd).mul (fun_sec (meas_wgt γ ρ) hn.1.chd))
    refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
    exact (mul_le_mul_left (hx t ht.1 ht.2) _).trans (liminf_mulc _ _)
  refine (lintegral_mono_ae h1).trans ((lintegral_liminf_le' fun n => tint_meas hγ hρ hCA (fun_left (hΨ n) n) 1).trans (le_of_eq ?_))
  refine liminf_congr ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact avg hγ hρ hCA (hΨ n) hn

/-! ## The measure -/

/-- `E ∫_(0,1] F(θ_t x) e^{-c C_t} m(dt)`. -/
def Qe (γ CA : ℝ) (ρ : ℂ → ℝ) (F : HField × Curve → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ x, tint γ CA ρ (fun x t => F (th γ ρ t x)) 1 x ∂pairLaw γ ρ

/-- **Every cell knows the measure.** -/
theorem qe_cell (hγ : Zip.Range γ) (hρ : IsSigma ρ) (hCA : 0 < CA) {F : HField × Curve → ℝ≥0∞} (hF : Measurable F) {n : ℕ} (hn : 0 < n) :
    Qe γ CA ρ F = n * ∫⁻ x, tint γ CA ρ (fun x t => F (th γ ρ t x)) (1 / n) x ∂pairLaw γ ρ := by
  rw [← avg hγ hρ hCA (fun_th hF) hn]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_nice hγ hρ hCA] with x hx
  refine lintegral_congr fun t => ?_
  dsimp only
  rw [th_th hρ hx.1, add_tsub_cancel_of_le (left_le' n t)]

/-- The indicator of a small average. -/
def sm (γ : ℝ) (ρ : ℂ → ℝ) (x : HField × Curve) (t : ℝ≥0) : ℝ≥0∞ := if |capC γ ρ x t| ≤ 1 then 1 else 0

theorem sm_fun (γ : ℝ) (ρ : ℂ → ℝ) : Fun (sm γ ρ) :=
  Measurable.ite ((meas_capC γ ρ).abs measurableSet_Iic) measurable_const measurable_const

/-- **`Qe 1` is finite.** -/
theorem qe_fin (hγ : Zip.Range γ) (hρ : IsSigma ρ) (hCA : 0 < CA) (hM : ∫⁻ x, areaClock γ CA x (Iic 1) ∂pairLaw γ ρ < ⊤) :
    Qe γ CA ρ (fun _ => 1) < ⊤ := by
  obtain ⟨C, hC, h1⟩ := small_time hγ hρ hCA hM
  have hc : 0 < cN γ := div_pos two_pos (rng hγ).1
  have h2 := fatou hγ hρ hCA (Ψ := fun _ => sm γ ρ) (fun _ => sm_fun γ ρ) (Φ := fun _ _ => 1) (by
    filter_upwards [ae_nice hγ hρ hCA] with x hx t ht _
    refine le_of_eq ((tendsto_const_nhds.congr' ?_).liminf_eq).symm
    have h3 := (capC_left hx.1 ρ ht).const_sub (capC γ ρ x t)
    rw [sub_self] at h3
    filter_upwards [left_pos ht, Metric.tendsto_nhds.1 h3 1 one_pos] with n hn h4
    rw [Real.dist_eq, sub_zero] at h4
    unfold sm
    rw [th_pos hn, (theta_theta hρ hx.1 _ _).2, add_tsub_cancel_of_le (left_le' n t), ite_eq_left h4.le])
  refine h2.trans_lt (lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (ex_ne_top (cN γ)).lt_top hC))
  refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ≥0) < n := Nat.cast_pos.2 hn
  have h5 : ∀ x, tint γ CA ρ (sm γ ρ) (1 / n) x ≤ ex (cN γ) * areaClock γ CA x (Ioc 0 (1 / n)) := fun x => by
    unfold tint
    rw [← setLIntegral_const]
    refine lintegral_mono fun t => ?_
    unfold sm
    split_ifs with h
    · rw [one_mul]
      refine ex_mono ?_
      have := (abs_le.1 h).1
      nlinarith
    · simp
  calc (n : ℝ≥0∞) * ∫⁻ x, tint γ CA ρ (sm γ ρ) (1 / n) x ∂pairLaw γ ρ
      ≤ n * (ex (cN γ) * (C * ((1 / n : ℝ≥0) : ℝ≥0∞))) := by
        gcongr
        refine (lintegral_mono h5).trans ?_
        rw [lintegral_const_mul' _ _ (ex_ne_top _)]
        gcongr
        refine h1 _ (by positivity) ?_
        rw [div_le_one hn']; exact_mod_cast hn
    _ = ex (cN γ) * C := by
        have h6 : (n : ℝ≥0∞) * ((1 / n : ℝ≥0) : ℝ≥0∞) = 1 := by
          rw [← ENNReal.coe_natCast, ← ENNReal.coe_mul, mul_one_div_cancel hn'.ne', ENNReal.coe_one]
        calc _ = ex (cN γ) * C * ((n : ℝ≥0∞) * ((1 / n : ℝ≥0) : ℝ≥0∞)) := by ring
          _ = _ := by rw [h6, mul_one]

end MoT.N30
