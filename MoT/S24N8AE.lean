import MoT.S24N8AC
import MoT.Sec24N8
import MoT.S04B2I
import MoT.S03S2A

/-!
# 24.N8, part E: dilations of the field, the bead times the shift

`bead_shift`: the bead measure times Lebesgue measure of a dilation `e^s` is `Λ_a` with the independent lateral field (24.N7 (c), stationarity).
`insert_dil`: the insertion at `e^v` seen from `e^v`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S24N8A

open MoT.Anc MoT.S04B2 MoT.Pf.S24_N7 MoT.Sec24N8

variable {γ : ℝ}

/-- The lateral field. -/
abbrev Lt : Measure HField := gaussField hWin latH

/-- The field with radial path `X` and lateral part `Y`. -/
def fl (γ : ℝ) (p : C(ℝ, ℝ) × HField) : HField := radField γ p.1 p.2

theorem hnz {z : ℂ} (hz : z ∈ points hWin) : z ≠ 0 := fun h => by
  have h1 : 0 < z.im := hz
  rw [h] at h1; simp at h1

theorem cont_log : ContinuousOn (fun z : ℂ => Real.log ‖z‖) (points hWin) :=
  continuous_norm.continuousOn.log fun _ hz => norm_ne_zero_iff.2 (hnz hz)

theorem cont_rad (γ : ℝ) (X : C(ℝ, ℝ)) : ContinuousOn (fun z : ℂ => X (Real.log ‖z‖) - Q γ * Real.log ‖z‖) (points hWin) :=
  (X.continuous.comp_continuousOn cont_log).sub (cont_log.const_mul _)

theorem measurable_fl (γ : ℝ) : Measurable (fl γ) := by
  refine Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_
  have e : (fun p : C(ℝ, ℝ) × HField => fl γ p φ) =
      fun p => p.2 φ + ∫ z, (p.1 (Real.log ‖z‖) - Q γ * Real.log ‖z‖) * φ z := by
    funext p
    exact congrArg (p.2 φ + ·) (S03S2.reg_apply (S03S2.loc_cont (cont_rad γ p.1)) φ)
  rw [e]
  refine ((S03F1.measurable_eval φ).comp measurable_snd).add ?_
  have hl : Measurable fun p : (C(ℝ, ℝ) × HField) × ℂ => Real.log ‖p.2‖ := Real.measurable_log.comp measurable_snd.norm
  have hx : Measurable fun p : (C(ℝ, ℝ) × HField) × ℂ => p.1.1 (Real.log ‖p.2‖) :=
    (continuous_eval : Continuous fun p : C(ℝ, ℝ) × ℝ => p.1 p.2).measurable.comp (measurable_fst.fst.prodMk hl)
  have hr : Measurable fun p : (C(ℝ, ℝ) × HField) × ℂ => (p.1.1 (Real.log ‖p.2‖) - Q γ * Real.log ‖p.2‖) * φ p.2 :=
    (hx.sub (hl.const_mul _)).mul (φ.continuous.measurable.comp measurable_snd)
  exact (hr.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-! ## Dilations -/

theorem conf_e (s : ℝ) : Conf (mulChart ((Real.exp s : ℝ) : ℂ)) hWin hWin := conf_mul_half (Real.exp_pos s)

theorem measurable_seen (γ : ℝ) : Measurable fun q : HField × ℝ => seen γ (Real.exp q.2) q.1 := by
  refine S05M6.measurable_chg_family γ (F := fun s : ℝ => mulChart ((Real.exp s : ℝ) : ℂ)) conf_e fun z _ => ?_
  have h : Continuous fun s : ℝ => ((Real.exp s : ℝ) : ℂ) * z := by fun_prop
  exact h.measurable

/-- The lateral field after a dilation. -/
def lat (s : ℝ) (Y : HField) : HField := S03F1.comp hWin (mulChart ((Real.exp s : ℝ) : ℂ)) Y

theorem mp_lat (s : ℝ) : MeasurePreserving (lat s) Lt Lt := ⟨S03F1.measurable_comp (conf_e s), lat_stationary Lat.strip s⟩

theorem log_dil (s : ℝ) {z : ℂ} (hz : z ∈ points hWin) : Real.log ‖((Real.exp s : ℝ) : ℂ) * z‖ = Real.log ‖z‖ + s := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos s).le,
    Real.log_mul (Real.exp_pos s).ne' (norm_ne_zero_iff.2 (hnz hz)), Real.log_exp, add_comm]

theorem corr_dil (γ s : ℝ) (z : ℂ) : corr γ (mulChart ((Real.exp s : ℝ) : ℂ)) z = Q γ * s := by
  have : deriv (mulChart ((Real.exp s : ℝ) : ℂ)) z = Real.exp s := by
    show deriv (fun z : ℂ => ((Real.exp s : ℝ) : ℂ) * z) z = _
    simp
  unfold corr
  rw [this, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos s).le, Real.log_exp]

/-- A lateral field with a continuous addition, seen from `e^s`. -/
theorem seen_add (γ s : ℝ) (Y : HField) {u : ℂ → ℝ} (hu : ContinuousOn u (points hWin)) :
    seen γ (Real.exp s) (Y + regular hWin u) = lat s Y + regular hWin fun z => Q γ * s + u (((Real.exp s : ℝ) : ℂ) * z) := by
  have hc := conf_e s
  have h1 := S03S2.chg_add γ hc Y hu
  have hu' : ContinuousOn (fun z => u (mulChart ((Real.exp s : ℝ) : ℂ) z)) (points hWin) := hu.comp hc.diff.continuousOn hc.maps
  rw [S03S2.chg_eq γ hc Y, funext (corr_dil γ s), add_assoc, ← S03S2.reg_add (S03S2.loc_cont continuousOn_const) (S03S2.loc_cont hu')] at h1
  exact h1

/-- **A dilation shifts the radial path** and acts on the lateral field by composition. -/
theorem seen_fl (γ s : ℝ) (X : C(ℝ, ℝ)) (Y : HField) : seen γ (Real.exp s) (fl γ (X, Y)) = fl γ (shiftC s X, lat s Y) := by
  refine (seen_add γ s Y (cont_rad γ X)).trans ?_
  show _ = lat s Y + regular hWin _
  congr 1
  refine S03S2.reg_congr fun z hz => ?_
  show Q γ * s + (X (Real.log ‖((Real.exp s : ℝ) : ℂ) * z‖) - Q γ * Real.log ‖((Real.exp s : ℝ) : ℂ) * z‖) =
    X (Real.log ‖z‖ + s) - Q γ * Real.log ‖z‖
  rw [log_dil s hz]; ring

/-! ## The bead times the shift -/

/-- The bead measure, with the path on the line. -/
theorem bead_lint {a : ℝ} (ha : 0 < a) {F : HField → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ h, F h ∂beadMeasure γ a = ∫⁻ q, ∫⁻ Y, F (fl γ (pth a q, Y)) ∂Lt ∂excM 2 a := by
  let f : ((TwoSided × ℝ) × HField) → HField := fun q => fl γ (pth a q.1, q.2)
  have mf : Measurable f := (measurable_fl γ).comp (((measurable_pth a).comp measurable_fst).prodMk measurable_snd)
  have hre : MeasurePreserving (fun q : (TwoSided × HField) × ℝ => ((q.1.1, q.2), q.1.2)) ((fieldSample hWin latH).prod (maxInt 2 a))
      ((excM 2 a).prod Lt) := mp_rearr _ _ _
  have hae : beadOf γ a 2 =ᵐ[(fieldSample hWin latH).prod (maxInt 2 a)] fun q => f ((q.1.1, q.2), q.1.2) := by
    filter_upwards [hre.quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst.ae (exc_pth ha))] with q hq
    show radField γ (exc 2 a (q.1.1, q.2)) q.1.2 = radField γ (pth a (q.1.1, q.2)) q.1.2
    rw [hq]
  have hFf : Measurable fun q => F (f q) := hF.comp mf
  have h1 : beadMeasure γ a = ((excM 2 a).prod Lt).map f := by
    unfold beadMeasure
    rw [Measure.map_congr hae, ← hre.map_eq, Measure.map_map mf hre.measurable]
    rfl
  rw [h1, lintegral_map hF mf, lintegral_prod _ hFf.aemeasurable]

/-- **The bead measure times the dilation** is `Λ_a` with the independent lateral field. -/
theorem bead_shift {a : ℝ} (ha : 0 < a) {F : HField → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ h, (∫⁻ s, F (seen γ (Real.exp s) h)) ∂beadMeasure γ a = ∫⁻ X, ∫⁻ Y, F (fl γ (X, Y)) ∂Lt ∂liftLaw a := by
  have m1 : Measurable fun q : HField × ℝ => F (seen γ (Real.exp q.2) q.1) := hF.comp (measurable_seen γ)
  have m2 : Measurable fun p : C(ℝ, ℝ) × HField => F (fl γ p) := hF.comp (measurable_fl γ)
  have m3 : Measurable fun X => ∫⁻ Y, F (fl γ (X, Y)) ∂Lt := m2.lintegral_prod_right'
  rw [bead_lint ha m1.lintegral_prod_right', ← nu_eq ha, nu_lint a m3]
  refine lintegral_congr fun q => ?_
  have m4 : Measurable fun p : HField × ℝ => F (seen γ (Real.exp p.2) (fl γ (pth a q, p.1))) :=
    m1.comp (((measurable_fl γ).comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)
  rw [lintegral_lintegral_swap m4.aemeasurable]
  refine lintegral_congr fun s => ?_
  simp only [seen_fl]
  exact (mp_lat s).lintegral_comp (f := fun Y => F (fl γ (shiftC s (pth a q), Y))) (m2.comp measurable_prodMk_left)

/-! ## The insertion -/

theorem cont_insert (γ v : ℝ) : ContinuousOn (insert γ v) (points hWin) := by
  have h2 : ContinuousOn (fun z : ℂ => Real.log ‖z - (Real.exp v : ℝ)‖) (points hWin) :=
    ContinuousOn.log (Continuous.continuousOn (by fun_prop)) fun z hz => norm_ne_zero_iff.2 fun h => by
      have h0 : 0 < z.im := hz
      rw [sub_eq_zero.1 h, Complex.ofReal_im] at h0
      exact lt_irrefl _ h0
  have h3 : ContinuousOn (fun z : ℂ => Real.log (max ‖z‖ 1)) (points hWin) :=
    ContinuousOn.log (Continuous.continuousOn (by fun_prop)) fun z _ => (lt_max_of_lt_right one_pos).ne'
  unfold Sec24N8.insert
  exact continuousOn_const.mul (((h2.const_mul _).neg.add (h3.const_mul _)).add continuousOn_const)

theorem log_max {r : ℝ} (hr : 0 < r) : Real.log (max r 1) = max (Real.log r) 0 := by
  rcases le_total r 1 with h | h
  · rw [max_eq_right h, Real.log_one, max_eq_right (Real.log_nonpos hr.le h)]
  · rw [max_eq_left h, max_eq_left (Real.log_nonneg h)]

theorem two_max (x : ℝ) : 2 * max x 0 = |x| + x := by
  rcases le_total 0 x with h | h
  · rw [max_eq_left h, abs_of_nonneg h]; ring
  · rw [max_eq_right h, abs_of_nonpos h]; ring

/-- The insertion at `e^v`, seen from `e^v`, is the insertion at `1` and a function of `|z|`. -/
theorem insert_dil (γ v : ℝ) {z : ℂ} (hz : z ∈ points hWin) :
    insert γ v (((Real.exp v : ℝ) : ℂ) * z) = insert γ 0 z + γ / 2 * (|Real.log ‖z‖ + v| + v - |Real.log ‖z‖|) := by
  have h1 : z - 1 ≠ 0 := fun h => by
    have h0 : 0 < z.im := hz
    rw [sub_eq_zero.1 h, Complex.one_im] at h0
    exact lt_irrefl _ h0
  have he := Real.exp_pos v
  have e1 : Real.log ‖((Real.exp v : ℝ) : ℂ) * z - ((Real.exp v : ℝ) : ℂ)‖ = v + Real.log ‖z - 1‖ := by
    rw [show ((Real.exp v : ℝ) : ℂ) * z - ((Real.exp v : ℝ) : ℂ) = ((Real.exp v : ℝ) : ℂ) * (z - 1) by ring, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg he.le, Real.log_mul he.ne' (norm_ne_zero_iff.2 h1), Real.log_exp]
  have hn : ((Real.exp v : ℝ) : ℂ) * z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 he.ne') (hnz hz)
  have t1 := two_max (Real.log ‖z‖ + v)
  have t2 := two_max (Real.log ‖z‖)
  unfold Sec24N8.insert
  rw [e1, log_max (norm_pos_iff.2 hn), log_max (norm_pos_iff.2 (hnz hz)), log_dil v hz, Real.exp_zero, Complex.ofReal_one]
  linear_combination (γ / 2) * t1 - (γ / 2) * t2

end MoT.S24N8A
