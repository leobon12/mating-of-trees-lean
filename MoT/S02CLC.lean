import MoT.S02CLB
import MoT.Pf.S02_C8bf
import MoT.S24N5AG

/-!
# 2.coneLim, part C: the exit density as a function of the starting point

`GoodEnd θ ξ`: `ξ` is a point of the boundary for which `J_ξ` does not increase under the killed motion and is integrable against Gaussians.
Every point of the boundary without the vertex is one (`good_ry` on the ray of angle `θ`, `GoodEnd.refl` for the other ray).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev InteractingSLE
open scoped NNReal ENNReal Real

namespace MoT.S02CL

open MoT.S24N5A MoT.S02C10B MoT.Sec2C8b MoT.Pf.S02_C2i MoT.Pf.S02_C8bc

variable {θ : ℝ}

/-- `J_ξ` as a function with values in `[0,∞]`. -/
abbrev JJ (θ : ℝ) (ξ y : ℂ) : ℝ≥0∞ := ENNReal.ofReal (exitDens (π / θ) ξ y)

/-- The properties of an end point which are used for the limit. -/
structure GoodEnd (θ : ℝ) (ξ : ℂ) : Prop where
  ne : ξ ≠ 0
  bdry : harm (π / θ) ξ = 0
  le : ∀ (t : ℝ≥0), ∀ z ∈ Lev.sector θ, killedInt θ t z (fun x => JJ θ ξ (x t)) ≤ JJ θ ξ z
  gauss : ∀ ε : ℝ, 0 < ε → ∫⁻ y in Lev.sector θ, JJ θ ξ y * ENNReal.ofReal (Real.exp (-ε * ‖y‖ ^ 2)) < ⊤

/-! ## The exit density does not increase under the killed motion -/

lemma tendsto_dens (hθ : θ ∈ Ioo 0 π) {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ∈ Lev.sector θ) :
    Tendsto (fun r => dens θ r z) (𝓝 r) (𝓝 (dens θ r z)) := by
  have h1 := (continuousAt_exitDens hθ (harm_ry hθ hr) (slit_ry hθ hr) hz).tendsto
  have h2 : Tendsto (ry θ) (𝓝 r) (𝓝 (ry θ r)) := (Complex.continuous_ofReal.mul continuous_const).tendsto r
  simp only [dens_eq]
  exact ENNReal.tendsto_ofReal (h1.comp h2)

lemma ae_kill_le (hθ : θ ∈ Ioo 0 π) {y : ℂ} (hy : y ∈ Lev.sector θ) (b : ℝ≥0) :
    ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), killedInt θ b y (fun x => dens θ r (x b)) ≤ dens θ r y := by
  have hm : Measurable fun r => killedInt θ b y (fun x => dens θ r (x b)) := by
    have h := (measurable_kill₂ hθ y b (Φ := fun _ => 1) measurable_const).lintegral_prod_left' (μ := wienerC)
    simp only [one_mul] at h
    simp only [killedInt_eq]
    exact h
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite hm fun A hA _ => ?_
  rw [Measure.restrict_restrict hA]
  have hA' := hA.inter (measurableSet_Ioi (a := (0 : ℝ)))
  have h := run_past hθ hy b hA' inter_subset_right (Φ := fun _ => 1) measurable_const
  simp only [one_mul] at h
  have m := measurable_run hθ y (measurableSet_endsIn θ hA')
  rw [← h, ← exit_ray hθ hy hA' inter_subset_right]
  refine le_trans ?_ (lintegral_indicator_one m).le
  refine lintegral_mono fun w => ?_
  exact indicator_le_indicator_of_subset (s := {q : Run | b < q.2 ∧ q ∈ endsIn θ (A ∩ Ioi 0)}) (t := endsIn θ (A ∩ Ioi 0))
    (f := fun _ => (1 : ℝ≥0∞)) (fun q hq => hq.2) (fun _ => zero_le) (exitRun θ y w)

theorem kill_dens_le (hθ : θ ∈ Ioo 0 π) {y : ℂ} (hy : y ∈ Lev.sector θ) (b : ℝ≥0) {r : ℝ} (hr : 0 < r) :
    killedInt θ b y (fun x => dens θ r (x b)) ≤ dens θ r y := by
  have hk := (ae_restrict_iff' measurableSet_Ioi).1 (ae_kill_le hθ hy b)
  obtain ⟨x, -, hx, hlim⟩ := (Measure.dense_of_ae hk).exists_seq_strictMono_tendsto r
  have hev : ∀ᶠ n in atTop, 0 < x n := hlim.eventually (lt_mem_nhds hr)
  have hpt : ∀ w : PathC, (alive θ b).indicator (fun x => dens θ r (x b)) (stp b (y, w)) =
      liminf (fun n => (alive θ b).indicator (fun z => dens θ (x n) (z b)) (stp b (y, w))) atTop := fun w => by
    refine (Tendsto.liminf_eq ?_).symm
    by_cases h : stp b (y, w) ∈ alive θ b
    · simp only [indicator_of_mem h]
      exact (tendsto_dens hθ hr (h ⟨zero_le, le_rfl⟩)).comp hlim
    · simp only [indicator_of_notMem h]
      exact tendsto_const_nhds
  rw [killedInt_eq]
  simp only [hpt]
  refine (lintegral_liminf_le fun n => ?_).trans ?_
  · exact (((measurable_dens θ (x n)).comp (measurable_evalC b)).indicator (measurableSet_alive hθ b)).comp
      ((measurable_stp b).comp (measurable_const.prodMk measurable_id))
  · refine (liminf_le_liminf (hev.mono fun n hn => ?_)).trans_eq ((tendsto_dens hθ hr hy).comp hlim).liminf_eq
    rw [← killedInt_eq]
    exact (hx n).2 hn

/-! ## Scaling -/

lemma cpow_real_mul (p : ℝ) {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : z ≠ 0) :
    ((c : ℂ) * z) ^ (p : ℂ) = ((c ^ p : ℝ) : ℂ) * z ^ (p : ℂ) := by
  have hcz : (c : ℂ) * z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hc.ne') hz
  rw [Complex.cpow_def_of_ne_zero hcz, Complex.cpow_def_of_ne_zero hz, Complex.log_ofReal_mul hc hz, Real.rpow_def_of_pos hc,
    Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma exitDens_scale (p : ℝ) {c : ℝ} (hc : 0 < c) {ξ y : ℂ} (hξ : ξ ≠ 0) (hy : y ≠ 0) :
    exitDens p ((c : ℂ) * ξ) ((c : ℂ) * y) = c⁻¹ * exitDens p ξ y := by
  have hP : 0 < c ^ p := Real.rpow_pos_of_pos hc p
  have h1 : ‖(c : ℂ) * ξ‖ = c * ‖ξ‖ := by rw [norm_mul, Complex.norm_of_nonneg hc.le]
  have h2 : c ^ (p - 1) = c ^ p * c⁻¹ := by rw [Real.rpow_sub hc, Real.rpow_one, div_eq_mul_inv]
  have h3 : harm p ((c : ℂ) * y) = c ^ p * harm p y := by rw [← Complex.real_smul]; exact Pf.S02_C8bf.harm_smul p hc y
  rw [exitDens, exitDens, h1, h3, cpow_real_mul p hc hξ, cpow_real_mul p hc hy, ← mul_sub, norm_mul,
    Complex.norm_of_nonneg hP.le, mul_pow, Real.mul_rpow hc.le (norm_nonneg _), h2]
  field_simp

lemma ne_of_sector {y : ℂ} (hy : y ∈ Lev.sector θ) : y ≠ 0 := norm_pos_iff.1 (Pf.S02_C3.norm_pos_of_mem hy)

lemma ry_mul (c r : ℝ) : ry θ (c * r) = (c : ℂ) * ry θ r := by unfold ry; push_cast; ring

lemma JJ_scale {c : ℝ} (hc : 0 < c) {ξ y : ℂ} (hξ : ξ ≠ 0) (hy : y ∈ Lev.sector θ) :
    JJ θ ((c : ℂ) * ξ) ((c : ℂ) * y) = ENNReal.ofReal c⁻¹ * JJ θ ξ y := by
  rw [JJ, exitDens_scale _ hc hξ (ne_of_sector hy), ENNReal.ofReal_mul (inv_pos.2 hc).le]

/-! ## Integrability against Gaussians -/

lemma gauss_ry (hθ : θ ∈ Ioo 0 π) {r : ℝ} (hr : 0 < r) {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ y in Lev.sector θ, JJ θ (ry θ r) y * ENNReal.ofReal (Real.exp (-ε * ‖y‖ ^ 2)) < ⊤ := by
  have : (ae (volume.restrict (Ioi (0 : ℝ)))).NeBot := by
    rw [ae_neBot, Ne, Measure.restrict_eq_zero, Real.volume_Ioi]
    exact ENNReal.top_ne_zero
  obtain ⟨a, ha, ha0⟩ := ((exit_gauss hθ).and (ae_restrict_mem measurableSet_Ioi)).exists
  have ha0 : 0 < a := ha0
  set c := r / a with hc
  have hc0 : 0 < c := div_pos hr ha0
  have hca : ry θ r = (c : ℂ) * ry θ a := by rw [← ry_mul, hc, div_mul_cancel₀ _ ha0.ne']
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < ε * c ^ 2 by positivity)
  have hS := (isOpen_sec hθ).measurableSet
  rw [lint_sector_scale hθ hc0]
  have hle : ∀ y ∈ Lev.sector θ, JJ θ (ry θ r) ((c : ℂ) * y) * ENNReal.ofReal (Real.exp (-ε * ‖(c : ℂ) * y‖ ^ 2)) ≤
      ENNReal.ofReal c⁻¹ * (JJ θ (ry θ a) y * ENNReal.ofReal (Real.exp (-(1 / ((n : ℝ) + 1)) * ‖y‖ ^ 2))) := fun y hy => by
    rw [hca, JJ_scale hc0 (ry_ne ha0) hy, mul_assoc]
    refine mul_le_mul' le_rfl (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)))
    rw [norm_mul, Complex.norm_of_nonneg hc0.le]
    nlinarith [mul_le_mul_of_nonneg_right hn.le (sq_nonneg ‖y‖)]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((setLIntegral_mono' hS hle).trans_lt ?_)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ha n)

/-- **Every point of the ray of angle `θ`** is a good end. -/
theorem good_ry (hθ : θ ∈ Ioo 0 π) {r : ℝ} (hr : 0 < r) : GoodEnd θ (ry θ r) :=
  ⟨ry_ne hr, harm_ry hθ hr, fun t z hz => by simpa only [dens_eq] using kill_dens_le hθ hz t hr, fun _ hε => gauss_ry hθ hr hε⟩

/-- The reflection of the sector maps good ends to good ends. -/
theorem GoodEnd.refl (hθ : θ ∈ Ioo 0 π) {ξ : ℂ} (h : GoodEnd θ ξ) (hξ : ξ ∈ S02CE.Cl θ) : GoodEnd θ (S02CE.refl θ ξ) := by
  have hJ : ∀ y ∈ Lev.sector θ, JJ θ (S02CE.refl θ ξ) y = JJ θ ξ (S02CE.refl θ y) := fun y hy => by
    have h1 := S02CE.exitDens_refl hθ hξ (S02CE.sector_sub θ ((S02CE.refl_mem hθ).2 hy))
    rw [S02CE.refl_refl] at h1
    rw [JJ, JJ, h1]
  refine ⟨fun h0 => h.ne ((S02CE.refl θ).map_eq_zero_iff.1 h0), by rw [S02CE.harm_refl hθ hξ, h.bdry], fun t z hz => ?_, fun ε hε => ?_⟩
  · have h1 := h.le t (S02CE.refl θ z) ((S02CE.refl_mem hθ).2 hz)
    rw [S02CE.killedInt_refl hθ, ← hJ z hz] at h1
    rwa [S02CE.killedInt_congr t z fun x hx => (hJ _ hx)]
  · have hpre : S02CE.refl θ ⁻¹' Lev.sector θ = Lev.sector θ := ext fun y => S02CE.refl_mem hθ
    have h2 := (S02CE.refl θ).measurePreserving.setLIntegral_comp_preimage_emb (S02CE.refl θ).toHomeomorph.measurableEmbedding
      (fun y => JJ θ ξ y * ENNReal.ofReal (Real.exp (-ε * ‖y‖ ^ 2))) (Lev.sector θ)
    rw [hpre] at h2
    refine lt_of_eq_of_lt (setLIntegral_congr_fun (isOpen_sec hθ).measurableSet fun y hy => ?_) (h2.trans_lt (h.gauss ε hε))
    change _ = JJ θ ξ (S02CE.refl θ y) * ENNReal.ofReal (Real.exp (-ε * ‖S02CE.refl θ y‖ ^ 2))
    rw [hJ y hy, (S02CE.refl θ).norm_map]

end MoT.S02CL
