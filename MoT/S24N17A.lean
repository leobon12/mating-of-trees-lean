import InteractingSLE.Spec.Sec2.RestartMarkov
import MoT.Pf.S02_C1
import MoT.Pf.S02_C3

/-!
# 24.N17, terminal control, part A: planar Brownian motion in a box at the side of the sector

`side θ y` is the distance of `y` from the ray of angle `θ`, `along θ y` the coordinate along that ray. `box θ z a` is the open box
`0 < side < a`, `|along - along z| < a`.

* `exit_entrance`: the entrance density of the killed motion, seen at the exit from an open part `V` of the sector (optional stopping; both sides are
  Dynkin's formula with the same heat function).
* `exit_wave`: the mean of `e^{-λ²t} sinh(λ side) cosh(λ (along - c))` at the exit from the box is at most its value at the start.
  This replaces the harmonic measure of the box and the Gaussian tail of the plan.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology InnerProductSpace InteractingSLE
open scoped NNReal ENNReal Real Laplacian Manifold

namespace MoT.S24N17

open MoT.Lev MoT.Pf.S02_Dynkin MoT.Pf.S02_C2ii MoT.Pf.S02_C1

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

/-- The coordinate along the ray of angle `θ`. -/
def along (θ : ℝ) (y : ℂ) : ℝ := Real.cos θ * y.re + Real.sin θ * y.im

lemma continuous_along (θ : ℝ) : Continuous (along θ) := by unfold along; fun_prop

lemma im_eq (θ : ℝ) (y : ℂ) : y.im = Real.sin θ * along θ y - Real.cos θ * side θ y := by
  unfold along side; linear_combination (-y.im) * Real.sin_sq_add_cos_sq θ

/-- The box at the side of angle `θ`, around `z`. -/
def box (θ : ℝ) (z : ℂ) (a : ℝ) : Set ℂ := {y | (0 < side θ y ∧ side θ y < a) ∧ |along θ y - along θ z| < a}

lemma isOpen_box (θ : ℝ) (z : ℂ) (a : ℝ) : IsOpen (box θ z a) :=
  ((isOpen_lt continuous_const (continuous_side θ)).inter (isOpen_lt (continuous_side θ) continuous_const)).inter
    (isOpen_lt ((continuous_along θ).sub continuous_const).abs continuous_const)

lemma closure_box {θ : ℝ} {z : ℂ} {a : ℝ} {y : ℂ} (hy : y ∈ closure (box θ z a)) :
    (0 ≤ side θ y ∧ side θ y ≤ a) ∧ |along θ y - along θ z| ≤ a := by
  have h : closure (box θ z a) ⊆ {y | (0 ≤ side θ y ∧ side θ y ≤ a) ∧ |along θ y - along θ z| ≤ a} :=
    closure_minimal (fun y hy => ⟨⟨hy.1.1.le, hy.1.2.le⟩, hy.2.le⟩)
      (((isClosed_le continuous_const (continuous_side θ)).inter (isClosed_le (continuous_side θ) continuous_const)).inter
        (isClosed_le ((continuous_along θ).sub continuous_const).abs continuous_const))
  exact h hy

lemma im_ge {θ : ℝ} {z y : ℂ} {a : ℝ} (hz : 0 ≤ side θ z ∧ side θ z ≤ a) (hy : (0 ≤ side θ y ∧ side θ y ≤ a) ∧ |along θ y - along θ z| ≤ a)
    (h4 : 4 * a ≤ z.im) : z.im / 2 ≤ y.im := by
  have e : z.im - y.im = Real.sin θ * (along θ z - along θ y) + Real.cos θ * (side θ y - side θ z) := by
    rw [im_eq θ z, im_eq θ y]; ring
  have h1 : Real.sin θ * (along θ z - along θ y) ≤ a := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_sub_comm]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one θ)).trans hy.2
  have h2 : Real.cos θ * (side θ y - side θ z) ≤ a := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one θ)).trans ?_
    rw [abs_le]; constructor <;> linarith [hy.1.1, hy.1.2, hz.1, hz.2]
  linarith

lemma box_subset {θ : ℝ} (hθ : θ ∈ Ioo 0 π) {z : ℂ} {a : ℝ} (hz : z ∈ Lev.sector θ) (hza : side θ z ≤ a) (h4 : 4 * a ≤ z.im) :
    box θ z a ⊆ Lev.sector θ := by
  intro y hy
  rw [sector_eq hθ] at hz ⊢
  have := im_ge ⟨hz.2.le, hza⟩ ⟨⟨hy.1.1.le, hy.1.2.le⟩, hy.2.le⟩ h4
  have := hz.1
  exact ⟨by linarith, hy.1.1⟩

/-! ## The entrance density at the exit from an open part of the sector -/

lemma entrance_testFn {p s r : ℝ} (hs : 0 < s) (hr : 0 ≤ r) (y : ℂ) :
    entrance p (s + r) y = bConst p * s ^ (-p - 1) * testFn p (1 / s) r y := by
  have h1 : s + r = s * (1 + 1 / s * r) := by field_simp
  have h2 : 0 < 1 + 1 / s * r := by positivity
  have h3 : (s + r) ^ (-p - 1) = s ^ (-p - 1) * (1 + 1 / s * r) ^ (-1 - p) := by
    rw [h1, Real.mul_rpow hs.le h2.le]; ring_nf
  have h4 : -‖y‖ ^ 2 / (2 * (s + r)) = -(1 / s) * ‖y‖ ^ 2 / (2 * (1 + 1 / s * r)) := by
    rw [h1]; field_simp
  rw [entrance, harm, testFn, h3, h4]; ring

lemma testFn_nonneg {θ d t : ℝ} (hθ : θ ∈ Ioo 0 π) (hd : 0 ≤ d) (ht : 0 ≤ t) {y : ℂ} (hy : y ∈ closure (Lev.sector θ)) :
    0 ≤ testFn (π / θ) d t y := by
  rcases eq_or_ne y 0 with rfl | h0
  · have : (0 : ℝ) < π / θ := div_pos Real.pi_pos hθ.1
    simp [testFn, Real.zero_rpow this.ne']
  have h := Pf.S02_C1.arg_mem_of_closure hθ h0 hy
  have hp : 0 < π / θ := div_pos Real.pi_pos hθ.1
  have h1 : 0 ≤ Real.sin (π / θ * y.arg) := by
    refine Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hp.le h.1) ?_
    calc π / θ * y.arg ≤ π / θ * θ := mul_le_mul_of_nonneg_left h.2 hp.le
      _ = π := div_mul_cancel₀ _ hθ.1.ne'
  unfold testFn
  positivity

/-- Dynkin's formula for the heat function `testFn (π/θ) d (t - r)` at the exit from an open part of the sector. -/
lemma dynkin_testFn {θ d : ℝ} (hθ : θ ∈ Ioo 0 π) (hd : 0 ≤ d) {B : ℝ≥0 → Ω → ℂ} (hB : IsPlanarBrownian 𝓕 B P) {x : ℂ}
    (hx : ∀ ω, B 0 ω = x) {V : Set ℂ} (hV : IsOpen V) (hVG : V ⊆ Lev.sector θ) (hxV : x ∈ V) (t : ℝ≥0) :
    let S : Ω → ℝ≥0 := fun ω => (min (exitTime V (B · ω)) (t : ℝ≥0∞)).toNNReal
    Integrable (fun ω => testFn (π / θ) d ((t : ℝ) - S ω) (B (S ω) ω)) P ∧
      ∫ ω, testFn (π / θ) d ((t : ℝ) - S ω) (B (S ω) ω) ∂P = testFn (π / θ) d t x := by
  intro S
  set ν : ℝ := π / θ with hνdef
  have hν : 0 < ν := div_pos Real.pi_pos hθ.1
  set v : ℝ × ℂ → ℝ := fun p => testFn ν d ((t : ℝ) - p.1) p.2 with hvdef
  have hform : v = fun p : ℝ × ℂ => (1 + d * ((t : ℝ) - p.1)) ^ (-1 - ν) *
      ((p.2 ^ (ν : ℂ)).im * Real.exp (-(d / (2 * (1 + d * ((t : ℝ) - p.1)))) * ‖p.2‖ ^ 2)) :=
    funext fun p => testFn_eq _ _ _ _
  have ha : ∀ s ≤ (t : ℝ), 1 ≤ 1 + d * ((t : ℝ) - s) := fun s hs =>
    le_add_of_nonneg_right (mul_nonneg hd (sub_nonneg.2 hs))
  have hbase : Continuous fun p : ℝ × ℂ => 1 + d * ((t : ℝ) - p.1) := by fun_prop
  have hcont : ContinuousOn v (Icc 0 (t : ℝ) ×ˢ closure V) := by
    intro p hp
    refine ContinuousAt.continuousWithinAt ?_
    have h1 : (1 + d * ((t : ℝ) - p.1)) ≠ 0 := (zero_lt_one.trans_le (ha _ hp.1.2)).ne'
    have h2 : 2 * (1 + d * ((t : ℝ) - p.1)) ≠ 0 := mul_ne_zero two_ne_zero h1
    have hc : ContinuousAt (fun p : ℝ × ℂ => p.2 ^ (ν : ℂ)) p :=
      (Complex.continuousAt_cpow_const_of_re_pos (re_nonneg_or_im_ne hθ (closure_mono hVG hp.2)) (by simpa using hν)).comp
        continuousAt_snd
    rw [hform]
    refine (hbase.continuousAt.rpow_const (Or.inl h1)).mul
      ((Complex.continuous_im.continuousAt.comp hc).mul (Real.continuous_exp.continuousAt.comp ?_))
    exact ((continuousAt_const.div (continuousAt_const.mul hbase.continuousAt) h2).neg).mul (by fun_prop)
  have hgrow : ∀ s ∈ Icc 0 (t : ℝ), ∀ z ∈ closure V, |v (s, z)| ≤ 1 * (1 + ‖z‖) ^ ⌈ν⌉₊ := fun s hs z _ =>
    abs_testFn_le hν hd (sub_nonneg.2 hs.2) z
  have hsmooth : ContDiffOn ℝ 3 v (Ioo 0 (t : ℝ) ×ˢ V) := by
    intro p hp
    refine ContDiffAt.contDiffWithinAt ?_
    have h1 : (1 + d * ((t : ℝ) - p.1)) ≠ 0 := (zero_lt_one.trans_le (ha _ hp.1.2.le)).ne'
    have h2 : 2 * (1 + d * ((t : ℝ) - p.1)) ≠ 0 := mul_ne_zero two_ne_zero h1
    have hb : ContDiffAt ℝ 3 (fun p : ℝ × ℂ => 1 + d * ((t : ℝ) - p.1)) p :=
      contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_fst))
    have hc : ContDiffAt ℝ 3 (fun p : ℝ × ℂ => (p.2 ^ (ν : ℂ)).im) p :=
      (contDiffAt_cpow_im (ν : ℂ) (Or.inr (im_pos_of_sector hθ (hVG hp.2)).ne') (n := 3)).comp p contDiffAt_snd
    rw [hform]
    refine (hb.rpow_const_of_ne h1).mul (hc.mul (ContDiffAt.exp ?_))
    exact ((contDiffAt_const.div (contDiffAt_const.mul hb) h2).neg).mul (contDiffAt_snd.norm_sq ℝ)
  have hheat : ∀ s ∈ Ioo 0 (t : ℝ), ∀ z ∈ V, heatOp v (s, z) = 0 := by
    intro s hs z hz
    have h := (testFn_heat hθ hd 1 le_rfl).1 ((t : ℝ) - s) (sub_nonneg.2 hs.2.le) z (hVG hz)
    rw [Nat.cast_one, one_mul, ← hνdef] at h
    change deriv (fun r => testFn ν d ((t : ℝ) - r) z) s + (1 / 2) * Δ (testFn ν d ((t : ℝ) - s)) z = 0
    rw [deriv_comp_const_sub (fun r => testFn ν d r z), h]
    ring
  have key := dynkin_time_exit hB hx hV hxV t hcont hgrow hsmooth hheat
  simpa only [hvdef, sub_zero] using key

/-- **The entrance density at the exit from `V`.** -/
theorem exit_entrance {θ s : ℝ} (hθ : θ ∈ Ioo 0 π) (hs : 0 < s) {B : ℝ≥0 → Ω → ℂ} (hB : IsPlanarBrownian 𝓕 B P) {x : ℂ}
    (hx : ∀ ω, B 0 ω = x) {V : Set ℂ} (hV : IsOpen V) (hVG : V ⊆ Lev.sector θ) (hxV : x ∈ V) (t : ℝ≥0) :
    ∫⁻ ω in {ω | (t : ℝ≥0∞) < exitTime (Lev.sector θ) (B · ω) ∧ exitTime V (B · ω) ≤ t}, ENNReal.ofReal (entrance (π / θ) s (B t ω)) ∂P =
      ∫⁻ ω in {ω | exitTime V (B · ω) ≤ t},
        ENNReal.ofReal (entrance (π / θ) (s + (t - (exitTime V (B · ω)).toNNReal)) (exitPoint V (B · ω))) ∂P := by
  have hprob := hB.isProbabilityMeasure
  have hm : ∀ t, Measurable (B t) := fun t => hB.measurable' t
  have hGo := Pf.S02_C1.isOpen_sector hθ
  have hd : 0 ≤ 1 / s := by positivity
  set ν : ℝ := π / θ with hνdef
  have hν : 0 < ν := div_pos Real.pi_pos hθ.1
  have hb : 0 < bConst ν * s ^ (-ν - 1) := by
    have : 0 < bConst ν := by
      have := Real.Gamma_pos_of_pos (show 0 < ν + 1 by linarith)
      have := Real.rpow_pos_of_pos two_pos ν
      rw [bConst]; positivity
    positivity
  set A : Set Ω := {ω | (t : ℝ≥0∞) < exitTime (Lev.sector θ) (B · ω)} with hA
  set E : Set Ω := {ω | exitTime V (B · ω) ≤ t} with hE
  have mA : MeasurableSet A := measurableSet_lt measurable_const (measurable_exitTime hm hB.continuous hGo)
  have mE : MeasurableSet E := measurableSet_le (measurable_exitTime hm hB.continuous hV) measurable_const
  have hEA : Eᶜ ⊆ A := fun ω hω => lt_of_lt_of_le (not_le.1 (show ¬ exitTime V (B · ω) ≤ t from hω)) (exitTime_mono hVG)
  set F : Ω → ℝ := fun ω => testFn ν (1 / s) 0 (B t ω) with hF
  set S : Ω → ℝ≥0 := fun ω => (min (exitTime V (B · ω)) (t : ℝ≥0∞)).toNNReal with hS
  set X : Ω → ℝ := fun ω => testFn ν (1 / s) ((t : ℝ) - S ω) (B (S ω) ω) with hX
  obtain ⟨iX, eX⟩ := dynkin_testFn hθ hd hB hx hV hVG hxV t
  have h1 : ∫ ω in A, F ω ∂P = testFn ν (1 / s) t x := by
    have := integral_testFn_killed hθ hd 1 le_rfl hB hx (hVG hxV) t
    simpa only [Nat.cast_one, one_mul] using this
  have hpos : 0 < testFn ν (1 / s) t x := by
    have hh := Pf.S02_C3.harm_pos hθ (hVG hxV)
    have e : testFn ν (1 / s) t x = (1 + 1 / s * t) ^ (-1 - ν) * harm ν x * Real.exp (-(1 / s) * ‖x‖ ^ 2 / (2 * (1 + 1 / s * t))) := by
      rw [testFn, harm]; ring
    rw [e]; positivity
  have iF : IntegrableOn F A P := Integrable.of_integral_ne_zero (by rw [h1]; exact hpos.ne')
  have hSE : ∀ ω ∈ E, S ω = (exitTime V (B · ω)).toNNReal := fun ω hω => by simp only [hS]; rw [min_eq_left hω]
  have hSc : ∀ ω ∈ Eᶜ, X ω = F ω := fun ω hω => by
    have : S ω = t := by simp only [hS]; rw [min_eq_right (not_le.1 (show ¬ exitTime V (B · ω) ≤ t from hω)).le, ENNReal.toNNReal_coe]
    simp only [hX, hF, this, sub_self]
  -- the two stopped formulas agree
  have h2 : ∫ ω in A ∩ E, F ω ∂P = ∫ ω in E, X ω ∂P := by
    have e1 := integral_add_compl mE iX
    rw [setIntegral_congr_fun mE.compl hSc] at e1
    have e2 := integral_inter_add_sdiff mE iF
    have e3 : A \ E = Eᶜ := by
      ext ω; exact ⟨fun h => h.2, fun h => ⟨hEA h, h⟩⟩
    rw [e3] at e2
    have e4 : ∫ ω, X ω ∂P = testFn ν (1 / s) t x := eX
    linarith
  have hclos : ∀ ω ∈ E, B (S ω) ω ∈ closure (Lev.sector θ) := fun ω hω => by
    rw [hSE ω hω]
    exact closure_mono hVG (exitPoint_mem_closure hV (hB.continuous ω) (by simpa only [hx ω] using hxV)
      (ne_top_of_le_ne_top ENNReal.coe_ne_top hω))
  have hSt : ∀ ω, S ω ≤ t := fun ω => by
    simp only [hS]
    exact (ENNReal.toNNReal_mono ENNReal.coe_ne_top (min_le_right _ _)).trans_eq (ENNReal.toNNReal_coe _)
  have l1 : ∫⁻ ω in A ∩ E, ENNReal.ofReal (F ω) ∂P = ENNReal.ofReal (∫ ω in A ∩ E, F ω ∂P) := by
    refine (ofReal_integral_eq_lintegral_ofReal (iF.mono_set inter_subset_left) ?_).symm
    filter_upwards [ae_restrict_mem (mA.inter mE)] with ω hω
    exact testFn_nonneg hθ hd le_rfl (subset_closure (mem_of_lt_exitTime hω.1))
  have l2 : ∫⁻ ω in E, ENNReal.ofReal (X ω) ∂P = ENNReal.ofReal (∫ ω in E, X ω ∂P) := by
    refine (ofReal_integral_eq_lintegral_ofReal iX.integrableOn ?_).symm
    filter_upwards [ae_restrict_mem mE] with ω hω
    exact testFn_nonneg hθ hd (sub_nonneg.2 (NNReal.coe_le_coe.2 (hSt ω))) (hclos ω hω)
  have h3 : ∀ ω, ENNReal.ofReal (entrance ν s (B t ω)) = ENNReal.ofReal (bConst ν * s ^ (-ν - 1)) * ENNReal.ofReal (F ω) := fun ω => by
    have := entrance_testFn (p := ν) hs le_rfl (B t ω)
    rw [add_zero] at this
    rw [this, ENNReal.ofReal_mul hb.le]
  have h4 : ∀ ω ∈ E, ENNReal.ofReal (entrance ν (s + (t - (exitTime V (B · ω)).toNNReal)) (exitPoint V (B · ω))) =
      ENNReal.ofReal (bConst ν * s ^ (-ν - 1)) * ENNReal.ofReal (X ω) := fun ω hω => by
    have h5 := hSt ω
    have h6 : exitPoint V (B · ω) = B (S ω) ω := by rw [hSE ω hω]; rfl
    rw [← hSE ω hω, h6, entrance_testFn hs (sub_nonneg.2 (NNReal.coe_le_coe.2 h5)), ENNReal.ofReal_mul hb.le]
  rw [setLIntegral_congr_fun mE h4, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, l2, ← h2, ← l1,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun ω => h3 ω

end MoT.S24N17
