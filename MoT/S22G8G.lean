import MoT.S22G8E
import MoT.S04L4E

/-!
# 22.G8, part G: the pairing over the closed section exists, its value, and its bounds

`pairing`: for a field with radial path `X` and lateral part `Y = ∑ a_n(x) cos ((n+1) y)`, with `|a_n| ≤ A n` on the band and
`∑ A n / (n+1) < ∞`, the pairing in every chart which can be read backwards (`Back`) exists. The event is only on `X` and `a`, so all charts
are treated at once.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped Real

namespace MoT.S22G8
open Sec22 S03F3 S04L4

variable {f F : ℂ → ℂ} {ρ t₀ C T : ℝ} {ϕ : ℝ → ℝ}

/-- Pairings with the test of the statement, in the coordinate `ω`. -/
theorem pair_box (h : Back f F ρ t₀ C) (hϕ : IsBump ϕ) (hT : t₀ ≤ T) (n : ℕ) (K : ℂ → ℝ) :
    ∫ z, K z * secTest ϕ T n z = ∫ ω in box ρ C T, K (F ω) * moved ϕ T (edgeCut n) F ω := by
  rw [← change h hϕ hT, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact integral_congr_ae (ae_of_all _ fun z => by simp only [secTest_apply hϕ (h.one.trans hT)])
  · intro z hz
    have h0 : edgeCut n z.im = 0 := by
      by_contra hne
      have h1 := edgeCut_zero hne
      have h2 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact hz ⟨by linarith [h1.1], by linarith [h1.2]⟩
    rw [h0, mul_zero, zero_div, mul_zero]

theorem moved_supp (h : Back f F ρ t₀ C) (hϕ : IsBump ϕ) (hT : t₀ ≤ T) {c : ℝ → ℝ} {ω : ℂ} (hω : ω ∈ box ρ C T) (hne : moved ϕ T c F ω ≠ 0) :
    F ω ∈ points farStrip := by
  have h0 : ϕ ((F ω).re - T) ≠ 0 := fun h0 => hne (by unfold moved; rw [h0, zero_mul, zero_div, zero_mul])
  have h1 := bump_zero hϕ h0
  exact ⟨by linarith [h1.1, h.one], h.maps ω hω.1.1 hω.2⟩

/-- The derivatives of the chart and of its inverse. -/
theorem log_deriv (h : Back f F ρ t₀ C) {ω : ℂ} (hω : ω ∈ box ρ C T) (hF : F ω ∈ points farStrip) :
    Real.log ‖deriv f (F ω)‖ = ω.re - Real.log ‖deriv F ω‖ := by
  have hO : box ρ C T ⊆ {ω : ℂ | ρ < ω.re ∧ ω.im ∈ Ioo 0 π} := fun ω hω => ⟨hω.1.1, hω.2⟩
  have hn : {ω : ℂ | ρ < ω.re ∧ ω.im ∈ Ioo 0 π} ∈ 𝓝 ω :=
    ((open_right ρ).inter (isOpen_Ioo.preimage Complex.continuous_im)).mem_nhds (hO hω)
  have h1 : HasDerivAt (fun x => f (F x)) (deriv f (F ω) * deriv F ω) ω :=
    (h.conf.diff.differentiableAt (farStrip.isOpen.mem_nhds hF)).hasDerivAt.comp ω
      (h.dF.differentiableAt ((open_right ρ).mem_nhds hω.1.1)).hasDerivAt
  have h2 : HasDerivAt (fun x => f (F x)) (Complex.exp ω) ω :=
    (Complex.hasDerivAt_exp ω).congr_of_eventuallyEq (by filter_upwards [hn] with x hx using h.inv x hx.1 hx.2)
  have h3 := congrArg (fun z => Real.log ‖z‖) (h1.unique h2)
  have h4 : ‖deriv F ω‖ ≠ 0 := by linarith [(deriv_mem h hω.1.1).1]
  have h5 : ‖deriv f (F ω)‖ ≠ 0 := norm_ne_zero_iff.2 (h.conf.deriv_ne hF)
  simp only [norm_mul, norm_exp_log] at h3
  rw [Real.log_mul h5 h4] at h3
  linarith

theorem abs_log_deriv (h : Back f F ρ t₀ C) {ω : ℂ} (hω : ω ∈ box ρ C T) : |Real.log ‖deriv F ω‖| ≤ 1 := by
  obtain ⟨h1, h2⟩ := deriv_mem h hω.1.1
  have h0 : 0 < ‖deriv F ω‖ := by linarith
  refine abs_le.2 ⟨?_, by linarith [Real.log_le_sub_one_of_pos h0]⟩
  have h3 := Real.one_sub_inv_le_log_of_pos h0
  have h4 : ‖deriv F ω‖⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h1
  norm_num at h4; linarith

theorem cont_log_deriv (h : Back f F ρ t₀ C) : ContinuousOn (fun ω => Real.log ‖deriv F ω‖) (box ρ C T) :=
  ((h.dF'.continuousOn.mono fun ω hω => hω.1.1).norm).log fun ω hω => by linarith [(deriv_mem h hω.1.1).1]

/-- A continuous function of `Re ω` is bounded on the box. -/
theorem bdd_re (X : C(ℝ, ℝ)) : ∃ B, ∀ ω ∈ box ρ C T, |X ω.re| ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := T - C) (b := T + 1 + C)).exists_bound_of_continuousOn X.continuous.continuousOn
  exact ⟨B, fun ω hω => hB _ hω.1.2⟩

/-- The radial weight: the path and the derivative correction. -/
def radW (γ : ℝ) (X : C(ℝ, ℝ)) (F : ℂ → ℂ) (ω : ℂ) : ℝ := X ω.re - Q γ * Real.log ‖deriv F ω‖

theorem cont_radW (h : Back f F ρ t₀ C) (γ : ℝ) (X : C(ℝ, ℝ)) : ContinuousOn (radW γ X F) (box ρ C T) :=
  (X.continuous.comp Complex.continuous_re).continuousOn.sub (continuousOn_const.mul (cont_log_deriv h))

theorem bdd_radW (h : Back f F ρ t₀ C) (γ : ℝ) (X : C(ℝ, ℝ)) : ∃ B, ∀ ω ∈ box ρ C T, |radW γ X F ω| ≤ B := by
  obtain ⟨B, hB⟩ := bdd_re (ρ := ρ) (C := C) (T := T) X
  refine ⟨B + |Q γ| * 1, fun ω hω => (abs_sub _ _).trans (add_le_add (hB ω hω) ?_)⟩
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_log_deriv h hω) (abs_nonneg _)

/-- A bounded continuous weight times the moved test is integrable. -/
theorem int_weight (h : Back f F ρ t₀ C) (hϕ : IsBump ϕ) {k : ℂ → ℝ} (hk : ContinuousOn k (box ρ C T)) (hB : ∃ B, ∀ ω ∈ box ρ C T, |k ω| ≤ B)
    {c : ℝ → ℝ} (hc : Continuous c) (hc' : ∀ y, 0 ≤ c y ∧ c y ≤ 1) : IntegrableOn (fun ω => k ω * moved ϕ T c F ω) (box ρ C T) := by
  obtain ⟨M, hM, h0, -⟩ := bump_bound hϕ
  obtain ⟨B, hB⟩ := hB
  refine int_box (hk.mul (cont_moved h hϕ hc)) (B := B * M) fun ω hω => ?_
  rw [abs_mul]
  exact mul_le_mul (hB ω hω) (moved_le h hϕ hM h0 hc' hω.1.1) (abs_nonneg _) ((abs_nonneg _).trans (hB ω hω))

/-- **The pairing with the cut test**, in the coordinate `ω`. -/
theorem value (h : Back f F ρ t₀ C) (hϕ : IsBump ϕ) (hT : t₀ ≤ T) (γ : ℝ) {Y : HField} {a : ℕ → C(ℝ, ℝ)} (hY : CosSeries a Y) {X : C(ℝ, ℝ)}
    (hX : Tme X) (n : ℕ) : ∃ y : ℝ, HasSum (fun m => modeInt (a m) m ρ C ϕ T (edgeCut n) F) y ∧
      chg γ farStrip f (radField γ X Y) (secTest ϕ T n) = y + ∫ ω in box ρ C T, radW γ X F ω * moved ϕ T (edgeCut n) F ω := by
  obtain ⟨P, -, hP, hPi, -⟩ := Lib.N4_6FieldCompose.pullAdd_rule h.conf.diff h.conf.inj h.conf.maps (h.conf.corr_cont γ)
  set φ := secTest ϕ T n
  refine ⟨Y (P φ), (hY.sum (P φ)).congr_fun fun m => ?_, ?_⟩
  · rw [hPi (fun z => a m (Real.log ‖z‖) * Real.cos (((m : ℝ) + 1) * z.arg)), pair_box h hϕ hT n
      fun z => a m (Real.log ‖f z‖) * Real.cos (((m : ℝ) + 1) * (f z).arg)]
    refine setIntegral_congr_fun measurableSet_box fun ω hω => ?_
    have h1 := ang_exp (m, true) ω
    simp only [ang, ite_true] at h1
    simp only [h.inv ω hω.1.1 hω.2, norm_exp_log, h1]
  · have e0 : chg γ farStrip f (radField γ X Y) φ = radField γ X Y (P φ) + ∫ z, corr γ f z * φ z := hP _ _
    have i1 := hPi (fun z => X (Real.log ‖z‖)) φ
    have i2 := hPi (fun z => Real.log ‖z‖) φ
    have i3 : ∫ z, corr γ f z * φ z = Q γ * ∫ z, Real.log ‖deriv f z‖ * φ z := by
      rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun z => by simp only [corr]; ring)
    have hidc : ContinuousOn (fun ω : ℂ => ω.re) (box ρ C T) := Complex.continuous_re.continuousOn
    have hidb : ∃ B, ∀ ω ∈ box ρ C T, |ω.re| ≤ B := bdd_re (ρ := ρ) (C := C) (T := T) (ContinuousMap.id ℝ)
    have j1 : IntegrableOn (fun ω => X ω.re * moved ϕ T (edgeCut n) F ω) (box ρ C T) :=
      int_weight h hϕ (X.continuous.comp Complex.continuous_re).continuousOn (bdd_re (ρ := ρ) (C := C) (T := T) X) (cont_edgeCut n) (edgeCut_mem n)
    have j2 := int_weight h hϕ hidc hidb (cont_edgeCut n) (edgeCut_mem n)
    have j3 := int_weight (T := T) h hϕ (cont_log_deriv h) ⟨1, fun ω hω => abs_log_deriv h hω⟩ (cont_edgeCut n) (edgeCut_mem n)
    have k1 : ∫ z, X (Real.log ‖f z‖) * φ z = ∫ ω in box ρ C T, X ω.re * moved ϕ T (edgeCut n) F ω := by
      rw [pair_box h hϕ hT n fun z => X (Real.log ‖f z‖)]
      exact setIntegral_congr_fun measurableSet_box fun ω hω => by simp only [h.inv ω hω.1.1 hω.2, norm_exp_log]
    have k2 : ∫ z, Real.log ‖f z‖ * φ z = ∫ ω in box ρ C T, ω.re * moved ϕ T (edgeCut n) F ω := by
      rw [pair_box h hϕ hT n fun z => Real.log ‖f z‖]
      exact setIntegral_congr_fun measurableSet_box fun ω hω => by simp only [h.inv ω hω.1.1 hω.2, norm_exp_log]
    have k3 : ∫ z, Real.log ‖deriv f z‖ * φ z = (∫ ω in box ρ C T, ω.re * moved ϕ T (edgeCut n) F ω) -
        ∫ ω in box ρ C T, Real.log ‖deriv F ω‖ * moved ϕ T (edgeCut n) F ω := by
      rw [pair_box h hϕ hT n fun z => Real.log ‖deriv f z‖, ← integral_sub j2 j3]
      refine setIntegral_congr_fun measurableSet_box fun ω hω => ?_
      show _ * _ = _ * _ - _ * _
      by_cases h0 : moved ϕ T (edgeCut n) F ω = 0
      · rw [h0, mul_zero, mul_zero, mul_zero, sub_zero]
      · rw [log_deriv h hω (moved_supp h hϕ hT hω h0), sub_mul]
    have k4 : ∫ ω in box ρ C T, radW γ X F ω * moved ϕ T (edgeCut n) F ω = (∫ ω in box ρ C T, X ω.re * moved ϕ T (edgeCut n) F ω) -
        Q γ * ∫ ω in box ρ C T, Real.log ‖deriv F ω‖ * moved ϕ T (edgeCut n) F ω := by
      rw [← integral_const_mul, ← integral_sub j1 (j3.const_mul _)]
      exact integral_congr_ae (ae_of_all _ fun ω => by simp only [radW]; ring)
    rw [e0, radField_apply γ hX, i1, i2, i3, k1, k2, k3, k4]
    ring

/-- The lateral and the radial part of the pairing over the closed section. -/
def latPart (a : ℕ → C(ℝ, ℝ)) (ρ C : ℝ) (ϕ : ℝ → ℝ) (T : ℝ) (F : ℂ → ℂ) : ℝ := ∑' m, modeInt (a m) m ρ C ϕ T (fun _ => 1) F
def radPart (γ : ℝ) (X : C(ℝ, ℝ)) (ρ C : ℝ) (ϕ : ℝ → ℝ) (T : ℝ) (F : ℂ → ℂ) : ℝ :=
  ∫ ω in box ρ C T, radW γ X F ω * moved ϕ T (fun _ => 1) F ω

theorem mode_tendsto (h : Back f F ρ t₀ C) (hϕ : IsBump ϕ) (a : C(ℝ, ℝ)) (m : ℕ) :
    Tendsto (fun n => modeInt a m ρ C ϕ T (edgeCut n) F) atTop (𝓝 (modeInt a m ρ C ϕ T (fun _ => 1) F)) := by
  obtain ⟨B, hB⟩ := bdd_re (ρ := ρ) (C := C) (T := T) a
  refine tendsto_cut (B := B * 1) h hϕ (k := fun ω => a ω.re * Real.cos (((m : ℝ) + 1) * ω.im)) (Continuous.continuousOn (by fun_prop)) fun ω hω => ?_
  rw [abs_mul]
  exact mul_le_mul (hB ω hω) (Real.abs_cos_le_one _) (abs_nonneg _) ((abs_nonneg _).trans (hB ω hω))

/-- **The pairing over the closed section exists**, for all charts at once. -/
theorem pairing (h : Back f F ρ t₀ C) (hC : 0 ≤ C) (hϕ : IsBump ϕ) (hT : t₀ ≤ T) (γ : ℝ) {Y : HField} {a : ℕ → C(ℝ, ℝ)} (hY : CosSeries a Y)
    {X : C(ℝ, ℝ)} (hX : Tme X) {A : ℕ → ℝ} (hA0 : ∀ n, 0 ≤ A n) (hs : Summable fun n => A n / ((n : ℝ) + 1))
    (hA : ∀ n, ∀ u ∈ Icc (T - C) (T + 1 + C), |a n u| ≤ A n) :
    SecPair ϕ T (chg γ farStrip f (radField γ X Y)) (latPart a ρ C ϕ T F + radPart γ X ρ C ϕ T F) := by
  obtain ⟨M, hM, h0, h1⟩ := bump_bound hϕ
  have e : ∀ n, chg γ farStrip f (radField γ X Y) (secTest ϕ T n) = (∑' m, modeInt (a m) m ρ C ϕ T (edgeCut n) F) +
      ∫ ω in box ρ C T, radW γ X F ω * moved ϕ T (edgeCut n) F ω := fun n => by
    obtain ⟨y, hy, hy'⟩ := value h hϕ hT γ hY hX n
    rw [hy', hy.tsum_eq]
  obtain ⟨B, hB⟩ := bdd_radW (T := T) h γ X
  refine Tendsto.congr (fun n => (e n).symm) (Tendsto.add ?_ (tendsto_cut h hϕ (cont_radW h γ X) hB))
  exact tendsto_tsum_of_dominated_convergence (hs.mul_left ((1 + 2 * C) * (60 * M))) (fun m => mode_tendsto h hϕ (a m) m)
    (Eventually.of_forall fun n m => modeInt_le h hC hϕ hM h0 h1 (a m).continuous (hA0 m) (hA m) m n)

theorem lat_le (h : Back f F ρ t₀ C) (hC : 0 ≤ C) (hϕ : IsBump ϕ) {M : ℝ} (hM : 0 ≤ M) (h0 : ∀ x, |ϕ x| ≤ M) (h1 : ∀ x, |deriv ϕ x| ≤ M)
    {a : ℕ → C(ℝ, ℝ)} {A : ℕ → ℝ} (hA0 : ∀ n, 0 ≤ A n) (hs : Summable fun n => A n / ((n : ℝ) + 1))
    (hA : ∀ n, ∀ u ∈ Icc (T - C) (T + 1 + C), |a n u| ≤ A n) :
    |latPart a ρ C ϕ T F| ≤ (1 + 2 * C) * (60 * M) * ∑' n, A n / ((n : ℝ) + 1) := by
  rw [← tsum_mul_left]
  refine tsum_of_norm_bounded (f := fun m => modeInt (a m) m ρ C ϕ T (fun _ => 1) F) (hs.mul_left _).hasSum fun m => ?_
  have h2 := (mode_tendsto (T := T) h hϕ (a m) m).abs
  exact le_of_tendsto h2 (Eventually.of_forall fun n => modeInt_le h hC hϕ hM h0 h1 (a m).continuous (hA0 m) (hA m) m n)

theorem rad_ge (h : Back f F ρ t₀ C) (hϕ : IsBump ϕ) (hT : t₀ ≤ T) (γ : ℝ) {X : C(ℝ, ℝ)} {m : ℝ}
    (hX : ∀ u ∈ Icc (T - C) (T + 1 + C), m ≤ X u) : m - |Q γ| ≤ radPart γ X ρ C ϕ T F := by
  have hc : ∀ y : ℝ, (0 : ℝ) ≤ (fun _ : ℝ => (1 : ℝ)) y ∧ (fun _ : ℝ => (1 : ℝ)) y ≤ 1 := fun _ => ⟨zero_le_one, le_rfl⟩
  have e : m - |Q γ| = ∫ ω in box ρ C T, (m - |Q γ|) * moved ϕ T (fun _ => 1) F ω := by
    rw [integral_const_mul, mass_one h hϕ hT, mul_one]
  rw [e]
  refine setIntegral_mono_on (int_weight h hϕ continuousOn_const ⟨_, fun _ _ => le_rfl⟩ continuous_const hc)
    (int_weight h hϕ (cont_radW h γ X) (bdd_radW h γ X) continuous_const hc) measurableSet_box fun ω hω => ?_
  refine mul_le_mul_of_nonneg_right ?_ (moved_nonneg hϕ (fun _ => zero_le_one) ω)
  have h1 : |Q γ * Real.log ‖deriv F ω‖| ≤ |Q γ| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_log_deriv h hω)
  exact sub_le_sub (hX _ hω.1.2) ((le_abs_self _).trans h1)

end MoT.S22G8
