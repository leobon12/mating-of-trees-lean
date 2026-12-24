import MoT.Pf.S24_N14a
import MoT.Anc3Def
import IGBlueprint.Lib.N2_3Restrict
import QuantumZipper.Proofs.LQG.LocalRule

/-!
# 24.N14 (a) and the independence: the exterior of the half disk

The lengths `x₀`, `y_out` and the constant `D` are, almost surely, measurable functions of the outer radial motion and the
lateral field; the inner radial motion is independent of the two.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped NNReal ENNReal Real Classical BoundedContinuousFunction

namespace MoT.Pf.S24_N14

/-! ## Hypotheses -/

/-- The words of 24.N8 for a field with good lengths and area. -/
def Good (γ : ℝ) (h : HField) : Prop :=
  (∀ s : Side, bankTotal γ h s < ⊤) ∧ qArea γ h univ < ⊤ ∧ (∀ t : ℝ, qLen γ h {t} = 0) ∧ (∀ z : ℂ, qArea γ h {z} = 0) ∧
    (∀ p q : ℝ, p < q → 0 < qLen γ h (Ioo p q)) ∧
    ∀ V : Set ℂ, IsOpen V → V.Nonempty → V ⊆ {z | 0 < z.im} → 0 < qArea γ h V

/-- **24.N8 (c)** for the rooted field, as a hypothesis. -/
def H_good : Prop :=
  ∀ (γ : ℝ), γ ∈ Ioo (0 : ℝ) 2 → ∀ (a : ℝ), 0 < a → ∀ (v : ℝ), 0 ≤ v →
    ∀ u : ℝ, ∀ᵐ p ∂fieldSample hWin latH, Good γ (rooted γ a v u p)

/-- Measurability of the length on a flat edge (part of 3.A2), as a hypothesis. -/
def H_edge (γ : ℝ) : Prop :=
  ∀ (U : Window) (J : Set ℝ), FlatEdge U J → Measurable (edgeLen γ J : Fld U → Measure ℝ)

/-! ## The exterior -/

def extW : Window := ⟨{z | 0 < z.im ∧ 1 < ‖z - (Real.exp 1 : ℂ)‖},
  (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm)⟩

/-- `z ↦ z - e`. -/
def tm (z : ℂ) : ℂ := z - (Real.exp 1 : ℂ)

/-- The outer radial motion. -/
def radOut (w : HalfPath) (z : ℂ) : ℝ := √2 * w (Real.log ‖z‖).toNNReal

/-- The pin constant, from the outer motion and the lateral field. -/
def Cm (Ψ : Fld extWin → ℝ) (q : HalfPath × HField) : ℝ :=
  Ψ (restrictField extWin q.2 + regular extWin (radOut q.1))

/-- The rooted field on the exterior, from the outer motion and the lateral field. -/
def Mf (γ : ℝ) (Ψ : Fld extWin → ℝ) (q : HalfPath × HField) : Fld extW :=
  pullAdd extW tm (fun _ => 0) q.2 + regular extW fun y => radOut q.1 (tm y) + Cm Ψ q + kf γ y

theorem extW_le : extW ≤ hWin := fun _ hz => hz.1

theorem extWin_le : extWin ≤ hWin := fun _ hz => hz.1

theorem tm_diff (V : Set ℂ) : DifferentiableOn ℂ tm V := (differentiable_id.sub_const _).differentiableOn

theorem tm_inj (V : Set ℂ) : InjOn tm V := fun _ _ _ _ h => sub_left_injective h

theorem tm_im (z : ℂ) : (tm z).im = z.im := by
  unfold tm
  rw [Complex.sub_im, Complex.ofReal_im, sub_zero]

theorem tm_maps : MapsTo tm (points extW) (points hWin) := fun z hz => by
  show 0 < (tm z).im
  rw [tm_im]
  exact hz.1

theorem tm_deriv (z : ℂ) : deriv tm z = 1 := by
  show deriv (fun w : ℂ => w - (Real.exp 1 : ℂ)) z = 1
  simp

theorem radOut_cont (w : HalfPath) {U : Set ℂ} (hU : ∀ z ∈ U, z ≠ 0) : ContinuousOn (radOut w) U :=
  continuousOn_const.mul ((w.continuous.comp continuous_real_toNNReal).comp_continuousOn (log_norm_cont hU))

theorem radOut_tm_cont (w : HalfPath) : ContinuousOn (fun y => radOut w (tm y)) (points extW) := by
  refine (radOut_cont w (U := points extWin) fun z hz => ne_zero_of_hWin (extWin_le hz)).comp
    (tm_diff _).continuousOn fun y hy => ?_
  exact ⟨tm_maps hy, hy.2⟩

theorem Mf_fun_cont (γ : ℝ) (Ψ : Fld extWin → ℝ) (q : HalfPath × HField) :
    ContinuousOn (fun y => radOut q.1 (tm y) + Cm Ψ q + kf γ y) (points extW) :=
  ((radOut_tm_cont q.1).add continuousOn_const).add ((kf_cont γ).mono extW_le)

/-! ## Measurability -/

theorem meas_radOut (g : ℂ → ℂ) (hg : Measurable g) :
    Measurable fun p : HalfPath × ℂ => radOut p.1 (g p.2) := by
  have h1 : Measurable (Function.uncurry fun (t : ℝ≥0) (w : HalfPath) => w t) :=
    (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable (u := fun t (w : HalfPath) => w t) (fun w => w.continuous)
      fun t => (continuous_eval_const t).measurable.stronglyMeasurable).measurable
  have h2 : Measurable fun p : HalfPath × ℂ => ((Real.log ‖g p.2‖).toNNReal, p.1) :=
    ((hg.comp measurable_snd).norm.log.real_toNNReal).prodMk measurable_fst
  exact (h1.comp h2).const_mul _

theorem meas_int (g : ℂ → ℂ) (hg : Measurable g) {U : Window} (φ : Test U) :
    Measurable fun w : HalfPath => ∫ y, radOut w (g y) * φ y := by
  have h : Measurable fun p : HalfPath × ℂ => radOut p.1 (g p.2) * φ p.2 :=
    (meas_radOut g hg).mul (φ.continuous.measurable.comp measurable_snd)
  exact (h.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

theorem meas_fld {U : Window} (φ : Test U) : Measurable fun h : Fld U => h φ :=
  (IGBlueprint.Lib.N2_3R.measurable_fld_iff.1 measurable_id) φ

theorem meas_Cm {Ψ : Fld extWin → ℝ} (hΨ : Measurable Ψ) : Measurable (Cm Ψ) := by
  refine hΨ.comp (IGBlueprint.Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_)
  have he : (fun q : HalfPath × HField => (restrictField extWin q.2 + regular extWin (radOut q.1)) φ)
      = fun q => q.2 (asTest hWin φ) + ∫ y, radOut q.1 (id y) * φ y := by
    funext q
    show restrictField extWin q.2 φ + regular extWin (radOut q.1) φ = _
    rw [IGBlueprint.Lib.N4_7.restrictField_apply extWin_le,
      reg_apply (radOut_cont q.1 fun z hz => ne_zero_of_hWin (extWin_le hz))]
    rfl
  rw [he]
  exact ((meas_fld _).comp measurable_snd).add ((meas_int id measurable_id φ).comp measurable_fst)

theorem meas_Mf (γ : ℝ) {Ψ : Fld extWin → ℝ} (hΨ : Measurable Ψ) : Measurable (Mf γ Ψ) := by
  refine IGBlueprint.Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_
  obtain ⟨P, -, hP, -, -⟩ := IGBlueprint.Lib.N4_6FieldCompose.pullAdd_rule (U := hWin) (V := extW)
    (b := fun _ => 0) (tm_diff _) (tm_inj _) tm_maps continuousOn_const
  have htm : Measurable tm := (continuous_id.sub continuous_const).measurable
  have he : (fun q => Mf γ Ψ q φ) = fun q : HalfPath × HField => q.2 (P φ)
      + ((∫ y, radOut q.1 (tm y) * φ y) + Cm Ψ q * (∫ y, φ y) + ∫ y, kf γ y * φ y) := by
    funext q
    show pullAdd extW tm (fun _ => 0) q.2 φ + regular extW _ φ = _
    rw [hP, reg_apply (Mf_fun_cont γ Ψ q)]
    have i1 := int_mul (radOut_tm_cont q.1) φ
    have i2 : Integrable fun y => Cm Ψ q * φ y := int_mul (U := extW) (g := fun _ => Cm Ψ q) continuousOn_const φ
    have i3 := int_mul (U := extW) ((kf_cont γ).mono extW_le) φ
    have i12 : Integrable fun y => radOut q.1 (tm y) * φ y + Cm Ψ q * φ y := i1.add i2
    rw [← integral_const_mul, ← integral_add i1 i2, ← integral_add i12 i3]
    simp only [zero_mul, integral_zero, add_zero]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun y => by ring)
  rw [he]
  exact ((meas_fld _).comp measurable_snd).add (((((meas_int tm htm φ).comp measurable_fst).add
    ((meas_Cm hΨ).mul_const _)).add_const _))

/-! ## The identity on the exterior -/

theorem restrict_ext {w : HalfPath × HalfPath} (h1 : w.1 0 = 0) (h2 : w.2 0 = 0) (Y : HField) :
    restrictField extWin (Y + regular hWin (radial w)) = restrictField extWin Y + regular extWin (radOut w.1) := by
  have hr : ContinuousOn (radial w) (points hWin) := radial_cont h1 h2 fun _ hz => ne_zero_of_hWin hz
  have ho : ContinuousOn (radOut w.1) (points extWin) :=
    radOut_cont w.1 fun z hz => ne_zero_of_hWin (extWin_le hz)
  refine IGBlueprint.Lib.N25_2.fld_ext fun φ => ?_
  show restrictField extWin (Y + regular hWin (radial w)) φ = restrictField extWin Y φ + regular extWin (radOut w.1) φ
  rw [IGBlueprint.Lib.N4_7.restrictField_apply extWin_le, IGBlueprint.Lib.N4_7.restrictField_apply extWin_le]
  show Y (asTest hWin φ) + regular hWin (radial w) (asTest hWin φ) = _
  rw [reg_apply hr, reg_apply ho]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  show radial w z * asTest hWin φ z = radOut w.1 z * φ z
  rw [IGBlueprint.Lib.N4_7.asTest_apply extWin_le]
  by_cases hz : z ∈ points extWin
  · have : 0 ≤ Real.log ‖z‖ := Real.log_nonneg hz.2.le
    unfold radial radOut
    rw [ite_eq_left this]
  · have : φ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (φ.tsupport_subset h)
    rw [this, mul_zero, mul_zero]

theorem outside (γ : ℝ) {p : TwoSided × HField} (h1 : p.1.1 0 = 0) (h2 : p.1.2.1 0 0 = 0)
    {cc : HField → ℝ} {Ψ : Fld extWin → ℝ} {w : HalfPath × HalfPath} {Y : HField} (hw1 : w.1 0 = 0) (hw2 : w.2 0 = 0)
    (hs : shifted cc (G p) = Y + regular hWin (radial w)) (hc : cc (G p) = Ψ (restrictField extWin (shifted cc (G p)))) :
    cc (G p) = Cm Ψ (w.1, Y) ∧ restrictField extW (h0 γ p) = Mf γ Ψ (w.1, Y) := by
  have hC : cc (G p) = Cm Ψ (w.1, Y) := by
    rw [hc, hs, restrict_ext hw1 hw2]
    rfl
  refine ⟨hC, IGBlueprint.Lib.N25_2.fld_ext fun φ => ?_⟩
  obtain ⟨P, hPs, hP, -, hPv⟩ := IGBlueprint.Lib.N4_6FieldCompose.pullAdd_rule (U := hWin) (V := hWin)
    (b := fun _ => 0) (te_diff _) (te_inj _) te_maps continuousOn_const
  obtain ⟨P', hQs, hQ, hQj, hQv⟩ := IGBlueprint.Lib.N4_6FieldCompose.pullAdd_rule (U := hWin) (V := extW)
    (b := fun _ => 0) (tm_diff _) (tm_inj _) tm_maps continuousOn_const
  set ψ : HTest := P' φ with hψ
  have hψv : ∀ y ∈ points extW, ψ (tm y) = φ y := by
    intro y hy
    have h := hQv φ y hy
    rwa [tm_deriv, norm_one, one_pow, mul_one] at h
  have hψ0 : ∀ z, ψ z ≠ 0 → z ∈ tm '' points extW := fun z hz => hQs φ (subset_tsupport _ hz)
  have hPψ : P ψ = asTest hWin φ := by
    ext y
    rw [IGBlueprint.Lib.N4_7.asTest_apply extW_le]
    by_cases hy : y ∈ te '' points hWin
    · obtain ⟨z, hz, rfl⟩ := hy
      have h := hPv ψ z hz
      rw [te_deriv, norm_one, one_pow, mul_one] at h
      rw [h]
      have ht : tm (te z) = z := by
        unfold tm te
        ring
      by_cases hm : te z ∈ points extW
      · rw [← hψv _ hm, ht]
      · have h0' : φ (te z) = 0 := image_eq_zero_of_notMem_tsupport fun h => hm (φ.tsupport_subset h)
        rw [h0']
        by_contra hne
        obtain ⟨y', hy', hyz⟩ := hψ0 z hne
        apply hm
        have : y' = te z := by
          have : tm y' = tm (te z) := by rw [hyz, ht]
          exact sub_left_injective this
        exact this ▸ hy'
    · rw [image_eq_zero_of_notMem_tsupport fun h => hy (hPs ψ h)]
      symm
      refine image_eq_zero_of_notMem_tsupport fun h => hy ?_
      have hyH : 0 < y.im := (φ.tsupport_subset h).1
      refine ⟨tm y, ?_, ?_⟩
      · show 0 < (tm y).im
        rwa [tm_im]
      · unfold tm te
        ring
  have hr : ContinuousOn (radial w) (points hWin) := radial_cont hw1 hw2 fun _ hz => ne_zero_of_hWin hz
  have h3 : G p (asTest hWin φ) = Y ψ + (∫ z, radial w z * ψ z) + cc (G p) * ∫ z, ψ z := by
    have h4 := congrArg (fun T : HField => T ψ) hs
    change pullAdd hWin te (fun _ => 0) (G p) ψ + regular hWin (fun _ => -cc (G p)) ψ
      = Y ψ + regular hWin (radial w) ψ at h4
    rw [hP, reg_apply continuousOn_const, reg_apply hr, hPψ] at h4
    simp only [zero_mul, integral_zero, add_zero, integral_const_mul] at h4
    linear_combination h4
  have h5 : (∫ z, radial w z * ψ z) = ∫ y, radOut w.1 (tm y) * φ y := by
    have h6 : (∫ z, radial w z * ψ z) = ∫ z, radOut w.1 z * ψ z := by
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      show radial w z * ψ z = radOut w.1 z * ψ z
      by_cases hz : ψ z = 0
      · rw [hz, mul_zero, mul_zero]
      · obtain ⟨y, hy, rfl⟩ := hψ0 z hz
        have : 0 ≤ Real.log ‖tm y‖ := Real.log_nonneg hy.2.le
        unfold radial radOut
        rw [ite_eq_left this]
    rw [h6]
    exact hQj (radOut w.1) φ
  have h7 : (∫ z, ψ z) = ∫ y, φ y := by
    have h := hQj (fun _ => 1) φ
    simpa using h
  have hk : ContinuousOn (kf γ) (points extW) := (kf_cont γ).mono extW_le
  show restrictField extW (h0 γ p) φ = pullAdd extW tm (fun _ => 0) Y φ + regular extW _ φ
  rw [IGBlueprint.Lib.N4_7.restrictField_apply extW_le, hQ, ← hψ, reg_apply (Mf_fun_cont γ Ψ (w.1, Y)),
    h0_eq γ h1 h2]
  show G p (asTest hWin φ) + regular hWin (kf γ) (asTest hWin φ) = _
  rw [h3, h5, h7, reg_apply (kf_cont γ)]
  have h8 : (∫ z, kf γ z * asTest hWin φ z) = ∫ z, kf γ z * φ z :=
    integral_congr_ae (ae_of_all _ fun z => by
      show kf γ z * asTest hWin φ z = kf γ z * φ z
      rw [IGBlueprint.Lib.N4_7.asTest_apply extW_le])
  rw [h8]
  have i1 := int_mul (radOut_tm_cont w.1) φ
  have i2 : Integrable fun y => cc (G p) * φ y := int_mul (U := extW) (g := fun _ => cc (G p)) continuousOn_const φ
  have i3 := int_mul (U := extW) hk φ
  have i12 : Integrable fun y => radOut w.1 (tm y) * φ y + cc (G p) * φ y := i1.add i2
  simp only [zero_mul, integral_zero, add_zero]
  rw [add_assoc, add_assoc, ← integral_const_mul, ← add_assoc (∫ y, radOut w.1 (tm y) * φ y), ← integral_add i1 i2,
    ← integral_add i12 i3]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  show radOut w.1 (tm y) * φ y + cc (G p) * φ y + kf γ y * φ y
    = (radOut w.1 (tm y) + Cm Ψ (w.1, Y) + kf γ y) * φ y
  rw [hC]
  ring

/-! ## The lengths on the exterior -/

theorem exists_test {U : Window} {g : ℂ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) {K : Set ℂ} (hK : IsCompact K)
    (hs : ∀ z, g z ≠ 0 → z ∈ K) (hKU : K ⊆ points U) : ∃ φ : Test U, ∀ z, φ z = g z := by
  have ht : tsupport g ⊆ K := closure_minimal (fun z hz => hs z hz) hK.isClosed
  exact ⟨⟨g, hg, hK.of_isClosed_subset (isClosed_tsupport _) ht, ht.trans hKU⟩, fun _ => rfl⟩

theorem mollifier_eq (z : ℂ) : radialMollifier z = expNegInvGlue (1 - ‖z‖ ^ 2) := by
  unfold radialMollifier expNegInvGlue
  by_cases h : ‖z‖ < 1
  · have h2 : ¬ 1 - ‖z‖ ^ 2 ≤ 0 := by
      have := norm_nonneg z
      nlinarith
    rw [ite_eq_left h, ite_eq_right h2]
  · have h2 : 1 - ‖z‖ ^ 2 ≤ 0 := by
      have := not_lt.1 h
      nlinarith
    rw [ite_eq_right h, ite_eq_left h2]

theorem edgeBump_smooth : ContDiff ℝ (⊤ : ℕ∞) edgeBump := by
  have h : ContDiff ℝ (⊤ : ℕ∞) radialMollifier := by
    rw [show radialMollifier = fun z => expNegInvGlue (1 - ‖z‖ ^ 2) from funext mollifier_eq]
    exact expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))
  exact (h.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).div_const _

/-- The test of the boundary approximants, at a point of the edge and a small scale. -/
theorem edge_test {x s : ℝ} (hs : Real.exp (-s) < |x - Real.exp 1| - 1) :
    (∃ φ : Test extW, ∀ z, φ z = atScale edgeBump x s z) ∧
      Metric.closedBall ((x : ℂ) + (Real.exp (-s) / 2 : ℝ) * Complex.I) (Real.exp (-s) / 3) ⊆ points extW := by
  set r := Real.exp (-s) with hr
  have hr0 : 0 < r := Real.exp_pos _
  set c : ℂ := (x : ℂ) + (r / 2 : ℝ) * Complex.I with hc
  have hsub : Metric.closedBall c (r / 3) ⊆ points extW := by
    intro z hz
    have hz' : ‖z - c‖ ≤ r / 3 := by simpa [dist_eq_norm] using hz
    have h1 : |(z - c).im| ≤ r / 3 := (Complex.abs_im_le_norm _).trans hz'
    have h2 : (z - c).im = z.im - r / 2 := by
      simp [hc]
    refine ⟨?_, ?_⟩
    · rw [h2] at h1
      have := (abs_le.1 h1).1
      show 0 < z.im
      linarith
    · have h3 : ‖c - (x : ℂ)‖ = r / 2 := by
        rw [show c - (x : ℂ) = ((r / 2 : ℝ) : ℂ) * Complex.I by rw [hc]; ring, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      have h4 : ‖(x : ℂ) - (Real.exp 1 : ℂ)‖ = |x - Real.exp 1| := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have h5 : ‖(x : ℂ) - (Real.exp 1 : ℂ)‖ ≤ ‖z - (Real.exp 1 : ℂ)‖ + ‖z - c‖ + ‖c - (x : ℂ)‖ := by
        have e : (x : ℂ) - (Real.exp 1 : ℂ) = (z - (Real.exp 1 : ℂ)) - (z - c) - (c - (x : ℂ)) := by ring
        rw [e]
        exact (norm_sub_le _ _).trans (by
          have := norm_sub_le (z - (Real.exp 1 : ℂ)) (z - c)
          linarith)
      show 1 < ‖z - (Real.exp 1 : ℂ)‖
      linarith
  refine ⟨?_, hsub⟩
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (atScale edgeBump x s) := by
    unfold atScale
    exact contDiff_const.mul (edgeBump_smooth.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  refine exists_test hsm (isCompact_closedBall c (r / 3)) (fun w hw => ?_) hsub
  have h1 : ‖4 * ((Real.exp s : ℂ) * (w - (x : ℂ)) - Complex.I / 2)‖ < 1 := by
    by_contra h
    apply hw
    have : radialMollifier (4 * ((Real.exp s : ℂ) * (w - (x : ℂ)) - Complex.I / 2)) = 0 := by
      unfold radialMollifier
      rw [ite_eq_right h]
    unfold atScale edgeBump
    rw [this, zero_div, mul_zero]
  have h2 : (Real.exp s : ℂ) * (w - (x : ℂ)) - Complex.I / 2 = (Real.exp s : ℂ) * (w - c) := by
    have h3 : (Real.exp s : ℂ) * (r : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, hr, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
    rw [hc, Complex.ofReal_div, Complex.ofReal_ofNat]
    linear_combination (Complex.I / 2) * h3
  rw [h2, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos s).le,
    show ‖(4 : ℂ)‖ = 4 by norm_num] at h1
  have h4 : Real.exp s * r = 1 := by rw [hr, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h5 : ‖w - c‖ ≤ r / 3 := by
    have h6 : Real.exp s * ‖w - c‖ < 1 / 4 := by linarith
    have h7 := mul_lt_mul_of_pos_left h6 hr0
    rw [← mul_assoc, mul_comm r, h4, one_mul] at h7
    linarith
  simpa [dist_eq_norm] using h5

def Je : Set ℝ := {x | x ≠ 0 ∧ 1 < |x - Real.exp 1|}

theorem Je_open : IsOpen Je :=
  isOpen_ne.inter (isOpen_lt continuous_const (continuous_id.sub continuous_const).abs)

theorem Je_flat : FlatEdge extW Je := by
  refine ⟨Je_open, fun x hx => ⟨|x - Real.exp 1| - 1, by linarith [hx.2], ?_⟩⟩
  ext z
  constructor
  · rintro ⟨hz, hb⟩
    exact ⟨hb, hz.1⟩
  · rintro ⟨hb, hz⟩
    refine ⟨⟨hz, ?_⟩, hb⟩
    have h1 : ‖z - (x : ℂ)‖ < |x - Real.exp 1| - 1 := by simpa [dist_eq_norm] using hb
    have h4 : ‖(x : ℂ) - (Real.exp 1 : ℂ)‖ = |x - Real.exp 1| := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have h5 : ‖(x : ℂ) - (Real.exp 1 : ℂ)‖ ≤ ‖z - (Real.exp 1 : ℂ)‖ + ‖z - (x : ℂ)‖ := by
      have := norm_sub_le (z - (Real.exp 1 : ℂ)) (z - (x : ℂ))
      rwa [show z - (Real.exp 1 : ℂ) - (z - (x : ℂ)) = (x : ℂ) - (Real.exp 1 : ℂ) by ring] at this
    show 1 < ‖z - (Real.exp 1 : ℂ)‖
    linarith

theorem len_ext (γ : ℝ) {h : HField} (hg : Good γ h) :
    edgeLen γ Je (restrictField extW h) = (qLen γ h).restrict Je := by
  have hex : ∃ ν, QuantumZipper.IsVagueLimitOnR {0}ᶜ (lenSeq γ h) ν := by
    by_contra hne
    have h0' : qLen γ h = 0 := by
      unfold qLen qLenOn
      rw [dite_eq_right hne]
    have := hg.2.2.2.2.1 1 2 one_lt_two
    rw [h0'] at this
    exact lt_irrefl _ this
  have hν : QuantumZipper.IsVagueLimitOnR {0}ᶜ (lenSeq γ h) (qLen γ h) := by
    have he : qLen γ h = hex.choose := by
      unfold qLen qLenOn
      rw [dite_eq_left hex]
    rw [he]
    exact hex.choose_spec
  have hJ0 : Je ⊆ {0}ᶜ := fun x hx => hx.1
  have hlim : QuantumZipper.IsVagueLimitOnR Je (edgeSeq γ (restrictField extW h)) ((qLen γ h).restrict Je) := by
    refine ⟨?_, fun K hK hKJ => ?_, fun f hf hfc hfs => ?_⟩
    · rw [Measure.restrict_apply Je_open.measurableSet.compl, compl_inter_self, measure_empty]
    · exact lt_of_le_of_lt (Measure.restrict_apply_le _ _) (hν.2.1 K hK (hKJ.trans hJ0))
    have h1 := hν.2.2 f hf hfc (hfs.trans hJ0)
    have h2 : ∫ t, f t ∂(qLen γ h).restrict Je = ∫ t, f t ∂qLen γ h :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
        image_eq_zero_of_notMem_tsupport fun hh => hx (hfs hh)
    rw [h2]
    refine h1.congr' ?_
    set K := tsupport f with hK
    have hKc : IsCompact K := hfc
    obtain ⟨δ, hδ, hδK⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, 1 + δ ≤ |x - Real.exp 1| := by
      rcases K.eq_empty_or_nonempty with he | hne
      · exact ⟨1, one_pos, fun x hx => by simp [he] at hx⟩
      · obtain ⟨x0', hx0, hmin⟩ := hKc.exists_isMinOn hne
          (Continuous.continuousOn (by fun_prop : Continuous fun x : ℝ => |x - Real.exp 1|))
        refine ⟨|x0' - Real.exp 1| - 1, by linarith [(hfs hx0).2], fun x hx => ?_⟩
        have := hmin hx
        simp only [mem_setOf_eq] at this
        linarith
    have hev : ∀ᶠ k : ℕ in atTop, Real.exp (-((2 ^ k : ℕ) : ℝ)) < δ := by
      have ht : Tendsto (fun k : ℕ => Real.exp (-((2 ^ k : ℕ) : ℝ))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))
      exact ht.eventually_lt_const hδ
    filter_upwards [hev] with k hk
    set n : ℕ := 2 ^ k with hn
    have hres : (edgeApp γ (restrictField extW h) n).restrict K = (lenApp γ h n).restrict K := by
      unfold edgeApp lenApp
      rw [restrict_withDensity hKc.isClosed.measurableSet, restrict_withDensity hKc.isClosed.measurableSet]
      refine withDensity_congr_ae ((ae_restrict_mem hKc.isClosed.measurableSet).mono fun x hx => ?_)
      refine congrArg (fun t => ENNReal.ofReal ((n : ℝ)⁻¹ * t)) ?_
      refine intervalIntegral.integral_congr fun s hs => ?_
      have hn2 : (n : ℝ) ≤ 2 * n := by
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
        linarith
      rw [uIcc_of_le hn2] at hs
      have hsx : Real.exp (-s) < |x - Real.exp 1| - 1 := by
        have h3 : Real.exp (-s) ≤ Real.exp (-(n : ℝ)) := Real.exp_le_exp.2 (neg_le_neg hs.1)
        linarith [hδK x hx]
      obtain ⟨⟨φ, hφ⟩, hb⟩ := edge_test hsx
      show edgeDens γ (restrictField extW h) s x = lenDens γ h s x
      unfold edgeDens lenDens
      rw [ite_eq_left hb, IGBlueprint.Lib.N4_7.restrictField_apply extW_le]
      have e1 : asTest extW (atScale edgeBump x s) = φ := by
        ext z
        rw [hφ]
        exact Classical.epsilon_spec (p := fun ψ : Test extW => ∀ z, ψ z = atScale edgeBump x s z) ⟨φ, hφ⟩ z
      have e2 : asTest hWin (φ : ℂ → ℝ) = asTest hWin (atScale edgeBump x s) := by
        rw [show (φ : ℂ → ℝ) = atScale edgeBump x s from funext hφ]
      rw [e1, e2]
    have hz : ∀ μ : Measure ℝ, ∫ t, f t ∂μ = ∫ t, f t ∂μ.restrict K := fun μ =>
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => image_eq_zero_of_notMem_tsupport hx).symm
    show ∫ t, f t ∂lenApp γ h n = ∫ t, f t ∂edgeApp γ (restrictField extW h) n
    rw [hz (lenApp γ h n), hz (edgeApp γ (restrictField extW h) n), hres]
  have hex2 : ∃ ν, QuantumZipper.IsVagueLimitOnR Je (edgeSeq γ (restrictField extW h)) ν := ⟨_, hlim⟩
  unfold edgeLen
  rw [dite_eq_left hex2]
  exact QuantumZipper.LocalRule.isVagueLimitOnR_unique Je_open hex2.choose_spec hlim

def Oy : Set ℝ := {x | 0 < x ∧ 1 < |x - Real.exp 1|}

theorem x0_eq (γ : ℝ) {p : TwoSided × HField} (hg : Good γ (h0 γ p)) :
    x0 γ p = (edgeLen γ Je (restrictField extW (h0 γ p)) (Iio 0)).toReal := by
  have hs : Iio (0 : ℝ) ⊆ Je := by
    intro x hx
    have hx' : x < 0 := hx
    have he := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    refine ⟨hx'.ne, ?_⟩
    rw [abs_of_neg (by linarith [Real.exp_pos 1])]
    linarith
  unfold x0
  rw [len_ext γ hg, Measure.restrict_eq_self _ hs]

theorem yOut_eq (γ : ℝ) {p : TwoSided × HField} (hg : Good γ (h0 γ p)) :
    yOut γ p = edgeLen γ Je (restrictField extW (h0 γ p)) Oy := by
  have hs : Oy ⊆ Je := fun x hx => ⟨hx.1.ne', hx.2⟩
  rw [len_ext γ hg, Measure.restrict_eq_self _ hs]
  unfold yOut
  refine le_antisymm ?_ (measure_mono fun x hx => ⟨hx.1, hx.2.le⟩)
  have h1 : {x : ℝ | 0 < x ∧ 1 ≤ |x - Real.exp 1|} ⊆ Oy ∪ ({Real.exp 1 - 1} ∪ {Real.exp 1 + 1}) := by
    intro x hx
    rcases hx.2.lt_or_eq with h | h
    · exact Or.inl ⟨hx.1, h⟩
    · right
      rcases abs_cases (x - Real.exp 1) with ⟨ha, -⟩ | ⟨ha, -⟩
      · right
        show x = Real.exp 1 + 1
        linarith
      · left
        show x = Real.exp 1 - 1
        linarith
  refine (measure_mono h1).trans ((measure_union_le _ _).trans ?_)
  have h2 : qLen γ (h0 γ p) ({Real.exp 1 - 1} ∪ {Real.exp 1 + 1}) = 0 :=
    measure_union_null (hg.2.2.1 _) (hg.2.2.1 _)
  rw [h2, add_zero]

end MoT.Pf.S24_N14
