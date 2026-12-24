import MoT.SrfMeas
import MoT.Anc_3_text2
import IGBlueprint.Lib.N27_1TotalField
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N4_7
import IGBlueprint.Lib.N25_2FieldBasics

/-!
# 24.N14, the field near the tag: words and the deterministic identities

`h₀ = G + regular k`, `G` the pinned free field, `k` explicit. Seen from the tag `e = e^1`, inside the half disk this is
the lateral field, plus the radial motion, plus `-γ log ‖z‖ + eps`, plus a constant; outside the half disk around `e` it is
a function of the outer radial motion and the lateral field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped NNReal ENNReal Real Classical BoundedContinuousFunction

namespace MoT.Pf.S24_N14

/-! ## Words of the statement -/

def insert (γ v : ℝ) (z : ℂ) : ℝ :=
  γ / 2 * (-(2 * Real.log ‖z - (Real.exp v : ℂ)‖) + 2 * Real.log (max ‖z‖ 1) + 2 * v)

def rooted (γ a v u : ℝ) (p : TwoSided × HField) : HField :=
  radField γ (fun x => twoBM 2 p.1 x - a * |x| + u) p.2 + regular hWin (insert γ v)

def b (γ : ℝ) : ℝ := γ / 2
def c (γ : ℝ) : ℝ := γ - 2 / γ
def d (γ : ℝ) : ℝ := 2 / γ - γ / 2

def h0 (γ : ℝ) (p : TwoSided × HField) : HField := rooted γ (c γ) 1 0 p

def x0 (γ : ℝ) (p : TwoSided × HField) : ℝ := (qLen γ (h0 γ p) (Iio 0)).toReal

def yOut (γ : ℝ) (p : TwoSided × HField) : ℝ≥0∞ := qLen γ (h0 γ p) {x : ℝ | 0 < x ∧ 1 ≤ |x - Real.exp 1|}

def atTag (γ : ℝ) (p : TwoSided × HField) : HField := chg γ hWin (fun z => z + (Real.exp 1 : ℂ)) (h0 γ p)

def halfDisk : Window := ⟨{z : ℂ | 0 < z.im ∧ ‖z‖ < 1},
  (isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt continuous_norm continuous_const)⟩

def eps (γ : ℝ) (z : ℂ) : ℝ := -(b γ) * Real.log ‖1 + z / (Real.exp 1 : ℂ)‖

/-! ## Words of 3.F3 and 3.F1 -/

def pinned : Measure HField := gaussField hWin (S03F1.pinKer S03F1.kerH S03F1.semi)

def radial (w : HalfPath × HalfPath) (z : ℂ) : ℝ :=
  √2 * if 0 ≤ Real.log ‖z‖ then w.1 (Real.log ‖z‖).toNNReal else w.2 (-Real.log ‖z‖).toNNReal

def extWin : Window := ⟨{z | 0 < z.im ∧ 1 < ‖z‖},
  (isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt continuous_const continuous_norm)⟩

/-- The pinned field seen from `e`, with the new pin. -/
def shifted (cc : HField → ℝ) (h : HField) : HField :=
  S03F1.comp hWin (fun z => z + Real.exp 1) h + regular hWin (fun _ => -cc h)

/-- **3.F3**, as a hypothesis. -/
def H_split : Prop :=
  ∃ Φ : HField → (HalfPath × HalfPath) × HField, Measurable Φ ∧
    pinned.map Φ = (wiener.prod wiener).prod (gaussField hWin latH) ∧
    ∀ᵐ h ∂pinned, h = (Φ h).2 + regular hWin (radial (Φ h).1)

/-- **3.F1**, as a hypothesis. -/
def H_trans : Prop :=
  ∃ (cc : HField → ℝ) (Ψ : Fld extWin → ℝ) (v : ℝ≥0), Measurable cc ∧ Measurable Ψ ∧
    AEMeasurable (shifted cc) pinned ∧ pinned.map (shifted cc) = pinned ∧ pinned.map cc = gaussianReal 0 v ∧
    ∀ᵐ h ∂pinned, cc h = Ψ (restrictField extWin (shifted cc h))

/-! ## The radial motion -/

/-- The pinned field built from the sample. -/
def G (p : TwoSided × HField) : HField := p.2 + regular hWin fun z => twoBM 2 p.1 (Real.log ‖z‖)

/-- `h₀ - G`. -/
def kf (γ : ℝ) (z : ℂ) : ℝ := -(c γ) * |Real.log ‖z‖| - Q γ * Real.log ‖z‖ + insert γ 1 z

theorem mem_hWin {z : ℂ} : z ∈ points hWin ↔ 0 < z.im := Iff.rfl

theorem ne_zero_of_hWin {z : ℂ} (hz : z ∈ points hWin) : z ≠ 0 := by
  rintro rfl
  exact lt_irrefl (0 : ℝ) (mem_hWin.1 hz)

theorem ne_real_of_hWin {z : ℂ} (hz : z ∈ points hWin) (r : ℝ) : z ≠ (r : ℂ) := by
  intro h
  have := mem_hWin.1 hz
  rw [h, Complex.ofReal_im] at this
  exact lt_irrefl _ this

theorem loc_of_cont {U : Window} {g : ℂ → ℝ} (hg : ContinuousOn g (points U)) :
    LocallyIntegrableOn g (points U) := hg.locallyIntegrableOn U.isOpen.measurableSet

theorem reg_apply {U : Window} {g : ℂ → ℝ} (hg : ContinuousOn g (points U)) (φ : Test U) :
    regular U g φ = ∫ z, g z * φ z :=
  IGBlueprint.Lib.N25_2.regular_apply (loc_of_cont hg) φ

theorem int_mul {U : Window} {g : ℂ → ℝ} (hg : ContinuousOn g (points U)) (φ : Test U) :
    Integrable fun z => g z * φ z :=
  IGBlueprint.Lib.N4_6FieldCompose.integrable_mul_test hg φ

theorem log_norm_cont {U : Set ℂ} (h : ∀ z ∈ U, z ≠ 0) : ContinuousOn (fun z : ℂ => Real.log ‖z‖) U :=
  continuous_norm.continuousOn.log fun z hz => norm_ne_zero_iff.2 (h z hz)

theorem twoBM_cont {β : TwoSided} (h1 : β.1 0 = 0) (h2 : β.2.1 0 0 = 0) : Continuous (twoBM 2 β) := by
  have he : twoBM 2 β = fun x => √2 * (β.1 x.toNNReal + β.2.1 0 (-x).toNNReal) := by
    funext x
    unfold twoBM
    split_ifs with hx
    · rw [Real.toNNReal_of_nonpos (by linarith : -x ≤ 0), h2, add_zero]
    · rw [Real.toNNReal_of_nonpos (le_of_lt (not_le.1 hx)), h1, zero_add]
  rw [he]
  exact continuous_const.mul ((β.1.continuous.comp continuous_real_toNNReal).add
    ((β.2.1 0).continuous.comp (continuous_real_toNNReal.comp continuous_neg)))

theorem radial_cont {w : HalfPath × HalfPath} (h1 : w.1 0 = 0) (h2 : w.2 0 = 0) {U : Set ℂ} (hU : ∀ z ∈ U, z ≠ 0) :
    ContinuousOn (radial w) U := by
  have he : radial w = fun z => √2 * (w.1 (Real.log ‖z‖).toNNReal + w.2 (-Real.log ‖z‖).toNNReal) := by
    funext z
    unfold radial
    split_ifs with hx
    · rw [Real.toNNReal_of_nonpos (by linarith : -Real.log ‖z‖ ≤ 0), h2, add_zero]
    · rw [Real.toNNReal_of_nonpos (le_of_lt (not_le.1 hx)), h1, zero_add]
  rw [he]
  have hl := log_norm_cont hU
  exact continuousOn_const.mul (((w.1.continuous.comp continuous_real_toNNReal).comp_continuousOn hl).add
    ((w.2.continuous.comp continuous_real_toNNReal).comp_continuousOn hl.neg))

theorem insert_cont (γ : ℝ) : ContinuousOn (insert γ 1) (points hWin) := by
  have h1 : ContinuousOn (fun z : ℂ => Real.log ‖z - (Real.exp 1 : ℂ)‖) (points hWin) :=
    (continuous_norm.comp (continuous_id.sub continuous_const)).continuousOn.log fun z hz =>
      norm_ne_zero_iff.2 (sub_ne_zero.2 (ne_real_of_hWin hz _))
  have h2 : Continuous fun z : ℂ => Real.log (max ‖z‖ 1) :=
    (continuous_norm.max continuous_const).log fun z => (lt_of_lt_of_le one_pos (le_max_right _ _)).ne'
  exact continuousOn_const.mul (((continuousOn_const.mul h1).neg.add
    (continuousOn_const.mul h2.continuousOn)).add continuousOn_const)

theorem kf_cont (γ : ℝ) : ContinuousOn (kf γ) (points hWin) := by
  have hl := log_norm_cont (U := points hWin) fun _ hz => ne_zero_of_hWin hz
  exact ((continuousOn_const.mul hl.abs).sub (continuousOn_const.mul hl)).add (insert_cont γ)

theorem twoBM_log_cont {β : TwoSided} (h1 : β.1 0 = 0) (h2 : β.2.1 0 0 = 0) :
    ContinuousOn (fun z : ℂ => twoBM 2 β (Real.log ‖z‖)) (points hWin) :=
  (twoBM_cont h1 h2).comp_continuousOn (log_norm_cont fun _ hz => ne_zero_of_hWin hz)

theorem h0_eq (γ : ℝ) {p : TwoSided × HField} (h1 : p.1.1 0 = 0) (h2 : p.1.2.1 0 0 = 0) :
    h0 γ p = G p + regular hWin (kf γ) := by
  refine IGBlueprint.Lib.N25_2.fld_ext fun φ => ?_
  have hl := log_norm_cont (U := points hWin) fun _ hz => ne_zero_of_hWin hz
  have hB := twoBM_log_cont h1 h2
  have hf : ContinuousOn (fun z : ℂ => twoBM 2 p.1 (Real.log ‖z‖) - c γ * |Real.log ‖z‖| + 0 - Q γ * Real.log ‖z‖)
      (points hWin) :=
    ((hB.sub (continuousOn_const.mul hl.abs)).add continuousOn_const).sub (continuousOn_const.mul hl)
  show p.2 φ + regular hWin (fun z => twoBM 2 p.1 (Real.log ‖z‖) - c γ * |Real.log ‖z‖| + 0 - Q γ * Real.log ‖z‖) φ
      + regular hWin (insert γ 1) φ
    = p.2 φ + regular hWin (fun z => twoBM 2 p.1 (Real.log ‖z‖)) φ + regular hWin (kf γ) φ
  rw [reg_apply hf, reg_apply (insert_cont γ), reg_apply hB, reg_apply (kf_cont γ), add_assoc, add_assoc,
    ← integral_add (int_mul hf φ) (int_mul (insert_cont γ) φ),
    ← integral_add (int_mul hB φ) (int_mul (kf_cont γ) φ)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  show (twoBM 2 p.1 (Real.log ‖z‖) - c γ * |Real.log ‖z‖| + 0 - Q γ * Real.log ‖z‖) * φ z + insert γ 1 z * φ z
    = twoBM 2 p.1 (Real.log ‖z‖) * φ z + kf γ z * φ z
  unfold kf
  ring

/-! ## The translation -/

/-- `z ↦ z + e`. -/
def te (z : ℂ) : ℂ := z + (Real.exp 1 : ℂ)

theorem te_diff (V : Set ℂ) : DifferentiableOn ℂ te V :=
  (differentiable_id.add_const _).differentiableOn

theorem te_inj (V : Set ℂ) : InjOn te V := fun _ _ _ _ h => add_right_cancel h

theorem te_maps : MapsTo te (points hWin) (points hWin) := by
  intro z hz
  have h := mem_hWin.1 hz
  show 0 < (z + (Real.exp 1 : ℂ)).im
  rwa [Complex.add_im, Complex.ofReal_im, add_zero]

theorem te_deriv (z : ℂ) : deriv te z = 1 := by
  show deriv (fun w : ℂ => w + (Real.exp 1 : ℂ)) z = 1
  simp

theorem corr_te (γ : ℝ) : corr γ te = fun _ => 0 := by
  funext z
  unfold corr
  rw [te_deriv, norm_one, Real.log_one, mul_zero]

/-- The additive term of a pullback by the translation splits off. -/
theorem pull_split {g : ℂ → ℝ} (hg : ContinuousOn g (points hWin)) (h : HField) :
    pullAdd hWin te g h = pullAdd hWin te (fun _ => 0) h + regular hWin g := by
  obtain ⟨P, hPs, hP, -, hPv⟩ := IGBlueprint.Lib.N4_6FieldCompose.pullAdd_rule (U := hWin) (V := hWin)
    (te_diff _) (te_inj _) te_maps hg
  obtain ⟨P0, hP0s, hP0, -, hP0v⟩ := IGBlueprint.Lib.N4_6FieldCompose.pullAdd_rule (U := hWin) (V := hWin)
    (b := fun _ => 0) (te_diff _) (te_inj _) te_maps continuousOn_const
  refine IGBlueprint.Lib.N25_2.fld_ext fun φ => ?_
  have he : P φ = P0 φ := by
    ext y
    by_cases hy : y ∈ te '' points hWin
    · obtain ⟨z, hz, rfl⟩ := hy
      have h1 := hPv φ z hz
      have h2 := hP0v φ z hz
      rw [te_deriv, norm_one, one_pow, mul_one] at h1 h2
      rw [h1, h2]
    · rw [image_eq_zero_of_notMem_tsupport fun h => hy (hPs φ h),
        image_eq_zero_of_notMem_tsupport fun h => hy (hP0s φ h)]
  show pullAdd hWin te g h φ = pullAdd hWin te (fun _ => 0) h φ + regular hWin g φ
  rw [hP, hP0, he, reg_apply hg]
  simp

theorem shifted_eq (cc : HField → ℝ) (h : HField) :
    shifted cc h = pullAdd hWin te (fun _ => 0) h + regular hWin (fun _ => -cc h) := rfl

theorem atTag_eq (γ : ℝ) {p : TwoSided × HField} (h1 : p.1.1 0 = 0) (h2 : p.1.2.1 0 0 = 0) :
    atTag γ p = pullAdd hWin te (fun _ => 0) (G p) + regular hWin (fun z => kf γ (te z)) := by
  have hk : ContinuousOn (fun z => kf γ (te z)) (points hWin) :=
    (kf_cont γ).comp (te_diff _).continuousOn te_maps
  have hb : ContinuousOn (corr γ te) (points hWin) := by
    rw [corr_te]
    exact continuousOn_const
  show pullAdd hWin te (corr γ te) (h0 γ p) = _
  rw [h0_eq γ h1 h2, IGBlueprint.Lib.N27_1.TotalField.pullAdd_add_regular (U := hWin) (V := hWin) (te_diff _)
    (te_inj _) te_maps hb hk (loc_of_cont (kf_cont γ)), corr_te]
  simp only [zero_add]
  exact pull_split hk (G p)

/-! ## Inside the half disk -/

theorem halfDisk_le : halfDisk ≤ hWin := fun _ hz => hz.1

theorem inside_point (γ : ℝ) (hγ : γ ≠ 0) {w : HalfPath × HalfPath} (cc : ℝ) {z : ℂ} (hz : z ∈ points halfDisk) :
    radial w z + cc + kf γ (te z)
      = (b γ + cc) + √2 * w.2 (-Real.log ‖z‖).toNNReal - γ * Real.log ‖z‖ + eps γ z := by
  obtain ⟨him, hz1⟩ : 0 < z.im ∧ ‖z‖ < 1 := hz
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 (ne_zero_of_hWin (mem_hWin.2 him))
  have hlog : Real.log ‖z‖ < 0 := Real.log_neg hz0 hz1
  have he : 2 < Real.exp 1 := by
    have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    linarith
  have hw : 1 < ‖te z‖ := by
    have h1 : ‖(Real.exp 1 : ℂ)‖ ≤ ‖te z‖ + ‖z‖ := by
      have h2 := norm_sub_le (te z) z
      rwa [show te z - z = (Real.exp 1 : ℂ) by unfold te; ring] at h2
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos 1).le] at h1
    linarith
  have hL : 0 < Real.log ‖te z‖ := Real.log_pos hw
  have h1 : radial w z = √2 * w.2 (-Real.log ‖z‖).toNNReal := by
    unfold radial
    rw [ite_eq_right (not_le.2 hlog)]
  have h2 : insert γ 1 (te z) = γ / 2 * (-(2 * Real.log ‖z‖) + 2 * Real.log ‖te z‖ + 2) := by
    unfold insert
    rw [show te z - (Real.exp 1 : ℂ) = z by unfold te; ring, max_eq_left hw.le, mul_one]
  have h3 : eps γ z = -(b γ) * (Real.log ‖te z‖ - 1) := by
    unfold eps
    have h4 : 1 + z / (Real.exp 1 : ℂ) = te z / (Real.exp 1 : ℂ) := by
      have : (Real.exp 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos 1).ne'
      unfold te
      field_simp
      ring
    rw [h4, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos 1).le,
      Real.log_div (lt_trans one_pos hw).ne' (Real.exp_pos 1).ne', Real.log_exp]
  rw [h1, h3]
  unfold kf
  rw [h2, abs_of_pos hL]
  unfold b c Q QuantumZipper.Qc
  field_simp
  ring

/-- **(a), the identity.** -/
theorem inside (γ : ℝ) (hγ : γ ≠ 0) {p : TwoSided × HField} (h1 : p.1.1 0 = 0) (h2 : p.1.2.1 0 0 = 0)
    {cc : HField → ℝ} {w : HalfPath × HalfPath} {Y : HField} (hw1 : w.1 0 = 0) (hw2 : w.2 0 = 0)
    (hs : shifted cc (G p) = Y + regular hWin (radial w)) :
    restrictField halfDisk (atTag γ p) = restrictField halfDisk Y +
      regular halfDisk fun z => (b γ + cc (G p)) + √2 * w.2 (-Real.log ‖z‖).toNNReal - γ * Real.log ‖z‖ + eps γ z := by
  have hz0 : ∀ z ∈ points halfDisk, z ≠ 0 := fun z hz => ne_zero_of_hWin (halfDisk_le hz)
  have hk : ContinuousOn (fun z => kf γ (te z)) (points hWin) :=
    (kf_cont γ).comp (te_diff _).continuousOn te_maps
  have hr : ContinuousOn (radial w) (points hWin) := radial_cont hw1 hw2 fun _ hz => ne_zero_of_hWin hz
  have he : ContinuousOn (eps γ) (points halfDisk) := by
    refine continuousOn_const.mul (ContinuousOn.log (by fun_prop) fun z hz => norm_ne_zero_iff.2 fun h => ?_)
    have h4 : z / (Real.exp 1 : ℂ) = -1 := by linear_combination h
    have h5 := congrArg norm h4
    rw [norm_div, norm_neg, norm_one, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos 1).le,
      div_eq_one_iff_eq (Real.exp_pos 1).ne'] at h5
    have h6 := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    linarith [hz.2]
  have hg : ContinuousOn (fun z => (b γ + cc (G p)) + √2 * w.2 (-Real.log ‖z‖).toNNReal - γ * Real.log ‖z‖ + eps γ z)
      (points halfDisk) := by
    have hl := log_norm_cont (U := points halfDisk) hz0
    exact ((continuousOn_const.add (continuousOn_const.mul
      ((w.2.continuous.comp continuous_real_toNNReal).comp_continuousOn hl.neg))).sub
      (continuousOn_const.mul hl)).add he
  refine IGBlueprint.Lib.N25_2.fld_ext fun φ => ?_
  set ψ : HTest := asTest hWin φ with hψ
  have hψv : ∀ z, ψ z = φ z := fun z => IGBlueprint.Lib.N4_7.asTest_apply halfDisk_le φ z
  show restrictField halfDisk (atTag γ p) φ = restrictField halfDisk Y φ + regular halfDisk _ φ
  rw [IGBlueprint.Lib.N4_7.restrictField_apply halfDisk_le, IGBlueprint.Lib.N4_7.restrictField_apply halfDisk_le,
    reg_apply hg, ← hψ, atTag_eq γ h1 h2]
  have h3 : pullAdd hWin te (fun _ => 0) (G p) ψ
      = Y ψ + (∫ z, radial w z * ψ z) + cc (G p) * ∫ z, ψ z := by
    have h4 := congrArg (fun T : HField => T ψ) hs
    change pullAdd hWin te (fun _ => 0) (G p) ψ + regular hWin (fun _ => -cc (G p)) ψ
      = Y ψ + regular hWin (radial w) ψ at h4
    rw [reg_apply continuousOn_const, reg_apply hr, integral_const_mul] at h4
    linear_combination h4
  show pullAdd hWin te (fun _ => 0) (G p) ψ + regular hWin (fun z => kf γ (te z)) ψ = _
  have i1 := int_mul hr ψ
  have i2 : Integrable fun z => cc (G p) * ψ z := by
    exact int_mul (U := hWin) (g := fun _ => cc (G p)) continuousOn_const ψ
  have i3 := int_mul hk ψ
  have i12 : Integrable fun z => radial w z * ψ z + cc (G p) * ψ z := i1.add i2
  rw [h3, reg_apply hk, add_assoc, add_assoc, ← integral_const_mul, ← add_assoc (∫ z, radial w z * ψ z),
    ← integral_add i1 i2, ← integral_add i12 i3]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  show radial w z * ψ z + cc (G p) * ψ z + kf γ (te z) * ψ z = _ * φ z
  rw [hψv]
  by_cases hz : z ∈ points halfDisk
  · rw [← inside_point γ hγ (w := w) (cc (G p)) hz]
    ring
  · have : φ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (φ.tsupport_subset h)
    simp [this]

end MoT.Pf.S24_N14
