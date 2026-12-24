import MoT.SrfGroup
import MoT.SrfMeas
import MoT.Anc_3_1
import MoT.Anc_3_text2
import IGBlueprint.Lib.N25_2FieldBasics
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N4_6FieldRandom

/-! # 24.N8, words and first facts: dilations of fields on `ℍ`, Borel maps, the length kernel -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S24_N8

/-! ## The words of the statement -/

/-- The insertion `-γ log|z - e^v|` minus its semicircle average around `0`. -/
def insert (γ v : ℝ) (z : ℂ) : ℝ :=
  γ / 2 * (-(2 * Real.log ‖z - (Real.exp v : ℂ)‖) + 2 * Real.log (max ‖z‖ 1) + 2 * v)

/-- The rooted field. -/
def rooted (γ a v u : ℝ) (p : TwoSided × HField) : HField :=
  radField γ (fun x => twoBM 2 p.1 x - a * |x| + u) p.2 + regular hWin (insert γ v)

/-- The field seen from the scale `t`. -/
def seen (γ t : ℝ) (h : HField) : HField := chg γ hWin (fun z => (t : ℂ) * z) h

/-- The almost sure properties. -/
def Good (γ : ℝ) (h : HField) : Prop :=
  (∀ s : Side, bankTotal γ h s < ⊤) ∧ qArea γ h univ < ⊤ ∧ (∀ t : ℝ, qLen γ h {t} = 0) ∧ (∀ z : ℂ, qArea γ h {z} = 0) ∧
    (∀ p q : ℝ, p < q → 0 < qLen γ h (Ioo p q)) ∧
    ∀ V : Set ℂ, IsOpen V → V.Nonempty → V ⊆ {z | 0 < z.im} → 0 < qArea γ h V

/-! ## Functions on the half-plane as fields -/

theorem ne_zero_of_mem {z : ℂ} (hz : z ∈ points hWin) : z ≠ 0 := by
  rintro rfl
  exact lt_irrefl (0 : ℝ) hz

theorem cont_logNorm : ContinuousOn (fun z : ℂ => Real.log ‖z‖) (points hWin) :=
  continuous_norm.continuousOn.log fun _ hz => norm_ne_zero_iff.2 (ne_zero_of_mem hz)

theorem cont_comp_logNorm {X : ℝ → ℝ} (hX : Continuous X) :
    ContinuousOn (fun z : ℂ => X (Real.log ‖z‖)) (points hWin) := hX.comp_continuousOn cont_logNorm

theorem int_mul {w : ℂ → ℝ} (hw : ContinuousOn w (points hWin)) (φ : HTest) : Integrable fun z => w z * φ z := by
  have h1 : IntegrableOn (fun z => w z * φ z) (tsupport (φ : ℂ → ℝ)) :=
    ((hw.mono φ.tsupport_subset).mul φ.continuous.continuousOn).integrableOn_compact φ.hasCompactSupport
  refine (integrableOn_iff_integrable_of_support_subset ?_).1 h1
  exact (Function.support_mul_subset_right _ _).trans (subset_tsupport _)

theorem reg_apply {w : ℂ → ℝ} (hw : ContinuousOn w (points hWin)) (φ : HTest) :
    regular hWin w φ = ∫ z, w z * φ z :=
  Lib.N25_2.regular_apply (hw.locallyIntegrableOn hWin.isOpen.measurableSet) φ

theorem fld_ext {h k : HField} (H : ∀ φ : HTest, h φ = k φ) : h = k := DFunLike.ext _ _ H

theorem regular_add {w w' : ℂ → ℝ} (hw : ContinuousOn w (points hWin)) (hw' : ContinuousOn w' (points hWin)) :
    regular hWin (fun z => w z + w' z) = regular hWin w + regular hWin w' := by
  refine fld_ext fun φ => ?_
  show _ = regular hWin w φ + regular hWin w' φ
  rw [reg_apply (hw.fun_add hw'), reg_apply hw, reg_apply hw', ← integral_add (int_mul hw φ) (int_mul hw' φ)]
  simp only [add_mul]

theorem regular_congr {w w' : ℂ → ℝ} (h : EqOn w w' (points hWin)) : regular hWin w = regular hWin w' := by
  have e : ∀ φ : HTest, ∫ z, w z * φ z = ∫ z, w' z * φ z := by
    intro φ
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ points hWin
    · simp only [h hz]
    · have : φ z = 0 := image_eq_zero_of_notMem_tsupport fun hc => hz (φ.tsupport_subset hc)
      simp [this]
  unfold regular
  simp_rw [e]

/-! ## Dilations -/

theorem conf_dil {t : ℝ} (ht : 0 < t) : Conf (fun z => (t : ℂ) * z) hWin hWin := conf_mul_half ht

theorem image_dil {t : ℝ} (ht : 0 < t) : (fun z => (t : ℂ) * z) '' points hWin = points hWin := by
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
  refine Subset.antisymm (image_subset_iff.2 (conf_dil ht).maps) fun y hy => ⟨y / t, ?_, mul_div_cancel₀ y ht'⟩
  show 0 < (y / (t : ℂ)).im
  rw [Complex.div_ofReal_im]
  exact div_pos hy ht

/-- The action of a dilation on tests. -/
theorem pull_dil {t : ℝ} (ht : 0 < t) : ∃ P : HTest → HTest,
    (∀ b : ℂ → ℝ, ContinuousOn b (points hWin) → ∀ (h : HField) (φ : HTest),
      pullAdd hWin (fun z => (t : ℂ) * z) b h φ = h (P φ) + ∫ z, b z * φ z) ∧
    (∀ (a : ℂ → ℝ) (φ : HTest), ∫ y, a y * P φ y = ∫ z, a ((t : ℂ) * z) * φ z) ∧
    ∀ (φ : HTest) (y : ℂ), P φ y = φ (y / t) / t ^ 2 := by
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
  have hc := conf_dil ht
  have hval : ∀ (P : HTest → HTest), (∀ φ, tsupport (P φ : ℂ → ℝ) ⊆ (fun z => (t : ℂ) * z) '' points hWin) →
      (∀ φ : HTest, ∀ z ∈ points hWin, P φ ((t : ℂ) * z) * ‖deriv (fun z => (t : ℂ) * z) z‖ ^ 2 = φ z) →
      ∀ (φ : HTest) (y : ℂ), P φ y = φ (y / t) / t ^ 2 := by
    intro P h1 h2 φ y
    by_cases hy : y ∈ points hWin
    · rw [← image_dil ht] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      have := h2 φ z hz
      have hd : deriv (fun z => (t : ℂ) * z) z = t := by
        rw [deriv_const_mul _ differentiableAt_fun_id, deriv_id'', mul_one]
      rw [hd, Complex.norm_real, Real.norm_eq_abs, sq_abs] at this
      show P φ ((t : ℂ) * z) = _
      rw [mul_div_cancel_left₀ z ht', eq_div_iff (pow_ne_zero 2 ht.ne')]
      exact this
    · have h3 : P φ y = 0 := image_eq_zero_of_notMem_tsupport fun hc' => hy (by rw [← image_dil ht]; exact h1 φ hc')
      have h4 : y / (t : ℂ) ∉ points hWin := by
        intro hc'
        refine hy ?_
        have := (conf_dil ht).maps hc'
        simpa only [mul_div_cancel₀ y ht'] using this
      have h5 : φ (y / t) = 0 := image_eq_zero_of_notMem_tsupport fun hc' => h4 (φ.tsupport_subset hc')
      rw [h3, h5, zero_div]
  obtain ⟨P, p1, p2, p3, p4⟩ := Lib.N4_6FieldCompose.pullAdd_rule (U := hWin) (V := hWin)
    (b := fun _ => 0) hc.diff hc.inj hc.maps continuousOn_const
  have e := hval P p1 p4
  refine ⟨P, fun b hb h φ => ?_, p3, e⟩
  obtain ⟨P', q1, q2, q3, q4⟩ := Lib.N4_6FieldCompose.pullAdd_rule (U := hWin) (V := hWin)
    (b := b) hc.diff hc.inj hc.maps hb
  have : P' φ = P φ := DFunLike.ext _ _ fun y => by rw [hval P' q1 q4, e]
  rw [q2, this]

/-- The test function moved by the dilation. -/
def dil (t : ℝ) (φ : HTest) : HTest := if ht : 0 < t then (pull_dil ht).choose φ else φ

theorem dil_val {t : ℝ} (ht : 0 < t) (φ : HTest) (y : ℂ) : dil t φ y = φ (y / t) / t ^ 2 := by
  rw [dil, dite_eq_left ht]
  exact (pull_dil ht).choose_spec.2.2 φ y

theorem int_dil {t : ℝ} (ht : 0 < t) (a : ℂ → ℝ) (φ : HTest) :
    ∫ y, a y * dil t φ y = ∫ z, a ((t : ℂ) * z) * φ z := by
  rw [dil, dite_eq_left ht]
  exact (pull_dil ht).choose_spec.2.1 a φ

theorem pull_apply {t : ℝ} (ht : 0 < t) {b : ℂ → ℝ} (hb : ContinuousOn b (points hWin)) (h : HField) (φ : HTest) :
    pullAdd hWin (fun z => (t : ℂ) * z) b h φ = h (dil t φ) + ∫ z, b z * φ z := by
  rw [dil, dite_eq_left ht]
  exact (pull_dil ht).choose_spec.1 b hb h φ

theorem corr_dil (γ : ℝ) {t : ℝ} (ht : 0 < t) :
    corr γ (fun z => (t : ℂ) * z) = fun _ => MoT.Q γ * Real.log t := by
  funext z
  have hd : deriv (fun z => (t : ℂ) * z) z = t := by
    rw [deriv_const_mul _ differentiableAt_fun_id, deriv_id'', mul_one]
  rw [corr, hd, Complex.norm_real, Real.norm_of_nonneg ht.le]

theorem seen_apply (γ : ℝ) {t : ℝ} (ht : 0 < t) (h : HField) (φ : HTest) :
    seen γ t h φ = h (dil t φ) + ∫ z, (MoT.Q γ * Real.log t) * φ z := by
  rw [seen, chg, corr_dil γ ht, pull_apply ht continuousOn_const]

/-- Composition with the dilation, without the logarithmic term. -/
def cmp (t : ℝ) (h : HField) : HField := S03F1.comp hWin (mulChart t) h

theorem cmp_apply {t : ℝ} (ht : 0 < t) (h : HField) (φ : HTest) : cmp t h φ = h (dil t φ) := by
  have := pull_apply ht (b := fun _ => 0) continuousOn_const h φ
  simp only [zero_mul, integral_zero, add_zero] at this
  exact this

theorem seen_eq_cmp (γ : ℝ) {t : ℝ} (ht : 0 < t) (h : HField) :
    seen γ t h = cmp t h + regular hWin fun _ => MoT.Q γ * Real.log t := by
  refine fld_ext fun φ => ?_
  show _ = cmp t h φ + regular hWin (fun _ => MoT.Q γ * Real.log t) φ
  rw [seen_apply γ ht, cmp_apply ht, reg_apply continuousOn_const]

theorem seen_add_reg (γ : ℝ) {t : ℝ} (ht : 0 < t) (h : HField) {w : ℂ → ℝ} (hw : ContinuousOn w (points hWin)) :
    seen γ t (h + regular hWin w) = seen γ t h + regular hWin fun z => w ((t : ℂ) * z) := by
  have hw' : ContinuousOn (fun z => w ((t : ℂ) * z)) (points hWin) :=
    hw.comp (continuous_const_mul _).continuousOn (conf_dil ht).maps
  refine fld_ext fun φ => ?_
  show _ = seen γ t h φ + regular hWin (fun z => w ((t : ℂ) * z)) φ
  rw [seen_apply γ ht, seen_apply γ ht, reg_apply hw']
  show h (dil t φ) + regular hWin w (dil t φ) + _ = _
  rw [reg_apply hw, int_dil ht]
  ring

theorem seen_one (γ : ℝ) (h : HField) : seen γ 1 h = h := by
  refine fld_ext fun φ => ?_
  have : dil 1 φ = φ := DFunLike.ext _ _ fun y => by
    rw [dil_val one_pos, Complex.ofReal_one, div_one, one_pow, div_one]
  rw [seen_apply γ one_pos, this]
  simp

theorem seen_seen (γ : ℝ) {t r : ℝ} (ht : 0 < t) (hr : 0 < r) (h : HField) :
    seen γ t (seen γ r h) = seen γ (t * r) h := by
  refine fld_ext fun φ => ?_
  have e : dil r (dil t φ) = dil (t * r) φ := DFunLike.ext _ _ fun y => by
    rw [dil_val hr, dil_val ht, dil_val (mul_pos ht hr)]
    have : y / (r : ℂ) / (t : ℂ) = y / ((t * r : ℝ) : ℂ) := by
      rw [div_div, Complex.ofReal_mul, mul_comm]
    rw [this, div_div, mul_pow]
  have e2 : ∫ y, (MoT.Q γ * Real.log r) * dil t φ y = ∫ z, (MoT.Q γ * Real.log r) * φ z :=
    int_dil ht (fun _ => MoT.Q γ * Real.log r) φ
  rw [seen_apply γ ht, seen_apply γ hr, seen_apply γ (mul_pos ht hr), e, e2, add_assoc,
    ← integral_add (int_mul continuousOn_const φ) (int_mul continuousOn_const φ)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  show _ = MoT.Q γ * Real.log (t * r) * φ z
  rw [Real.log_mul ht.ne' hr.ne']
  ring

/-- The radial part, moved. -/
theorem seen_radField (γ r : ℝ) {X : ℝ → ℝ} (hX : Continuous X) (Y : HField) :
    seen γ (Real.exp r) (radField γ X Y) = radField γ (fun x => X (x + r)) (cmp (Real.exp r) Y) := by
  have ht := Real.exp_pos r
  have hw : ContinuousOn (fun z : ℂ => X (Real.log ‖z‖) - MoT.Q γ * Real.log ‖z‖) (points hWin) :=
    (cont_comp_logNorm hX).fun_sub (continuousOn_const.fun_mul cont_logNorm)
  have hw1 : ContinuousOn (fun z : ℂ => X (Real.log ‖z‖ + r) - MoT.Q γ * Real.log ‖z‖) (points hWin) :=
    (cont_comp_logNorm (hX.comp (continuous_id.add continuous_const))).fun_sub (continuousOn_const.fun_mul cont_logNorm)
  unfold radField
  have hw2 : ContinuousOn (fun z : ℂ => X (Real.log ‖((Real.exp r : ℝ) : ℂ) * z‖) -
      MoT.Q γ * Real.log ‖((Real.exp r : ℝ) : ℂ) * z‖) (points hWin) :=
    hw.comp (continuous_const_mul _).continuousOn (conf_dil ht).maps
  rw [seen_add_reg γ ht Y hw, seen_eq_cmp γ ht, add_assoc]
  change cmp (Real.exp r) Y + (regular hWin (fun _ => MoT.Q γ * Real.log (Real.exp r)) +
    regular hWin (fun z : ℂ => X (Real.log ‖((Real.exp r : ℝ) : ℂ) * z‖) -
      MoT.Q γ * Real.log ‖((Real.exp r : ℝ) : ℂ) * z‖)) = _
  rw [← regular_add continuousOn_const hw2]
  congr 1
  refine regular_congr fun z hz => ?_
  have hz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 (ne_zero_of_mem hz)
  have : Real.log ‖((Real.exp r : ℝ) : ℂ) * z‖ = Real.log ‖z‖ + r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le, Real.log_mul ht.ne' hz', Real.log_exp, add_comm]
  show MoT.Q γ * Real.log (Real.exp r) + (X (Real.log ‖((Real.exp r : ℝ) : ℂ) * z‖) -
    MoT.Q γ * Real.log ‖((Real.exp r : ℝ) : ℂ) * z‖) = X (Real.log ‖z‖ + r) - MoT.Q γ * Real.log ‖z‖
  rw [this, Real.log_exp]
  ring

/-! ## Borel maps -/

/-- The radial and lateral parts give a Borel field. -/
theorem measurable_radField (γ : ℝ) : Measurable fun p : C(ℝ, ℝ) × HField => radField γ p.1 p.2 := by
  refine LQGMetric.measurable_distOn_iff.2 fun φ => ?_
  have e : (fun p : C(ℝ, ℝ) × HField => radField γ p.1 p.2 φ) =
      fun p => p.2 φ + ∫ z, (p.1 (Real.log ‖z‖) - MoT.Q γ * Real.log ‖z‖) * φ z := by
    funext p
    show p.2 φ + regular hWin _ φ = _
    rw [reg_apply ((cont_comp_logNorm p.1.continuous).fun_sub (continuousOn_const.fun_mul cont_logNorm))]
  rw [e]
  refine ((LQGMetric.measurable_distOn_apply φ).comp measurable_snd).add ?_
  have hl : Measurable fun z : ℂ => Real.log ‖z‖ := Real.measurable_log.comp measurable_norm
  have h1 : Measurable fun q : C(ℝ, ℝ) × ℂ => q.1 (Real.log ‖q.2‖) :=
    continuous_eval.measurable.comp (measurable_fst.prodMk (hl.comp measurable_snd))
  have h2 : Measurable fun q : C(ℝ, ℝ) × ℂ => (q.1 (Real.log ‖q.2‖) - MoT.Q γ * Real.log ‖q.2‖) * φ q.2 :=
    (h1.sub ((hl.comp measurable_snd).const_mul _)).mul (φ.continuous.measurable.comp measurable_snd)
  exact (h2.stronglyMeasurable.integral_prod_right'.measurable).comp measurable_fst

/-- The field seen from the scale `e^s` is Borel in `(s, h)`. -/
theorem measurable_seen_exp (γ : ℝ) : Measurable fun p : ℝ × HField => seen γ (Real.exp p.1) p.2 := by
  refine Lib.N4_6FieldRandom.measurable_pullAdd_family (U := hWin) (V := hWin)
    (F := fun s z => (Real.exp s : ℂ) * z) (G := fun s w => w / (Real.exp s : ℂ))
    (b := fun s => corr γ fun z => (Real.exp s : ℂ) * z)
    (fun s => (conf_dil (Real.exp_pos s)).diff) (fun s => (conf_dil (Real.exp_pos s)).inj)
    (fun s => (conf_dil (Real.exp_pos s)).maps) (fun s => (conf_dil (Real.exp_pos s)).corr_cont γ)
    (fun s z _ => mul_div_cancel_left₀ z (Complex.ofReal_ne_zero.2 (Real.exp_pos s).ne')) ?_ ?_ ?_
  · intro z
    have : {s : ℝ | z ∈ (fun w => (Real.exp s : ℂ) * w) '' points hWin} = {_s : ℝ | z ∈ points hWin} := by
      ext s
      show z ∈ (fun w => (Real.exp s : ℂ) * w) '' points hWin ↔ z ∈ points hWin
      rw [image_dil (Real.exp_pos s)]
    rw [this]
    exact MeasurableSet.const _
  · intro z
    exact measurable_const.div (Complex.measurable_ofReal.comp Real.measurable_exp)
  · have : (fun p : ℝ × ℂ => corr γ (fun z => (Real.exp p.1 : ℂ) * z) p.2) = fun p => MoT.Q γ * p.1 := by
      funext p
      rw [corr_dil γ (Real.exp_pos _), Real.log_exp]
    rw [this]
    exact measurable_fst.const_mul _

theorem measurable_seen (γ : ℝ) {t : ℝ} (ht : 0 < t) : Measurable (seen γ t) :=
  measurable_chg γ (conf_dil ht)

/-! ## The length as a kernel -/

theorem flat_half {J : Set ℝ} (hJ : IsOpen J) : FlatEdge hWin J := ⟨hJ, fun _ _ => ⟨1, one_pos, inter_comm _ _⟩⟩

theorem qLen_eq_edgeLen (γ : ℝ) : (qLen γ : HField → Measure ℝ) = edgeLen γ {0}ᶜ :=
  funext fun h => (edgeLen_half γ {0}ᶜ h).symm

theorem measurable_qLen {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : Measurable (qLen γ : HField → Measure ℝ) := by
  rw [qLen_eq_edgeLen]
  exact (anc_3_1 hγ).2.2.2.1 hWin {0}ᶜ (flat_half isOpen_compl_singleton)

theorem qLen_compact (γ : ℝ) (h : HField) {K : Set ℝ} (hK : IsCompact K) (h0 : K ⊆ {0}ᶜ) : qLen γ h K < ⊤ := by
  unfold qLen qLenOn
  split_ifs with H
  · exact H.choose_spec.2.1 K hK h0
  · simp

theorem qLen_zero (γ : ℝ) (h : HField) : qLen γ h {0} = 0 := by
  unfold qLen qLenOn
  split_ifs with H
  · simpa only [compl_compl] using H.choose_spec.1
  · simp

/-- Compact pieces which exhaust the two rays, and the mark. -/
def piece (n : ℕ) : Set ℝ := Nat.casesOn n {0} fun m => {x | ((m : ℝ) + 1)⁻¹ ≤ |x| ∧ |x| ≤ m + 1}

theorem measurableSet_piece (n : ℕ) : MeasurableSet (piece n) := by
  cases n with
  | zero => exact measurableSet_singleton 0
  | succ m =>
    exact (measurableSet_le measurable_const continuous_abs.measurable).inter
      (measurableSet_le continuous_abs.measurable measurable_const)

theorem iUnion_piece : ⋃ n, piece n = univ := by
  refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
  by_cases hx : x = 0
  · exact ⟨0, hx⟩
  have h0 : 0 < |x| := abs_pos.2 hx
  obtain ⟨m, hm⟩ := exists_nat_ge (max |x| |x|⁻¹)
  refine ⟨m + 1, ?_, ?_⟩
  · have : |x|⁻¹ ≤ (m : ℝ) + 1 := ((le_max_right _ _).trans hm).trans (by linarith)
    exact inv_le_of_inv_le₀ h0 this
  · exact ((le_max_left _ _).trans hm).trans (by linarith)

theorem qLen_piece (γ : ℝ) (h : HField) (n : ℕ) : qLen γ h (piece n) < ⊤ := by
  cases n with
  | zero => rw [show piece 0 = {0} from rfl, qLen_zero]; exact ENNReal.zero_lt_top
  | succ m =>
    have hm : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := inv_pos.2 (by positivity)
    refine qLen_compact γ h ?_ fun x hx h0 => ?_
    · refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
      · exact (isClosed_le continuous_const continuous_abs).inter (isClosed_le continuous_abs continuous_const)
      · refine (Metric.isBounded_Icc (-((m : ℝ) + 1)) ((m : ℝ) + 1)).subset fun x hx => ?_
        exact abs_le.1 hx.2
    · rw [mem_singleton_iff] at h0
      subst h0
      have := hx.1
      rw [abs_zero] at this
      exact absurd this (not_le.2 hm)

/-- `h ↦ ν_h`. -/
def lenKer {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : Kernel HField ℝ := ⟨qLen γ, measurable_qLen hγ⟩

instance {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : IsSFiniteKernel (lenKer hγ) := by
  have hA : ∀ n, MeasurableSet (disjointed piece n) := MeasurableSet.disjointed measurableSet_piece
  have hfin : ∀ h n, qLen γ h (disjointed piece n) < ⊤ := fun h n =>
    (measure_mono (disjointed_subset piece n)).trans_lt (qLen_piece γ h n)
  let S : ℕ → ℕ → Set HField := fun n m => (fun h => qLen γ h (disjointed piece n)) ⁻¹' Ico (m : ℝ≥0∞) (m + 1)
  have hS : ∀ n m, MeasurableSet (S n m) := fun n m =>
    ((Measure.measurable_coe (hA n)).comp (measurable_qLen hγ)) measurableSet_Ico
  let κ : ℕ × ℕ → Kernel HField ℝ := fun p =>
    Kernel.piecewise (hS p.1 p.2) ((lenKer hγ).restrict (hA p.1)) 0
  have hκ : ∀ p, IsFiniteKernel (κ p) := fun p => by
    refine ⟨⟨(p.2 : ℝ≥0∞) + 1, ENNReal.add_lt_top.2 ⟨ENNReal.natCast_lt_top _, ENNReal.one_lt_top⟩, fun h => ?_⟩⟩
    show (Kernel.piecewise _ _ _ h) univ ≤ _
    rw [Kernel.piecewise_apply]
    split_ifs with hh
    · rw [Kernel.restrict_apply, Measure.restrict_apply_univ]
      exact hh.2.le
    · simp
  have hsum : lenKer hγ = Kernel.sum κ := by
    refine Kernel.ext fun h => ?_
    rw [Kernel.sum_apply]
    refine Measure.ext fun B hB => ?_
    rw [Measure.sum_apply _ hB, ENNReal.tsum_prod']
    have key : ∀ n, ∑' m, κ (n, m) h B = qLen γ h (B ∩ disjointed piece n) := by
      intro n
      obtain ⟨m, hm⟩ : ∃ m, h ∈ S n m := by
        have h1 : qLen γ h (disjointed piece n) ≠ ∞ := (hfin h n).ne
        refine ⟨⌊(qLen γ h (disjointed piece n)).toReal⌋₊, ?_, ?_⟩
        all_goals dsimp only
        · conv_rhs => rw [← ENNReal.ofReal_toReal h1]
          rw [← ENNReal.ofReal_natCast]
          exact ENNReal.ofReal_le_ofReal (Nat.floor_le ENNReal.toReal_nonneg)
        · conv_lhs => rw [← ENNReal.ofReal_toReal h1]
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one]
          exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (Nat.lt_floor_add_one _)
      rw [tsum_eq_single m]
      · show (Kernel.piecewise _ _ _ h) B = _
        rw [Kernel.piecewise_apply, ite_eq_left hm, Kernel.restrict_apply, Measure.restrict_apply hB]
        rfl
      · intro m' hm'
        show (Kernel.piecewise _ _ _ h) B = 0
        rw [Kernel.piecewise_apply, ite_eq_right]
        · simp
        intro hc
        refine hm' ?_
        have h1 : (m : ℝ≥0∞) < m' + 1 := hm.1.trans_lt hc.2
        have h2 : (m' : ℝ≥0∞) < m + 1 := hc.1.trans_lt hm.2
        have h3 : m < m' + 1 := by exact_mod_cast h1
        have h4 : m' < m + 1 := by exact_mod_cast h2
        omega
    simp_rw [key]
    show qLen γ h B = _
    rw [← measure_iUnion (fun i j hij => (disjoint_disjointed piece hij).mono inter_subset_right inter_subset_right)
      (fun n => hB.inter (hA n)), ← inter_iUnion, iUnion_disjointed, iUnion_piece, inter_univ]
  rw [hsum]
  exact Kernel.isSFiniteKernel_sum (hκs := fun p => by have := hκ p; infer_instance)

/-- `h ↦ ∫_{t>0} G(h, t) ν_h(dt)` is Borel. -/
theorem measurable_lenInt {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {G : HField × ℝ → ℝ≥0∞} (hG : Measurable G) :
    Measurable fun h => ∫⁻ t in Ioi (0 : ℝ), G (h, t) ∂qLen γ h := by
  have := Measurable.lintegral_kernel_prod_right (κ := (lenKer hγ).restrict (measurableSet_Ioi (a := (0 : ℝ))))
    (f := fun h t => G (h, t)) hG
  simp only [Kernel.restrict_apply] at this
  exact this

/-! ## The length under a dilation -/

theorem onLine_ne {x : ℂ} (hx : x ∈ points hWin ∪ onLine {0}ᶜ) : x ≠ 0 := by
  rcases hx with hx | ⟨y, hy, rfl⟩
  · exact ne_zero_of_mem hx
  · exact Complex.ofReal_ne_zero.2 hy

theorem edgeChart_dil {t : ℝ} (ht : 0 < t) :
    EdgeChart (fun z => (t : ℂ) * z) hWin hWin {0}ᶜ {0}ᶜ (fun x => t * x) := by
  refine ⟨conf_dil ht, flat_half isOpen_compl_singleton, fun x hx => ⟨mul_ne_zero ht.ne' hx, ?_⟩⟩
  rw [Complex.ofReal_mul]
  exact ((continuous_const_mul _).tendsto _).mono_left nhdsWithin_le_nhds

/-- The rule of the length for dilations. -/
theorem qLen_seen {γ : ℝ} {h : HField} (H : EdgeRule γ hWin {0}ᶜ h) {u : ℂ → ℝ}
    (hu : ContinuousOn u (points hWin ∪ onLine {0}ᶜ)) {t : ℝ} (ht : 0 < t) :
    qLen γ (seen γ t (h + regular hWin u)) = (qLen γ (h + regular hWin u)).map fun x => x / t := by
  have H1 := H u hu hWin _ _ _ (edgeChart_dil ht)
  have H0 := H u hu hWin _ _ _ (edgeChart_dil one_pos)
  have e0 : chg γ hWin (fun z => ((1 : ℝ) : ℂ) * z) (h + regular hWin u) = h + regular hWin u := seen_one γ _
  have et : chg γ hWin (fun z => (t : ℂ) * z) (h + regular hWin u) = seen γ t (h + regular hWin u) := rfl
  rw [e0] at H0
  rw [et] at H1
  rw [qLen_eq_edgeLen]
  set h1 := h + regular hWin u
  have hz1 : edgeLen γ {0}ᶜ (seen γ t h1) {0} = 0 := by
    simpa only [compl_compl] using H1.1.1
  have hz0 : edgeLen γ {0}ᶜ h1 {0} = 0 := by simpa only [compl_compl] using H0.1.1
  have hm : Measurable fun x : ℝ => x / t := measurable_id.div_const t
  refine Measure.ext fun B hB => ?_
  rw [Measure.map_apply hm hB]
  have key : ∀ B : Set ℝ, MeasurableSet B → B ⊆ {0}ᶜ →
      edgeLen γ {0}ᶜ (seen γ t h1) B = edgeLen γ {0}ᶜ h1 ((fun x => x / t) ⁻¹' B) := by
    intro B hB h0
    have hpre : (fun x : ℝ => x / t) ⁻¹' B ⊆ {0}ᶜ := fun x hx hx0 => by
      rw [mem_singleton_iff] at hx0
      subst hx0
      exact h0 hx (by simp)
    have himg : (fun x => t * x) '' B = (fun x => 1 * x) '' ((fun x => x / t) ⁻¹' B) := by
      simp only [one_mul, image_id']
      ext y
      refine ⟨?_, fun hy => ⟨y / t, hy, mul_div_cancel₀ y ht.ne'⟩⟩
      rintro ⟨x, hx, rfl⟩
      show t * x / t ∈ B
      rwa [mul_div_cancel_left₀ x ht.ne']
    rw [H1.2.2 B h0 hB, H0.2.2 _ hpre (hm hB), himg]
  have hsplit : ∀ (ν : Measure ℝ), ν {0} = 0 → ∀ B : Set ℝ, ν B = ν (B \ {0}) := fun ν hν B =>
    (measure_sdiff_null hν).symm
  rw [hsplit _ hz1 B, key _ (hB.diff (measurableSet_singleton 0)) (fun x hx => hx.2), hsplit _ hz0 (_ ⁻¹' B),
    preimage_sdiff]
  congr 1
  congr 1
  ext x
  simp [ht.ne']

end MoT.Pf.S24_N8
