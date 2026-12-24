import MoT.Pf.S24_N14g
import MoT.Pf.S24_N14h

/-!
# 24.N14, part (c): the readings of a field as a continuous function of a fixed observation
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped NNReal ENNReal Real Classical BoundedContinuousFunction

namespace MoT.Pf.S24_N14

/-! ## General facts -/

theorem meas_bint {X : Type*} [MeasurableSpace X] {F : X → ℝ} (hF : Measurable F) :
    Measurable fun μ : Measure X => ∫ x, F x ∂μ := by
  have e : (fun μ : Measure X => ∫ x, F x ∂μ) = fun μ =>
      if (∫⁻ x, ‖F x‖ₑ ∂μ) < ⊤ then
        (∫⁻ x, ENNReal.ofReal (F x) ∂μ).toReal - (∫⁻ x, ENNReal.ofReal (-F x) ∂μ).toReal else 0 := by
    funext μ
    split_ifs with h
    · exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part ⟨hF.aestronglyMeasurable, h⟩
    · exact integral_undef fun c => h c.2
  rw [e]
  exact Measurable.ite (measurableSet_lt (Measure.measurable_lintegral hF.enorm) measurable_const)
    ((Measure.measurable_lintegral hF.ennreal_ofReal).ennreal_toReal.sub
      (Measure.measurable_lintegral hF.neg.ennreal_ofReal).ennreal_toReal) measurable_const

theorem vague_restrict {νs : ℕ → Measure ℝ} {ν : Measure ℝ} {I J : Set ℝ} (hI : IsOpen I) (hIJ : I ⊆ J)
    (h : QuantumZipper.IsVagueLimitOnR J νs ν) : QuantumZipper.IsVagueLimitOnR I νs (ν.restrict I) := by
  refine ⟨?_, fun K hK hKI => ?_, fun f hf hfc hfs => ?_⟩
  · rw [Measure.restrict_apply hI.measurableSet.compl, compl_inter_self, measure_empty]
  · exact (Measure.restrict_apply_le _ _).trans_lt (h.2.1 K hK (hKI.trans hIJ))
  · rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      image_eq_zero_of_notMem_tsupport fun c => hx (hfs c)]
    exact h.2.2 f hf hfc (hfs.trans hIJ)

/-- A weight close to one changes an integral by little, also when nothing is integrable. -/
theorem near_one {X : Type*} [MeasurableSpace X] {μ : Measure X} {G ψ : X → ℝ} (hψ : AEStronglyMeasurable ψ μ)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) (h : ∀ x, G x ≠ 0 → |ψ x - 1| ≤ δ) (hG : AEStronglyMeasurable G μ) :
    |(∫ x, G x * ψ x ∂μ) - ∫ x, G x ∂μ| ≤ δ * ∫ x, |G x| ∂μ := by
  have hb : ∀ x, |G x * ψ x - G x| ≤ δ * |G x| := by
    intro x
    by_cases h0 : G x = 0
    · simp [h0]
    rw [← mul_sub_one, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (h x h0) (abs_nonneg _)
  by_cases hi : Integrable G μ
  · have hd : Integrable (fun x => G x * ψ x - G x) μ :=
      (hi.norm.const_mul δ).mono' ((hG.mul hψ).sub hG) (ae_of_all _ fun x => by
        simpa only [Real.norm_eq_abs] using hb x)
    have hp : Integrable (fun x => G x * ψ x) μ := (hd.add hi).congr (ae_of_all _ fun x => by simp)
    rw [← integral_sub hp hi, ← integral_const_mul, ← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le (hi.norm.const_mul δ) (ae_of_all _ fun x => by
      simpa only [Real.norm_eq_abs] using hb x)
  · have hp : ¬ Integrable (fun x => G x * ψ x) μ := by
      refine fun c => hi ((c.norm.const_mul 2).mono' hG (ae_of_all _ fun x => ?_))
      have h1 := hb x
      have h2 : |G x| - |G x * ψ x| ≤ δ * |G x| :=
        (abs_sub_abs_le_abs_sub _ _).trans (by rw [abs_sub_comm]; exact h1)
      have h3 : δ * |G x| ≤ 1 / 2 * |G x| := mul_le_mul_of_nonneg_right hδ (abs_nonneg _)
      simp only [Real.norm_eq_abs]
      linarith
    rw [integral_undef hp, integral_undef hi]
    simp only [sub_zero, abs_zero]
    exact mul_nonneg hδ0 (integral_nonneg fun _ => abs_nonneg _)

/-! ## The limit profile -/

abbrev Two : Type := (Fin 3 → HalfPath) × (Fin 3 → HalfPath)

def Fine2 (c : Two) : Prop := (∀ i, c.1 i (0 : ℝ≥0) = 0) ∧ ∀ i, c.2 i (0 : ℝ≥0) = 0

def w0 (γ : ℝ) (c : Two) (z : ℂ) : ℝ := hat 2 (d γ) (0, c) (Real.log ‖z‖) - Q γ * Real.log ‖z‖

theorem hat_cont (e : ℝ) {c : Two} (hc : Fine2 c) : Continuous fun x : ℝ => hat 2 e (0, c) x := by
  unfold hat
  refine Continuous.if_le
    ((continuous_condPos 2 e c.2).comp continuous_real_toNNReal).neg
    ((continuous_condPos 2 e c.1).comp (continuous_real_toNNReal.comp continuous_neg)).neg
    continuous_const continuous_id ?_
  rintro x rfl
  simp [condPos_start hc.1, condPos_start hc.2]

theorem w0_cont (γ : ℝ) {c : Two} (hc : Fine2 c) {U : Set ℂ} (hU : ∀ z ∈ U, z ≠ 0) : ContinuousOn (w0 γ c) U := by
  have hl := log_norm_cont hU
  exact ((hat_cont (d γ) hc).comp_continuousOn hl).sub (continuousOn_const.mul hl)

theorem w0_meas (γ : ℝ) {c : Two} (hc : Fine2 c) : Measurable (w0 γ c) := by
  have hl : Measurable fun z : ℂ => Real.log ‖z‖ := Real.measurable_log.comp measurable_norm
  exact ((hat_cont (d γ) hc).measurable.comp hl).sub (measurable_const.mul hl)

/-! ## The observation and the readings -/

variable {n k l : ℕ}

abbrev Ix (n k l : ℕ) : Type := Fin n ⊕ Fin k ⊕ Fin l

def obs (γ m : ℝ) (c : Two) (φ : Fin n → HTest) (f : Fin k → ℂ → ℝ) (g : Fin l → ℝ → ℝ) (h : HField) : Ix n k l → ℝ :=
  Sum.elim (fun i => h (φ i)) <| Sum.elim
    (fun i => ∫ z, f i z * Real.exp (γ * (m + w0 γ c z)) ∂qArea γ h)
    (fun i => ∫ x, g i x * Real.exp (γ / 2 * (m + w0 γ c x)) ∂qLen γ h)

def rd (γ m : ℝ) (c : Two) (φ : Fin n → HTest) (o : Ix n k l → ℝ) (s : ℝ) :
    (Fin n → ℝ) × (Fin k → ℝ) × (Fin l → ℝ) × ℝ :=
  (fun i => o (Sum.inl i) + s * (∫ z, φ i z) + ∫ z, (m + w0 γ c z) * φ i z,
    fun i => Real.exp (γ * s) * o (Sum.inr (Sum.inl i)),
    fun i => Real.exp (γ / 2 * s) * o (Sum.inr (Sum.inr i)), s)

theorem rd_cont (γ m : ℝ) (c : Two) (φ : Fin n → HTest) :
    Continuous fun q : (Ix n k l → ℝ) × ℝ => rd γ m c φ q.1 q.2 := by
  unfold rd
  fun_prop

theorem meas_obs {γ : ℝ} (hA : Measurable (qArea γ : HField → Measure ℂ))
    (hL : Measurable (qLen γ : HField → Measure ℝ)) (m : ℝ) {c : Two} (hc : Fine2 c) (φ : Fin n → HTest)
    {f : Fin k → ℂ → ℝ} {g : Fin l → ℝ → ℝ} (hf : ∀ i, Measurable (f i)) (hg : ∀ i, Measurable (g i)) :
    Measurable (obs γ m c φ f g) := by
  refine measurable_pi_iff.2 fun j => ?_
  rcases j with i | i | i
  · exact IGBlueprint.Lib.N25_2.measurable_eval (φ i)
  · have hF : Measurable fun z => f i z * Real.exp (γ * (m + w0 γ c z)) :=
      (hf i).mul (Real.measurable_exp.comp (measurable_const.mul (measurable_const.add (w0_meas γ hc))))
    exact (meas_bint hF).comp hA
  · have hF : Measurable fun x : ℝ => g i x * Real.exp (γ / 2 * (m + w0 γ c x)) :=
      (hg i).mul (Real.measurable_exp.comp
        (measurable_const.mul (measurable_const.add ((w0_meas γ hc).comp Complex.measurable_ofReal))))
    exact (meas_bint hF).comp hL

theorem integral_exp_weight {X : Type*} [MeasurableSpace X] (μ : Measure X) {u : X → ℝ} (hu : Measurable u)
    (F : X → ℝ) : ∫ x, F x ∂μ.withDensity (fun x => ENNReal.ofReal (Real.exp (u x)))
      = ∫ x, Real.exp (u x) * F x ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul hu.exp.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  show (ENNReal.ofReal (Real.exp (u x))).toReal • F x = _
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]

/-- In the limit the readings are exactly the continuous function of the observation. -/
theorem read_bead {γ m s : ℝ} {c : Two} (hc : Fine2 c) (φ : Fin n → HTest) (f : Fin k → ℂ → ℝ)
    (g : Fin l → ℝ → ℝ) {h : HField} (hl : Len γ h) (hA : AreaRule γ hWin h) :
    readings γ φ f g (h + regular hWin fun z => s + m + w0 γ c z) s = rd γ m c φ (obs γ m c φ f g h) s := by
  have hne : ∀ z ∈ points hWin ∪ onLine {0}ᶜ, z ≠ 0 := fun z hz => ne_zero_line hz
  have hu : ContinuousOn (fun z => s + m + w0 γ c z) (points hWin ∪ onLine {0}ᶜ) :=
    continuousOn_const.add (w0_cont γ hc hne)
  have huH := hu.mono (subset_union_left : points hWin ⊆ _)
  have hum : Measurable fun z => s + m + w0 γ c z := measurable_const.add (w0_meas γ hc)
  obtain ⟨ν, hν⟩ := hl
  have hlen := qLen_of (len_add γ isOpen_compl_singleton hν hu (hum.comp Complex.measurable_ofReal))
  have hare := area_add hA huH
  refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) rfl))
  · show h (φ i) + regular hWin (fun z => s + m + w0 γ c z) (φ i)
      = h (φ i) + s * (∫ z, φ i z) + ∫ z, (m + w0 γ c z) * φ i z
    have hmw : ContinuousOn (fun z => m + w0 γ c z) (points hWin) :=
      continuousOn_const.add ((w0_cont γ hc hne).mono subset_union_left)
    have h1 : Integrable (fun z => s * φ i z) volume :=
      ((φ i).continuous.integrable_of_hasCompactSupport (φ i).hasCompactSupport).const_mul s
    rw [reg_apply huH, add_assoc, ← integral_const_mul, ← integral_add h1 (int_mul hmw (φ i))]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun z => by ring)
  · show ∫ z, f i z ∂qArea γ (h + regular hWin fun z => s + m + w0 γ c z)
      = Real.exp (γ * s) * ∫ z, f i z * Real.exp (γ * (m + w0 γ c z)) ∂qArea γ h
    have hw : Measurable fun z => γ * (s + m + w0 γ c z) := measurable_const.mul hum
    rw [hare, integral_exp_weight _ hw, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show Real.exp (γ * (s + m + w0 γ c z)) * f i z
      = Real.exp (γ * s) * (f i z * Real.exp (γ * (m + w0 γ c z)))
    rw [show γ * (s + m + w0 γ c z) = γ * s + γ * (m + w0 γ c z) by ring, Real.exp_add]
    ring
  · show ∫ x, g i x ∂qLen γ (h + regular hWin fun z => s + m + w0 γ c z)
      = Real.exp (γ / 2 * s) * ∫ x, g i x * Real.exp (γ / 2 * (m + w0 γ c x)) ∂qLen γ h
    have hw : Measurable fun x : ℝ => γ / 2 * (s + m + w0 γ c x) :=
      measurable_const.mul (hum.comp Complex.measurable_ofReal)
    rw [hlen, qLen_of hν, integral_exp_weight _ hw, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show Real.exp (γ / 2 * (s + m + w0 γ c x)) * g i x
      = Real.exp (γ / 2 * s) * (g i x * Real.exp (γ / 2 * (m + w0 γ c x)))
    rw [show γ / 2 * (s + m + w0 γ c x) = γ / 2 * s + γ / 2 * (m + w0 γ c x) by ring, Real.exp_add]
    ring

/-- The size of the error: what multiplies the small factor. -/
def bnd (γ m s : ℝ) (c : Two) (φ : Fin n → HTest) (f : Fin k → ℂ → ℝ) (g : Fin l → ℝ → ℝ) (h : HField) : ℝ :=
  (∑ i, ∫ z, |φ i z|) + Real.exp (γ * s) * (∑ i, obs γ m c φ (fun i z => |f i z|) g h (Sum.inr (Sum.inl i)))
    + Real.exp (γ / 2 * s) * ∑ i, obs γ m c φ f (fun i x => |g i x|) h (Sum.inr (Sum.inr i))

/-- Near the tag the readings differ from the limit form by the small factor. -/
theorem read_tag {γ m s H δ : ℝ} {c : Two} (hc : Fine2 c) (φ : Fin n → HTest) (f : Fin k → ℂ → ℝ)
    (g : Fin l → ℝ → ℝ) {T : HField} (hl : Len γ T) (hA : AreaRule γ hWin T)
    {W e : ℂ → ℝ} (hWm : Measurable W) (hem : Measurable e)
    (hWU : ContinuousOn W (points hWin ∪ onLine {x | x ≠ 0 ∧ |x| < Real.exp H}))
    (hlW : Len γ (T + regular hWin W))
    (hW : ∀ z : ℂ, ‖z‖ < Real.exp H → W z = s + m + w0 γ c z + e z)
    (hfm : ∀ i, Measurable (f i)) (hgm : ∀ i, Measurable (g i))
    (hφ : ∀ i, ∀ z, φ i z ≠ 0 → ‖z‖ < Real.exp H ∧ |e z| ≤ δ)
    (hf : ∀ i, ∀ z, f i z ≠ 0 → ‖z‖ < Real.exp H ∧ |Real.exp (γ * e z) - 1| ≤ δ)
    (hg : ∀ i, Continuous (g i) ∧ HasCompactSupport (g i) ∧ (0 : ℝ) ∉ tsupport (g i))
    (hgs : ∀ i, ∀ x ∈ tsupport (g i), |x| < Real.exp H ∧ |Real.exp (γ / 2 * e x) - 1| ≤ δ)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) :
    ‖readings γ φ f g (T + regular hWin W) s - rd γ m c φ (obs γ m c φ f g T) s‖ ≤ δ * bnd γ m s c φ f g T := by
  have hne : ∀ z ∈ points hWin ∪ onLine {0}ᶜ, z ≠ 0 := fun z hz => ne_zero_line hz
  set I : Set ℝ := {x | x ≠ 0 ∧ |x| < Real.exp H} with hIdef
  have hI : IsOpen I := isOpen_compl_singleton.inter (isOpen_lt continuous_abs continuous_const)
  have hWH := hWU.mono (subset_union_left : points hWin ⊆ _)
  have hw0H : ContinuousOn (w0 γ c) (points hWin) := (w0_cont γ hc hne).mono subset_union_left
  obtain ⟨ν, hν⟩ := hl
  obtain ⟨ντ, hντ⟩ := hlW
  have hres := vague_restrict hI (fun x hx => hx.1) hν
  have h1 := len_add γ hI hres hWU (hWm.comp Complex.measurable_ofReal)
  have h2 := vague_restrict hI (fun x hx => hx.1) hντ
  have huniq : ντ.restrict I = (ν.restrict I).withDensity fun x => ENNReal.ofReal (Real.exp (γ / 2 * W x)) :=
    QuantumZipper.LocalRule.isVagueLimitOnR_unique hI h2 h1
  have hb0 : 0 ≤ ∑ i, ∫ z, |φ i z| := Finset.sum_nonneg fun i _ => integral_nonneg fun _ => abs_nonneg _
  have hbA : ∀ i, 0 ≤ obs γ m c φ (fun i z => |f i z|) g T (Sum.inr (Sum.inl i)) := fun i =>
    integral_nonneg fun z => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  have hbL : ∀ i, 0 ≤ obs γ m c φ f (fun i x => |g i x|) T (Sum.inr (Sum.inr i)) := fun i =>
    integral_nonneg fun z => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  have hSA := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hbA i
  have hSL := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hbL i
  have hbA' := mul_nonneg (Real.exp_pos (γ * s)).le hSA
  have hbL' := mul_nonneg (Real.exp_pos (γ / 2 * s)).le hSL
  have hB : 0 ≤ δ * bnd γ m s c φ f g T := mul_nonneg hδ0 (add_nonneg (add_nonneg hb0 hbA') hbL')
  -- the three kinds of readings
  have c1 : ∀ i, |(T + regular hWin W) (φ i) - (T (φ i) + s * (∫ z, φ i z) + ∫ z, (m + w0 γ c z) * φ i z)|
      ≤ δ * ∫ z, |φ i z| := by
    intro i
    have hmw : ContinuousOn (fun z => m + w0 γ c z) (points hWin) := continuousOn_const.add hw0H
    have i1 : Integrable (fun z => φ i z) volume :=
      (φ i).continuous.integrable_of_hasCompactSupport (φ i).hasCompactSupport
    have i2 := i1.const_mul s
    have i3 := int_mul hmw (φ i)
    have i4 := int_mul hWH (φ i)
    have e1 : (T + regular hWin W) (φ i) - (T (φ i) + s * (∫ z, φ i z) + ∫ z, (m + w0 γ c z) * φ i z)
        = ∫ z, (W z * φ i z - s * φ i z - (m + w0 γ c z) * φ i z) := by
      show T (φ i) + regular hWin W (φ i) - _ = _
      have i42 : Integrable (fun z => W z * φ i z - s * φ i z) volume := i4.sub i2
      rw [reg_apply hWH, integral_sub i42 i3, integral_sub i4 i2, integral_const_mul]
      ring
    rw [e1, ← Real.norm_eq_abs, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (i1.norm.const_mul δ |>.congr (ae_of_all _ fun z => by simp))
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs]
    by_cases h0 : φ i z = 0
    · simp [h0]
    obtain ⟨hz, he⟩ := hφ i z h0
    rw [hW z hz, show (s + m + w0 γ c z + e z) * φ i z - s * φ i z - (m + w0 γ c z) * φ i z = e z * φ i z by ring,
      abs_mul]
    exact mul_le_mul_of_nonneg_right he (abs_nonneg _)
  have c2 : ∀ i, |(∫ z, f i z ∂qArea γ (T + regular hWin W))
        - Real.exp (γ * s) * ∫ z, f i z * Real.exp (γ * (m + w0 γ c z)) ∂qArea γ T|
      ≤ δ * (Real.exp (γ * s) * obs γ m c φ (fun i z => |f i z|) g T (Sum.inr (Sum.inl i))) := by
    intro i
    set G : ℂ → ℝ := fun z => f i z * Real.exp (γ * (m + w0 γ c z)) with hG
    have hGm : Measurable G :=
      (hfm i).mul (Real.measurable_exp.comp (measurable_const.mul (measurable_const.add (w0_meas γ hc))))
    have e1 : ∫ z, f i z ∂qArea γ (T + regular hWin W)
        = Real.exp (γ * s) * ∫ z, G z * Real.exp (γ * e z) ∂qArea γ T := by
      rw [area_add hA hWH, integral_exp_weight _ (u := fun z => γ * W z) (measurable_const.mul hWm),
        ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      show Real.exp (γ * W z) * f i z = Real.exp (γ * s) * (G z * Real.exp (γ * e z))
      simp only [hG]
      by_cases h0 : f i z = 0
      · simp [h0]
      rw [hW z (hf i z h0).1,
        show γ * (s + m + w0 γ c z + e z) = γ * s + γ * (m + w0 γ c z) + γ * e z by ring,
        Real.exp_add, Real.exp_add]
      ring
    have hGf : ∀ z, G z ≠ 0 → |Real.exp (γ * e z) - 1| ≤ δ := fun z hz =>
      (hf i z (left_ne_zero_of_mul hz)).2
    have key := near_one (μ := qArea γ T) (G := G) (ψ := fun z => Real.exp (γ * e z))
      (Real.measurable_exp.comp (measurable_const.mul hem)).aestronglyMeasurable hδ0 hδ hGf
      hGm.aestronglyMeasurable
    have e2 : obs γ m c φ (fun i z => |f i z|) g T (Sum.inr (Sum.inl i)) = ∫ z, |G z| ∂qArea γ T :=
      integral_congr_ae (ae_of_all _ fun z => by simp only [hG, abs_mul, Real.abs_exp])
    rw [e1, e2, ← mul_sub, abs_mul, Real.abs_exp]
    calc _ ≤ Real.exp (γ * s) * (δ * ∫ z, |G z| ∂qArea γ T) := mul_le_mul_of_nonneg_left key (Real.exp_pos _).le
      _ = _ := by ring
  have c3 : ∀ i, |(∫ x, g i x ∂qLen γ (T + regular hWin W))
        - Real.exp (γ / 2 * s) * ∫ x, g i x * Real.exp (γ / 2 * (m + w0 γ c x)) ∂qLen γ T|
      ≤ δ * (Real.exp (γ / 2 * s) * obs γ m c φ f (fun i x => |g i x|) T (Sum.inr (Sum.inr i))) := by
    intro i
    set G : ℝ → ℝ := fun x => g i x * Real.exp (γ / 2 * (m + w0 γ c x)) with hG
    have hGm : Measurable G :=
      (hgm i).mul (Real.measurable_exp.comp
        (measurable_const.mul (measurable_const.add ((w0_meas γ hc).comp Complex.measurable_ofReal))))
    have hsupp : ∀ x, g i x ≠ 0 → x ∈ I := fun x hx =>
      ⟨fun c0 => (hg i).2.2 (c0 ▸ subset_tsupport _ hx), (hgs i x (subset_tsupport _ hx)).1⟩
    have hout : ∀ (μ : Measure ℝ) (F : ℝ → ℝ), (∀ x, g i x = 0 → F x = 0) → ∫ x, F x ∂μ.restrict I = ∫ x, F x ∂μ :=
      fun μ F hF => setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
        hF x (by_contra fun h0 => hx (hsupp x h0))
    have e1 : ∫ x, g i x ∂qLen γ (T + regular hWin W)
        = Real.exp (γ / 2 * s) * ∫ x, G x * Real.exp (γ / 2 * e x) ∂qLen γ T := by
      have hw : Measurable fun x : ℝ => γ / 2 * W x := measurable_const.mul (hWm.comp Complex.measurable_ofReal)
      rw [qLen_of hντ, qLen_of hν, ← hout ντ (g i) fun _ h => h, huniq,
        integral_exp_weight _ hw, ← integral_const_mul,
        hout ν (fun x => Real.exp (γ / 2 * W x) * g i x) fun x h => by simp [h]]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      show Real.exp (γ / 2 * W x) * g i x = Real.exp (γ / 2 * s) * (G x * Real.exp (γ / 2 * e x))
      simp only [hG]
      by_cases h0 : g i x = 0
      · simp [h0]
      have hx : ‖(x : ℂ)‖ < Real.exp H := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact (hsupp x h0).2
      rw [hW _ hx, show γ / 2 * (s + m + w0 γ c x + e x)
          = γ / 2 * s + γ / 2 * (m + w0 γ c x) + γ / 2 * e x by ring,
        Real.exp_add, Real.exp_add]
      ring
    have hGf : ∀ x, G x ≠ 0 → |Real.exp (γ / 2 * e x) - 1| ≤ δ := fun x hx =>
      (hgs i x (subset_tsupport _ (left_ne_zero_of_mul hx))).2
    have key := near_one (μ := qLen γ T) (G := G) (ψ := fun x => Real.exp (γ / 2 * e x))
      (Real.measurable_exp.comp (measurable_const.mul (hem.comp Complex.measurable_ofReal))).aestronglyMeasurable
      hδ0 hδ hGf hGm.aestronglyMeasurable
    have e2 : obs γ m c φ f (fun i x => |g i x|) T (Sum.inr (Sum.inr i)) = ∫ x, |G x| ∂qLen γ T :=
      integral_congr_ae (ae_of_all _ fun x => by simp only [hG, abs_mul, Real.abs_exp])
    rw [e1, e2, ← mul_sub, abs_mul, Real.abs_exp]
    calc _ ≤ Real.exp (γ / 2 * s) * (δ * ∫ x, |G x| ∂qLen γ T) :=
          mul_le_mul_of_nonneg_left key (Real.exp_pos _).le
      _ = _ := by ring
  -- together
  have s1 : ∀ i, δ * (∫ z, |φ i z|) ≤ δ * bnd γ m s c φ f g T := fun i => by
    refine mul_le_mul_of_nonneg_left ?_ hδ0
    have := Finset.single_le_sum (f := fun i => ∫ z, |φ i z|) (fun i _ => integral_nonneg fun _ => abs_nonneg _)
      (Finset.mem_univ i)
    unfold bnd
    linarith
  have s2 : ∀ i, δ * (Real.exp (γ * s) * obs γ m c φ (fun i z => |f i z|) g T (Sum.inr (Sum.inl i)))
      ≤ δ * bnd γ m s c φ f g T := fun i => by
    refine mul_le_mul_of_nonneg_left ?_ hδ0
    have := mul_le_mul_of_nonneg_left (Finset.single_le_sum
      (f := fun i => obs γ m c φ (fun i z => |f i z|) g T (Sum.inr (Sum.inl i))) (fun i _ => hbA i)
      (Finset.mem_univ i)) (Real.exp_pos (γ * s)).le
    unfold bnd
    linarith
  have s3 : ∀ i, δ * (Real.exp (γ / 2 * s) * obs γ m c φ f (fun i x => |g i x|) T (Sum.inr (Sum.inr i)))
      ≤ δ * bnd γ m s c φ f g T := fun i => by
    refine mul_le_mul_of_nonneg_left ?_ hδ0
    have := mul_le_mul_of_nonneg_left (Finset.single_le_sum
      (f := fun i => obs γ m c φ f (fun i x => |g i x|) T (Sum.inr (Sum.inr i))) (fun i _ => hbL i)
      (Finset.mem_univ i)) (Real.exp_pos (γ / 2 * s)).le
    unfold bnd
    linarith
  rw [Prod.norm_def, Prod.norm_def, Prod.norm_def]
  refine max_le ((pi_norm_le_iff_of_nonneg hB).2 fun i => ?_) (max_le
    ((pi_norm_le_iff_of_nonneg hB).2 fun i => ?_) (max_le ((pi_norm_le_iff_of_nonneg hB).2 fun i => ?_) ?_))
  · exact (c1 i).trans (s1 i)
  · exact (c2 i).trans (s2 i)
  · exact (c3 i).trans (s3 i)
  · show ‖s - s‖ ≤ _
    simpa using hB

end MoT.Pf.S24_N14
