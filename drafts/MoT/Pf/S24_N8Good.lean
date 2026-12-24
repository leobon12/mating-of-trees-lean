import MoT.Pf.S24_N8Main
import QuantumZipper.Proofs.Probability.BMLLN
import QuantumZipper.Proofs.LQG.VagueUniqueOn
import QuantumZipper.Proofs.LQG.LocalRule

/-! # 24.N8 (c): the almost sure properties of the bead and of the rooted field -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S24_N8

open MoT.Pf.S24_N7

/-! ## Adding a constant to the field: the densities -/

theorem mollifier_contDiff : ContDiff ℝ (⊤ : ℕ∞) radialMollifier := by
  have e : radialMollifier = fun z : ℂ => expNegInvGlue (1 - ‖z‖ ^ 2) := by
    funext z
    unfold radialMollifier expNegInvGlue
    have hn := norm_nonneg z
    by_cases h : ‖z‖ < 1
    · rw [ite_eq_left h, ite_eq_right (by nlinarith)]
    · rw [ite_eq_right h, ite_eq_left (by nlinarith)]
  rw [e]
  exact expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))

theorem mollifier_eq_zero {z : ℂ} (h : 1 ≤ ‖z‖) : radialMollifier z = 0 := by
  unfold radialMollifier
  exact ite_eq_right (not_lt.2 h)

theorem mollifier_nonneg (z : ℂ) : 0 ≤ radialMollifier z := by
  unfold radialMollifier
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

/-- The integral of a scaled and moved mollifier is positive. -/
theorem integral_moll_pos (k : ℝ) (hk : 1 ≤ k) (p : ℂ) : 0 < ∫ w : ℂ, radialMollifier (k * (w - p)) := by
  have hk0 : (0 : ℝ) < k := one_pos.trans_le hk
  have hc : Continuous fun w : ℂ => radialMollifier (k * (w - p)) :=
    mollifier_contDiff.continuous.comp (continuous_const.mul (continuous_id.sub continuous_const))
  refine hc.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := p) ?_ (fun w => mollifier_nonneg _) ?_
  · refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall p 1) fun w hw => ?_
    by_contra h
    rw [Metric.mem_closedBall, dist_eq_norm, not_le] at h
    refine hw (mollifier_eq_zero ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hk0.le]
    nlinarith [norm_nonneg (w - p)]
  · rw [sub_self, mul_zero]
    unfold radialMollifier
    rw [ite_eq_left (by simp)]
    exact (Real.exp_pos _).ne'

theorem integral_bulk : ∫ w : ℂ, bulkBump w = 1 := by
  have h := integral_moll_pos 2 (by norm_num) 0
  simp only [sub_zero, Complex.ofReal_ofNat] at h
  unfold bulkBump
  rw [integral_div]
  exact div_self h.ne'

theorem integral_edge : ∫ w : ℂ, edgeBump w = 1 := by
  have h := integral_moll_pos 4 (by norm_num) (Complex.I / 2)
  simp only [Complex.ofReal_ofNat] at h
  unfold edgeBump
  rw [integral_div]
  exact div_self h.ne'

theorem integral_atScale (ρ : ℂ → ℝ) (x : ℂ) (s : ℝ) : ∫ w, atScale ρ x s w = ∫ w, ρ w := by
  unfold atScale
  rw [integral_const_mul, integral_sub_right_eq_self (μ := volume) (fun w => ρ ((Real.exp s : ℂ) * w)) x]
  have : (fun w : ℂ => ρ ((Real.exp s : ℂ) * w)) = fun w => ρ (Real.exp s • w) := by
    funext w
    rw [Complex.real_smul]
  rw [this, Measure.integral_comp_smul, Complex.finrank_real_complex, smul_eq_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Real.exp s ^ 2)⁻¹), ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero 2 (Real.exp_pos s).ne'), one_mul]

theorem asTest_atScale {U : Window} {ρ : ℂ → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) {K : Set ℂ} (hK : IsCompact K)
    (hsupp : ∀ w, ρ w ≠ 0 → w ∈ K) {x : ℂ} {s : ℝ} (hsub : ∀ w ∈ K, x + (Real.exp (-s) : ℂ) * w ∈ points U) (z : ℂ) :
    asTest U (atScale ρ x s) z = atScale ρ x s z := by
  set L : ℂ → ℂ := fun w => x + (Real.exp (-s) : ℂ) * w
  have hL : IsCompact (L '' K) := hK.image (by fun_prop)
  have hmem : ∀ w, atScale ρ x s w ≠ 0 → w ∈ L '' K := fun w hw => by
    refine ⟨(Real.exp s : ℂ) * (w - x), hsupp _ fun h0 => hw (by rw [atScale, h0, mul_zero]), ?_⟩
    have he : (Real.exp (-s) : ℂ) * (Real.exp s : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one]
    show x + (Real.exp (-s) : ℂ) * ((Real.exp s : ℂ) * (w - x)) = w
    rw [← mul_assoc, he]; ring
  have hts : tsupport (atScale ρ x s) ⊆ L '' K := closure_minimal hmem hL.isClosed
  refine IGBlueprint.Lib.N4_7Inv.asTest_apply_of _ ?_ (HasCompactSupport.of_support_subset_isCompact hL hmem)
    (hts.trans ?_) z
  · have hlin : ContDiff ℝ (⊤ : ℕ∞) fun w : ℂ => (Real.exp s : ℂ) * (w - x) :=
      contDiff_const.mul (contDiff_id.sub contDiff_const)
    exact contDiff_const.mul (hρ.comp hlin)
  · rintro _ ⟨w, hw, rfl⟩
    exact hsub w hw

/-- A constant paired with a scaled bump of total mass one. -/
theorem const_atScale {U : Window} (c : ℝ) {ρ : ℂ → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (h1 : ∫ w, ρ w = 1)
    {K : Set ℂ} (hK : IsCompact K) (hsupp : ∀ w, ρ w ≠ 0 → w ∈ K) {x : ℂ} {s : ℝ}
    (hsub : ∀ w ∈ K, x + (Real.exp (-s) : ℂ) * w ∈ points U) :
    regular U (fun _ => c) (asTest U (atScale ρ x s)) = c := by
  rw [Lib.N25_2.regular_apply (continuousOn_const.locallyIntegrableOn U.isOpen.measurableSet)]
  simp only [asTest_atScale hρ hK hsupp hsub]
  rw [integral_const_mul, integral_atScale, h1, mul_one]

theorem areaDens_const (γ c : ℝ) {U : Window} (h : Fld U) (s : ℝ) (z : ℂ) :
    areaDens γ (h + regular U fun _ => c) s z = Real.exp (γ * c) * areaDens γ h s z := by
  unfold areaDens
  split_ifs with hz
  · have e : (h + regular U fun _ => c) (asTest U (atScale bulkBump z s)) =
        h (asTest U (atScale bulkBump z s)) + c := by
      change h _ + regular U (fun _ => c) _ = _
      congr 1
      refine const_atScale (ρ := bulkBump) c ((mollifier_contDiff.comp (contDiff_const.mul contDiff_id)).div_const _) integral_bulk
        (isCompact_closedBall (0 : ℂ) 1) (fun w hw => ?_) (fun w hw => hz ?_)
      · by_contra h'
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at h'
        refine hw ?_
        rw [bulkBump, mollifier_eq_zero (by rw [norm_mul]; simp; linarith), zero_div]
      · rw [Metric.mem_closedBall, dist_zero_right] at hw
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_of_le_one_right (Real.exp_pos _).le hw
    rw [e, mul_add γ, Real.exp_add (γ * h _)]
    ring
  · rw [mul_zero]

theorem lenDens_const (γ c : ℝ) (h : HField) (s x : ℝ) :
    lenDens γ (h + regular hWin fun _ => c) s x = Real.exp (γ / 2 * c) * lenDens γ h s x := by
  unfold lenDens
  have e : (h + regular hWin fun _ => c) (asTest hWin (atScale edgeBump x s)) =
      h (asTest hWin (atScale edgeBump x s)) + c := by
    change h _ + regular hWin (fun _ => c) _ = _
    congr 1
    refine const_atScale (ρ := edgeBump) c
      ((mollifier_contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).div_const _)
      integral_edge (isCompact_closedBall (Complex.I / 2) (1 / 4)) (fun w hw => ?_) (fun w hw => ?_)
    · by_contra h'
      rw [Metric.mem_closedBall, dist_eq_norm, not_le] at h'
      refine hw ?_
      rw [edgeBump, mollifier_eq_zero (by rw [norm_mul]; simp; linarith), zero_div]
    · rw [Metric.mem_closedBall, dist_eq_norm] at hw
      have h2 := (Complex.abs_im_le_norm _).trans hw
      rw [Complex.sub_im, Complex.div_ofNat_im, Complex.I_im, abs_le] at h2
      show 0 < ((x : ℂ) + (Real.exp (-s) : ℂ) * w).im
      rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul]
      exact mul_pos (Real.exp_pos _) (by linarith [h2.1])
  rw [e, mul_add (γ / 2), Real.exp_add (γ / 2 * h _)]
  ring

/-! ## Adding a constant to the field: the measures -/

theorem areaSeq_const (γ c : ℝ) {U : Window} (h : Fld U) :
    areaSeq γ (h + regular U fun _ => c) = fun j => ENNReal.ofReal (Real.exp (γ * c)) • areaSeq γ h j := by
  funext j
  unfold areaSeq areaApp
  rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  funext z
  rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  simp_rw [areaDens_const]
  rw [intervalIntegral.integral_const_mul]
  ring

theorem lenSeq_const (γ c : ℝ) (h : HField) :
    lenSeq γ (h + regular hWin fun _ => c) = fun j => ENNReal.ofReal (Real.exp (γ / 2 * c)) • lenSeq γ h j := by
  funext j
  unfold lenSeq lenApp
  rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  funext z
  rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  simp_rw [lenDens_const]
  rw [intervalIntegral.integral_const_mul]
  ring

theorem vague_smul {U : Set ℂ} {μs : ℕ → Measure ℂ} {μ : Measure ℂ} (H : QuantumZipper.IsVagueLimitOn U μs μ)
    {k : ℝ≥0∞} (hk : k ≠ ⊤) : QuantumZipper.IsVagueLimitOn U (fun j => k • μs j) (k • μ) := by
  refine ⟨by rw [Measure.smul_apply, H.1, smul_zero], fun K hK hKU => ?_, fun f hf hc hs => ?_⟩
  · rw [Measure.smul_apply]
    exact ENNReal.mul_lt_top hk.lt_top (H.2.1 K hK hKU)
  · simp only [integral_smul_measure]
    exact (H.2.2 f hf hc hs).const_smul _

theorem vagueR_smul {U : Set ℝ} {μs : ℕ → Measure ℝ} {μ : Measure ℝ} (H : QuantumZipper.IsVagueLimitOnR U μs μ)
    {k : ℝ≥0∞} (hk : k ≠ ⊤) : QuantumZipper.IsVagueLimitOnR U (fun j => k • μs j) (k • μ) := by
  refine ⟨by rw [Measure.smul_apply, H.1, smul_zero], fun K hK hKU => ?_, fun f hf hc hs => ?_⟩
  · rw [Measure.smul_apply]
    exact ENNReal.mul_lt_top hk.lt_top (H.2.1 K hK hKU)
  · simp only [integral_smul_measure]
    exact (H.2.2 f hf hc hs).const_smul _

theorem qArea_const (γ c : ℝ) {U : Window} {h : Fld U} (h0 : qArea γ h ≠ 0) :
    qArea γ (h + regular U fun _ => c) = ENNReal.ofReal (Real.exp (γ * c)) • qArea γ h := by
  have he : ∃ μ, QuantumZipper.IsVagueLimitOn (points U) (areaSeq γ h) μ := by
    by_contra H
    refine h0 ?_
    unfold qArea
    rw [dite_eq_right H]
  obtain ⟨μ, hμ⟩ := he
  have H := vague_smul (qArea_eq hμ) (k := ENNReal.ofReal (Real.exp (γ * c))) ENNReal.ofReal_ne_top
  rw [← areaSeq_const] at H
  exact QuantumZipper.isVagueLimitOn_unique U.isOpen (qArea_eq H) H

theorem qLen_const (γ c : ℝ) {h : HField} (h0 : qLen γ h ≠ 0) :
    qLen γ (h + regular hWin fun _ => c) = ENNReal.ofReal (Real.exp (γ / 2 * c)) • qLen γ h := by
  have he : ∃ ν, QuantumZipper.IsVagueLimitOnR {0}ᶜ (lenSeq γ h) ν := by
    by_contra H
    refine h0 ?_
    unfold qLen qLenOn
    rw [dite_eq_right H]
  have H0 : QuantumZipper.IsVagueLimitOnR {0}ᶜ (lenSeq γ h) (qLen γ h) := by
    unfold qLen qLenOn
    rw [dite_eq_left he]
    exact he.choose_spec
  have H := vagueR_smul H0 (k := ENNReal.ofReal (Real.exp (γ / 2 * c))) ENNReal.ofReal_ne_top
  rw [← lenSeq_const] at H
  have he' : ∃ ν, QuantumZipper.IsVagueLimitOnR {0}ᶜ (lenSeq γ (h + regular hWin fun _ => c)) ν := ⟨_, H⟩
  have H' : QuantumZipper.IsVagueLimitOnR {0}ᶜ (lenSeq γ (h + regular hWin fun _ => c))
      (qLen γ (h + regular hWin fun _ => c)) := by
    unfold qLen qLenOn
    rw [dite_eq_left he']
    exact he'.choose_spec
  exact QuantumZipper.LocalRule.isVagueLimitOnR_unique isOpen_compl_singleton H' H

theorem isOpen_half : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im

theorem good_const {γ : ℝ} {h : HField} (G : Good γ h) (c : ℝ) : Good γ (h + regular hWin fun _ => c) := by
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := G
  have hA : qArea γ h ≠ 0 := fun h0 => by
    have := g6 _ isOpen_half ⟨Complex.I, by simp⟩ subset_rfl
    rw [h0] at this
    simp at this
  have hL : qLen γ h ≠ 0 := fun h0 => by
    have := g5 0 1 one_pos
    rw [h0] at this
    simp at this
  have eA := qArea_const γ c hA
  have eL := qLen_const γ c hL
  have kA : ENNReal.ofReal (Real.exp (γ * c)) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have kL : ENNReal.ofReal (Real.exp (γ / 2 * c)) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  refine ⟨fun s => ?_, ?_, fun t => ?_, fun z => ?_, fun p q hpq => ?_, fun V hV hne hVH => ?_⟩
  · have e : bankTotal γ (h + regular hWin fun _ => c) s =
        ENNReal.ofReal (Real.exp (γ / 2 * c)) * bankTotal γ h s := by
      unfold bankTotal bankLen
      rw [eL, Measure.map_smul, Measure.restrict_smul, Measure.smul_apply, smul_eq_mul]
      exact (measurable_const_mul _).aemeasurable
    rw [e]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (g1 s)
  · rw [eA, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top g2
  · rw [eL, Measure.smul_apply, g3, smul_zero]
  · rw [eA, Measure.smul_apply, g4, smul_zero]
  · rw [eL, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_pos kL (g5 p q hpq).ne'
  · rw [eA, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_pos kA (g6 V hV hne hVH).ne'

/-! ## The properties are Borel -/

theorem noAtom_iff {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] (ν : Measure α) :
    (∀ t, ν {t} = 0) ↔ (∀ᵐ t ∂ν, ν {t} = 0) := by
  refine ⟨fun h => ae_of_all _ h, fun h t => ?_⟩
  by_contra h0
  refine h0 (measure_mono_null (fun s hs => ?_) (ae_iff.1 h))
  rw [mem_singleton_iff] at hs
  subst hs
  exact h0

/-- Having no atoms is a Borel property of an s-finite kernel. -/
theorem meas_noAtom {X α : Type*} [MeasurableSpace X] [MeasurableSpace α] [MeasurableEq α]
    (κ : Kernel X α) [IsSFiniteKernel κ] : MeasurableSet {x | ∀ t, κ x {t} = 0} := by
  have mf : Measurable fun p : X × α => κ p.1 {p.2} := by
    have hS : MeasurableSet {q : (X × α) × α | q.2 = q.1.2} :=
      measurableSet_eq_fun measurable_snd (measurable_snd.comp measurable_fst)
    exact Kernel.measurable_kernel_prodMk_left (κ := κ.comap Prod.fst measurable_fst) hS
  have mg : Measurable fun x => ∫⁻ t, κ x {t} ∂κ x :=
    Measurable.lintegral_kernel_prod_right (κ := κ) (f := fun x t => κ x {t}) mf
  have e : {x | ∀ t, κ x {t} = 0} = {x | ∫⁻ t, κ x {t} ∂κ x = 0} := by
    ext x
    show (∀ t, κ x {t} = 0) ↔ ∫⁻ t, κ x {t} ∂κ x = 0
    rw [noAtom_iff, lintegral_eq_zero_iff (f := fun t => κ x {t}) (mf.comp measurable_prodMk_left)]
    rfl
  rw [e]
  exact mg (measurableSet_singleton 0)

/-- The same for the finite values of a Borel family of measures. -/
theorem meas_noAtom_fin {X α : Type*} [MeasurableSpace X] [MeasurableSpace α] [MeasurableEq α]
    {m : X → Measure α} (hm : Measurable m) : MeasurableSet {x | m x univ < ⊤ ∧ ∀ t, m x {t} = 0} := by
  have mu : Measurable fun x => m x univ := (Measure.measurable_coe MeasurableSet.univ).comp hm
  let κ : Kernel X α := ⟨fun x => (m x univ)⁻¹ • m x, by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [Measure.smul_apply, smul_eq_mul]
    exact mu.inv.mul ((Measure.measurable_coe hs).comp hm)⟩
  have : IsFiniteKernel κ := ⟨1, ENNReal.one_lt_top, fun x => by
    show (m x univ)⁻¹ * m x univ ≤ 1
    exact ENNReal.inv_mul_le_one _⟩
  have e : {x | m x univ < ⊤ ∧ ∀ t, m x {t} = 0} = {x | m x univ < ⊤} ∩ {x | ∀ t, κ x {t} = 0} := by
    ext x
    refine and_congr_right fun hx => forall_congr' fun t => ?_
    show _ ↔ (m x univ)⁻¹ * m x {t} = 0
    rw [mul_eq_zero, ENNReal.inv_eq_zero, or_iff_right hx.ne]
  rw [e]
  exact (measurableSet_lt mu measurable_const).inter (meas_noAtom κ)

theorem meas_bankTotal {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (s : Side) : Measurable fun h => bankTotal γ h s := by
  have e : (fun h => bankTotal γ h s) = fun h => qLen γ h ((fun x => s.sign * x) ⁻¹' Ioi 0) := by
    funext h
    unfold bankTotal bankLen
    rw [Measure.restrict_apply_univ, Measure.map_apply (measurable_const_mul _) measurableSet_Ioi]
  rw [e]
  exact (Measure.measurable_coe (measurableSet_Ioi.preimage (measurable_const_mul _))).comp (measurable_qLen hγ)

theorem meas_Good {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : MeasurableSet {h : HField | Good γ h} := by
  have mA : Measurable (qArea γ : HField → Measure ℂ) := (anc_3_1 hγ).2.2.1 hWin
  have mL := measurable_qLen hγ
  have s1 : MeasurableSet {h : HField | ∀ s : Side, bankTotal γ h s < ⊤} := by
    have e : {h : HField | ∀ s : Side, bankTotal γ h s < ⊤} =
        {h | bankTotal γ h .left < ⊤} ∩ {h | bankTotal γ h .right < ⊤} := by
      ext h
      exact ⟨fun H => ⟨H _, H _⟩, fun H t => by cases t; exacts [H.1, H.2]⟩
    rw [e]
    exact (measurableSet_lt (meas_bankTotal hγ _) measurable_const).inter
      (measurableSet_lt (meas_bankTotal hγ _) measurable_const)
  have s2 := meas_noAtom_fin mA
  have s3 : MeasurableSet {h : HField | ∀ t : ℝ, qLen γ h {t} = 0} := by
    have := lenKer hγ
    exact meas_noAtom (X := HField) (α := ℝ) (lenKer hγ)
  have s4 : MeasurableSet {h : HField | ∀ p q : ℚ, (p : ℝ) < q → 0 < qLen γ h (Ioo (p : ℝ) q)} := by
    simp only [setOf_forall]
    exact MeasurableSet.iInter fun p => MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ =>
      measurableSet_lt measurable_const ((Measure.measurable_coe measurableSet_Ioo).comp mL)
  have s5 : MeasurableSet {h : HField | ∀ B ∈ TopologicalSpace.countableBasis ℂ, B.Nonempty →
      B ⊆ {z | 0 < z.im} → 0 < qArea γ h B} := by
    simp only [setOf_forall]
    refine MeasurableSet.biInter (TopologicalSpace.countable_countableBasis ℂ) fun B hB => ?_
    exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => measurableSet_lt measurable_const
      ((Measure.measurable_coe (TopologicalSpace.isOpen_of_mem_countableBasis hB).measurableSet).comp mA)
  have e : {h : HField | Good γ h} = {h | ∀ s : Side, bankTotal γ h s < ⊤} ∩
      {h | qArea γ h univ < ⊤ ∧ ∀ z, qArea γ h {z} = 0} ∩ {h | ∀ t : ℝ, qLen γ h {t} = 0} ∩
      {h | ∀ p q : ℚ, (p : ℝ) < q → 0 < qLen γ h (Ioo (p : ℝ) q)} ∩
      {h | ∀ B ∈ TopologicalSpace.countableBasis ℂ, B.Nonempty → B ⊆ {z | 0 < z.im} → 0 < qArea γ h B} := by
    ext h
    constructor
    · rintro ⟨g1, g2, g3, g4, g5, g6⟩
      exact ⟨⟨⟨⟨g1, g2, g4⟩, g3⟩, fun p q hpq => g5 _ _ hpq⟩,
        fun B hB hne hBH => g6 B (TopologicalSpace.isOpen_of_mem_countableBasis hB) hne hBH⟩
    · rintro ⟨⟨⟨⟨g1, g2, g4⟩, g3⟩, g5⟩, g6⟩
      refine ⟨g1, g2, g3, g4, fun p q hpq => ?_, fun V hV hne hVH => ?_⟩
      · obtain ⟨p', h1, h2⟩ := exists_rat_btwn hpq
        obtain ⟨q', h3, h4⟩ := exists_rat_btwn h2
        exact (g5 p' q' h3).trans_le (measure_mono (Ioo_subset_Ioo h1.le h4.le))
      · obtain ⟨z, hz⟩ := hne
        obtain ⟨B, hB, hzB, hBV⟩ :=
          (TopologicalSpace.isBasis_countableBasis ℂ).exists_subset_of_mem_open hz hV
        exact (g6 B hB ⟨z, hzB⟩ (hBV.trans hVH)).trans_le (measure_mono hBV)
  rw [e]
  exact (((s1.inter s2).inter s3).inter s4).inter s5

/-! ## The rules of length and area for a lateral field plus a radial process -/

theorem radField_eq (γ : ℝ) (X : ℝ → ℝ) (Y : HField) :
    radField γ X Y = Y + regular hWin fun z => X (Real.log ‖z‖) - MoT.Q γ * Real.log ‖z‖ := rfl

/-- `qLen` and `qArea` of `Y + v` against those of `Y`, on subsets. -/
theorem qLen_add {γ : ℝ} {Y : HField} (H : EdgeRule γ hWin {0}ᶜ Y) {v : ℂ → ℝ}
    (hv : ContinuousOn v (points hWin ∪ onLine {0}ᶜ)) {B : Set ℝ} (hB : MeasurableSet B) (h0 : B ⊆ {0}ᶜ) :
    qLen γ (Y + regular hWin v) B = ∫⁻ x in B, ENNReal.ofReal (Real.exp (γ / 2 * v x)) ∂edgeLen γ {0}ᶜ Y := by
  have H1 := H v hv hWin _ _ _ (edgeChart_dil one_pos)
  have e0 : chg γ hWin (fun z => ((1 : ℝ) : ℂ) * z) (Y + regular hWin v) = Y + regular hWin v := seen_one γ _
  rw [e0] at H1
  rw [qLen_eq_edgeLen, H1.2.2 B h0 hB]
  simp only [one_mul, image_id']

theorem qArea_add {γ : ℝ} {Y : HField} (H : AreaRule γ hWin Y) {v : ℂ → ℝ} (hv : ContinuousOn v (points hWin))
    {B : Set ℂ} (hB : MeasurableSet B) (h0 : B ⊆ points hWin) :
    qArea γ (Y + regular hWin v) B = ∫⁻ z in B, ENNReal.ofReal (Real.exp (γ * v z)) ∂qArea γ Y := by
  have H1 := H v hv hWin _ (conf_dil one_pos)
  have e0 : chg γ hWin (fun z => ((1 : ℝ) : ℂ) * z) (Y + regular hWin v) = Y + regular hWin v := seen_one γ _
  rw [e0] at H1
  rw [H1.2.2 B h0 hB]
  simp only [Complex.ofReal_one, one_mul, image_id']

/-- **The almost sure properties** of `Y + v`, seen from any point of the scale, if the total length and area are finite. -/
theorem good_seen {γ : ℝ} {Y : HField} (HA : AreaRule γ hWin Y) (HE : EdgeRule γ hWin {0}ᶜ Y) {v : ℂ → ℝ}
    (hv : ContinuousOn v (points hWin ∪ onLine {0}ᶜ)) (hL : qLen γ (Y + regular hWin v) univ < ⊤)
    (hM : qArea γ (Y + regular hWin v) univ < ⊤) {t : ℝ} (ht : 0 < t) :
    Good γ (seen γ t (Y + regular hWin v)) := by
  have hv' : ContinuousOn v (points hWin) := hv.mono subset_union_left
  have A := HA v hv' hWin _ (conf_dil ht)
  have A1 := HA v hv' hWin _ (conf_dil one_pos)
  have E := HE v hv hWin _ _ _ (edgeChart_dil ht)
  have e0 : chg γ hWin (fun z => ((1 : ℝ) : ℂ) * z) (Y + regular hWin v) = Y + regular hWin v := seen_one γ _
  have et : chg γ hWin (fun z => (t : ℂ) * z) (Y + regular hWin v) = seen γ t (Y + regular hWin v) := rfl
  rw [et] at A E
  rw [e0] at A1
  rw [← qLen_eq_edgeLen] at E
  have eL := qLen_seen HE hv ht
  have hm : Measurable fun x : ℝ => x / t := measurable_id.div_const t
  refine ⟨fun s => ?_, ?_, fun s => ?_, A.2.1.1, fun p q hpq => ?_, fun V hV hne hVH => A.2.1.2 V hVH hV hne⟩
  · have le : bankTotal γ (seen γ t (Y + regular hWin v)) s ≤ qLen γ (seen γ t (Y + regular hWin v)) univ := by
      unfold bankTotal bankLen
      rw [Measure.restrict_apply_univ, Measure.map_apply (measurable_const_mul _) measurableSet_Ioi]
      exact measure_mono (subset_univ _)
    refine le.trans_lt ?_
    rwa [eL, Measure.map_apply hm MeasurableSet.univ, preimage_univ]
  · have e : qArea γ (seen γ t (Y + regular hWin v)) univ = qArea γ (Y + regular hWin v) (points hWin) := by
      have hz : qArea γ (seen γ t (Y + regular hWin v)) (points hWin)ᶜ = 0 := A.1.1
      have hU : MeasurableSet (points hWin) := hWin.isOpen.measurableSet
      rw [← measure_add_measure_compl hU, hz, add_zero, A.2.2 _ subset_rfl hU, image_dil ht,
        qArea_add HA hv' hU subset_rfl]
    rw [e]
    exact (measure_mono (subset_univ _)).trans_lt hM
  · by_cases hs : s = 0
    · subst hs
      have := E.1.1
      rwa [compl_compl] at this
    · exact E.2.1.1 s
  · have key : ∀ p q : ℝ, p < q → 0 ≤ p ∨ q ≤ 0 → 0 < qLen γ (seen γ t (Y + regular hWin v)) (Ioo p q) := by
      intro p q hpq h
      refine E.2.1.2 _ (fun x hx h0 => ?_) isOpen_Ioo (nonempty_Ioo.2 hpq)
      rw [mem_singleton_iff] at h0
      subst h0
      rcases h with h | h
      · exact absurd hx.1 (not_lt.2 h)
      · exact absurd hx.2 (not_lt.2 h)
    rcases le_or_gt 0 p with h | h
    · exact key p q hpq (Or.inl h)
    · have h' : p < min q 0 := lt_min hpq h
      exact (key p _ h' (Or.inr (min_le_right _ _))).trans_le (measure_mono (Ioo_subset_Ioo_right (min_le_left _ _)))

/-! ## The radial part goes down linearly -/

theorem ae_condPos_ge (a : ℝ) (ha : 0 < a) : ∀ᵐ c ∂(Measure.pi fun _ : Fin 3 => wiener),
    ∃ K : ℝ, ∀ s : ℝ≥0, a / 2 * s - K ≤ condPos 2 a c s := by
  have h1 : ∀ᵐ w ∂wiener, Tendsto (fun t : ℝ≥0 => (t : ℝ)⁻¹ * w t) atTop (𝓝 0) :=
    QuantumZipper.BMLLN.ae_tendsto_div_atTop isWiener_wiener
  have h3 := (measurePreserving_eval (fun _ : Fin 3 => wiener) 0).quasiMeasurePreserving.ae h1
  filter_upwards [h3] with c hc
  have h2 : (0 : ℝ) < a / (2 * √2) := div_pos ha (mul_pos two_pos (Real.sqrt_pos.2 two_pos))
  obtain ⟨T0, hT⟩ := eventually_atTop.1 (hc.eventually (eventually_gt_nhds (neg_lt_zero.2 h2)))
  set T := max T0 1 with hTdef
  refine ⟨a / 2 * T, fun s => ?_⟩
  rcases le_total T s with h | h
  · have hb : -(a / (2 * √2) * s) ≤ c 0 s := by
      have hs : (0 : ℝ) < s := by exact_mod_cast lt_of_lt_of_le one_pos ((le_max_right _ _).trans h)
      have := mul_lt_mul_of_pos_left (hT s ((le_max_left _ _).trans h)) hs
      simp only [Function.eval] at this
      rw [mul_inv_cancel_left₀ hs.ne'] at this
      linarith
    have h5 : √2 * (-(a / (2 * √2) * s)) = -(a / 2 * s) := by
      have : √2 ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
      field_simp
    have h6 : √2 * c 0 s + a * s ≤ condPos 2 a c s := by
      unfold condPos
      refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
      nlinarith [sq_nonneg (c 1 s), sq_nonneg (c 2 s)]
    have h7 := mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg 2)
    have h8 : 0 ≤ a / 2 * (T : ℝ) := mul_nonneg (by linarith) T.coe_nonneg
    linarith
  · have h9 : a / 2 * (s : ℝ) ≤ a / 2 * T := mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by linarith)
    have := condPos_nonneg 2 a c s
    linarith

theorem ae_radial (a : ℝ) (ha : 0 < a) : ∀ᵐ b ∂twoSided, Zer b ∧ ∃ K : ℝ, ∀ x, hat 2 a b x ≤ K - a / 2 * |x| := by
  have h3 := ae_condPos_ge a ha
  have h4 : ∀ᵐ b ∂twoSided, (∃ K : ℝ, ∀ s : ℝ≥0, a / 2 * s - K ≤ condPos 2 a b.2.1 s) ∧
      ∃ K : ℝ, ∀ s : ℝ≥0, a / 2 * s - K ≤ condPos 2 a b.2.2 s := by
    unfold twoSided
    refine Measure.quasiMeasurePreserving_snd.ae (p := fun c : (Fin 3 → HalfPath) × (Fin 3 → HalfPath) =>
      (∃ K : ℝ, ∀ s : ℝ≥0, a / 2 * s - K ≤ condPos 2 a c.1 s) ∧
        ∃ K : ℝ, ∀ s : ℝ≥0, a / 2 * s - K ≤ condPos 2 a c.2 s) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h3, Measure.quasiMeasurePreserving_snd.ae h3] with c x y
      using ⟨x, y⟩
  filter_upwards [zer_ae, h4] with b hz ⟨⟨K1, h1⟩, ⟨K2, h2⟩⟩
  refine ⟨hz, max K1 K2, fun x => ?_⟩
  unfold hat
  split_ifs with hx
  · have := h2 x.toNNReal
    rw [Real.coe_toNNReal x hx] at this
    rw [abs_of_nonneg hx]
    linarith [le_max_right K1 K2]
  · have hx' : 0 ≤ -x := by linarith
    have := h1 (-x).toNNReal
    rw [Real.coe_toNNReal _ hx'] at this
    rw [abs_of_nonpos (by linarith : x ≤ 0)]
    linarith [le_max_left K1 K2]

/-! ## The total length and area are finite -/

theorem tsum_exp_abs {k : ℝ} (hk : 0 < k) : ∑' n : ℤ, ENNReal.ofReal (Real.exp (-k * |(n : ℝ)|)) ≠ ⊤ := by
  have h : Summable fun n : ℕ => Real.exp (n * -k) := Real.summable_exp_nat_mul_iff.2 (neg_lt_zero.2 hk)
  have s : Summable fun n : ℤ => Real.exp (-k * |(n : ℝ)|) := by
    refine summable_int_iff_summable_nat_and_neg.2 ⟨?_, ?_⟩ <;>
    · refine h.congr fun n => ?_
      rw [show |(_ : ℝ)| = (n : ℝ) by simp, mul_comm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => (Real.exp_pos _).le) s]
  exact ENNReal.ofReal_ne_top

theorem tsum_ne_top_of_rpow {ι : Type*} {f : ι → ℝ≥0∞} {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (h : ∑' i, f i ^ q ≠ ⊤) : ∑' i, f i ≠ ⊤ := by
  set S := ∑' i, f i ^ q with hS
  have le : ∀ i, f i ≤ S ^ (1 - q) / S ^ (1 - q) * 0 + (S ^ q⁻¹) ^ (1 - q) * f i ^ q := by
    intro i
    rw [mul_zero, zero_add]
    have h1 : f i ≤ S ^ q⁻¹ := by
      have := ENNReal.rpow_le_rpow (ENNReal.le_tsum (f := fun i => f i ^ q) i) (inv_nonneg.2 hq.le)
      rwa [ENNReal.rpow_rpow_inv hq.ne'] at this
    calc f i = f i ^ ((1 - q) + q) := by rw [sub_add_cancel, ENNReal.rpow_one]
      _ = f i ^ (1 - q) * f i ^ q := ENNReal.rpow_add_of_nonneg _ _ (by linarith) hq.le
      _ ≤ _ := mul_le_mul' (ENNReal.rpow_le_rpow h1 (by linarith)) le_rfl
  simp only [mul_zero, zero_add] at le
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum le)
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith)
    (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 hq.le) h)) h

/-- The radial bound on the unit band `[n, n+1]` of the logarithm. -/
theorem radial_band {X : C(ℝ, ℝ)} {K c : ℝ} (hc : 0 < c) (hX : ∀ x, X x ≤ K - c * |x|) (n : ℤ) {l : ℝ}
    (h1 : (n : ℝ) ≤ l) (h2 : l ≤ n + 1) : X l ≤ K + c - c * |(n : ℝ)| := by
  have h3 : |(n : ℝ)| - 1 ≤ |l| := by
    have := abs_sub_abs_le_abs_sub (n : ℝ) l
    have h4 : |(n : ℝ) - l| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    linarith
  have := mul_le_mul_of_nonneg_left h3 hc.le
  have := hX l
  nlinarith

/-- The two intervals of the line at the scales `e^n` to `e^(n+1)`. -/
def ann (n : ℤ) : Set ℝ := {x | |x| ∈ Icc (Real.exp n) (Real.exp (n + 1))}

theorem meas_ann (n : ℤ) : MeasurableSet (ann n) := measurableSet_Icc.preimage continuous_abs.measurable

theorem ann_ne (n : ℤ) : ann n ⊆ {0}ᶜ := fun x hx h0 => by
  rw [mem_singleton_iff] at h0
  have := hx.1
  rw [h0, abs_zero] at this
  exact (Real.exp_pos _).not_ge this

theorem log_mem {n : ℤ} {r : ℝ} (hr : r ∈ Icc (Real.exp n) (Real.exp (n + 1))) :
    (n : ℝ) ≤ Real.log r ∧ Real.log r ≤ n + 1 := by
  have h0 : 0 < r := (Real.exp_pos _).trans_le hr.1
  exact ⟨(Real.le_log_iff_exp_le h0).2 hr.1, (Real.log_le_iff_le_exp h0).2 hr.2⟩

theorem mem_floor {r : ℝ} (hr : 0 < r) :
    r ∈ Icc (Real.exp (⌊Real.log r⌋ : ℤ)) (Real.exp ((⌊Real.log r⌋ : ℤ) + 1)) :=
  ⟨(Real.le_log_iff_exp_le hr).1 (Int.floor_le _), (Real.log_le_iff_le_exp hr).1 (Int.lt_floor_add_one _).le⟩

theorem latField_eq (γ : ℝ) (Y : HField) : latField γ Y = radField γ (0 : C(ℝ, ℝ)) Y := rfl

theorem meas_latField (γ : ℝ) : Measurable fun Y : HField => latField γ Y :=
  (measurable_radField γ).comp (measurable_prodMk_left (x := (0 : C(ℝ, ℝ))))

theorem ae_len_sum {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {k : ℝ} (hk : 0 < k) : ∀ᵐ Y ∂muY,
    ∑' n : ℤ, ENNReal.ofReal (Real.exp (-k * |(n : ℝ)|)) * qLen γ (latField γ Y) (ann n) ≠ ⊤ := by
  obtain ⟨C, hC, hb⟩ := (anc_3_1 hγ).2.2.2.2.2.2.2.2.2.2
  have mq : ∀ B : Set ℝ, MeasurableSet B → Measurable fun Y => qLen γ (latField γ Y) B := fun B hB =>
    (Measure.measurable_coe hB).comp ((measurable_qLen hγ).comp (meas_latField γ))
  have m : ∀ n : ℤ, Measurable fun Y =>
      ENNReal.ofReal (Real.exp (-k * |(n : ℝ)|)) * qLen γ (latField γ Y) (ann n) := fun n =>
    (mq _ (meas_ann n)).const_mul _
  have mean : ∀ n : ℤ, ∫⁻ Y, qLen γ (latField γ Y) (ann n) ∂muY ≤ C + C := by
    intro n
    have bank : ∀ (s : Side) (Y : HField), bankLen γ (latField γ Y) s (Icc (Real.exp n) (Real.exp (n + 1))) =
        qLen γ (latField γ Y) ((fun x => s.sign * x) ⁻¹' Icc (Real.exp n) (Real.exp (n + 1))) := by
      intro s Y
      unfold bankLen
      rw [Measure.restrict_apply measurableSet_Icc,
        inter_eq_left.2 (show Icc (Real.exp n) (Real.exp (n + 1)) ⊆ Ioi 0 from
          fun x hx => (Real.exp_pos _).trans_le hx.1),
        Measure.map_apply (measurable_const_mul _) measurableSet_Icc]
    have sub : ∀ Y : HField, qLen γ (latField γ Y) (ann n) ≤
        bankLen γ (latField γ Y) .left (Icc (Real.exp n) (Real.exp (n + 1))) +
          bankLen γ (latField γ Y) .right (Icc (Real.exp n) (Real.exp (n + 1))) := by
      intro Y
      rw [bank, bank]
      refine (measure_mono (show ann n ⊆ (fun y : ℝ => Side.left.sign * y) ⁻¹' Icc (Real.exp n) (Real.exp (n + 1)) ∪
        (fun y : ℝ => Side.right.sign * y) ⁻¹' Icc (Real.exp n) (Real.exp (n + 1)) from fun x hx' => ?_)).trans
        (measure_union_le _ _)
      have hx : |x| ∈ Icc (Real.exp n) (Real.exp (n + 1)) := hx'
      rcases le_total 0 x with h | h
      · rw [abs_of_nonneg h] at hx
        refine Or.inr ?_
        show Side.right.sign * x ∈ Icc (Real.exp n) (Real.exp (n + 1))
        simpa [Side.sign] using hx
      · rw [abs_of_nonpos h] at hx
        refine Or.inl ?_
        show Side.left.sign * x ∈ Icc (Real.exp n) (Real.exp (n + 1))
        simpa [Side.sign] using hx
    refine (lintegral_mono sub).trans ?_
    have ml : Measurable fun Y => bankLen γ (latField γ Y) .left (Icc (Real.exp n) (Real.exp (n + 1))) := by
      simp only [bank]
      exact mq _ (measurableSet_Icc.preimage (measurable_const_mul _))
    rw [lintegral_add_left ml]
    exact add_le_add (hb .left n) (hb .right n)
  have fin : ∫⁻ Y, ∑' n : ℤ, ENNReal.ofReal (Real.exp (-k * |(n : ℝ)|)) * qLen γ (latField γ Y) (ann n) ∂muY ≠ ⊤ := by
    rw [lintegral_tsum fun n => (m n).aemeasurable]
    refine ne_top_of_le_ne_top (b := ∑' n : ℤ, ENNReal.ofReal (Real.exp (-k * |(n : ℝ)|)) * (C + C)) ?_
      (ENNReal.tsum_le_tsum fun n => ?_)
    · rw [ENNReal.tsum_mul_right]
      exact ENNReal.mul_ne_top (tsum_exp_abs hk) (ENNReal.add_ne_top.2 ⟨hC.ne, hC.ne⟩)
    · rw [lintegral_const_mul _ (mq _ (meas_ann n))]
      exact mul_le_mul' le_rfl (mean n)
  filter_upwards [ae_lt_top (Measurable.ennreal_tsum m) fin] with Y hY using hY.ne

theorem ae_area_sum {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {k : ℝ} (hk : 0 < k) : ∀ᵐ Y ∂muY,
    ∑' n : ℤ, ENNReal.ofReal (Real.exp (-k * |(n : ℝ)|)) * qArea γ (latField γ Y) (band n) ≠ ⊤ := by
  have hm : 0 < min 1 (2 / γ ^ 2) := lt_min one_pos (div_pos two_pos (pow_pos hγ.1 2))
  set q : ℝ := min 1 (2 / γ ^ 2) / 2 with hq
  have hq0 : 0 < q := by rw [hq]; linarith
  have hq1 : q ≤ 1 := by rw [hq]; linarith [min_le_left (1 : ℝ) (2 / γ ^ 2)]
  obtain ⟨C, hC, hb⟩ := ((anc_3_1 hγ).2.2.2.2.2.2.2.2.1 q hq0 (by rw [hq]; linarith)).2
  have mb : ∀ n : ℤ, MeasurableSet (band n) := fun n => measurableSet_Icc.preimage continuous_norm.measurable
  have mq : ∀ n : ℤ, Measurable fun Y => qArea γ (latField γ Y) (band n) ^ q := fun n =>
    ((Measure.measurable_coe (mb n)).comp (((anc_3_1 hγ).2.2.1 hWin).comp (meas_latField γ))).pow_const q
  have pw : ∀ (n : ℤ) (Y : HField), (ENNReal.ofReal (Real.exp (-k * |(n : ℝ)|)) * qArea γ (latField γ Y) (band n)) ^ q =
      ENNReal.ofReal (Real.exp (-(k * q) * |(n : ℝ)|)) * qArea γ (latField γ Y) (band n) ^ q := by
    intro n Y
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
    congr 3
    ring
  have fin : ∫⁻ Y, ∑' n : ℤ, ENNReal.ofReal (Real.exp (-(k * q) * |(n : ℝ)|)) *
      qArea γ (latField γ Y) (band n) ^ q ∂muY ≠ ⊤ := by
    rw [lintegral_tsum fun n => ((mq n).const_mul _).aemeasurable]
    refine ne_top_of_le_ne_top (b := ∑' n : ℤ, ENNReal.ofReal (Real.exp (-(k * q) * |(n : ℝ)|)) * C) ?_
      (ENNReal.tsum_le_tsum fun n => ?_)
    · rw [ENNReal.tsum_mul_right]
      exact ENNReal.mul_ne_top (tsum_exp_abs (mul_pos hk hq0)) hC.ne
    · rw [lintegral_const_mul _ (mq n)]
      exact mul_le_mul' le_rfl (hb n)
  filter_upwards [ae_lt_top (Measurable.ennreal_tsum fun n => (mq n).const_mul _) fin] with Y hY
  refine tsum_ne_top_of_rpow hq0 hq1 ?_
  simp only [pw]
  exact hY.ne

/-- For almost every lateral field: every radial path which goes down linearly gives finite length and area. -/
theorem ae_lateral {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {c : ℝ} (hc : 0 < c) : ∀ᵐ Y ∂muY,
    AreaRule γ hWin Y ∧ EdgeRule γ hWin {0}ᶜ Y ∧ ∀ X : C(ℝ, ℝ), (∃ K, ∀ x, X x ≤ K - c * |x|) →
      qLen γ (radField γ X Y) univ < ⊤ ∧ qArea γ (radField γ X Y) univ < ⊤ := by
  have hA : ∀ᵐ Y ∂muY, AreaRule γ hWin Y := (anc_3_1 hγ).1 hWin muY ((anc_3_text_fields hγ).2.2.2.1.1)
  filter_upwards [hA, lateral_rule hγ, ae_len_sum hγ (k := γ / 2 * c) (mul_pos (half_pos hγ.1) hc),
    ae_area_sum hγ (k := γ * c) (mul_pos hγ.1 hc)] with Y HA HE SL SA
  refine ⟨HA, HE, fun X ⟨K, hX⟩ => ⟨?_, ?_⟩⟩
  · have le : ∀ n : ℤ, qLen γ (radField γ X Y) (ann n) ≤ ENNReal.ofReal (Real.exp (γ / 2 * (K + c))) *
        (ENNReal.ofReal (Real.exp (-(γ / 2 * c) * |(n : ℝ)|)) * qLen γ (latField γ Y) (ann n)) := by
      intro n
      rw [latField_eq, radField_eq, radField_eq, qLen_add HE (cont_radial γ X) (meas_ann n) (ann_ne n),
        qLen_add HE (cont_radial γ 0) (meas_ann n) (ann_ne n), ← mul_assoc,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ((ae_restrict_iff' (meas_ann n)).2 (ae_of_all _ fun x hx => ?_))
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      have hl := log_mem (n := n) hx
      have hR := radial_band hc hX n hl.1 hl.2
      have := mul_le_mul_of_nonneg_left hR (half_pos hγ.1).le
      simp only [Complex.norm_real, Real.norm_eq_abs, ContinuousMap.zero_apply]
      nlinarith
    have z : qLen γ (radField γ X Y) {0} = 0 := by
      rw [radField_eq, qLen_eq_edgeLen]
      have H1 := HE _ (cont_radial γ X) hWin _ _ _ (edgeChart_dil one_pos)
      have e0 : ∀ h : HField, chg γ hWin (fun z => ((1 : ℝ) : ℂ) * z) h = h := seen_one γ
      rw [e0] at H1
      have := H1.1.1
      rwa [compl_compl] at this
    have cov : (univ : Set ℝ) ⊆ {0} ∪ ⋃ n : ℤ, ann n := by
      intro x _
      by_cases h : x = 0
      · exact Or.inl h
      · exact Or.inr (mem_iUnion.2 ⟨_, mem_floor (abs_pos.2 h)⟩)
    refine (measure_mono cov).trans_lt ((measure_union_le _ _).trans_lt ?_)
    rw [z, zero_add]
    refine (measure_iUnion_le _).trans_lt ((ENNReal.tsum_le_tsum le).trans_lt ?_)
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top SL.lt_top
  · have hU : MeasurableSet (points hWin) := hWin.isOpen.measurableSet
    have mb : ∀ n : ℤ, MeasurableSet (band n) := fun n => measurableSet_Icc.preimage continuous_norm.measurable
    have cX : ∀ W : C(ℝ, ℝ), ContinuousOn (fun z : ℂ => W (Real.log ‖z‖) - MoT.Q γ * Real.log ‖z‖) (points hWin) :=
      fun W => (cont_radial γ W).mono subset_union_left
    have le : ∀ n : ℤ, qArea γ (radField γ X Y) (points hWin ∩ band n) ≤ ENNReal.ofReal (Real.exp (γ * (K + c))) *
        (ENNReal.ofReal (Real.exp (-(γ * c) * |(n : ℝ)|)) * qArea γ (latField γ Y) (band n)) := by
      intro n
      have mS := hU.inter (mb n)
      refine le_trans ?_ (mul_le_mul' le_rfl (mul_le_mul' le_rfl
        (measure_mono (inter_subset_right (s := points hWin) (t := band n)))))
      rw [latField_eq, radField_eq, radField_eq, qArea_add HA (cX X) mS inter_subset_left,
        qArea_add HA (cX 0) mS inter_subset_left, ← mul_assoc,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ((ae_restrict_iff' mS).2 (ae_of_all _ fun z hz => ?_))
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      have hl := log_mem (n := n) hz.2
      have hR := radial_band hc hX n hl.1 hl.2
      have := mul_le_mul_of_nonneg_left hR hγ.1.le
      simp only [ContinuousMap.zero_apply]
      nlinarith
    have z : qArea γ (radField γ X Y) (points hWin)ᶜ = 0 := by
      have H1 := HA _ (cX X) hWin _ (conf_dil one_pos)
      have e0 : ∀ h : HField, chg γ hWin (fun z => ((1 : ℝ) : ℂ) * z) h = h := seen_one γ
      rw [e0] at H1
      exact H1.1.1
    have cov : (points hWin) ⊆ ⋃ n : ℤ, points hWin ∩ band n := by
      intro w hw
      exact mem_iUnion.2 ⟨_, hw, mem_floor (norm_pos_iff.2 (ne_zero_of_mem hw))⟩
    rw [← measure_add_measure_compl hU, z, add_zero]
    refine (measure_mono cov).trans_lt ((measure_iUnion_le _).trans_lt ((ENNReal.tsum_le_tsum le).trans_lt ?_))
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top SA.lt_top

theorem good_radField {γ : ℝ} {Y : HField} {c : ℝ}
    (H : AreaRule γ hWin Y ∧ EdgeRule γ hWin {0}ᶜ Y ∧ ∀ X : C(ℝ, ℝ), (∃ K, ∀ x, X x ≤ K - c * |x|) →
      qLen γ (radField γ X Y) univ < ⊤ ∧ qArea γ (radField γ X Y) univ < ⊤)
    (X : C(ℝ, ℝ)) (hX : ∃ K, ∀ x, X x ≤ K - c * |x|) {t : ℝ} (ht : 0 < t) : Good γ (seen γ t (radField γ X Y)) := by
  obtain ⟨HA, HE, HF⟩ := H
  obtain ⟨hL, hM⟩ := HF X hX
  exact good_seen HA HE (cont_radial γ X) hL hM ht

/-! ## The bead -/

/-- A Borel form of the field of a bead. -/
def beadB (γ a : ℝ) (p : (TwoSided × HField) × ℝ) : HField := radField γ (radB' a (p.1.1, p.2)) p.1.2

theorem meas_beadB (γ a : ℝ) : Measurable (beadB γ a) :=
  (measurable_radField γ).comp
    (((meas_radB' a).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
      (measurable_snd.comp measurable_fst))

theorem beadOf_ae (γ a : ℝ) : beadOf γ a (U := hWin) 2 =ᵐ[(fieldSample hWin latH).prod (maxInt 2 a)] beadB γ a := by
  have z : ∀ᵐ p ∂((fieldSample hWin latH).prod (maxInt 2 a)), Zer p.1.1 := by
    have z1 : ∀ᵐ q ∂(fieldSample hWin latH), Zer q.1 := by
      unfold fieldSample
      exact Measure.quasiMeasurePreserving_fst.ae zer_ae
    exact Measure.quasiMeasurePreserving_fst.ae z1
  filter_upwards [z] with p hp
  unfold beadOf beadB
  simp only [radB', if_pos hp]
  congr 1
  funext x
  exact (radB_apply a (q := (p.1.1, p.2)) hp x).symm

theorem beadMeasure_eq (γ a : ℝ) :
    beadMeasure γ a = ((fieldSample hWin latH).prod (maxInt 2 a)).map (beadB γ a) :=
  Measure.map_congr (beadOf_ae γ a)

/-- The bead has the properties, seen from every scale. -/
theorem ae_beadB {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (a : ℝ) (ha : 0 < a) :
    ∀ᵐ p ∂((fieldSample hWin latH).prod (maxInt 2 a)), ∀ t : ℝ, 0 < t → Good γ (seen γ t (beadB γ a p)) := by
  have h1 : ∀ᵐ q ∂(fieldSample hWin latH), (Zer q.1 ∧ ∃ K : ℝ, ∀ x, hat 2 a q.1 x ≤ K - a / 2 * |x|) ∧
      (AreaRule γ hWin q.2 ∧ EdgeRule γ hWin {0}ᶜ q.2 ∧ ∀ X : C(ℝ, ℝ), (∃ K, ∀ x, X x ≤ K - a / 2 * |x|) →
        qLen γ (radField γ X q.2) univ < ⊤ ∧ qArea γ (radField γ X q.2) univ < ⊤) := by
    unfold fieldSample
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_radial a ha),
      Measure.quasiMeasurePreserving_snd.ae (ae_lateral hγ (half_pos ha))] with q x y using ⟨x, y⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1] with p ⟨⟨hz, K, hK⟩, H⟩ t ht
  refine good_radField H _ ⟨p.2 + K, fun x => ?_⟩ ht
  have : radB' a (p.1.1, p.2) x = p.2 + hat 2 a p.1.1 x := by
    unfold radB'
    rw [if_pos hz]
    exact radB_apply a (q := (p.1.1, p.2)) hz x
  rw [this]
  linarith [hK x]

theorem n8_bead_pf (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (a : ℝ) (ha : 0 < a) : ∀ᵐ h ∂beadMeasure γ a, Good γ h := by
  rw [beadMeasure_eq, ae_map_iff (p := fun h => Good γ h) (meas_beadB γ a).aemeasurable (meas_Good hγ)]
  filter_upwards [ae_beadB hγ a ha] with p hp
  have := hp 1 one_pos
  rwa [seen_one] at this

/-! ## The rooted field -/

/-- A Borel form of the rooted field, jointly in the value at the root. -/
def rootB (γ a v : ℝ) (q : ℝ × (TwoSided × HField)) : HField :=
  radField γ (⟨fun x => √2 * gc (prj q.2.1) x - a * |x| + q.1, by fun_prop⟩ : C(ℝ, ℝ)) q.2.2 +
    regular hWin (insert γ v)

theorem meas_rootB (γ a v : ℝ) : Measurable (rootB γ a v) := by
  have mX : Measurable fun q : ℝ × (TwoSided × HField) =>
      (⟨fun x => √2 * gc (prj q.2.1) x - a * |x| + q.1, by fun_prop⟩ : C(ℝ, ℝ)) := by
    rw [ContinuousMap.measurable_iff_eval]
    intro x
    have mg : Measurable fun q : ℝ × (TwoSided × HField) => gc (prj q.2.1) x :=
      (continuous_eval_const x).measurable.comp
        (meas_gc.comp (mp_prj.measurable.comp (measurable_fst.comp measurable_snd)))
    exact ((mg.const_mul _).sub_const _).add measurable_fst
  exact (meas_add_const _).comp
    ((measurable_radField γ).comp (mX.prodMk (measurable_snd.comp measurable_snd)))

theorem rooted_ae (γ a v : ℝ) : ∀ᵐ p ∂fieldSample hWin latH, ∀ u, rooted γ a v u p = rootB γ a v (u, p) := by
  have z : ∀ᵐ b ∂twoSided, (prj b).1 0 = (prj b).2 0 := mp_prj.quasiMeasurePreserving.ae W2_eq
  have z1 : ∀ᵐ p ∂fieldSample hWin latH, (prj p.1).1 0 = (prj p.1).2 0 := by
    unfold fieldSample
    exact Measure.quasiMeasurePreserving_fst.ae z
  filter_upwards [z1] with p hp u
  unfold rooted rootB
  congr 2
  funext x
  have : twoBM 2 p.1 x = √2 * gc (prj p.1) x := by
    rw [gc_apply hp]
    rfl
  rw [this]
  rfl

theorem rootB_shift (γ a v u u' : ℝ) (p : TwoSided × HField) :
    rootB γ a v (u, p) = rootB γ a v (u', p) + regular hWin fun _ => u - u' := by
  set X : ℝ → C(ℝ, ℝ) := fun u => ⟨fun x => √2 * gc (prj p.1) x - a * |x| + u, by fun_prop⟩ with hX
  have c : ∀ u, ContinuousOn (fun z : ℂ => X u (Real.log ‖z‖) - MoT.Q γ * Real.log ‖z‖) (points hWin) :=
    fun u => (cont_radial γ (X u)).mono subset_union_left
  have e : radField γ (X u) p.2 = radField γ (X u') p.2 + regular hWin fun _ => u - u' := by
    rw [radField_eq, radField_eq, add_assoc, ← regular_add (c u') continuousOn_const]
    congr 2
    funext z
    change _ - _ + u - _ = (_ - _ + u' - _) + (u - u')
    ring
  change radField γ (X u) p.2 + _ = radField γ (X u') p.2 + _ + _
  rw [e, add_right_comm]

theorem n8_rootedField_of (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (a : ℝ) (ha : 0 < a) (v : ℝ) (hv : 0 ≤ v)
    (hglue : liftLaw a = ((radBead a).prod volume).map fun p => toR fun x => p.1 (x + p.2)) :
    ∀ u : ℝ, ∀ᵐ p ∂fieldSample hWin latH, Good γ (rooted γ a v u p) := by
  obtain ⟨C, hC, -, H⟩ := n8_rooted_of γ hγ a ha hglue
  have ht := Real.exp_pos (-v)
  set S : Set HField := {h | ¬Good γ (seen γ (Real.exp (-v)) h)} with hS
  have mS : MeasurableSet S := ((meas_Good hγ).preimage (measurable_seen γ ht)).compl
  set F : HField → ℝ≥0∞ := S.indicator 1 with hF
  have mF : Measurable F := measurable_one.indicator mS
  have LHS : ∫⁻ h, ∫⁻ t in Ioi (0 : ℝ), F (seen γ t h) ∂qLen γ h ∂beadMeasure γ a = 0 := by
    have mG : Measurable fun h => ∫⁻ t in Ioi (0 : ℝ), F (seen γ t h) ∂qLen γ h := by
      have m0 : Measurable fun p : HField × ℝ => seen γ (Real.exp (Real.log p.2)) p.1 :=
        Measurable.comp (g := fun q : ℝ × HField => seen γ (Real.exp q.1) q.2)
          (f := fun p : HField × ℝ => (Real.log p.2, p.1)) (measurable_seen_exp γ)
          ((Real.measurable_log.comp measurable_snd).prodMk measurable_fst)
      have m1 : Measurable fun p : HField × ℝ => F (seen γ (Real.exp (Real.log p.2)) p.1) :=
        Measurable.comp (g := F) (f := fun p : HField × ℝ => seen γ (Real.exp (Real.log p.2)) p.1) mF m0
      have ms : Measurable fun p : HField × ℝ =>
          if 0 < p.2 then F (seen γ (Real.exp (Real.log p.2)) p.1) else 0 :=
        Measurable.ite (measurableSet_lt measurable_const measurable_snd) m1 measurable_const
      have e : (fun h => ∫⁻ t in Ioi (0 : ℝ), F (seen γ t h) ∂qLen γ h) = fun h => ∫⁻ t in Ioi (0 : ℝ),
          (fun p : HField × ℝ => if 0 < p.2 then F (seen γ (Real.exp (Real.log p.2)) p.1) else 0) (h, t)
            ∂qLen γ h := by
        funext h
        refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
        simp only [if_pos ht, Real.exp_log ht]
      rw [e]
      exact measurable_lenInt hγ
        (G := fun p : HField × ℝ => if 0 < p.2 then F (seen γ (Real.exp (Real.log p.2)) p.1) else 0) ms
    rw [beadMeasure_eq, lintegral_map mG (meas_beadB γ a)]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [ae_beadB hγ a ha] with p hp
    refine (setLIntegral_congr_fun measurableSet_Ioi fun t (ht' : 0 < t) => ?_).trans lintegral_zero
    have nm : seen γ t (beadB γ a p) ∉ S := by
      intro h
      rw [hS, mem_ofPred_eq, seen_seen γ ht ht'] at h
      exact h (hp _ (mul_pos ht ht'))
    exact indicator_of_notMem nm _
  set T : Set (ℝ × (TwoSided × HField)) := {q | ¬Good γ (rootB γ a v q)} with hT
  have mT : MeasurableSet T := ((meas_Good hγ).preimage (meas_rootB γ a v)).compl
  have I : ∀ u, ∫⁻ p, F (seen γ (Real.exp v) (rooted γ a v u p)) ∂fieldSample hWin latH =
      fieldSample hWin latH (Prod.mk u ⁻¹' T) := by
    intro u
    rw [← lintegral_indicator_one (mT.preimage measurable_prodMk_left)]
    refine lintegral_congr_ae ?_
    filter_upwards [rooted_ae γ a v] with p hp
    have e : seen γ (Real.exp (-v)) (seen γ (Real.exp v) (rooted γ a v u p)) = rootB γ a v (u, p) := by
      rw [seen_seen γ ht (Real.exp_pos v), ← Real.exp_add, neg_add_cancel, Real.exp_zero, seen_one, hp]
    by_cases h : Good γ (rootB γ a v (u, p))
    · have k1 : seen γ (Real.exp v) (rooted γ a v u p) ∉ S := by
        intro k
        rw [hS, mem_ofPred_eq, e] at k
        exact k h
      have k2 : p ∉ Prod.mk u ⁻¹' T := fun k => (show ¬Good γ (rootB γ a v (u, p)) from k) h
      rw [hF, indicator_of_notMem k1, indicator_of_notMem k2]
    · have k1 : seen γ (Real.exp v) (rooted γ a v u p) ∈ S := by
        rw [hS, mem_ofPred_eq, e]
        exact h
      rw [hF, indicator_of_mem k1, indicator_of_mem (show p ∈ Prod.mk u ⁻¹' T from h)]
      rfl
  have E := H v hv F mF
  rw [LHS] at E
  simp_rw [I] at E
  have mI : Measurable fun u : ℝ => ENNReal.ofReal (Real.exp ((γ / 2 - a) * u)) *
      fieldSample hWin latH (Prod.mk u ⁻¹' T) :=
    ((measurable_id.const_mul _).exp.ennreal_ofReal).mul (measurable_measure_prodMk_left mT)
  have E0 : ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp ((γ / 2 - a) * u)) * fieldSample hWin latH (Prod.mk u ⁻¹' T) = 0 := by
    rcases mul_eq_zero.1 E.symm with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd h hC
      · exact absurd h (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
    · exact h
  rw [lintegral_eq_zero_iff mI] at E0
  obtain ⟨u0, hu0⟩ := E0.exists
  have h0 : ∀ᵐ p ∂fieldSample hWin latH, Good γ (rootB γ a v (u0, p)) := by
    rcases mul_eq_zero.1 hu0 with h | h
    · exact absurd h (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
    · rw [ae_iff]
      exact h
  intro u
  filter_upwards [h0, rooted_ae γ a v] with p hp hr
  rw [hr, rootB_shift γ a v u u0]
  exact good_const hp _

end MoT.Pf.S24_N8
