import MoT.Num.N15Labels

/-!
# 15.2: the records after a label, for a fixed high constant, uniformly in the event

The test functions `f N` may depend on the height `N`, so the limits hold in total variation. `recAfter` is the record of the family after a label, `wedgeMean` the mean under the thin wedge.
* `transfer_fix`: a limit under `μ` is one under `ν` if the two laws become close in total variation on small windows.
* `fut_fix`: a fixed label `s`, a fixed shift `u`, and a law `ν ≪ thinRaw`.
* `slice_limit`: such limits may be integrated against a law which is absolutely continuous with respect to a product.
* `fix_limit`: random shifts, labels and families, with a joint law `≪ (du ⊗ ds) ⊗ thinRaw`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper.GermZeroOne (IsTrivialSigma)
open scoped NNReal ENNReal Real Classical

namespace MoT.Num.N15

open MoT.Anc MoT.Sk15 MoT.S15A6 MoT.S15A52

variable {γ w L s : ℝ}

/-- The record after the label `s`, with `b` added. -/
def recAfter (γ L : ℝ) (q : ℝ × RawChain HField × ℝ) : Chain (Bead γ) := recf γ L (fut q.1 q.2.1, q.2.2)

theorem meas_recAfter (γ L : ℝ) : Measurable (recAfter γ L) :=
  (meas_recf γ L).comp ((meas_fut.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk (measurable_snd.comp measurable_snd))

/-- The mean under the thin wedge. -/
def wedgeMean (γ w L : ℝ) (f : Chain (Bead γ) → ℝ) : ℝ := ∫ c, f (record γ L c) ∂wedge γ w

/-- Its size. -/
theorem wedgeMean_le (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) {f : Chain (Bead γ) → ℝ} {C : ℝ} (hC : ∀ x, |f x| ≤ C) : |wedgeMean γ w L f| ≤ C := by
  have : IsProbabilityMeasure (wedge γ w) := by
    have h := fut_wedge hγ hw hw' le_rfl 0
    rw [← h.2]; exact ⟨by rw [Measure.map_apply_of_aemeasurable h.1 .univ, preimage_univ]; exact measure_univ⟩
  have := norm_integral_le_of_norm_le_const (μ := wedge γ w) (f := fun c => f (record γ L c)) (C := C) (ae_of_all _ fun c => hC _)
  simpa [wedgeMean] using this

section Core

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- Two bounded functions which agree on `S` have near integrals if `Sᶜ` is small. -/
theorem read_fix {P : Measure Ω} [IsProbabilityMeasure P] {S : Set Ω} {T R : Ω → ℝ} {C : ℝ} (hT : ∀ q, |T q| ≤ C)
    (hR : ∀ q, |R q| ≤ C) (hTm : Measurable T) (hRm : Measurable R) (h : ∀ q ∈ S, T q = R q) :
    |∫ q, T q ∂P - ∫ q, R q ∂P| ≤ 2 * C * P.real Sᶜ := by
  have i1 : Integrable T P := Integrable.of_bound hTm.aestronglyMeasurable C (ae_of_all _ hT)
  have i2 : Integrable R P := Integrable.of_bound hRm.aestronglyMeasurable C (ae_of_all _ hR)
  have e : ∫ q in Sᶜ, (T q - R q) ∂P = ∫ q, (T q - R q) ∂P :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq => by rw [h q (not_not.1 hq), sub_self]
  rw [← integral_sub i1 i2, ← e]
  refine norm_setIntegral_le_of_norm_le_const (μ := P) (s := Sᶜ) (f := fun q => T q - R q) (C := 2 * C) (measure_lt_top P Sᶜ) fun q _ => ?_
  rw [Real.norm_eq_abs]
  have := abs_sub (T q) (R q)
  linarith [hT q, hR q]

/-- **The transfer for one height.** -/
theorem transfer_fix {F : ℕ → MeasurableSpace Ω} (hF : ∀ n, F n ≤ mΩ)
    (hTV : Tendsto (fun n => ⨆ A : {A : Set Ω // MeasurableSet[F n] A}, |ν.real A.1 - μ.real A.1|) atTop (𝓝 0))
    {T : ℝ → Ω → ℝ} {C : ℝ} (hC : 0 < C) (hT : ∀ N q, |T N q| ≤ C) (hTm : ∀ N, Measurable (T N))
    {R : ℝ → ℕ → Ω → ℝ} {S : ℝ → ℕ → Set Ω} (hRm : ∀ N n, Measurable[F n] (R N n)) (hR : ∀ N n q, |R N n q| ≤ C)
    (hSm : ∀ N n, MeasurableSet[F n] (S N n)) (h : ∀ N n, ∀ q ∈ S N n, T N q = R N n q)
    (hS : ∀ n, Tendsto (fun N => μ.real (S N n)ᶜ) atTop (𝓝 0)) :
    Tendsto (fun N => ∫ q, T N q ∂ν - ∫ q, T N q ∂μ) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  set δ := ε / (16 * C) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨n, h2⟩ := (hTV.eventually (gt_mem_nhds hδ0)).exists
  have hle : ∀ A, MeasurableSet[F n] A → |ν.real A - μ.real A| ≤ δ := fun A hA => by
    refine le_trans (le_ciSup (f := fun A : {A : Set Ω // MeasurableSet[F n] A} => |ν.real A.1 - μ.real A.1|) ⟨1, ?_⟩ ⟨A, hA⟩) h2.le
    rintro _ ⟨B, rfl⟩
    exact abs_le.2 ⟨by linarith [measureReal_nonneg (μ := ν) (s := B.1), measureReal_le_one (μ := μ) (s := B.1)],
      by linarith [measureReal_nonneg (μ := μ) (s := B.1), measureReal_le_one (μ := ν) (s := B.1)]⟩
  filter_upwards [(hS n).eventually (gt_mem_nhds hδ0)] with N hN
  have hRN : Measurable (R N n) := (hRm N n).mono (hF n) le_rfl
  have a1 := read_fix (P := μ) (hT N) (hR N n) (hTm N) hRN (h N n)
  have a2 := read_fix (P := ν) (hT N) (hR N n) (hTm N) hRN (h N n)
  have a3 := (abs_le.1 (hle _ (@MeasurableSet.compl _ _ (F n) (hSm N n)))).2
  have a4 := int_close (hF n) hδ0.le hC hle (hRm N n) (hR N n)
  have e1 : 2 * C * ν.real (S N n)ᶜ ≤ 2 * C * (2 * δ) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have e2 : 2 * C * μ.real (S N n)ᶜ ≤ 2 * C * δ := mul_le_mul_of_nonneg_left hN.le (by positivity)
  have e4 : C * δ = ε / 16 := by rw [hδ]; field_simp
  rw [Real.dist_eq, sub_zero]
  have c1 := abs_le.1 a1
  have c2 := abs_le.1 a2
  have c4 := abs_le.1 a4
  exact abs_lt.2 ⟨by nlinarith, by nlinarith⟩

end Core

/-- The deviation for one height: the test function of the record of the family after `s`, minus the mean under the wedge. -/
def devAfter (γ w L : ℝ) (f : ℝ → Chain (Bead γ) → ℝ) (N : ℝ) (q : (ℝ × ℝ) × RawChain HField) : ℝ :=
  f N (recAfter γ L (q.1.2, q.2, N + q.1.1)) - wedgeMean γ w L (f N)

theorem devAfter_meas {f : ℝ → Chain (Bead γ) → ℝ} (hf : ∀ N, Measurable (f N)) (N : ℝ) : Measurable (devAfter γ w L f N) :=
  ((hf N).comp ((meas_recAfter γ L).comp ((measurable_snd.comp measurable_fst).prodMk
    (measurable_snd.prodMk ((measurable_fst.comp measurable_fst).const_add N))))).sub_const _

theorem devAfter_le (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) {f : ℝ → Chain (Bead γ) → ℝ} {C : ℝ} (hC : ∀ N x, |f N x| ≤ C) (N : ℝ)
    (q : (ℝ × ℝ) × RawChain HField) : ‖devAfter γ w L f N q‖ ≤ 2 * C := by
  refine (norm_sub_le _ _).trans ?_
  have h2 : ‖wedgeMean γ w L (f N)‖ ≤ C := wedgeMean_le hγ hw hw' (hC N)
  have h1 : ‖f N (recAfter γ L (q.1.2, q.2, N + q.1.1))‖ ≤ C := hC N _
  linarith

/-- **A fixed label and a fixed shift.** -/
theorem fut_fix (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (hs : 0 ≤ s) (u : ℝ) {f : ℝ → Chain (Bead γ) → ℝ} (hf : ∀ N, Measurable (f N))
    {C : ℝ} (hC0 : 0 < C) (hC : ∀ N x, |f N x| ≤ C) {ν : Measure (RawChain HField)} [IsProbabilityMeasure ν] (hν : ν ≪ thinRaw γ w) :
    Tendsto (fun N => ∫ r, devAfter γ w L f N ((u, s), r) ∂ν) atTop (𝓝 0) := by
  have := Sk04.sigmaFinite_bead hγ hw'
  have hTV := (trivial_germs hγ).2.2 _ _ (thinRaw γ w) ν (futS s) inferInstance inferInstance hν (futS_anti s) (futS_le s) (fut_germ _ s)
  have hm : ∀ n, Measurable[futS s n] fun r : RawChain HField => labelsBelow (s + dl n) (fut s r) := fun n =>
    comap_measurable (fun r => labelsBelow (s + dl n) (fut s r))
  let S : ℝ → ℕ → Set (RawChain HField) := fun N n => {r | ENNReal.ofReal L ≤ tot γ (s + dl n) (N + u) (fut s r)}
  have hS : ∀ N n, MeasurableSet[futS s n] (S N n) := fun N n => by
    have e : S N n = (fun r : RawChain HField => labelsBelow (s + dl n) (fut s r)) ⁻¹' {r | ENNReal.ofReal L ≤
        ENNReal.ofReal (Real.exp (γ / 2 * (N + u))) * ∑' j, entry (essLen γ .left) r j} := by
      ext q; exact iff_of_eq (congrArg (ENNReal.ofReal L ≤ ·) (tot_scale γ (s + dl n) (N + u) (fut s q)))
    rw [e]
    exact hm n (measurable_prodMk_right (y := N + u) (measurableSet_le (measurable_const (a := ENNReal.ofReal L)) (meas_tot0 γ)))
  have hfr : ∀ N, Measurable fun r => f N (recAfter γ L (s, r, N + u)) := fun N =>
    (hf N).comp ((meas_recAfter γ L).comp (measurable_const.prodMk (measurable_id.prodMk measurable_const)))
  have h := transfer_fix (μ := thinRaw γ w) (ν := ν) (futS_le s) hTV (T := fun N r => f N (recAfter γ L (s, r, N + u))) hC0 (fun N q => hC N _) hfr
    (R := fun N n r => f N (recf γ L (labelsBelow (s + dl n) (fut s r), N + u))) (S := S)
    (fun N n => (((hf N).comp (meas_recf γ L)).comp measurable_prodMk_right).comp (hm n)) (fun N n q => hC N _) hS
    (fun N n r hr => by
      have h1 := record_small (J := univ) (fun n _ _ => mem_univ n) hr
      rw [restr_univ] at h1
      exact congrArg (f N) h1) fun n => ?_
  · refine h.congr fun N => ?_
    have h1 : ∫ r, f N (recAfter γ L (s, r, N + u)) ∂thinRaw γ w = wedgeMean γ w L (f N) := by
      have h2 := fut_wedge hγ hw hw' hs (N + u)
      unfold wedgeMean
      rw [← h2.2]
      exact (integral_map h2.1 ((hf N).comp (S15A4.meas_record γ L)).aestronglyMeasurable).symm
    unfold devAfter
    rw [integral_sub (Integrable.of_bound (hfr N).aestronglyMeasurable C (ae_of_all _ fun _ => hC N _)) (integrable_const _), h1]
    simp
  · have h1 : ∀ᵐ r ∂thinRaw γ w, ∀ᶠ N in atTop, r ∈ S N n := (fut_large hγ hw hw').mono fun r hr =>
      (tendsto_atTop_add_const_right atTop u tendsto_id).eventually (hr s hs (dl n) (dl_pos n) L)
    have h2 := tendsto_integral_filter_of_dominated_convergence (μ := thinRaw γ w) (l := atTop) (F := fun N => (S N n)ᶜ.indicator fun _ => (1 : ℝ))
      (f := fun _ => (0 : ℝ)) (fun _ => 1) (Eventually.of_forall fun N => (measurable_const.indicator (futS_le s n _ (hS N n)).compl).aestronglyMeasurable)
      (Eventually.of_forall fun N => ae_of_all _ fun r => (norm_indicator_le_norm_self _ _).trans (by simp)) (integrable_const _) (h1.mono fun r hr =>
        tendsto_const_nhds.congr' (hr.mono fun N hN => (indicator_of_notMem (not_not.2 hN) _).symm))
    rw [integral_zero] at h2
    refine h2.congr fun N => ?_
    rw [integral_indicator_const _ (futS_le s n _ (hS N n)).compl]; simp

/-- The same for a finite measure. -/
theorem fut_fin (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (hs : 0 ≤ s) (u : ℝ) {f : ℝ → Chain (Bead γ) → ℝ} (hf : ∀ N, Measurable (f N))
    {C : ℝ} (hC0 : 0 < C) (hC : ∀ N x, |f N x| ≤ C) {ν : Measure (RawChain HField)} [IsFiniteMeasure ν] (hν : ν ≪ thinRaw γ w) :
    Tendsto (fun N => ∫ r, devAfter γ w L f N ((u, s), r) ∂ν) atTop (𝓝 0) := by
  by_cases h0 : ν univ = 0
  · rw [Measure.measure_univ_eq_zero.1 h0]; simp
  have hp : IsProbabilityMeasure ((ν univ)⁻¹ • ν) := ⟨by
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h0 (measure_ne_top _ _)]⟩
  have h := (fut_fix (L := L) hγ hw hw' hs u hf hC0 hC (Measure.smul_absolutelyContinuous.trans hν : (ν univ)⁻¹ • ν ≪ thinRaw γ w)).const_mul (ν univ).toReal
  rw [mul_zero] at h
  refine h.congr fun N => ?_
  rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, ← mul_assoc, mul_inv_cancel₀ (ENNReal.toReal_ne_zero.2 ⟨h0, measure_ne_top _ _⟩), one_mul]

/-- **Integration over the first coordinate.** -/
theorem slice_limit {Z R : Type} [MeasurableSpace Z] [MeasurableSpace R] {σ : Measure Z} [SigmaFinite σ] {P : Measure R} [IsProbabilityMeasure P]
    {g : ℝ → Z × R → ℝ} (hg : ∀ N, Measurable (g N)) {C : ℝ} (hC : ∀ N q, ‖g N q‖ ≤ C)
    (h : ∀ᵐ z ∂σ, ∀ ν : Measure R, IsFiniteMeasure ν → ν ≪ P → Tendsto (fun N => ∫ r, g N (z, r) ∂ν) atTop (𝓝 0))
    {Θ : Measure (Z × R)} [IsFiniteMeasure Θ] (hΘ : Θ ≪ σ.prod P) : Tendsto (fun N => ∫ q, g N q ∂Θ) atTop (𝓝 0) := by
  set M := σ.prod P with hM
  set D := Θ.rnDeriv M with hDd
  have hD : Measurable D := Measure.measurable_rnDeriv _ _
  have hwd : M.withDensity D = Θ := Measure.withDensity_rnDeriv_eq _ _ hΘ
  have hDf : ∫⁻ q, D q ∂M ≠ ⊤ := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, hwd]; exact measure_ne_top _ _
  have hDp : ∫⁻ z, ∫⁻ r, D (z, r) ∂P ∂σ ≠ ⊤ := by rwa [← lintegral_prod _ hD.aemeasurable]
  have hsl : ∀ᵐ z ∂σ, ∫⁻ r, D (z, r) ∂P < ⊤ := ae_lt_top hD.lintegral_prod_right' hDp
  have hDt : ∀ᵐ q ∂M, D q < ⊤ := ae_lt_top hD hDf
  have hDt' : ∀ᵐ z ∂σ, ∀ᵐ r ∂P, D (z, r) < ⊤ := Measure.ae_ae_of_ae_prod hDt
  have es : ∀ N, ∀ᵐ z ∂σ, ∫ r, (D (z, r)).toReal • g N (z, r) ∂P = ∫ r, g N (z, r) ∂P.withDensity (fun r => D (z, r)) := fun N => by
    filter_upwards [hDt'] with z hz
    exact (integral_withDensity_eq_integral_toReal_smul (hD.comp measurable_prodMk_left) hz _).symm
  have e : ∀ N, ∫ q, g N q ∂Θ = ∫ z, ∫ r, g N (z, r) ∂P.withDensity (fun r => D (z, r)) ∂σ := fun N => by
    have i0 : Integrable (g N) Θ := Integrable.of_bound (hg N).aestronglyMeasurable _ (ae_of_all _ (hC N))
    have i1 : Integrable (fun q => (D q).toReal • g N q) M := by
      rw [← hwd] at i0
      exact (integrable_withDensity_iff_integrable_smul' hD hDt).1 i0
    rw [← hwd, integral_withDensity_eq_integral_toReal_smul hD hDt, integral_prod _ i1]
    exact integral_congr_ae (es N)
  simp only [e]
  have hb : Integrable (fun z => C * (∫⁻ r, D (z, r) ∂P).toReal) σ :=
    (integrable_toReal_of_lintegral_ne_top hD.lintegral_prod_right'.aemeasurable hDp).const_mul _
  have h1 := tendsto_integral_filter_of_dominated_convergence (μ := σ) (l := atTop)
    (F := fun N z => ∫ r, g N (z, r) ∂P.withDensity (fun r => D (z, r))) (f := fun _ => (0 : ℝ))
    (fun z => C * (∫⁻ r, D (z, r) ∂P).toReal) (Eventually.of_forall fun N => ?_) (Eventually.of_forall fun N => ?_) hb ?_
  · rwa [integral_zero] at h1
  · have i1 : StronglyMeasurable fun q => (D q).toReal • g N q := (hD.ennreal_toReal.smul (hg N)).stronglyMeasurable
    exact ((i1.integral_prod_right' (ν := P)).aestronglyMeasurable (μ := σ)).congr (es N)
  · filter_upwards [hsl] with z hz
    have hfin : IsFiniteMeasure (P.withDensity (fun r => D (z, r))) := isFiniteMeasure_withDensity hz.ne
    refine (norm_integral_le_of_norm_le_const (ae_of_all _ fun r => hC N (z, r))).trans_eq ?_
    rw [measureReal_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  · filter_upwards [hsl, h] with z hz hz'
    exact hz' _ (isFiniteMeasure_withDensity hz.ne) (withDensity_absolutelyContinuous _ _)

/-- **Labels, shifts and families.** -/
theorem fix_limit (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) {f : ℝ → Chain (Bead γ) → ℝ} (hf : ∀ N, Measurable (f N))
    {C : ℝ} (hC0 : 0 < C) (hC : ∀ N x, |f N x| ≤ C) {Θ : Measure ((ℝ × ℝ) × RawChain HField)} [IsFiniteMeasure Θ]
    (hΘ : Θ ≪ ((volume : Measure ℝ).prod (volume.restrict (Ioi (0 : ℝ)))).prod (thinRaw γ w)) :
    Tendsto (fun N => ∫ q, devAfter γ w L f N q ∂Θ) atTop (𝓝 0) := by
  have := Sk04.sigmaFinite_bead hγ hw'
  refine slice_limit (devAfter_meas hf) (devAfter_le hγ hw hw' hC) ?_ hΘ
  have h : ∀ᵐ z ∂(volume : Measure ℝ).prod (volume.restrict (Ioi (0 : ℝ))), 0 < z.2 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [h] with z hz ν hν hac
  exact fut_fin hγ hw hw' hz.le z.1 hf hC0 hC hac

end MoT.Num.N15
