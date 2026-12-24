import MoT.Anc4Def
import MoT.Anc_3_text2
import QuantumZipper.Proofs.Probability.CameronMartin

/-!
# 24.N7, helper file: two-sided Brownian motion on the line

The two-sided motion of variance rate one as a law on `C(ℝ, ℝ)`, its Gaussian vectors, its stationary increments, and the
Cameron-Martin formula for the drift `β · min(·, T)` on the half line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S24_N7

/-! ## Measures on spaces of continuous functions -/

/-- A measure on continuous functions is determined by its image in the product. -/
theorem ext_coe {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [SecondCountableTopology X]
    {μ ν : Measure C(X, ℝ)} (h : μ.map (fun f : C(X, ℝ) => ⇑f) = ν.map (fun f : C(X, ℝ) => ⇑f)) : μ = ν := by
  have hc : Measurable fun f : C(X, ℝ) => ⇑f :=
    measurable_pi_iff.mpr fun x => (continuous_eval_const x).measurable
  have he : ∀ s : Set C(X, ℝ), MeasurableSet s →
      MeasurableSet[MeasurableSpace.comap (fun f : C(X, ℝ) => ⇑f) MeasurableSpace.pi] s := by
    have hle : (inferInstance : MeasurableSpace C(X, ℝ)) ≤
        MeasurableSpace.comap (fun f : C(X, ℝ) => ⇑f) MeasurableSpace.pi := by
      rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
      simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
      exact le_rfl
    exact fun s hs => hle s hs
  ext s hs
  obtain ⟨t, ht, rfl⟩ := he s hs
  rw [← Measure.map_apply hc ht, ← Measure.map_apply hc ht, h]

/-! ## The half line -/

theorem pre_wiener : IsPreBrownianReal (fun t (b : HalfPath) => b t) wiener :=
  isWiener_wiener.toIsPreBrownianReal

theorem meas_eval (t : ℝ≥0) : Measurable fun b : HalfPath => b t := (continuous_eval_const t).measurable

theorem zero_ae : ∀ᵐ b ∂wiener, b (0 : ℝ≥0) = 0 := pre_wiener.eval_zero_ae_eq_zero

/-- The path `b + β · min(·, T)`. -/
def addDrift (β : ℝ) (T : ℝ≥0) (b : HalfPath) : HalfPath :=
  ⟨fun t => b t + β * min (t : ℝ) T,
    b.continuous.add (continuous_const.mul (NNReal.continuous_coe.min continuous_const))⟩

theorem meas_addDrift (β : ℝ) (T : ℝ≥0) : Measurable (addDrift β T) := by
  rw [ContinuousMap.measurable_iff_eval]
  intro t
  exact (meas_eval t).add_const _

/-- The Cameron-Martin density of the drift `β · min(·, T)`. -/
def dens (β : ℝ) (T : ℝ≥0) (b : HalfPath) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (β * b T - β ^ 2 * T / 2))

theorem meas_dens (β : ℝ) (T : ℝ≥0) : Measurable (dens β T) :=
  (((meas_eval T).const_mul β).sub_const _).exp.ennreal_ofReal

theorem wiener_tilt (β : ℝ) (T : ℝ≥0) : wiener.withDensity (dens β T) = wiener.map (addDrift β T) := by
  have hX := pre_wiener.isGaussianProcess
  have hcent : ∀ i : ℝ≥0, wiener[fun b : HalfPath => b i] = 0 := fun i => pre_wiener.integral_eval i
  have h := QuantumZipper.CameronMartin.map_tiltMeasure_path (X := fun t (b : HalfPath) => b t) hX
    meas_eval hcent (Finsupp.single T β)
  have hK : ∀ j : ℝ≥0, QuantumZipper.CameronMartin.covShift (fun t (b : HalfPath) => b t) wiener
      (Finsupp.single T β) j = β * min (j : ℝ) T := by
    intro j
    change (Finsupp.single T β).sum (fun i c => c * QuantumZipper.CameronMartin.covK
      (fun t (b : HalfPath) => b t) wiener j i) = _
    rw [Finsupp.sum_single_index (zero_mul _)]
    simp only [QuantumZipper.CameronMartin.covK]
    rw [pre_wiener.covariance_eval j T, NNReal.coe_min]
  have hd : QuantumZipper.CameronMartin.tiltMeasure (fun t (b : HalfPath) => b t) wiener (Finsupp.single T β)
      = wiener.withDensity (dens β T) := by
    unfold QuantumZipper.CameronMartin.tiltMeasure
    congr 1
    funext b
    have hN : QuantumZipper.CameronMartin.covNorm (fun t (b : HalfPath) => b t) wiener (Finsupp.single T β)
        = β ^ 2 * T := by
      change (Finsupp.single T β).sum (fun j c => c * QuantumZipper.CameronMartin.covShift
        (fun t (b : HalfPath) => b t) wiener (Finsupp.single T β) j) = _
      rw [Finsupp.sum_single_index (zero_mul _), hK, min_self]
      ring
    have hC : QuantumZipper.CameronMartin.comb (fun t (b : HalfPath) => b t) (Finsupp.single T β) b = β * b T := by
      change (Finsupp.single T β).sum (fun i c => c * b i) = _
      rw [Finsupp.sum_single_index (zero_mul _)]
    simp only [QuantumZipper.CameronMartin.tiltDensity, hN, hC, dens]
    rfl
  rw [hd] at h
  apply ext_coe
  have hc : Measurable fun f : HalfPath => (f : ℝ≥0 → ℝ) :=
    measurable_pi_iff.mpr meas_eval
  rw [Measure.map_map hc (meas_addDrift β T)]
  refine h.trans (congrArg (fun F => wiener.map F) ?_)
  funext b j
  rw [hK]
  rfl

/-! ## The line -/

/-- The value at `x` of the two paths glued at zero. -/
def val (x : ℝ) (z : HalfPath × HalfPath) : ℝ := if 0 ≤ x then z.1 x.toNNReal else z.2 (-x).toNNReal

theorem meas_val (x : ℝ) : Measurable (val x) := by
  unfold val
  split_ifs
  · exact (meas_eval _).comp measurable_fst
  · exact (meas_eval _).comp measurable_snd

theorem continuous_val (z : HalfPath × HalfPath) (hz : z.1 0 = z.2 0) : Continuous fun x => val x z := by
  unfold val
  refine Continuous.if_le (z.1.continuous.comp continuous_real_toNNReal)
    (z.2.continuous.comp (continuous_real_toNNReal.comp continuous_neg)) continuous_const continuous_id ?_
  intro x hx
  subst hx
  simpa using hz

/-- The glued path; junk: the zero path. -/
def gc (z : HalfPath × HalfPath) : C(ℝ, ℝ) :=
  if h : z.1 0 = z.2 0 then ⟨fun x => val x z, continuous_val z h⟩ else 0

theorem gc_apply {z : HalfPath × HalfPath} (hz : z.1 0 = z.2 0) (x : ℝ) : gc z x = val x z := by
  unfold gc
  rw [dif_pos hz]
  rfl

theorem meas_gc : Measurable gc := by
  rw [ContinuousMap.measurable_iff_eval]
  intro x
  have : (fun z => gc z x) = fun z => if z.1 0 = z.2 0 then val x z else 0 := by
    funext z
    by_cases h : z.1 0 = z.2 0
    · rw [if_pos h, gc_apply h]
    · rw [if_neg h]
      unfold gc
      rw [dif_neg h]
      rfl
  rw [this]
  exact Measurable.ite (measurableSet_eq_fun ((meas_eval 0).comp measurable_fst)
    ((meas_eval 0).comp measurable_snd)) (meas_val x) measurable_const

/-- The two half line motions. -/
def W2 : Measure (HalfPath × HalfPath) := wiener.prod wiener

instance : IsProbabilityMeasure W2 := by unfold W2; infer_instance

theorem W2_zero : ∀ᵐ z ∂W2, z.1 0 = 0 ∧ z.2 0 = 0 := by
  have h1 : ∀ᵐ z ∂W2, z.1 0 = 0 := (measurePreserving_fst (ν := wiener)).quasiMeasurePreserving.ae zero_ae
  have h2 : ∀ᵐ z ∂W2, z.2 0 = 0 := (measurePreserving_snd (μ := wiener)).quasiMeasurePreserving.ae zero_ae
  filter_upwards [h1, h2] with z a b using ⟨a, b⟩

theorem W2_eq : ∀ᵐ z ∂W2, z.1 0 = z.2 0 := by
  filter_upwards [W2_zero] with z h
  rw [h.1, h.2]

/-- Two-sided Brownian motion of variance rate one on the line. -/
def muW : Measure C(ℝ, ℝ) := W2.map gc

instance : IsProbabilityMeasure muW :=
  ⟨by rw [muW, Measure.map_apply meas_gc MeasurableSet.univ, preimage_univ, measure_univ]⟩

theorem muW_zero : ∀ᵐ w ∂muW, w (0 : ℝ) = 0 := by
  unfold muW
  rw [ae_map_iff meas_gc.aemeasurable
    (measurableSet_eq_fun (continuous_eval_const (0 : ℝ)).measurable measurable_const)]
  filter_upwards [W2_zero] with z h
  have h' : z.1 0 = z.2 0 := by rw [h.1, h.2]
  rw [gc_apply h']
  simpa [val] using h.1

/-! ## The Gaussian vectors -/

theorem gauss_half {ι : Type*} [Fintype ι] (τ : ι → ℝ≥0) :
    HasGaussianLaw (fun (b : HalfPath) (i : ι) => b (τ i)) wiener := by
  have h := (pre_wiener.isGaussianProcess.hasGaussianLaw (Finset.univ.image τ)).map_fun
    (ContinuousLinearMap.pi fun i : ι => ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : (Finset.univ.image τ) => ℝ) ⟨τ i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
  exact h

theorem gauss_val {ι : Type*} [Fintype ι] (τ : ι → ℝ) :
    HasGaussianLaw (fun (z : HalfPath × HalfPath) (i : ι) => val (τ i) z) W2 := by
  have hA := gauss_half fun i => (τ i).toNNReal
  have hB := gauss_half fun i => (-(τ i)).toNNReal
  have mA : Measurable fun (b : HalfPath) (i : ι) => b (τ i).toNNReal := measurable_pi_iff.mpr fun i => meas_eval _
  have mB : Measurable fun (b : HalfPath) (i : ι) => b (-(τ i)).toNNReal := measurable_pi_iff.mpr fun i => meas_eval _
  have hA' : HasGaussianLaw (fun (z : HalfPath × HalfPath) (i : ι) => z.1 (τ i).toNNReal) W2 := by
    refine { isGaussian_map := ?_, aemeasurable := (mA.comp measurable_fst).aemeasurable }
    have : W2.map (fun z (i : ι) => z.1 (τ i).toNNReal) = wiener.map (fun b (i : ι) => b (τ i).toNNReal) := by
      conv_rhs => rw [← (measurePreserving_fst (μ := wiener) (ν := wiener)).map_eq]
      rw [Measure.map_map mA measurable_fst]
      rfl
    rw [this]
    exact hA.isGaussian_map
  have hB' : HasGaussianLaw (fun (z : HalfPath × HalfPath) (i : ι) => z.2 (-(τ i)).toNNReal) W2 := by
    refine { isGaussian_map := ?_, aemeasurable := (mB.comp measurable_snd).aemeasurable }
    have : W2.map (fun z (i : ι) => z.2 (-(τ i)).toNNReal) = wiener.map (fun b (i : ι) => b (-(τ i)).toNNReal) := by
      conv_rhs => rw [← (measurePreserving_snd (μ := wiener) (ν := wiener)).map_eq]
      rw [Measure.map_map mB measurable_snd]
      rfl
    rw [this]
    exact hB.isGaussian_map
  have hind : IndepFun (fun (z : HalfPath × HalfPath) (i : ι) => z.1 (τ i).toNNReal)
      (fun (z : HalfPath × HalfPath) (i : ι) => z.2 (-(τ i)).toNNReal) W2 := indepFun_prod mA mB
  have h := (hind.hasGaussianLaw hA' hB').map_fun
    (ContinuousLinearMap.pi fun i : ι => if 0 ≤ τ i then
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).comp (ContinuousLinearMap.fst ℝ _ _)
      else (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).comp (ContinuousLinearMap.snd ℝ _ _))
  have e : (fun (z : HalfPath × HalfPath) (i : ι) => val (τ i) z) = fun z =>
      (ContinuousLinearMap.pi fun i : ι => if 0 ≤ τ i then
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).comp (ContinuousLinearMap.fst ℝ _ _)
        else (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).comp (ContinuousLinearMap.snd ℝ _ _))
      ((fun i => z.1 (τ i).toNNReal), (fun i => z.2 (-(τ i)).toNNReal)) := by
    funext z i
    simp only [val, ContinuousLinearMap.coe_pi']
    split_ifs <;> rfl
  rw [e]
  exact h

theorem gauss_one {ι : Type*} [Fintype ι] {α : Type*} [MeasurableSpace α] {P : Measure α} {F : α → ι → ℝ}
    (hF : HasGaussianLaw F P) (i : ι) : HasGaussianLaw (fun a => F a i) P :=
  hF.map_fun (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i)

theorem memLp_val (x : ℝ) : MemLp (val x) 2 W2 :=
  (gauss_one (gauss_val fun _ : Unit => x) ()).memLp_two

theorem integral_val (x : ℝ) : ∫ z, val x z ∂W2 = 0 := by
  unfold val W2
  split_ifs
  · rw [integral_fun_fst (fun b : HalfPath => b x.toNNReal), probReal_univ, one_smul]
    exact pre_wiener.integral_eval _
  · rw [integral_fun_snd (fun b : HalfPath => b (-x).toNNReal), probReal_univ, one_smul]
    exact pre_wiener.integral_eval _

/-- The covariance of the two-sided motion. -/
def cK (x y : ℝ) : ℝ := (|x| + |y| - |x - y|) / 2

theorem cov_half (s t : ℝ≥0) : cov[fun b : HalfPath => b s, fun b : HalfPath => b t; wiener] = min (s : ℝ) t := by
  rw [pre_wiener.covariance_eval s t, NNReal.coe_min]

theorem cov_fst (s t : ℝ≥0) :
    cov[fun z : HalfPath × HalfPath => z.1 s, fun z : HalfPath × HalfPath => z.1 t; W2] = min (s : ℝ) t := by
  have h := covariance_map (μ := W2) (Z := Prod.fst) (X := fun b : HalfPath => b s) (Y := fun b : HalfPath => b t)
    (meas_eval s).aestronglyMeasurable (meas_eval t).aestronglyMeasurable measurable_fst.aemeasurable
  have e : W2.map Prod.fst = wiener := (measurePreserving_fst (μ := wiener) (ν := wiener)).map_eq
  rw [e, cov_half] at h
  exact h.symm

theorem cov_snd (s t : ℝ≥0) :
    cov[fun z : HalfPath × HalfPath => z.2 s, fun z : HalfPath × HalfPath => z.2 t; W2] = min (s : ℝ) t := by
  have h := covariance_map (μ := W2) (Z := Prod.snd) (X := fun b : HalfPath => b s) (Y := fun b : HalfPath => b t)
    (meas_eval s).aestronglyMeasurable (meas_eval t).aestronglyMeasurable measurable_snd.aemeasurable
  have e : W2.map Prod.snd = wiener := (measurePreserving_snd (μ := wiener) (ν := wiener)).map_eq
  rw [e, cov_half] at h
  exact h.symm

theorem cov_cross (s t : ℝ≥0) :
    cov[fun z : HalfPath × HalfPath => z.1 s, fun z : HalfPath × HalfPath => z.2 t; W2] = 0 := by
  have hi : IndepFun (fun z : HalfPath × HalfPath => z.1 s) (fun z : HalfPath × HalfPath => z.2 t) W2 :=
    indepFun_prod (meas_eval s) (meas_eval t)
  refine hi.covariance_eq_zero ?_ ?_
  · exact ((pre_wiener.isGaussianProcess.hasGaussianLaw_eval s).memLp_two).comp_measurePreserving
      (measurePreserving_fst (μ := wiener) (ν := wiener))
  · exact ((pre_wiener.isGaussianProcess.hasGaussianLaw_eval t).memLp_two).comp_measurePreserving
      (measurePreserving_snd (μ := wiener) (ν := wiener))

theorem cov_val (x y : ℝ) : cov[val x, val y; W2] = cK x y := by
  unfold val cK
  split_ifs with hx hy hy
  · rw [cov_fst, Real.coe_toNNReal _ hx, Real.coe_toNNReal _ hy, abs_of_nonneg hx, abs_of_nonneg hy]
    rcases le_total x y with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  · have hy' : y < 0 := not_le.mp hy
    rw [cov_cross, abs_of_nonneg hx, abs_of_neg hy', abs_of_nonneg (by linarith : 0 ≤ x - y)]; ring
  · have hx' : x < 0 := not_le.mp hx
    rw [covariance_comm, cov_cross, abs_of_neg hx', abs_of_nonneg hy, abs_of_nonpos (by linarith : x - y ≤ 0)]; ring
  · have hx' : x < 0 := not_le.mp hx
    have hy' : y < 0 := not_le.mp hy
    rw [cov_snd, Real.coe_toNNReal _ (by linarith : (0:ℝ) ≤ -x), Real.coe_toNNReal _ (by linarith : (0:ℝ) ≤ -y),
      abs_of_neg hx', abs_of_neg hy']
    rcases le_total x y with h | h
    · rw [min_eq_right (neg_le_neg h), abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_left (neg_le_neg h), abs_of_nonneg (sub_nonneg.mpr h)]; ring

/-- Two centred Gaussian vectors with the same covariances have the same law. -/
theorem gauss_ext {ι : Type*} [Fintype ι] {α : Type*} [MeasurableSpace α] {P : Measure α} [IsProbabilityMeasure P]
    {F G : α → ι → ℝ} (hF : HasGaussianLaw F P) (hG : HasGaussianLaw G P)
    (mF : ∀ i, ∫ a, F a i ∂P = 0) (mG : ∀ i, ∫ a, G a i ∂P = 0)
    (hc : ∀ i j, cov[fun a => F a i, fun a => F a j; P] = cov[fun a => G a i, fun a => G a j; P]) :
    P.map F = P.map G := by
  have := hF.isGaussian_map
  have := hG.isGaussian_map
  apply Measure.ext_of_charFunDual
  funext L
  rw [IsGaussian.charFunDual_eq, IsGaussian.charFunDual_eq]
  have hL : ∀ x : ι → ℝ, L x = ∑ i, L (Pi.single i 1) * x i := by
    intro x
    conv_lhs => rw [← Finset.univ_sum_single x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (Pi.single i (x i) : ι → ℝ) = x i • Pi.single i 1 := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [this, map_smul, smul_eq_mul, mul_comm]
  have key : ∀ H : α → ι → ℝ, HasGaussianLaw H P → (∀ i, ∫ a, H a i ∂P = 0) →
      (∫ x, L x ∂(P.map H)) = 0 ∧ Var[L; P.map H] =
        ∑ i, ∑ j, L (Pi.single i 1) * (L (Pi.single j 1) * cov[fun a => H a i, fun a => H a j; P]) := by
    intro H hH mH
    have m2 : ∀ i, MemLp (fun a => H a i) 2 P := fun i => (gauss_one hH i).memLp_two
    have e : (fun a => L (H a)) = fun a => ∑ i, L (Pi.single i 1) * H a i := funext fun a => hL (H a)
    constructor
    · rw [integral_map hH.aemeasurable L.continuous.aestronglyMeasurable, e,
        integral_finsetSum _ fun i _ => ((m2 i).integrable one_le_two).const_mul _]
      simp [integral_const_mul, mH]
    · rw [variance_map L.continuous.aemeasurable hH.aemeasurable]
      change Var[fun a => L (H a); P] = _
      rw [e, variance_fun_sum fun i => (m2 i).const_mul _]
      simp only [covariance_const_mul_left, covariance_const_mul_right]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [covariance_comm]
  obtain ⟨a1, a2⟩ := key F hF mF
  obtain ⟨b1, b2⟩ := key G hG mG
  rw [integral_complex_ofReal, integral_complex_ofReal, a1, b1, a2, b2]
  simp only [hc]

/-! ## Stationary increments -/

/-- The path seen from the time `s`. -/
def incr (s : ℝ) (w : C(ℝ, ℝ)) : C(ℝ, ℝ) := ⟨fun t => w (t + s) - w s, by fun_prop⟩

theorem meas_incr (s : ℝ) : Measurable (incr s) := by
  rw [ContinuousMap.measurable_iff_eval]
  intro t
  exact (continuous_eval_const (t + s)).measurable.sub (continuous_eval_const s).measurable

theorem muW_incr (s : ℝ) : muW.map (incr s) = muW := by
  have m1 : AEMeasurable (fun w : C(ℝ, ℝ) => (incr s w : ℝ → ℝ)) muW :=
    (measurable_pi_iff.mpr fun t => (continuous_eval_const t).measurable.comp (meas_incr s)).aemeasurable
  have m2 : AEMeasurable (fun w : C(ℝ, ℝ) => (w : ℝ → ℝ)) muW :=
    (measurable_pi_iff.mpr fun t => (continuous_eval_const t).measurable).aemeasurable
  apply ext_coe
  have hc : Measurable fun f : C(ℝ, ℝ) => (f : ℝ → ℝ) :=
    measurable_pi_iff.mpr fun t => (continuous_eval_const t).measurable
  rw [Measure.map_map hc (meas_incr s)]
  refine (map_eq_iff_forall_finset_map_restrict_eq (X := fun t w => incr s w t) (Y := fun t (w : C(ℝ, ℝ)) => w t)
    (P := muW) m1 m2).mpr fun I => ?_
  have r1 : Measurable fun w : C(ℝ, ℝ) => I.restrict (fun t => incr s w t) :=
    measurable_pi_iff.mpr fun t => (continuous_eval_const (t : ℝ)).measurable.comp (meas_incr s)
  have r2 : Measurable fun w : C(ℝ, ℝ) => I.restrict (fun t => w t) :=
    measurable_pi_iff.mpr fun t => (continuous_eval_const (t : ℝ)).measurable
  unfold muW
  rw [Measure.map_map r1 meas_gc, Measure.map_map r2 meas_gc]
  have e1 : ((fun w : C(ℝ, ℝ) => I.restrict (fun t => incr s w t)) ∘ gc) =ᵐ[W2]
      fun z (i : I) => val ((i : ℝ) + s) z - val s z := by
    filter_upwards [W2_eq] with z hz
    funext i
    change gc z ((i : ℝ) + s) - gc z s = _
    rw [gc_apply hz, gc_apply hz]
  have e2 : ((fun w : C(ℝ, ℝ) => I.restrict (fun t => w t)) ∘ gc) =ᵐ[W2] fun z (i : I) => val (i : ℝ) z := by
    filter_upwards [W2_eq] with z hz
    funext i
    exact gc_apply hz _
  rw [Measure.map_congr e1, Measure.map_congr e2]
  have big := gauss_val (Sum.elim (fun i : I => (i : ℝ) + s) (fun _ : Unit => s))
  have h1 : HasGaussianLaw (fun z (i : I) => val ((i : ℝ) + s) z - val s z) W2 :=
    big.map_fun (ContinuousLinearMap.pi fun i : I =>
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ⊕ Unit => ℝ) (Sum.inl i) -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ⊕ Unit => ℝ) (Sum.inr ()))
  refine gauss_ext h1 (gauss_val fun i : I => (i : ℝ)) (fun i => ?_) (fun i => integral_val _) (fun i j => ?_)
  · rw [integral_sub ((memLp_val _).integrable one_le_two) ((memLp_val _).integrable one_le_two),
      integral_val, integral_val, sub_zero]
  · change cov[val ((i : ℝ) + s) - val s, val ((j : ℝ) + s) - val s; W2] = cov[val (i : ℝ), val (j : ℝ); W2]
    rw [covariance_sub_left (memLp_val _) (memLp_val _) ((memLp_val _).sub (memLp_val _)),
      covariance_sub_right (memLp_val _) (memLp_val _) (memLp_val _),
      covariance_sub_right (memLp_val _) (memLp_val _) (memLp_val _)]
    simp only [cov_val, cK]
    rw [show (i : ℝ) + s - ((j : ℝ) + s) = (i : ℝ) - j by ring, show (i : ℝ) + s - s = i by ring,
      show s - ((j : ℝ) + s) = -(j : ℝ) by ring, sub_self, abs_neg, abs_zero]
    ring

end MoT.Pf.S24_N7
