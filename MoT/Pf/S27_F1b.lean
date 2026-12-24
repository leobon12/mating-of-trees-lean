import MoT.POIA

/-!
# Section 27, piece F1, helper b: the compensated sum of the large jumps converges

`IntSt c p` is the intensity `dt ⊗ c c_p z^{-1-p} dz` of the jumps. For a Poisson random measure with this intensity, `Sn n t` is
the sum of the sizes larger than `2^{-n}` of the atoms with label at most `t`, minus its mean. It converges uniformly on every
compact set of times (Kolmogorov's inequality and the lemma of Borel–Cantelli).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev
open scoped NNReal ENNReal

namespace MoT.Pf.S27_F1

/-! ## Kolmogorov's inequality -/

section kolmogorov

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}

lemma kolmogorov (hY : ∀ i, Measurable (Y i)) (hi : iIndepFun Y P) (h2 : ∀ i, MemLp (Y i) 2 P)
    (h0 : ∀ i, ∫ ω, Y i ω ∂P = 0) {a : ℝ} (ha : 0 < a) (K : ℕ) :
    P {ω | ∃ k ≤ K, a ≤ |∑ i ∈ Finset.range k, Y i ω|} ≤
      ENNReal.ofReal ((∑ i ∈ Finset.range K, ∫ ω, (Y i ω) ^ 2 ∂P) / a ^ 2) := by
  set S : ℕ → Ω → ℝ := fun k ω => ∑ i ∈ Finset.range k, Y i ω with hS
  have hSm : ∀ k, Measurable (S k) := fun k => Finset.measurable_sum _ fun i _ => hY i
  have hS2 : ∀ k, MemLp (S k) 2 P := fun k => memLp_finsetSum _ fun i _ => h2 i
  set E : ℕ → Set Ω := fun k => {ω | a ≤ |S k ω| ∧ ∀ j < k, |S j ω| < a} with hE
  have hEm : ∀ k, MeasurableSet (E k) := by
    intro k
    have h1 : MeasurableSet {ω | a ≤ |S k ω|} := measurableSet_le measurable_const (hSm k).abs
    have h3 : MeasurableSet {ω | ∀ j < k, |S j ω| < a} := by
      simp only [setOf_forall]
      exact .iInter fun j => .iInter fun _ => measurableSet_lt (hSm j).abs measurable_const
    exact h1.inter h3
  have hsub : {ω | ∃ k ≤ K, a ≤ |S k ω|} ⊆ ⋃ k ∈ Finset.range (K + 1), E k := by
    rintro ω ⟨k, hk, h⟩
    classical
    have hex : ∃ k, a ≤ |S k ω| := ⟨k, h⟩
    refine mem_biUnion (x := Nat.find hex) (Finset.mem_range.2 (Nat.lt_succ_of_le ((Nat.find_min' hex h).trans hk))) ?_
    exact ⟨Nat.find_spec hex, fun j hj => not_le.1 (Nat.find_min hex hj)⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (K + 1))) E := by
    intro i _ j _ hij
    refine disjoint_left.2 fun ω hi hj => ?_
    rcases hij.lt_or_gt with h | h
    · exact (hj.2 i h).not_ge hi.1
    · exact (hi.2 j h).not_ge hj.1
  have hSK : Integrable (fun ω => (S K ω) ^ 2) P := (hS2 K).integrable_sq
  have key : ∀ k ∈ Finset.range (K + 1), a ^ 2 * P.real (E k) ≤ ∫ ω in E k, (S K ω) ^ 2 ∂P := by
    intro k hk
    have hkK : k ≤ K := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    -- the past and the future of `k`
    set V : Ω → (Finset.range k → ℝ) := fun ω i => Y i ω with hV
    set W : Ω → (Finset.Ico k K → ℝ) := fun ω i => Y i ω with hW
    have hVW : IndepFun V W P :=
      hi.indepFun_finset (Finset.range k) (Finset.Ico k K)
        (Finset.disjoint_left.2 fun i h1 h3 => (Finset.mem_range.1 h1).not_ge (Finset.mem_Ico.1 h3).1) hY
    set ex : (Finset.range k → ℝ) → ℕ → ℝ := fun v i => if h : i ∈ Finset.range k then v ⟨i, h⟩ else 0 with hex
    set T : ℕ → (Finset.range k → ℝ) → ℝ := fun j v => ∑ i ∈ Finset.range j, ex v i with hT
    have hexm : ∀ i, Measurable fun v => ex v i := by
      intro i
      by_cases h : i ∈ Finset.range k
      · simp only [hex, dif_pos h]; exact measurable_pi_apply _
      · simp only [hex, dif_neg h]; exact measurable_const
    have hTm : ∀ j, Measurable (T j) := fun j => Finset.measurable_sum _ fun i _ => hexm i
    have hTS : ∀ j ≤ k, ∀ ω, T j (V ω) = S j ω := by
      intro j hj ω
      refine Finset.sum_congr rfl fun i hij => ?_
      have : i ∈ Finset.range k := Finset.mem_range.2 ((Finset.mem_range.1 hij).trans_le hj)
      simp only [hex, dif_pos this, hV]
    set A : Set (Finset.range k → ℝ) := {v | a ≤ |T k v| ∧ ∀ j < k, |T j v| < a} with hA
    have hAm : MeasurableSet A := by
      have h1 : MeasurableSet {v | a ≤ |T k v|} := measurableSet_le measurable_const (hTm k).abs
      have h3 : MeasurableSet {v | ∀ j < k, |T j v| < a} := by
        simp only [setOf_forall]
        exact .iInter fun j => .iInter fun _ => measurableSet_lt (hTm j).abs measurable_const
      exact h1.inter h3
    have hEA : ∀ ω, ω ∈ E k ↔ V ω ∈ A := by
      intro ω
      simp only [hE, hA, mem_setOf_eq, hTS k le_rfl]
      refine and_congr_right fun _ => forall₂_congr fun j hj => ?_
      rw [hTS j hj.le]
    set R : Ω → ℝ := fun ω => S K ω - S k ω with hR
    have hR2 : MemLp R 2 P := (hS2 K).sub (hS2 k)
    have hRW : ∀ ω, R ω = ∑ i : Finset.Ico k K, W ω i := by
      intro ω
      simp only [hR, hS, hW]
      rw [Finset.sum_coe_sort (Finset.Ico k K) fun i => Y i ω, Finset.sum_Ico_eq_sub _ hkK]
    have hR0 : ∫ ω, R ω ∂P = 0 := by
      have : ∀ j, ∫ ω, S j ω ∂P = 0 := fun j => by
        rw [integral_finsetSum _ fun i _ => (h2 i).integrable one_le_two]
        exact Finset.sum_eq_zero fun i _ => h0 i
      rw [integral_sub ((hS2 K).integrable one_le_two) ((hS2 k).integrable one_le_two), this, this, sub_zero]
    set U : Ω → ℝ := fun ω => (E k).indicator (S k) ω with hU
    have hUV : ∀ ω, U ω = A.indicator (T k) (V ω) := by
      intro ω
      by_cases h : ω ∈ E k
      · rw [hU]
        simp only [indicator_of_mem h, indicator_of_mem ((hEA ω).1 h), hTS k le_rfl]
      · rw [hU]
        simp only [indicator_of_notMem h, indicator_of_notMem (mt (hEA ω).2 h)]
    have hUR : IndepFun U R P := by
      have h1 := hVW.comp (φ := A.indicator (T k)) (ψ := fun w => ∑ i : Finset.Ico k K, w i)
        ((hTm k).indicator hAm) (Finset.measurable_sum _ fun i _ => measurable_pi_apply _)
      exact h1.congr (.of_forall fun ω => (hUV ω).symm) (.of_forall fun ω => (hRW ω).symm)
    have hUm : Measurable U := (hSm k).indicator (hEm k)
    have hcross : ∫ ω, U ω * R ω ∂P = 0 := by
      rw [hUR.integral_fun_mul_eq_mul_integral hUm.aestronglyMeasurable hR2.aestronglyMeasurable, hR0, mul_zero]
    have hU2 : MemLp U 2 P := (hS2 k).indicator (hEm k)
    have hsq : Integrable (fun ω => (E k).indicator (fun ω => (S k ω) ^ 2) ω) P := (hS2 k).integrable_sq.indicator (hEm k)
    have hcr : Integrable (fun ω => U ω * R ω) P := hU2.integrable_mul hR2
    have h1 : ∫ ω, ((E k).indicator (fun ω => (S k ω) ^ 2) ω + 2 * (U ω * R ω)) ∂P ≤ ∫ ω in E k, (S K ω) ^ 2 ∂P := by
      rw [← integral_indicator (hEm k)]
      refine integral_mono (hsq.add (hcr.const_mul 2)) (hSK.indicator (hEm k)) fun ω => ?_
      by_cases h : ω ∈ E k
      · simp only [hU, indicator_of_mem h, hR]
        nlinarith [sq_nonneg (S K ω - S k ω)]
      · simp [hU, indicator_of_notMem h]
    rw [integral_add hsq (hcr.const_mul 2), integral_const_mul, hcross, mul_zero, add_zero, integral_indicator (hEm k)] at h1
    refine le_trans ?_ h1
    have h3 : ∫ _ in E k, a ^ 2 ∂P ≤ ∫ ω in E k, (S k ω) ^ 2 ∂P := by
      refine setIntegral_mono_on (integrable_const _).integrableOn (hS2 k).integrable_sq.integrableOn (hEm k) fun ω hω => ?_
      rw [← sq_abs (S k ω)]
      exact pow_le_pow_left₀ ha.le hω.1 2
    rwa [setIntegral_const, smul_eq_mul, mul_comm] at h3
  have hsum : ∫ ω, (S K ω) ^ 2 ∂P = ∑ i ∈ Finset.range K, ∫ ω, (Y i ω) ^ 2 ∂P := by
    have h1 := IndepFun.variance_sum (μ := P) (X := Y) (s := Finset.range K) (fun i _ => h2 i)
      fun i _ j _ hij => hi.indepFun hij
    have h3 : (∑ i ∈ Finset.range K, Y i) = S K := by
      funext ω; simp [hS, Finset.sum_apply]
    have h4 : ∫ ω, S K ω ∂P = 0 := by
      rw [integral_finsetSum _ fun i _ => (h2 i).integrable one_le_two]
      exact Finset.sum_eq_zero fun i _ => h0 i
    rw [h3, variance_of_integral_eq_zero (hSm K).aemeasurable h4] at h1
    rw [h1]
    exact Finset.sum_congr rfl fun i _ => variance_of_integral_eq_zero (hY i).aemeasurable (h0 i)
  have htot : a ^ 2 * ∑ k ∈ Finset.range (K + 1), P.real (E k) ≤ ∫ ω, (S K ω) ^ 2 ∂P := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum key).trans ?_
    rw [← integral_biUnion_finset _ (fun k _ => hEm k) hdisj fun k _ => hSK.integrableOn]
    exact setIntegral_le_integral hSK (.of_forall fun ω => sq_nonneg _)
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have h5 : ∑ k ∈ Finset.range (K + 1), P (E k) = ENNReal.ofReal (∑ k ∈ Finset.range (K + 1), P.real (E k)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ => measureReal_nonneg]
    exact Finset.sum_congr rfl fun k _ => (ofReal_measureReal (measure_ne_top _ _)).symm
  rw [h5]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_div_iff₀ (by positivity), mul_comm, ← hsum]
  exact htot

end kolmogorov

/-! ## Mean and second moment of a Poisson integral -/

section moments

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω} {N : Ω → Measure S} {M : Measure S}

lemma mean_lintegral [SigmaFinite M] (h : IsPoisson N M P) (hN : AEMeasurable N P) {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, ∫⁻ x, f x ∂N ω ∂P = ∫⁻ x, f x ∂M := by
  have hb : P.bind N = M := by
    refine Measure.ext fun A hA => ?_
    have hmono : Monotone fun n => A ∩ spanningSets M n := fun m n hmn =>
      inter_subset_inter_right _ (monotone_spanningSets M hmn)
    have hU : A = ⋃ n, A ∩ spanningSets M n := by rw [← inter_iUnion, iUnion_spanningSets, inter_univ]
    rw [hU, hmono.measure_iUnion, hmono.measure_iUnion]
    refine iSup_congr fun n => ?_
    have hm := hA.inter (measurableSet_spanningSets M n)
    rw [Measure.bind_apply hm hN]
    exact MoT.POIA.mean_set h hm (measure_ne_top_of_subset inter_subset_right (measure_spanningSets_lt_top M n).ne)
  rw [← hb, Measure.lintegral_bind hN hf.aemeasurable]

lemma sq_lintegral [SigmaFinite M] (h : IsPoisson N M P) (hN : AEMeasurable N P) {B : Set S} (hB : MeasurableSet B)
    (hM : M B ≠ ⊤) {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, (∫⁻ x in B, f x ∂N ω) ^ 2 ∂P = (∫⁻ x in B, f x ∂M) ^ 2 + ∫⁻ x in B, f x ^ 2 ∂M := by
  have := MoT.POIA.isProbabilityMeasure h
  have hmeas : Measurable fun ν : Measure S => ∫⁻ y in B, f y ∂ν := by
    simp_rw [← lintegral_indicator hB]
    exact Measure.measurable_lintegral (hf.indicator hB)
  set F : S → Measure S → ℝ≥0∞ := fun x ν => f x * ∫⁻ y in B, f y ∂ν with hF
  have hFm : Measurable (Function.uncurry F) := (hf.comp measurable_fst).mul (hmeas.comp measurable_snd)
  have h1 := MoT.POIA.mecke_fin h hN hB hM hFm
  have hmean : ∫⁻ ω, ∫⁻ y in B, f y ∂N ω ∂P = ∫⁻ y in B, f y ∂M := by
    simp_rw [← lintegral_indicator hB]
    exact mean_lintegral h hN (hf.indicator hB)
  have hL : ∫⁻ ω, ∫⁻ x in B, F x (N ω) ∂N ω ∂P = ∫⁻ ω, (∫⁻ x in B, f x ∂N ω) ^ 2 ∂P := by
    refine lintegral_congr fun ω => ?_
    rw [hF, lintegral_mul_const _ hf, sq]
  have hR : ∫⁻ x in B, ∫⁻ ω, F x (N ω + Measure.dirac x) ∂P ∂M =
      ∫⁻ x in B, (f x * ∫⁻ y in B, f y ∂M) + f x ^ 2 ∂M := by
    refine setLIntegral_congr_fun hB fun x hx => ?_
    have h2 : ∀ ω, F x (N ω + Measure.dirac x) = f x * ((∫⁻ y in B, f y ∂N ω) + f x) := by
      intro ω
      classical
      simp only [hF]
      rw [Measure.restrict_add, lintegral_add_measure, restrict_dirac' hB, ite_eq_left hx, lintegral_dirac' _ hf]
    simp only [h2]
    have h3 : AEMeasurable (fun ω => ∫⁻ y in B, f y ∂N ω) P := hmeas.comp_aemeasurable hN
    rw [lintegral_const_mul'' _ (h3.add_const _), lintegral_add_right' _ aemeasurable_const, hmean, lintegral_const,
      measure_univ, mul_one, mul_add, sq]
  rw [hL, hR] at h1
  rw [h1, lintegral_add_left (hf.mul_const _), lintegral_mul_const _ hf, sq (∫⁻ x in B, f x ∂M)]

/-- The centred Poisson integral over a set of finite mass: square integrable, mean zero, variance `∫_B f² dM`. -/
lemma centred [SigmaFinite M] (h : IsPoisson N M P) (hN : Measurable N) {B : Set S} (hB : MeasurableSet B) (hM : M B ≠ ⊤)
    {f : S → ℝ≥0∞} (hf : Measurable f) (h1 : ∫⁻ x in B, f x ∂M ≠ ⊤) (h2 : ∫⁻ x in B, f x ^ 2 ∂M ≠ ⊤) :
    let Y := fun ω => (∫⁻ x in B, f x ∂N ω).toReal - (∫⁻ x in B, f x ∂M).toReal
    Measurable Y ∧ MemLp Y 2 P ∧ ∫ ω, Y ω ∂P = 0 ∧ ∫ ω, (Y ω) ^ 2 ∂P = (∫⁻ x in B, f x ^ 2 ∂M).toReal := by
  intro Y
  have := MoT.POIA.isProbabilityMeasure h
  set X : Ω → ℝ≥0∞ := fun ω => ∫⁻ x in B, f x ∂N ω with hX
  have hXm : Measurable X := by
    have hmeas : Measurable fun ν : Measure S => ∫⁻ y in B, f y ∂ν := by
      simp_rw [← lintegral_indicator hB]
      exact Measure.measurable_lintegral (hf.indicator hB)
    exact hmeas.comp hN
  have hmean : ∫⁻ ω, X ω ∂P = ∫⁻ x in B, f x ∂M := by
    simp only [hX, ← lintegral_indicator hB]
    exact mean_lintegral h hN.aemeasurable (hf.indicator hB)
  have hsq : ∫⁻ ω, X ω ^ 2 ∂P = (∫⁻ x in B, f x ∂M) ^ 2 + ∫⁻ x in B, f x ^ 2 ∂M :=
    sq_lintegral h hN.aemeasurable hB hM hf
  have hsqfin : ∫⁻ ω, X ω ^ 2 ∂P ≠ ⊤ := by
    rw [hsq]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.pow_ne_top h1, h2⟩
  have hfin : ∀ᵐ ω ∂P, X ω < ⊤ := ae_lt_top hXm (by rw [hmean]; exact h1)
  have hZm : Measurable fun ω => (X ω).toReal := hXm.ennreal_toReal
  have hZ2 : MemLp (fun ω => (X ω).toReal) 2 P := by
    refine (memLp_two_iff_integrable_sq hZm.aestronglyMeasurable).2 ?_
    have : (fun ω => (X ω).toReal ^ 2) = fun ω => (X ω ^ 2).toReal := funext fun ω => (ENNReal.toReal_pow _ _).symm
    rw [this]
    exact integrable_toReal_of_lintegral_ne_top (hXm.pow_const 2).aemeasurable hsqfin
  have hEZ : ∫ ω, (X ω).toReal ∂P = (∫⁻ x in B, f x ∂M).toReal := by
    rw [integral_toReal hXm.aemeasurable hfin, hmean]
  have hEZ2 : ∫ ω, (X ω).toReal ^ 2 ∂P = (∫⁻ x in B, f x ∂M).toReal ^ 2 + (∫⁻ x in B, f x ^ 2 ∂M).toReal := by
    have : (fun ω => (X ω).toReal ^ 2) = fun ω => (X ω ^ 2).toReal := funext fun ω => (ENNReal.toReal_pow _ _).symm
    rw [this, integral_toReal (hXm.pow_const 2).aemeasurable (ae_lt_top (hXm.pow_const 2) hsqfin), hsq,
      ENNReal.toReal_add (ENNReal.pow_ne_top h1) h2, ENNReal.toReal_pow]
  have hY : Y = fun ω => (X ω).toReal - (∫⁻ x in B, f x ∂M).toReal := rfl
  have hYm : Measurable Y := hZm.sub_const _
  have hY0 : ∫ ω, Y ω ∂P = 0 := by
    rw [hY, integral_sub (hZ2.integrable one_le_two) (integrable_const _), hEZ, integral_const, probReal_univ,
      one_smul, sub_self]
  refine ⟨hYm, hZ2.sub (memLp_const _), hY0, ?_⟩
  rw [← variance_of_integral_eq_zero hYm.aemeasurable hY0, hY, variance_sub_const hZm.aestronglyMeasurable,
    variance_eq_sub hZ2]
  have : ∫ ω, ((fun ω => (X ω).toReal) ^ 2) ω ∂P = ∫ ω, (X ω).toReal ^ 2 ∂P := rfl
  rw [this, hEZ2, hEZ]
  ring

end moments

/-! ## The intensity -/

/-- The jump measure `c c_p z^{-1-p} dz` on `z > 0`. -/
def PiSt (c p : ℝ) : Measure ℝ := (volume.restrict (Ioi (0 : ℝ))).withDensity fun z => ENNReal.ofReal (c * cStable p * z ^ (-1 - p))

/-- The intensity of the jumps, on (time, size). -/
def IntSt (c p : ℝ) : Measure (ℝ≥0 × ℝ) := leb.prod (PiSt c p)

lemma leb_apply {A : Set ℝ≥0} (hA : MeasurableSet A) : leb A = volume (Real.toNNReal ⁻¹' A ∩ Ici 0) := by
  rw [leb, Measure.map_apply measurable_real_toNNReal hA, Measure.restrict_apply (measurable_real_toNNReal hA)]

lemma leb_Ioc (a b : ℝ≥0) : leb (Ioc a b) = ((b - a : ℝ≥0) : ℝ≥0∞) := by
  have h : Real.toNNReal ⁻¹' Ioc a b ∩ Ici 0 = Ioc (a : ℝ) b := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_Ioc, mem_Ici]
    constructor
    · rintro ⟨⟨h1, h2⟩, h0⟩
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal x h0] at h1
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal x h0] at h2
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      have h0 : 0 ≤ x := a.2.trans h1.le
      rw [← NNReal.coe_lt_coe, ← NNReal.coe_le_coe, Real.coe_toNNReal x h0]
      exact ⟨⟨h1, h2⟩, h0⟩
  rw [leb_apply measurableSet_Ioc, h, Real.volume_Ioc, ENNReal.coe_nnreal_eq]
  rcases le_total a b with hab | hab
  · rw [NNReal.coe_sub hab]
  · rw [tsub_eq_zero_of_le hab, NNReal.coe_zero, ENNReal.ofReal_zero]
    exact ENNReal.ofReal_of_nonpos (sub_nonpos.2 (NNReal.coe_le_coe.2 hab))

lemma leb_singleton_zero : leb {0} = 0 := by
  rw [leb_apply (measurableSet_singleton _)]
  refine measure_mono_null (t := {(0 : ℝ)}) (fun x hx => ?_) Real.volume_singleton
  obtain ⟨h1, h2⟩ := hx
  rw [mem_preimage, mem_singleton_iff] at h1
  rw [mem_singleton_iff]
  exact le_antisymm (Real.toNNReal_eq_zero.1 h1) h2

lemma leb_Iic (b : ℝ≥0) : leb (Iic b) = (b : ℝ≥0∞) := by
  have h : Iic b = {0} ∪ Ioc 0 b := by
    ext x
    simp only [mem_Iic, mem_union, mem_singleton_iff, mem_Ioc]
    constructor
    · intro hx
      rcases eq_zero_or_pos x with h | h
      exacts [Or.inl h, Or.inr ⟨h, hx⟩]
    · rintro (h | h)
      exacts [h ▸ zero_le, h.2]
  refine le_antisymm ?_ ?_
  · rw [h]
    refine (measure_union_le _ _).trans ?_
    rw [leb_singleton_zero, leb_Ioc, zero_add, tsub_zero]
  · refine le_trans ?_ (measure_mono (Ioc_subset_Iic_self (a := (0 : ℝ≥0))))
    rw [leb_Ioc, tsub_zero]

instance sigmaFinite_leb : SigmaFinite leb := by
  refine ⟨⟨⟨fun n => Iic (n : ℝ≥0), fun _ => trivial, fun n => ?_, ?_⟩⟩⟩
  · rw [leb_Iic]
    exact ENNReal.coe_lt_top
  · refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
    obtain ⟨n, hn⟩ := exists_nat_ge x
    exact ⟨n, hn⟩

instance sigmaFinite_PiSt (c p : ℝ) : SigmaFinite (PiSt c p) := by
  unfold PiSt
  exact SigmaFinite.withDensity_ofReal _

instance sigmaFinite_IntSt (c p : ℝ) : SigmaFinite (IntSt c p) := by
  unfold IntSt
  infer_instance

lemma cStable_pos {p : ℝ} (hp : 1 < p ∧ p < 2) : 0 < cStable p :=
  div_pos (mul_pos (by linarith [hp.1]) (by linarith [hp.1])) (Real.Gamma_pos_of_pos (by linarith [hp.2]))

lemma setLIntegral_PiSt (c p : ℝ) {A : Set ℝ} (hA : MeasurableSet A) (hA0 : A ⊆ Ioi 0) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z in A, f z ∂PiSt c p = ∫⁻ z in A, ENNReal.ofReal (c * cStable p * z ^ (-1 - p)) * f z := by
  have hg : Measurable fun z : ℝ => ENNReal.ofReal (c * cStable p * z ^ (-1 - p)) := by fun_prop
  rw [PiSt, restrict_withDensity hA, Measure.restrict_restrict hA, inter_eq_left.2 hA0,
    lintegral_withDensity_eq_lintegral_mul _ hg hf]
  rfl

/-- `∫_{z > u} z^k c c_p z^{-1-p} dz` for `k < p`. -/
lemma tail_pow {c p : ℝ} (hc : 0 < c) (hp : 1 < p ∧ p < 2) {u : ℝ} (hu : 0 < u) (k : ℕ) (hk : (k : ℝ) < p) :
    ∫⁻ z in Ioi u, ENNReal.ofReal z ^ k ∂PiSt c p = ENNReal.ofReal (c * cStable p * u ^ ((k : ℝ) - p) / (p - k)) := by
  have hcp := cStable_pos hp
  have ha : (k : ℝ) - 1 - p < -1 := by linarith
  have hi : IntegrableOn (fun x : ℝ => c * cStable p * x ^ ((k : ℝ) - 1 - p)) (Ioi u) :=
    (integrableOn_Ioi_rpow_of_lt ha hu).const_mul _
  rw [setLIntegral_PiSt c p measurableSet_Ioi (Ioi_subset_Ioi hu.le) (by fun_prop)]
  have h1 : ∫⁻ z in Ioi u, ENNReal.ofReal (c * cStable p * z ^ (-1 - p)) * ENNReal.ofReal z ^ k =
      ∫⁻ z in Ioi u, ENNReal.ofReal (c * cStable p * z ^ ((k : ℝ) - 1 - p)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
    have hz0 : 0 < z := hu.trans hz
    rw [← ENNReal.ofReal_pow hz0.le, ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hc.le hcp.le)
      (Real.rpow_nonneg hz0.le _))]
    congr 1
    rw [mul_assoc, ← Real.rpow_natCast z k, ← Real.rpow_add hz0]
    congr 2
    ring
  rw [h1, ← ofReal_integral_eq_lintegral_ofReal hi]
  · congr 1
    rw [integral_const_mul, integral_Ioi_rpow_of_lt ha hu, show (k : ℝ) - 1 - p + 1 = (k : ℝ) - p by ring]
    have h2 : (k : ℝ) - p ≠ 0 := by linarith
    have h3 : p - (k : ℝ) ≠ 0 := by linarith
    field_simp
    ring
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun x hx => ?_)
    exact mul_nonneg (mul_nonneg hc.le hcp.le) (Real.rpow_nonneg (hu.trans hx).le _)

/-- `∫_{0 < z ≤ u} z² c c_p z^{-1-p} dz`, bounded from above. -/
lemma head_sq {c p : ℝ} (hc : 0 < c) (hp : 1 < p ∧ p < 2) {u : ℝ} (hu : 0 < u) :
    ∫⁻ z in Ioc 0 u, ENNReal.ofReal z ^ 2 ∂PiSt c p = ENNReal.ofReal (c * cStable p * u ^ (2 - p) / (2 - p)) := by
  have hcp := cStable_pos hp
  have ha : -1 < 1 - p := by linarith [hp.2]
  rw [setLIntegral_PiSt c p measurableSet_Ioc Ioc_subset_Ioi_self (by fun_prop)]
  have h1 : ∫⁻ z in Ioc 0 u, ENNReal.ofReal (c * cStable p * z ^ (-1 - p)) * ENNReal.ofReal z ^ 2 =
      ∫⁻ z in Ioc 0 u, ENNReal.ofReal (c * cStable p * z ^ (1 - p)) := by
    refine setLIntegral_congr_fun measurableSet_Ioc fun z hz => ?_
    have hz0 : 0 < z := hz.1
    rw [← ENNReal.ofReal_pow hz0.le, ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hc.le hcp.le)
      (Real.rpow_nonneg hz0.le _))]
    congr 1
    rw [mul_assoc, ← Real.rpow_natCast z 2, ← Real.rpow_add hz0]
    congr 2
    push_cast
    ring
  have hi : IntegrableOn (fun x : ℝ => c * cStable p * x ^ (1 - p)) (Ioc 0 u) :=
    ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := u) ha).1).const_mul _
  rw [h1, ← ofReal_integral_eq_lintegral_ofReal hi]
  · congr 1
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hu.le, integral_rpow (Or.inl ha),
      show 1 - p + 1 = 2 - p by ring, Real.zero_rpow (by linarith [hp.2] : (2 : ℝ) - p ≠ 0), sub_zero, mul_div_assoc]
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun x hx => ?_)
    exact mul_nonneg (mul_nonneg hc.le hcp.le) (Real.rpow_nonneg hx.1.le _)

/-! ## The compensated sums -/

/-- The cut `2^{-n}`. -/
def un (n : ℕ) : ℝ := (1 / 2) ^ n

lemma un_pos (n : ℕ) : 0 < un n := by unfold un; positivity

lemma un_anti : Antitone un := fun _ _ h => pow_le_pow_of_le_one (by norm_num) (by norm_num) h

/-- The mean rate of the jumps larger than `2^{-n}`. -/
def mm (c p : ℝ) (n : ℕ) : ℝ := c * cStable p * un n ^ (1 - p) / (p - 1)

/-- The sizes `> 2^{-n}` at times `≤ t`, minus the mean. -/
def Sn (c p : ℝ) (ν : Measure (ℝ≥0 × ℝ)) (n : ℕ) (t : ℝ≥0) : ℝ :=
  (∫⁻ x in Iic t ×ˢ Ioi (un n), ENNReal.ofReal x.2 ∂ν).toReal - t * mm c p n

/-- The compensated sum of all jumps. -/
def Phi (c p : ℝ) (ν : Measure (ℝ≥0 × ℝ)) (t : ℝ≥0) : ℝ := limUnder atTop fun n => Sn c p ν n t

lemma measurable_size : Measurable fun x : ℝ≥0 × ℝ => ENNReal.ofReal x.2 := measurable_snd.ennreal_ofReal

lemma measurable_setLInt {A : Set (ℝ≥0 × ℝ)} (hA : MeasurableSet A) :
    Measurable fun ν : Measure (ℝ≥0 × ℝ) => ∫⁻ x in A, ENNReal.ofReal x.2 ∂ν := by
  simp_rw [← lintegral_indicator hA]
  exact Measure.measurable_lintegral (measurable_size.indicator hA)

lemma measurable_Sn (c p : ℝ) (n : ℕ) (t : ℝ≥0) : Measurable fun ν => Sn c p ν n t :=
  ((measurable_setLInt (measurableSet_Iic.prod measurableSet_Ioi)).ennreal_toReal).sub_const _

lemma measurable_Phi (c p : ℝ) (t : ℝ≥0) : Measurable fun ν => Phi c p ν t :=
  (StronglyMeasurable.limUnder fun n => (measurable_Sn c p n t).stronglyMeasurable).measurable

lemma setLIntegral_IntSt (c p : ℝ) {I : Set ℝ≥0} {A : Set ℝ} (k : ℕ) :
    ∫⁻ x in I ×ˢ A, ENNReal.ofReal x.2 ^ k ∂IntSt c p = leb I * ∫⁻ z in A, ENNReal.ofReal z ^ k ∂PiSt c p := by
  have hm : Measurable fun z : ℝ => ENNReal.ofReal z ^ k := ENNReal.measurable_ofReal.pow_const k
  rw [IntSt, ← Measure.prod_restrict, lintegral_prod (fun x => ENNReal.ofReal x.2 ^ k) (hm.comp measurable_snd).aemeasurable]
  simp only
  rw [lintegral_const, Measure.restrict_apply_univ, mul_comm]

section poisson

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Measure (ℝ≥0 × ℝ)} {c p : ℝ}

lemma mean_tail (hc : 0 < c) (hp : 1 < p ∧ p < 2) (I : Set ℝ≥0) {u : ℝ} (hu : 0 < u) :
    ∫⁻ x in I ×ˢ Ioi u, ENNReal.ofReal x.2 ∂IntSt c p = leb I * ENNReal.ofReal (c * cStable p * u ^ (1 - p) / (p - 1)) := by
  have h := setLIntegral_IntSt c p (I := I) (A := Ioi u) 1
  have h2 := tail_pow hc hp hu 1 (by exact_mod_cast hp.1)
  simp only [pow_one, Nat.cast_one] at h h2
  rw [h, h2]

/-- Almost surely all the sums are finite and no atom sits at time zero. -/
lemma ae_fin (hN : IsPoisson N (IntSt c p) P) (hNm : Measurable N) (hc : 0 < c) (hp : 1 < p ∧ p < 2) :
    ∀ᵐ ω ∂P, (∀ (n : ℕ) (t : ℝ≥0), ∫⁻ x in Iic t ×ˢ Ioi (un n), ENNReal.ofReal x.2 ∂N ω ≠ ⊤) ∧
      ∀ n : ℕ, N ω (({0} : Set ℝ≥0) ×ˢ Ioi (un n)) = 0 := by
  have h1 : ∀ᵐ ω ∂P, ∀ (n k : ℕ), ∫⁻ x in Iic (k : ℝ≥0) ×ˢ Ioi (un n), ENNReal.ofReal x.2 ∂N ω ≠ ⊤ := by
    rw [ae_all_iff]; intro n; rw [ae_all_iff]; intro k
    have hA : MeasurableSet (Iic (k : ℝ≥0) ×ˢ Ioi (un n)) := measurableSet_Iic.prod measurableSet_Ioi
    have h2 : ∫⁻ ω, ∫⁻ x in Iic (k : ℝ≥0) ×ˢ Ioi (un n), ENNReal.ofReal x.2 ∂N ω ∂P ≠ ⊤ := by
      simp_rw [← lintegral_indicator hA]
      rw [mean_lintegral hN hNm.aemeasurable (measurable_size.indicator hA), lintegral_indicator hA,
        mean_tail hc hp _ (un_pos n), leb_Iic]
      exact ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
    exact (ae_lt_top ((measurable_setLInt hA).comp hNm) h2).mono fun ω h => h.ne
  have h3 : ∀ᵐ ω ∂P, ∀ n : ℕ, N ω (({0} : Set ℝ≥0) ×ˢ Ioi (un n)) = 0 := by
    rw [ae_all_iff]; intro n
    have hA : MeasurableSet (({0} : Set ℝ≥0) ×ˢ Ioi (un n)) := (measurableSet_singleton _).prod measurableSet_Ioi
    have h0 : IntSt c p (({0} : Set ℝ≥0) ×ˢ Ioi (un n)) = 0 := by
      rw [IntSt, Measure.prod_prod, leb_singleton_zero, zero_mul]
    have h2 := MoT.POIA.mean_set hN hA (by rw [h0]; exact ENNReal.zero_ne_top)
    rw [h0] at h2
    have h4 : Measurable fun ω => N ω (({0} : Set ℝ≥0) ×ˢ Ioi (un n)) := (Measure.measurable_coe hA).comp hNm
    exact (lintegral_eq_zero_iff h4).1 h2
  filter_upwards [h1, h3] with ω h h'
  refine ⟨fun n t => ?_, h'⟩
  obtain ⟨k, hk⟩ := exists_nat_ge t
  exact ne_top_of_le_ne_top (h n k) (lintegral_mono' (Measure.restrict_mono
    (prod_mono (Iic_subset_Iic.2 hk) subset_rfl) le_rfl) le_rfl)

/-- The sum of the sizes in the band `(2^{-(n+1)}, 2^{-n}]` at times `≤ t`. -/
def Aband (ν : Measure (ℝ≥0 × ℝ)) (n : ℕ) (t : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ x in Iic t ×ˢ Ioc (un (n + 1)) (un n), ENNReal.ofReal x.2 ∂ν

lemma tail_split (ν : Measure (ℝ≥0 × ℝ)) (n : ℕ) (I : Set ℝ≥0) (hI : MeasurableSet I) :
    ∫⁻ x in I ×ˢ Ioi (un (n + 1)), ENNReal.ofReal x.2 ∂ν =
      (∫⁻ x in I ×ˢ Ioc (un (n + 1)) (un n), ENNReal.ofReal x.2 ∂ν) + ∫⁻ x in I ×ˢ Ioi (un n), ENNReal.ofReal x.2 ∂ν := by
  have h : I ×ˢ Ioi (un (n + 1)) = I ×ˢ Ioc (un (n + 1)) (un n) ∪ I ×ˢ Ioi (un n) := by
    rw [← prod_union, Ioc_union_Ioi_eq_Ioi (un_anti n.le_succ)]
  rw [h, lintegral_union (hI.prod measurableSet_Ioi)]
  exact Disjoint.set_prod_right (Ioc_disjoint_Ioi le_rfl) _ _

/-- The mean rate of the band. -/
def bm (c p : ℝ) (n : ℕ) : ℝ := mm c p (n + 1) - mm c p n

lemma Sn_sub {ν : Measure (ℝ≥0 × ℝ)} (hfin : ∀ (n : ℕ) (t : ℝ≥0), ∫⁻ x in Iic t ×ˢ Ioi (un n), ENNReal.ofReal x.2 ∂ν ≠ ⊤)
    (n : ℕ) (t : ℝ≥0) : Sn c p ν (n + 1) t - Sn c p ν n t = (Aband ν n t).toReal - t * bm c p n := by
  have h := tail_split ν n (Iic t) measurableSet_Iic
  have h1 : Aband ν n t ≠ ⊤ := ne_top_of_le_ne_top (hfin (n + 1) t) (by rw [h]; exact le_self_add)
  unfold Sn bm
  rw [h, ENNReal.toReal_add (by exact h1) (hfin n t)]
  unfold Aband
  ring

lemma mean_band (hc : 0 < c) (hp : 1 < p ∧ p < 2) (I : Set ℝ≥0) (hI : MeasurableSet I) (hI' : leb I ≠ ⊤) (n : ℕ) :
    ∫⁻ x in I ×ˢ Ioc (un (n + 1)) (un n), ENNReal.ofReal x.2 ∂IntSt c p = leb I * ENNReal.ofReal (bm c p n) := by
  have h := tail_split (IntSt c p) n I hI
  rw [mean_tail hc hp I (un_pos _), mean_tail hc hp I (un_pos _)] at h
  have h1 : 0 ≤ mm c p n := div_nonneg (mul_nonneg (mul_nonneg hc.le (cStable_pos hp).le)
    (Real.rpow_nonneg (un_pos n).le _)) (by linarith [hp.1])
  unfold bm
  rw [ENNReal.ofReal_sub _ h1, ENNReal.mul_sub fun _ _ => hI']
  unfold mm
  rw [h, ENNReal.add_sub_cancel_right (ENNReal.mul_ne_top hI' ENNReal.ofReal_ne_top)]

lemma bm_nonneg (hc : 0 < c) (hp : 1 < p ∧ p < 2) (n : ℕ) : 0 ≤ bm c p n := by
  unfold bm mm
  rw [sub_nonneg]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hc.le (cStable_pos hp).le))
    (by linarith [hp.1])
  exact Real.rpow_le_rpow_of_nonpos (un_pos _) (un_anti n.le_succ) (by linarith [hp.1])

/-- Kolmogorov's inequality for the band on a grid of mesh `h`. -/
lemma grid (hN : IsPoisson N (IntSt c p) P) (hNm : Measurable N) (hc : 0 < c) (hp : 1 < p ∧ p < 2) (n : ℕ) (h : ℝ≥0)
    (K : ℕ) {a : ℝ} (ha : 0 < a) :
    P {ω | ∃ k ≤ K, a ≤ |∑ j ∈ Finset.range k,
        ((∫⁻ x in Ioc ((j : ℝ≥0) * h) ((j + 1 : ℕ) * h) ×ˢ Ioc (un (n + 1)) (un n), ENNReal.ofReal x.2 ∂N ω).toReal
          - h * bm c p n)|} ≤
      ENNReal.ofReal (K * (h * (c * cStable p * un n ^ (2 - p) / (2 - p))) / a ^ 2) := by
  have := MoT.POIA.isProbabilityMeasure hN
  set I : ℕ → Set ℝ≥0 := fun j => Ioc ((j : ℝ≥0) * h) ((j + 1 : ℕ) * h) with hI
  set B : ℕ → Set (ℝ≥0 × ℝ) := fun j => I j ×ˢ Ioc (un (n + 1)) (un n) with hB
  have hIm : ∀ j, MeasurableSet (I j) := fun j => measurableSet_Ioc
  have hBm : ∀ j, MeasurableSet (B j) := fun j => (hIm j).prod measurableSet_Ioc
  have hlI : ∀ j, leb (I j) = (h : ℝ≥0∞) := by
    intro j
    rw [hI, leb_Ioc]
    congr 1
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_tsub_cancel_left]
  have hmono : Monotone fun j : ℕ => (j : ℝ≥0) * h := fun _ _ hij => mul_le_mul_of_nonneg_right (Nat.cast_le.2 hij) zero_le
  have hd : Pairwise (Function.onFun Disjoint B) := by
    intro i j hij
    refine Disjoint.set_prod_left ?_ _ _
    have := hmono.pairwise_disjoint_on_Ioc_succ hij
    simpa [hI, Function.onFun, Nat.succ_eq_succ] using this
  have hsq : ∀ j, ∫⁻ x in B j, ENNReal.ofReal x.2 ^ 2 ∂IntSt c p ≤
      ENNReal.ofReal (h * (c * cStable p * un n ^ (2 - p) / (2 - p))) := by
    intro j
    rw [hB, setLIntegral_IntSt c p 2, hlI, ENNReal.ofReal_mul (NNReal.coe_nonneg h), ENNReal.ofReal_coe_nnreal]
    refine mul_le_mul_right ?_ _
    rw [← head_sq hc hp (un_pos n)]
    exact lintegral_mono' (Measure.restrict_mono (Ioc_subset_Ioc_left (un_pos _).le) le_rfl) le_rfl
  have hfirst : ∀ j, ∫⁻ x in B j, ENNReal.ofReal x.2 ∂IntSt c p = (h : ℝ≥0∞) * ENNReal.ofReal (bm c p n) := by
    intro j
    rw [hB, mean_band hc hp (I j) (hIm j) (by rw [hlI]; exact ENNReal.coe_ne_top), hlI]
  have hBfin : ∀ j, IntSt c p (B j) ≠ ⊤ := by
    intro j
    rw [hB, IntSt, Measure.prod_prod, hlI]
    refine ENNReal.mul_ne_top ENNReal.coe_ne_top (ne_top_of_le_ne_top ?_ (measure_mono (Ioc_subset_Ioi_self)))
    have h0 := tail_pow hc hp (un_pos (n + 1)) 0 (by simp; linarith [hp.1])
    simp only [pow_zero, setLIntegral_one] at h0
    rw [h0]
    exact ENNReal.ofReal_ne_top
  set Y : ℕ → Ω → ℝ := fun j ω => (∫⁻ x in B j, ENNReal.ofReal x.2 ∂N ω).toReal - h * bm c p n with hY
  have hc' : ∀ j, Measurable (Y j) ∧ MemLp (Y j) 2 P ∧ ∫ ω, Y j ω ∂P = 0 ∧
      ∫ ω, (Y j ω) ^ 2 ∂P = (∫⁻ x in B j, ENNReal.ofReal x.2 ^ 2 ∂IntSt c p).toReal := by
    intro j
    have h1 := centred hN hNm (hBm j) (hBfin j) measurable_size
      (by rw [hfirst]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hsq j))
    have h2 : (∫⁻ x in B j, ENNReal.ofReal x.2 ∂IntSt c p).toReal = h * bm c p n := by
      rw [hfirst, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal (bm_nonneg hc hp n)]
    simp only [h2] at h1
    exact h1
  have hind : iIndepFun Y P := by
    have h1 := MoT.POIA.iIndepFun_restrict hN hNm.aemeasurable hBm hd
    exact h1.comp (fun _ ν => (∫⁻ x, ENNReal.ofReal x.2 ∂ν).toReal - h * bm c p n)
      fun _ => ((Measure.measurable_lintegral measurable_size).ennreal_toReal).sub_const _
  refine (kolmogorov (fun j => (hc' j).1) hind (fun j => (hc' j).2.1) (fun j => (hc' j).2.2.1) ha K).trans ?_
  refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (sq_nonneg a))
  have h0 : 0 ≤ (h : ℝ) * (c * cStable p * un n ^ (2 - p) / (2 - p)) :=
    mul_nonneg h.2 (div_nonneg (mul_nonneg (mul_nonneg hc.le (cStable_pos hp).le) (Real.rpow_nonneg (un_pos n).le _))
      (by linarith [hp.2]))
  have h1 : ∀ j ∈ Finset.range K, ∫ ω, (Y j ω) ^ 2 ∂P ≤ h * (c * cStable p * un n ^ (2 - p) / (2 - p)) := by
    intro j _
    rw [(hc' j).2.2.2]
    exact ENNReal.toReal_le_of_le_ofReal h0 (hsq j)
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- The bound for the oscillation of the band up to time `T`. -/
def an (p : ℝ) (n : ℕ) : ℝ := un n ^ ((2 - p) / 4)

lemma band_bound (hN : IsPoisson N (IntSt c p) P) (hNm : Measurable N) (hc : 0 < c) (hp : 1 < p ∧ p < 2) (T : ℝ≥0)
    (hT : 0 < T) (n : ℕ) :
    P {ω | (∀ (m : ℕ) (t : ℝ≥0), ∫⁻ x in Iic t ×ˢ Ioi (un m), ENNReal.ofReal x.2 ∂N ω ≠ ⊤) ∧
        (∀ m : ℕ, N ω (({0} : Set ℝ≥0) ×ˢ Ioi (un m)) = 0) ∧
        ∃ t ≤ T, 2 * an p n ≤ |Sn c p (N ω) (n + 1) t - Sn c p (N ω) n t|} ≤
      ENNReal.ofReal (2 * T * (c * cStable p / (2 - p)) * (un n ^ ((2 - p) / 2))) := by
  have han : 0 < an p n := Real.rpow_pos_of_pos (un_pos n) _
  have hbm := bm_nonneg hc hp n
  obtain ⟨K, hK⟩ := exists_nat_ge (T * bm c p n / an p n + 1)
  have hK1 : (1 : ℝ) ≤ K := le_trans (le_add_of_nonneg_left (div_nonneg (mul_nonneg T.2 hbm) han.le)) hK
  have hK0 : (0 : ℝ) < K := lt_of_lt_of_le one_pos hK1
  have hKn : (K : ℝ≥0) ≠ 0 := by
    have : K ≠ 0 := by
      rintro rfl
      simp at hK0
    exact_mod_cast this
  set h : ℝ≥0 := T / K with hh
  have hh0 : 0 < h := div_pos hT (pos_iff_ne_zero.2 hKn)
  have hKh : (K : ℝ≥0) * h = T := by rw [hh, mul_div_cancel₀ _ hKn]
  have hbh : (h : ℝ) * bm c p n ≤ an p n := by
    have h1 : (T : ℝ) * bm c p n / an p n ≤ K := le_trans (le_add_of_nonneg_right one_pos.le) hK
    rw [div_le_iff₀ han] at h1
    rw [hh, NNReal.coe_div, NNReal.coe_natCast, div_mul_eq_mul_div, div_le_iff₀ hK0]
    linarith
  refine le_trans (measure_mono ?_) ((grid hN hNm hc hp n h (K + 1) han).trans (ENNReal.ofReal_le_ofReal ?_))
  swap
  · have h1 : (h : ℝ) * K = T := by
      have := congrArg NNReal.toReal hKh
      rw [NNReal.coe_mul, NNReal.coe_natCast, mul_comm] at this
      exact this
    have h2 : (h : ℝ) ≤ T := h1 ▸ le_mul_of_one_le_right h.2 hK1
    have h3 : an p n ^ 2 = un n ^ ((2 - p) / 2) := by
      unfold an
      rw [← Real.rpow_natCast, ← Real.rpow_mul (un_pos n).le]
      congr 1
      push_cast
      ring
    have h4 : un n ^ (2 - p) = un n ^ ((2 - p) / 2) * un n ^ ((2 - p) / 2) := by
      rw [← Real.rpow_add (un_pos n), add_halves]
    have h5 : 0 < un n ^ ((2 - p) / 2) := Real.rpow_pos_of_pos (un_pos n) _
    have h6 : 0 ≤ c * cStable p / (2 - p) := div_nonneg (mul_nonneg hc.le (cStable_pos hp).le) (by linarith [hp.2])
    rw [h3, div_le_iff₀ h5, h4]
    have h7 : ((K + 1 : ℕ) : ℝ) * h ≤ 2 * T := by
      push_cast
      nlinarith [h1, h2]
    calc ((K + 1 : ℕ) : ℝ) * (h * (c * cStable p * (un n ^ ((2 - p) / 2) * un n ^ ((2 - p) / 2)) / (2 - p)))
        = (((K + 1 : ℕ) : ℝ) * h) * ((c * cStable p / (2 - p)) * (un n ^ ((2 - p) / 2) * un n ^ ((2 - p) / 2))) := by ring
      _ ≤ (2 * T) * ((c * cStable p / (2 - p)) * (un n ^ ((2 - p) / 2) * un n ^ ((2 - p) / 2))) :=
          mul_le_mul_of_nonneg_right h7 (mul_nonneg h6 (mul_nonneg h5.le h5.le))
      _ = 2 * T * (c * cStable p / (2 - p)) * un n ^ ((2 - p) / 2) * un n ^ ((2 - p) / 2) := by ring
  rintro ω ⟨hfin, hzero, t, ht, hbig⟩
  by_contra hcon
  simp only [mem_setOf_eq, not_exists, not_and, not_le] at hcon
  -- the values on the grid
  set D : ℝ≥0 → ℝ := fun s => (Aband (N ω) n s).toReal - s * bm c p n with hD
  have hAfin : ∀ s, Aband (N ω) n s ≠ ⊤ := fun s =>
    ne_top_of_le_ne_top (hfin (n + 1) s) (by rw [tail_split _ n _ measurableSet_Iic]; exact le_self_add)
  have hgrid : ∀ k : ℕ, D (k * h) = ∑ j ∈ Finset.range k,
      ((∫⁻ x in Ioc ((j : ℝ≥0) * h) ((j + 1 : ℕ) * h) ×ˢ Ioc (un (n + 1)) (un n), ENNReal.ofReal x.2 ∂N ω).toReal
        - h * bm c p n) := by
    intro k
    induction k with
    | zero =>
      have h0 : Aband (N ω) n 0 = 0 := by
        refine setLIntegral_measure_zero _ _ (measure_mono_null (fun x hx => ?_) (hzero (n + 1)))
        exact ⟨le_antisymm hx.1 zero_le, hx.2.1⟩
      simp [hD, h0]
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih]
      have hle : (k : ℝ≥0) * h ≤ (k + 1 : ℕ) * h := mul_le_mul_of_nonneg_right (Nat.cast_le.2 k.le_succ) zero_le
      have hsplit : Aband (N ω) n ((k + 1 : ℕ) * h) = Aband (N ω) n (k * h) +
          ∫⁻ x in Ioc ((k : ℝ≥0) * h) ((k + 1 : ℕ) * h) ×ˢ Ioc (un (n + 1)) (un n), ENNReal.ofReal x.2 ∂N ω := by
        unfold Aband
        rw [← Iic_union_Ioc_eq_Iic hle, union_prod, lintegral_union (measurableSet_Ioc.prod measurableSet_Ioc)]
        exact Disjoint.set_prod_left (Iic_disjoint_Ioc le_rfl) _ _
      have hfin2 := hAfin ((k + 1 : ℕ) * h)
      rw [hsplit, ENNReal.add_ne_top] at hfin2
      simp only [hD]
      rw [hsplit, ENNReal.toReal_add hfin2.1 hfin2.2]
      push_cast
      ring
  have hmonoA : ∀ s s', s ≤ s' → (Aband (N ω) n s).toReal ≤ (Aband (N ω) n s').toReal := fun s s' hs =>
    ENNReal.toReal_mono (hAfin s') (lintegral_mono' (Measure.restrict_mono
      (prod_mono (Iic_subset_Iic.2 hs) subset_rfl) le_rfl) le_rfl)
  set k : ℕ := ⌊t / h⌋₊ with hk
  have hk1 : (k : ℝ≥0) * h ≤ t := by
    have := Nat.floor_le (zero_le : 0 ≤ t / h)
    rwa [le_div_iff₀ hh0] at this
  have hk2 : t ≤ (k + 1 : ℕ) * h := by
    have := (Nat.lt_floor_add_one (t / h)).le
    rw [div_le_iff₀ hh0] at this
    exact_mod_cast this
  have hkK : k ≤ K := by
    refine Nat.floor_le_of_le ?_
    rw [div_le_iff₀ hh0, hKh]
    exact ht
  have h1 := hcon k (hkK.trans K.le_succ)
  have h2 := hcon (k + 1) (Nat.succ_le_succ hkK)
  rw [← hgrid, abs_lt] at h1 h2
  rw [Sn_sub hfin] at hbig
  have hk1' : (k : ℝ) * h ≤ t := by exact_mod_cast hk1
  have hk2' : (t : ℝ) ≤ ((k : ℝ) + 1) * h := by exact_mod_cast hk2
  have hup : D t ≤ D ((k + 1 : ℕ) * h) + h * bm c p n := by
    have := hmonoA _ _ hk2
    simp only [hD]
    push_cast at this ⊢
    nlinarith [mul_le_mul_of_nonneg_right hk1' hbm]
  have hlo : D (k * h) - h * bm c p n ≤ D t := by
    have := hmonoA _ _ hk1
    simp only [hD]
    push_cast at this ⊢
    nlinarith [mul_le_mul_of_nonneg_right hk2' hbm]
  have : |D t| < 2 * an p n := by
    rw [abs_lt]
    constructor <;> linarith [h1.1, h2.2]
  exact absurd hbig (not_le.2 this)

/-- **Uniform convergence of the compensated sums** on every compact set of times. -/
theorem ae_uniform (hN : IsPoisson N (IntSt c p) P) (hNm : Measurable N) (hc : 0 < c) (hp : 1 < p ∧ p < 2) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, TendstoUniformlyOn (fun n t => Sn c p (N ω) n t) (Phi c p (N ω)) atTop (Iic T) := by
  set r : ℝ := (1 / 2) ^ ((2 - p) / 4) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith [hp.2])
  have han : ∀ n, an p n = r ^ n := by
    intro n
    unfold an un
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
  have hsq : ∀ n, un n ^ ((2 - p) / 2) = (r ^ 2) ^ n := by
    intro n
    rw [← pow_mul, mul_comm, pow_mul, ← han n]
    unfold an
    rw [← Real.rpow_natCast (un n ^ _), ← Real.rpow_mul (un_pos n).le]
    congr 1
    push_cast
    ring
  have hBC : ∀ᵐ ω ∂P, ∀ T : ℕ, ∀ᶠ n in atTop, ¬((∀ (m : ℕ) (t : ℝ≥0),
        ∫⁻ x in Iic t ×ˢ Ioi (un m), ENNReal.ofReal x.2 ∂N ω ≠ ⊤) ∧
      (∀ m : ℕ, N ω (({0} : Set ℝ≥0) ×ˢ Ioi (un m)) = 0) ∧
      ∃ t ≤ ((T + 1 : ℕ) : ℝ≥0), 2 * an p n ≤ |Sn c p (N ω) (n + 1) t - Sn c p (N ω) n t|) := by
    rw [ae_all_iff]
    intro T
    refine ae_eventually_notMem (ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun n =>
      band_bound hN hNm hc hp ((T + 1 : ℕ) : ℝ≥0) (by positivity) n))
    have h1 : Summable fun n => 2 * (((T + 1 : ℕ) : ℝ≥0) : ℝ) * (c * cStable p / (2 - p)) * un n ^ ((2 - p) / 2) := by
      simp only [hsq]
      exact (summable_geometric_of_lt_one (sq_nonneg r) (pow_lt_one₀ hr0.le hr1 two_ne_zero)).mul_left _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => ?_) h1]
    · exact ENNReal.ofReal_ne_top
    · exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (NNReal.coe_nonneg _))
        (div_nonneg (mul_nonneg hc.le (cStable_pos hp).le) (by linarith [hp.2])))
        (Real.rpow_nonneg (un_pos n).le _)
  filter_upwards [hBC, ae_fin hN hNm hc hp] with ω hω hfin T
  obtain ⟨T', hT'⟩ := exists_nat_ge T
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hω T')
  have hstep : ∀ n, n₀ ≤ n → ∀ t ≤ T, |Sn c p (N ω) (n + 1) t - Sn c p (N ω) n t| ≤ 2 * r ^ n := by
    intro n hn t ht
    by_contra hcon
    rw [not_le, ← han] at hcon
    exact hn₀ n hn ⟨hfin.1, hfin.2, t, ht.trans (hT'.trans (Nat.cast_le.2 T'.le_succ)), hcon.le⟩
  have hgeo : ∀ t ≤ T, ∀ n, n₀ ≤ n → dist (Sn c p (N ω) n t) (Phi c p (N ω) t) ≤ 2 * r ^ n / (1 - r) := by
    intro t ht n hn
    have hu : ∀ k, dist (Sn c p (N ω) (n + k) t) (Sn c p (N ω) (n + (k + 1)) t) ≤ (2 * r ^ n) * r ^ k := by
      intro k
      rw [dist_comm, Real.dist_eq, ← add_assoc]
      refine (hstep (n + k) (hn.trans (Nat.le_add_right _ _)) t ht).trans (le_of_eq ?_)
      rw [pow_add, mul_assoc]
    have hcau : CauchySeq fun k => Sn c p (N ω) (n + k) t := cauchySeq_of_le_geometric r _ hr1 hu
    obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hcau
    have hl' : Tendsto (fun m => Sn c p (N ω) m t) atTop (𝓝 l) := by
      refine (tendsto_add_atTop_iff_nat n).1 (hl.congr fun k => ?_)
      rw [add_comm]
    rw [show Phi c p (N ω) t = l from hl'.limUnder_eq]
    exact dist_le_of_le_geometric_of_tendsto₀ r _ hr1 hu hl
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have h0 : Tendsto (fun n => 2 * r ^ n / (1 - r)) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).const_mul 2).div_const (1 - r)
    simpa using this
  filter_upwards [h0.eventually_lt_const hε, eventually_ge_atTop n₀] with n h1 h2 t ht
  rw [dist_comm]
  exact (hgeo t ht n h2).trans_lt h1

end poisson

end MoT.Pf.S27_F1
