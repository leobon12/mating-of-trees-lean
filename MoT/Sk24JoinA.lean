import MoT.S24N5B

/-!
# Section 24, first part, the join, part A: Lemmas 24.1 and 24.2 from the pieces

* `lintegral_recPot`: `recPot` is the measure whose integrals are `potInt`.
* `cond_seen`: the law of the scaled data under `ℙ°( · | Y > R)` is `scaledMass / potInt (tilt R)`.
* `limit_seen`: the limit law is the iterated integral of Lemma 24.2.
* `join24_1`, `join24_2`: the numbered lemmas, with the types of the statement file.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.Sk24

open MoT.Lev
open QuantumZipper.TV (tvDist le_tvDist le_tvDist')

/-! ## The record potential as a measure -/

section Pot

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] {𝓕 : Filtration ℝ≥0 mΩ}
  {F : Ω → Set ℝ≥0} {X : ℝ≥0 → Ω → E} {β : ℝ} {ℓ : ℝ≥0 → Ω → ℝ≥0}

theorem invR_lt {F : Set ℝ≥0} {ℓ : ℝ≥0 → ℝ≥0} (h : IsClock F ℓ) (s q : ℝ≥0) : invR ℓ s < q ↔ s < ℓ q := by
  constructor
  · intro h1
    obtain ⟨t, ht, h2⟩ := exists_lt_of_csInf_lt (h.top.eventually_gt_atTop s).exists h1
    exact lt_of_lt_of_le ht (h.mono h2.le)
  · intro h1
    have h2 : {t | s < ℓ t} ∈ 𝓝 q := (isOpen_lt continuous_const h.cont).mem_nhds h1
    have hq : 0 < q := pos_iff_ne_zero.2 fun e => by rw [e, h.zero] at h1; exact not_lt_zero h1
    obtain ⟨l, hl, h3⟩ := exists_Ioc_subset_of_mem_nhds h2 ⟨0, hq⟩
    obtain ⟨m, h4, h5⟩ := exists_between hl
    exact (csInf_le (OrderBot.bddBelow _) (h3 ⟨h4, h5.le⟩)).trans_lt h5

variable [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- `(ω, v) ↦ (ω, T_v)` is measurable up to null sets. -/
theorem aem_pair (hℓ : IsLocalTime 𝓕 F X β ℓ P) : AEMeasurable (fun q : Ω × ℝ≥0 => (q.1, invR (path ℓ q.1) q.2)) (P.prod leb) := by
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hℓ.clock)
  have hclk : ∀ ω ∉ N, IsClock (F ω) (path ℓ ω) := fun ω h => not_not.1 fun h' => h (hN h')
  classical
  let T : Ω × ℝ≥0 → ℝ≥0 := fun q => if q.1 ∈ N then 0 else invR (path ℓ q.1) q.2
  have hT : Measurable T := measurable_of_Iio fun s => by
    have hN' : MeasurableSet {q : Ω × ℝ≥0 | q.1 ∈ N} := measurable_fst hNm
    have hs : MeasurableSet {q : Ω × ℝ≥0 | q.2 < ℓ s q.1} :=
      measurableSet_lt measurable_snd (((hℓ.adapted s).mono (𝓕.le s) le_rfl).comp measurable_fst)
    rcases eq_or_ne s 0 with rfl | h0
    · convert MeasurableSet.empty; ext q; simp
    · have e : T ⁻¹' Iio s = {q | q.1 ∈ N} ∪ ({q | q.1 ∈ N}ᶜ ∩ {q | q.2 < ℓ s q.1}) := by
        ext q
        by_cases h : q.1 ∈ N
        · simp [T, h, pos_iff_ne_zero.2 h0]
        · simp only [T, h, ite_false, mem_preimage, mem_Iio, mem_union, mem_ofPred_eq, mem_inter_iff, mem_compl_iff, not_false_eq_true, true_and, false_or]
          exact invR_lt (hclk _ h) q.2 s
      rw [e]; exact hN'.union (hN'.compl.inter hs)
  refine ⟨fun q => (q.1, T q), measurable_fst.prodMk hT, ?_⟩
  have h : ∀ᵐ ω ∂P, ω ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h] with q hq
  simp [T, hq]

omit [IsProbabilityMeasure P] in
/-- `recPot` is the measure of the integrals `potInt`. -/
theorem lintegral_recPot (hℓ : IsLocalTime 𝓕 F X β ℓ P) {Φ : Ω × ℝ≥0 → ℝ≥0∞} (hΦ : AEMeasurable Φ (recPot P ℓ)) :
    ∫⁻ q, Φ q ∂recPot P ℓ = potInt P ℓ fun ω T => Φ (ω, T) := by
  rw [recPot, lintegral_map' hΦ (aem_pair hℓ)]
  exact lintegral_prod _ (hΦ.comp_aemeasurable (aem_pair hℓ))

omit [IsProbabilityMeasure P] in
/-- What holds for almost every `ω` holds almost everywhere for `recPot`. -/
theorem recPot_ae (hℓ : IsLocalTime 𝓕 F X β ℓ P) {p : Ω → Prop} (h : ∀ᵐ ω ∂P, p ω) : ∀ᵐ q ∂recPot P ℓ, p q.1 := by
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have h1 : ∀ᵐ q ∂recPot P ℓ, q.1 ∉ N := by
    refine (ae_map_iff (p := fun q : Ω × ℝ≥0 => q.1 ∉ N) (aem_pair hℓ) (measurable_fst hNm).compl).2 ?_
    exact Measure.quasiMeasurePreserving_fst.ae (measure_eq_zero_iff_ae_notMem.1 hN0)
  exact h1.mono fun q hq => not_not.1 fun h' => hq (hN h')

variable {σ ρ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ}

omit [IsProbabilityMeasure P] in
/-- `(ω, T) ↦ Z_T(ω)` is measurable up to null sets. -/
theorem aem_end (hℓ : IsLocalTime 𝓕 F X β ℓ P) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P) :
    AEMeasurable (fun q : Ω × ℝ≥0 => Z q.2 q.1) (recPot P ℓ) := by
  obtain ⟨W, -, hW, hWc, hae⟩ := Pf.S02_C5.exists_good_version hZ h𝓕
  have hm : Measurable (Function.uncurry fun (ω : Ω) (t : ℝ≥0) => W t ω) :=
    (measurable_uncurry_of_continuous_of_measurable (u := fun (t : ℝ≥0) (ω : Ω) => W t ω) hWc
      fun t => (hW.adapted t).mono (𝓕.le t) le_rfl).comp measurable_swap
  refine ⟨_, hm, ?_⟩
  filter_upwards [recPot_ae hℓ hae] with q hq
  exact congrFun hq q.2

end Pot

/-! ## The tilt -/

theorem measurable_tilt (R : ℝ) : Measurable (tilt R) := by
  unfold tilt
  exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) (by fun_prop) measurable_const

theorem tilt_ne_top (R : ℝ) (z : ℝ × ℝ) : tilt R z ≠ ⊤ := by unfold tilt; split_ifs <;> simp

theorem tilt_mul {R : ℝ} (hR : 0 ≤ R) (z : ℝ × ℝ) (c : ℝ≥0∞) : tilt 0 z * (if R < -z.2 then c else 0) = tilt R z * c := by
  unfold tilt
  by_cases h : R < -z.2
  · simp [h, hR.trans_lt h]
  · simp [h]

/-! ## The limit law -/

section Limit

variable {σ ρ : ℝ} {n : ℕ} (a b : Fin n → ℝ≥0)

/-- The scaled data without `X`, in the limit. -/
def limSeen (σ ρ : ℝ) (q : ℝ × (C(ℝ≥0, ℝ × ℝ) × ℝ≥0)) : ℝ × ℝ≥0 × (Fin n → C(ℝ≥0, ℂ)) :=
  seen a b q.1 q.2.2 fun u => whiten σ ρ (q.2.1 u)

theorem measurable_limSeen : Measurable (limSeen a b σ ρ) := by
  refine measurable_fst.prodMk (measurable_snd.snd.prodMk (measurable_pi_iff.2 fun i => ?_))
  refine Measurable.ite (measurableSet_lt measurable_const measurable_snd.snd) ?_ measurable_const
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  have hc : ∀ e : C(ℝ≥0, ℝ × ℝ), Continuous fun u : ℝ≥0 => whiten σ ρ (e (a i + min u (b i - a i))) := fun e =>
    (Pf.S02_C0.continuous_whiten σ ρ).comp (e.continuous.comp (by fun_prop))
  have e : (fun q : ℝ × (C(ℝ≥0, ℝ × ℝ) × ℝ≥0) => window (fun u => whiten σ ρ (q.2.1 u)) (a i) (b i - a i) t) =
      fun q => whiten σ ρ (q.2.1 (a i + min t (b i - a i))) := by
    funext q
    simp only [window, toC, hc q.2.1, dite_true, ContinuousMap.coe_mk]
  rw [e]
  exact (Pf.S02_C0.continuous_whiten σ ρ).measurable.comp ((ContinuousMap.measurable_eval _).comp measurable_snd.fst)

/-- The law of the limit data is the iterated integral of Lemma 24.2. -/
theorem limit_seen (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) {A : Set (ℝ × ℝ≥0 × (Fin n → C(ℝ≥0, ℂ)))} (hA : MeasurableSet A) :
    gapLaw σ ρ (limSeen a b σ ρ ⁻¹' A) = ∫⁻ l in Ioi (1 : ℝ), ENNReal.ofReal ((expo ρ - 1) * l ^ (-expo ρ)) *
      ∫⁻ q, A.indicator 1 (seen a b l q.2 fun u => whiten σ ρ (q.1 u)) ∂coneExc σ ρ (0, l) := by
  have hB := measurable_limSeen (σ := σ) (ρ := ρ) a b hA
  have hJ := (MoT.S24J.n24_J1 hσ hρ).2.1.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi (zero_le_one' ℝ)) le_rfl)
  have hs : sizeLaw (expo ρ) ≪ volume.restrict (Ioi 1) := withDensity_absolutelyContinuous _ _
  rw [gapLaw, Measure.bind_apply hB (hJ.mono_ac hs), sizeLaw]
  refine (lintegral_withDensity_eq_lintegral_mul₀ (by fun_prop) ((Measure.measurable_coe hB).comp_aemeasurable hJ)).trans ?_
  refine lintegral_congr fun l => ?_
  have hl : Measurable fun e : C(ℝ≥0, ℝ × ℝ) × ℝ≥0 => (l, e) := measurable_const.prodMk measurable_id
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [Measure.map_apply hl hB, ← lintegral_indicator_one (hl hB)]
  rfl

theorem gamma_mass : gammaTwo univ = 1 := by
  rw [gammaTwo, withDensity_apply _ .univ, Measure.restrict_univ]
  have h := Real.Gamma_eq_integral (s := 2) two_pos
  have hi := Real.GammaIntegral_convergent (s := 2) two_pos
  have e : ∀ x : ℝ, Real.exp (-x) * x ^ ((2 : ℝ) - 1) = x * Real.exp (-x) := fun x => by
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, mul_comm]
  simp only [e] at h hi
  rw [← ofReal_integral_eq_lintegral_ofReal hi, ← h, Real.Gamma_two, ENNReal.ofReal_one]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact mul_nonneg (le_of_lt hx) (Real.exp_pos _).le

end Limit

/-! ## The lemmas -/

open scoped Classical in
/-- **Lemma 24.1**: the piece 24.N3 itself. -/
theorem join24_1 : ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ} {𝓕 : Filtration ℝ≥0 mΩ} (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P)
    {β : ℝ} (hβ : 0 < β ∧ β ≤ 1) {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 (fun ω => simMin (path Z ω)) Z β ℓ P),
    ∃ C : ℝ≥0, 0 < C ∧
      (∀ s : ℝ≥0, 0 < s → ∀ Φ : ℝ≥0 × C(ℝ≥0, ℂ) → ℝ≥0∞, Measurable Φ →
        potInt P ℓ (fun ω T => if s < T then Φ (T, window (backPath σ ρ (path Z ω) T) s (T - s)) else 0) =
          C * ∫⁻ T in Ioi s, (∫⁻ y in MoT.Lev.sector (angle ρ), ENNReal.ofReal (entrance (expo ρ) s y) *
            killedInt (angle ρ) (T - s) y (fun x => Φ (T, x))) ∂leb) ∧
      ∀ ψ : ℂ → ℝ≥0∞, Measurable ψ →
        potInt P ℓ (fun ω T => ψ (whiten σ ρ (-Z T ω))) =
          C * ∫⁻ y in MoT.Lev.sector (angle ρ), ψ y * ENNReal.ofReal (potDens (expo ρ) y) := by
  intro Ω mΩ P _ σ ρ Z 𝓕 hσ hρ hZ h𝓕 β hβ ℓ hℓ
  exact MoT.S24BRA.n24_N3 hσ hρ hZ h𝓕 hβ hℓ

section Seen

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ} {𝓕 : Filtration ℝ≥0 mΩ}

/-- The law of the scaled data under `ℙ°( · | Y > R)`. -/
theorem cond_seen (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P) {β : ℝ} {ℓ : ℝ≥0 → Ω → ℝ≥0}
    (hℓ : IsLocalTime 𝓕 (fun ω => simMin (path Z ω)) Z β ℓ P)
    (h0 : 0 < potInt P ℓ (fun ω T => tilt 0 (Z T ω)) ∧ potInt P ℓ (fun ω T => tilt 0 (Z T ω)) < ⊤)
    {n : ℕ} (a b : Fin n → ℝ≥0) {R : ℝ≥0} (hm : AEMeasurable (scaledData σ ρ Z a b R) (tagLaw P ℓ Z))
    {A : Set (ℝ × ℝ≥0 × (Fin n → C(ℝ≥0, ℂ)))} (hA : MeasurableSet A) :
    (cond (tagLaw P ℓ Z) (longSide Z R)).map (scaledData σ ρ Z a b R) (univ ×ˢ A) =
      scaledMass P σ ρ Z ℓ a b R A / potInt P ℓ (fun ω T => tilt R (Z T ω)) := by
  classical
  set f : Ω × ℝ≥0 → ℝ≥0∞ := fun q => tilt 0 (Z q.2 q.1) with hf
  have hz := aem_end hℓ hZ h𝓕
  have mf : AEMeasurable f (recPot P ℓ) := (measurable_tilt 0).comp_aemeasurable hz
  set μ₀ := (recPot P ℓ).withDensity f with hμ₀
  have hc : μ₀ univ = potInt P ℓ (fun ω T => tilt 0 (Z T ω)) := by
    rw [hμ₀, withDensity_apply _ .univ, Measure.restrict_univ, lintegral_recPot hℓ mf]
  have c0 : μ₀ univ ≠ 0 := by rw [hc]; exact h0.1.ne'
  have c1 : μ₀ univ ≠ ⊤ := by rw [hc]; exact h0.2.ne
  have ht : tagLaw P ℓ Z = (μ₀ univ)⁻¹ • μ₀ := rfl
  have ac : μ₀ ≪ tagLaw P ℓ Z := by
    rw [ht]; exact Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.2 c1)
  -- the integral of an indicator on `Y > R`
  have key : ∀ B : Set (Ω × ℝ≥0), NullMeasurableSet B μ₀ → μ₀ (longSide Z R ∩ B) =
      potInt P ℓ fun ω T => tilt R (Z T ω) * B.indicator 1 (ω, T) := by
    intro B hB
    have hS : NullMeasurableSet (longSide Z R) μ₀ := by
      have h1 : AEMeasurable (fun q => bankY Z q) μ₀ := (hz.mono_ac (withDensity_absolutelyContinuous _ _)).snd.neg
      exact h1.nullMeasurableSet_preimage measurableSet_Ioi
    have hI := hS.inter hB
    have e : ∀ q : Ω × ℝ≥0, f q * (longSide Z R ∩ B).indicator 1 q = tilt R (Z q.2 q.1) * B.indicator 1 q := fun q => by
      rw [← tilt_mul (R := R) R.2]
      refine congrArg (f q * ·) ?_
      by_cases h1 : q ∈ longSide Z R
      · have h2 : (R : ℝ) < -(Z q.2 q.1).2 := h1
        by_cases h3 : q ∈ B <;> simp [h1, h2, h3]
      · have h2 : ¬ (R : ℝ) < -(Z q.2 q.1).2 := h1
        simp [h1, h2]
    have mg : AEMeasurable ((longSide Z R ∩ B).indicator (1 : Ω × ℝ≥0 → ℝ≥0∞)) μ₀ := (aemeasurable_indicator_const_iff 1).2 hI
    have mfg : AEMeasurable (fun q => f q * (longSide Z R ∩ B).indicator 1 q) (recPot P ℓ) := by
      have hfn : f = fun q => ((f q).toNNReal : ℝ≥0∞) := funext fun q => (ENNReal.coe_toNNReal (tilt_ne_top _ _)).symm
      have h1 := (aemeasurable_withDensity_ennreal_iff' (μ := recPot P ℓ) (f := fun q => (f q).toNNReal) mf.ennreal_toNNReal
        (g := (longSide Z R ∩ B).indicator (1 : Ω × ℝ≥0 → ℝ≥0∞))).1 (by rw [← hfn]; exact mg)
      refine h1.congr (.of_forall fun q => ?_)
      simp only
      rw [ENNReal.coe_toNNReal (tilt_ne_top _ _)]
    rw [← lintegral_indicator_one₀ hI, hμ₀, lintegral_withDensity_eq_lintegral_mul₀' mf mg]
    refine (lintegral_recPot hℓ mfg).trans ?_
    unfold potInt
    simp only [e]
  have hS : μ₀ (longSide Z R) = potInt P ℓ (fun ω T => tilt R (Z T ω)) := by
    have := key univ .univ
    simpa using this
  have hB : NullMeasurableSet (scaledData σ ρ Z a b R ⁻¹' (univ ×ˢ A)) (tagLaw P ℓ Z) :=
    hm.nullMeasurableSet_preimage (MeasurableSet.univ.prod hA)
  have hSt : NullMeasurableSet (longSide Z R) (tagLaw P ℓ Z) := by
    have h1 : AEMeasurable (fun q => bankY Z q) (tagLaw P ℓ Z) := by
      rw [ht]; exact ((hz.mono_ac (withDensity_absolutelyContinuous _ _)).snd.neg).smul_measure _
    exact h1.nullMeasurableSet_preimage measurableSet_Ioi
  rw [Measure.map_apply_of_aemeasurable (hm.mono_ac cond_absolutelyContinuous) (MeasurableSet.univ.prod hA), ProbabilityTheory.cond,
    Measure.smul_apply, Measure.restrict_apply₀ (hB.mono_ac Measure.restrict_le_self.absolutelyContinuous), inter_comm, ht,
    Measure.smul_apply, Measure.smul_apply, hS, key _ (hB.mono_ac ac)]
  have e : potInt P ℓ (fun ω T => tilt R (Z T ω) * (scaledData σ ρ Z a b R ⁻¹' (univ ×ˢ A)).indicator 1 (ω, T)) =
      scaledMass P σ ρ Z ℓ a b R A := by
    unfold scaledMass potInt
    refine lintegral_congr fun ω => lintegral_congr fun v => ?_
    refine congrArg (tilt R (Z (invR (path ℓ ω) v) ω) * ·) ?_
    by_cases h : (scaledData σ ρ Z a b R (ω, invR (path ℓ ω) v)).2 ∈ A
    · exact (indicator_of_mem (show _ ∈ scaledData σ ρ Z a b R ⁻¹' (univ ×ˢ A) from ⟨mem_univ _, h⟩) _).trans (indicator_of_mem h (1 : ℝ × ℝ≥0 × (Fin n → C(ℝ≥0, ℂ)) → ℝ≥0∞)).symm
    · exact (indicator_of_notMem (show _ ∉ scaledData σ ρ Z a b R ⁻¹' (univ ×ˢ A) from fun h' => h h'.2) _).trans
        (indicator_of_notMem h (1 : ℝ × ℝ≥0 × (Fin n → C(ℝ≥0, ℂ)) → ℝ≥0∞)).symm
  rw [e, smul_eq_mul, smul_eq_mul, smul_eq_mul, ENNReal.mul_inv (.inl (ENNReal.inv_ne_zero.2 c1)) (.inl (ENNReal.inv_ne_top.2 c0)), inv_inv,
    mul_mul_mul_comm, ENNReal.mul_inv_cancel c0 c1, one_mul, mul_comm, div_eq_mul_inv]

end Seen

open scoped Classical in
/-- **Lemma 24.2** from 24.N4b, 24.N5b and 24.J1. -/
theorem join24_2 : ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ} {𝓕 : Filtration ℝ≥0 mΩ} (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P)
    {β : ℝ} (hβ : 0 < β ∧ β ≤ 1) {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 (fun ω => simMin (path Z ω)) Z β ℓ P)
    {n : ℕ} (a b : Fin n → ℝ≥0) (hab : ∀ i, 0 < a i ∧ a i < b i),
    (∀ R : ℝ≥0, 0 < potInt P ℓ (fun ω T => tilt R (Z T ω)) ∧ potInt P ℓ (fun ω T => tilt R (Z T ω)) < ⊤) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ≥0 in atTop, ∀ A : Set (ℝ × ℝ≥0 × (Fin n → C(ℝ≥0, ℂ))), MeasurableSet A →
      |(scaledMass P σ ρ Z ℓ a b R A / potInt P ℓ (fun ω T => tilt R (Z T ω))).toReal -
        (∫⁻ l in Ioi (1 : ℝ), ENNReal.ofReal ((expo ρ - 1) * l ^ (-expo ρ)) *
          ∫⁻ q, A.indicator 1 (seen a b l q.2 fun u => whiten σ ρ (q.1 u)) ∂coneExc σ ρ (0, l)).toReal| ≤ ε := by
  intro Ω mΩ P _ σ ρ Z 𝓕 hσ hρ hZ h𝓕 β hβ ℓ hℓ n a b hab
  obtain ⟨-, hfin, hprob, -, -⟩ := MoT.S24BRA.n24_N4b hσ hρ hZ h𝓕 hβ hℓ
  obtain ⟨hm, hg, hlim⟩ := MoT.S24N5B.n24_N5b hσ hρ hZ h𝓕 hβ hℓ a b hab
  have hgap := (MoT.S24J.n24_J1 hσ hρ).2.2
  have : IsProbabilityMeasure gammaTwo := ⟨gamma_mass⟩
  refine ⟨hfin, fun ε hε => ?_⟩
  filter_upwards [hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε)), eventually_gt_atTop 0] with R hR hR0 A hA
  have e1 := cond_seen hZ h𝓕 hℓ (hfin 0) a b (hm R hR0) hA
  have e2 : (gammaTwo.prod (gapLaw σ ρ)).map (gapData σ ρ a b) (univ ×ˢ A) = gapLaw σ ρ (limSeen a b σ ρ ⁻¹' A) := by
    rw [Measure.map_apply_of_aemeasurable hg (MeasurableSet.univ.prod hA)]
    have : gapData σ ρ a b ⁻¹' (univ ×ˢ A) = univ ×ˢ (limSeen a b σ ρ ⁻¹' A) := by
      ext q; simp [gapData, limSeen]
    rw [this, Measure.prod_prod, measure_univ, one_mul]
  rw [limit_seen a b hσ hρ hA] at e2
  have h1 := le_tvDist (μ := (cond (tagLaw P ℓ Z) (longSide Z R)).map (scaledData σ ρ Z a b R))
    (ν := (gammaTwo.prod (gapLaw σ ρ)).map (gapData σ ρ a b)) (MeasurableSet.univ.prod hA)
  have h2 := le_tvDist' (μ := (cond (tagLaw P ℓ Z) (longSide Z R)).map (scaledData σ ρ Z a b R))
    (ν := (gammaTwo.prod (gapLaw σ ρ)).map (gapData σ ρ a b)) (MeasurableSet.univ.prod hA)
  have f1 : (cond (tagLaw P ℓ Z) (longSide Z R)).map (scaledData σ ρ Z a b R) (univ ×ˢ A) ≠ ⊤ := by
    have := (cond_isProbabilityMeasure_of_finite (μ := tagLaw P ℓ Z) (s := longSide Z R))
    exact measure_ne_top _ _
  have f2 : (gammaTwo.prod (gapLaw σ ρ)).map (gapData σ ρ a b) (univ ×ˢ A) ≠ ⊤ := measure_ne_top _ _
  rw [e1] at h1 h2 f1
  rw [e2] at h1 h2 f2
  have g1 := (tsub_le_iff_right.1 (h1.trans hR.le))
  have g2 := (tsub_le_iff_right.1 (h2.trans hR.le))
  have k1 := ENNReal.toReal_mono (by finiteness) g1
  have k2 := ENNReal.toReal_mono (by finiteness) g2
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top f2, ENNReal.toReal_ofReal hε.le] at k1
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top f1, ENNReal.toReal_ofReal hε.le] at k2
  rw [abs_le]
  constructor <;> linarith

end MoT.Sk24
