import MoT.S24N5AL

/-!
# 24.N5a: Lemma 24.2 for one window

Way (one Scheffé on one reference space, no separate integration over `(x,l)`): the reference space is
`(x,l) ∈ (0,∞) × (1,∞)`, time `t`, path `w`, with the measure `dx dl ⊗ Mt` (`Mref`). Under `ℙ°( · | Y > R)` the data have the density `Fn R / ∫ Fn R`
(`law_pre`, from 24.N3), in the limit they have the density `Gn` (`law_lim`, from the Markov clause of the excursion law and
`∫ P_b J = (1/2) ∫_b^∞ ∂P`, part E). The densities converge almost everywhere (`tendsto_Fn`), the masses too (`tendsto_mass`, with 24.N4a).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev MoT.Sk24
open scoped NNReal ENNReal Real

namespace MoT.S24N5A

open MoT.S02C10B MoT.Pf.S02_C0
open QuantumZipper.TV (tvDist tvDist_map_le)

variable {σ ρ : ℝ} {u v : ℝ≥0}

/-! ## The limit law -/

lemma measurable_side₃ (θ : ℝ) : Measurable fun q : ℝ × ℂ × ℂ => Pf.S02_C3.sideDeriv θ q.1 q.2.1 q.2.2 := by
  unfold Pf.S02_C3.sideDeriv
  refine Measurable.mul (Measurable.mul (by fun_prop) ?_) (Measurable.tsum fun j => ?_)
  · exact Measurable.ite ((Complex.measurable_arg.comp measurable_snd.snd) (measurableSet_singleton 0)) measurable_const measurable_const
  · have := measurable_besselI (((j : ℝ) + 1) * (π / θ))
    fun_prop

lemma measurable_Gn (σ ρ : ℝ) (u v : ℝ≥0) : Measurable (Gn σ ρ u v) := by
  have hw : Measurable fun q : (ℝ × ℝ) × (ℝ≥0 × PathC) => whiten σ ρ (0, q.1.2) :=
    (continuous_whiten σ ρ).measurable.comp (measurable_const.prodMk measurable_fst.snd)
  have ht : Measurable fun q : (ℝ × ℝ) × (ℝ≥0 × PathC) => (q.2.1 : ℝ) := measurable_coe_nnreal_real.comp measurable_snd.fst
  have h1 : Measurable fun q : (ℝ × ℝ) × (ℝ≥0 × PathC) =>
      ENNReal.ofReal (1 / 2 * Pf.S02_C3.sideDeriv (angle ρ) ((q.2.1 : ℝ) - v) (q.2.2 (v - u)) (whiten σ ρ (0, q.1.2))) :=
    (((measurable_side₃ (angle ρ)).comp ((ht.sub_const _).prodMk (((measurable_evalC (v - u)).comp measurable_snd.snd).prodMk hw))).const_mul _).ennreal_ofReal
  have h2 : Measurable fun q : (ℝ × ℝ) × (ℝ≥0 × PathC) => ENNReal.ofReal (exitVertex (π / angle ρ) ‖whiten σ ρ (0, q.1.2)‖) := by
    unfold exitVertex
    have := hw.norm
    fun_prop
  have h3 : Measurable fun q : (ℝ × ℝ) × (ℝ≥0 × PathC) => ENNReal.ofReal (lifeDens (π / angle ρ) ‖whiten σ ρ (0, q.1.2)‖ q.2.1) := by
    unfold lifeDens
    have := hw.norm
    fun_prop
  have hL : Measurable fun q : (ℝ × ℝ) × (ℝ≥0 × PathC) => Lt (angle ρ) u v (whiten σ ρ (0, q.1.2)) q.2 :=
    Measurable.ite (measurableSet_lt measurable_const measurable_snd.fst) (h1.mul h2.inv) h3
  exact (by fun_prop : Measurable fun q : (ℝ × ℝ) × (ℝ≥0 × PathC) =>
    ENNReal.ofReal (q.1.1 * Real.exp (-q.1.1)) * ENNReal.ofReal ((expo ρ - 1) * q.1.2 ^ (-expo ρ))).mul hL

lemma gamma_one : gammaTwo univ = 1 := by
  rw [gammaTwo, withDensity_apply _ .univ, Measure.restrict_univ]
  have h := Real.Gamma_eq_integral (s := 2) two_pos
  have hi := Real.GammaIntegral_convergent (s := 2) two_pos
  have e : ∀ x : ℝ, Real.exp (-x) * x ^ ((2 : ℝ) - 1) = x * Real.exp (-x) := fun x => by
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, mul_comm]
  simp only [e] at h hi
  rw [← ofReal_integral_eq_lintegral_ofReal hi, ← h, Real.Gamma_two, ENNReal.ofReal_one]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact mul_nonneg (le_of_lt hx) (Real.exp_pos _).le

/-- The law of the limit data on the reference space. -/
theorem law_lim (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hu : 0 < u) (huv : u < v) :
    (gammaTwo.prod (gapLaw σ ρ)).map (limD σ ρ u v) = (Mref (angle ρ) u v).withDensity (Gn σ ρ u v) := by
  have hρ' : -1 < ρ ∧ ρ < 1 := ⟨by linarith [hρ.1], hρ.2⟩
  have := sFinite_Mt (angle_mem hρ') hu v
  have : IsFiniteMeasure gammaTwo := ⟨S24N17.gammaTwo_lt_top⟩
  have := (S24J.n24_J1 hσ hρ).2.2
  refine Measure.ext_prod₃' fun {A B D} hA hB hD => ?_
  have hS := (hA.prod hB).prod hD
  have hm := (measurable_Gn σ ρ u v).indicator hS
  rw [lint_limit hσ hρ hu huv hA hB hD, withDensity_apply _ hS, ← lintegral_indicator hS, Mref, lintegral_prod _ hm.aemeasurable,
    Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hm.lintegral_prod_right'.aemeasurable]

/-- The mass of the limit of the densities. -/
lemma mass_Hi (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hu : 0 < u) (huv : u < v) (h1 : ∫⁻ q, Gn σ ρ u v q ∂Mref (angle ρ) u v = 1) :
    ∫⁻ x in Qr, Hi σ ρ x = ENNReal.ofReal (kc σ ρ) := by
  have hρ' : -1 < ρ ∧ ρ < 1 := ⟨by linarith [hρ.1], hρ.2⟩
  have := sFinite_Mt (angle_mem hρ') hu v
  have hQ : MeasurableSet Qr := measurableSet_Ioi.prod measurableSet_Ioi
  have hmass : ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)).restrict Qr, ∫⁻ m, Lt (angle ρ) u v (whiten σ ρ (0, x.2)) m ∂Mt (angle ρ) u v = 1 := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact Measure.quasiMeasurePreserving_snd.ae (ae_mono (Measure.restrict_mono (Ioi_subset_Ioi (zero_le_one' ℝ)) le_rfl) (mass_Lt hσ hρ hu huv))
  rw [← mul_one (ENNReal.ofReal (kc σ ρ)), ← h1, Mref, lintegral_prod _ (measurable_Gn σ ρ u v).aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae ?_
  filter_upwards [hmass, ae_restrict_mem hQ] with x hx hxQ
  have e := (Hi_eq hσ hρ hxQ.1 (one_pos.trans (show 1 < x.2 from hxQ.2))).2
  rw [e]
  refine congrArg _ ?_
  simp only [Gn]
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top), hx, mul_one]

/-! ## The law before the limit -/

section Pot

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℝ≥0 → Ω → ℝ × ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  {E : Ω → Set ℝ≥0} {β : ℝ} {ℓ : ℝ≥0 → Ω → ℝ≥0} {R : ℝ≥0}

/-- The data are measurable up to null sets of the record potential. -/
theorem aem_preD (hℓ : IsLocalTime 𝓕 E Z β ℓ P) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P) (huv : u < v) (hR : 0 < R) :
    AEMeasurable (preD σ ρ Z u v R) (recPot P ℓ) := by
  obtain ⟨h1, h2⟩ := S24N17.aem_window hℓ hZ h𝓕
  have hR2 : 0 < R ^ 2 := by positivity
  have hS : MeasurableSet {q : Ω × ℝ≥0 | R ^ 2 * v < q.2} := measurableSet_lt measurable_const measurable_snd
  refine (h1.fst.neg.prodMk (h1.snd.neg.div_const _)).prodMk ((measurable_snd.div_const _).aemeasurable.prodMk ?_)
  have h3 := ((((measurable_stopC (v - u)).comp (measurable_scl R⁻¹)).comp_aemeasurable (h2 (R ^ 2 * u))).indicator hS)
  refine h3.congr ?_
  filter_upwards [ae_good hℓ hZ] with q hq
  have hiff : v < q.2 / R ^ 2 ↔ R ^ 2 * v < q.2 := lt_div_iff₀' hR2
  by_cases h : R ^ 2 * v < q.2
  · rw [indicator_of_mem (show q ∈ {q : Ω × ℝ≥0 | R ^ 2 * v < q.2} from h), lastW, ite_eq_left (hiff.2 h), window_scaled hR hq.1 huv.le h]
    rfl
  · rw [indicator_of_notMem (show q ∉ {q : Ω × ℝ≥0 | R ^ 2 * v < q.2} from h), lastW, ite_eq_right fun h' => h (hiff.1 h')]

/-- The law of any data under `ℙ°( · | Y > R)`. -/
theorem cond_data (hℓ : IsLocalTime 𝓕 E Z β ℓ P) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P)
    (h0 : ∫⁻ q, tilt 0 (Z q.2 q.1) ∂recPot P ℓ ≠ 0) (h1 : ∫⁻ q, tilt 0 (Z q.2 q.1) ∂recPot P ℓ ≠ ⊤)
    {δ : Type*} [MeasurableSpace δ] {D : Ω × ℝ≥0 → δ} (hD : AEMeasurable D (recPot P ℓ)) {A : Set δ} (hA : MeasurableSet A) :
    (cond (tagLaw P ℓ Z) (longSide Z R)).map D A =
      (∫⁻ q, tilt R (Z q.2 q.1) * A.indicator 1 (D q) ∂recPot P ℓ) / ∫⁻ q, tilt R (Z q.2 q.1) ∂recPot P ℓ := by
  have hz := (S24N17.aem_window hℓ hZ h𝓕).1
  set f : Ω × ℝ≥0 → ℝ≥0∞ := fun q => tilt 0 (Z q.2 q.1) with hf
  set μ₀ := (recPot P ℓ).withDensity f with hμ₀
  have hc : μ₀ univ = ∫⁻ q, f q ∂recPot P ℓ := by rw [hμ₀, withDensity_apply _ .univ, Measure.restrict_univ]
  have c0 : μ₀ univ ≠ 0 := by rw [hc]; exact h0
  have c1 : μ₀ univ ≠ ⊤ := by rw [hc]; exact h1
  have ht : tagLaw P ℓ Z = (μ₀ univ)⁻¹ • μ₀ := rfl
  have acQ : μ₀ ≪ recPot P ℓ := withDensity_absolutelyContinuous _ _
  have acT : tagLaw P ℓ Z ≪ recPot P ℓ := by rw [ht]; exact (Measure.smul_absolutelyContinuous).trans acQ
  have hL : NullMeasurableSet (longSide Z R) (recPot P ℓ) := by
    have h2 : AEMeasurable (fun q => bankY Z q) (recPot P ℓ) := hz.snd.neg
    exact h2.nullMeasurableSet_preimage measurableSet_Ioi
  have key : ∀ B : Set (Ω × ℝ≥0), NullMeasurableSet B (recPot P ℓ) →
      μ₀ (longSide Z R ∩ B) = ∫⁻ q, tilt R (Z q.2 q.1) * B.indicator 1 q ∂recPot P ℓ := fun B hB => by
    rw [hμ₀, withDensity_apply₀ _ (hL.inter hB), ← lintegral_indicator₀ (hL.inter hB)]
    refine lintegral_congr fun q => ?_
    have hR0 : (0 : ℝ) ≤ R := R.2
    by_cases h2 : (R : ℝ) < -(Z q.2 q.1).2
    · have h3 : q ∈ longSide Z R := h2
      by_cases h4 : q ∈ B
      · rw [indicator_of_mem (show q ∈ longSide Z R ∩ B from ⟨h3, h4⟩), indicator_of_mem h4, hf]
        simp only [tilt, h2, hR0.trans_lt h2, ite_true, Pi.one_apply, mul_one]
      · rw [indicator_of_notMem fun h => h4 h.2, indicator_of_notMem h4, mul_zero]
    · rw [indicator_of_notMem fun h => h2 h.1, tilt, ite_eq_right h2, zero_mul]
  have hB : NullMeasurableSet (D ⁻¹' A) (recPot P ℓ) := hD.nullMeasurableSet_preimage hA
  have hS : μ₀ (longSide Z R) = ∫⁻ q, tilt R (Z q.2 q.1) ∂recPot P ℓ := by simpa using key univ .univ
  have e : ∫⁻ q, tilt R (Z q.2 q.1) * (D ⁻¹' A).indicator 1 q ∂recPot P ℓ = ∫⁻ q, tilt R (Z q.2 q.1) * A.indicator 1 (D q) ∂recPot P ℓ := rfl
  rw [Measure.map_apply_of_aemeasurable (hD.mono_ac (cond_absolutelyContinuous.trans acT)) hA, ProbabilityTheory.cond,
    Measure.smul_apply, Measure.restrict_apply₀ (hB.mono_ac (Measure.restrict_le_self.absolutelyContinuous.trans acT)), inter_comm, ht,
    Measure.smul_apply, Measure.smul_apply, hS, key _ hB, e, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    ENNReal.mul_inv (.inl (ENNReal.inv_ne_zero.2 c1)) (.inl (ENNReal.inv_ne_top.2 c0)), inv_inv,
    mul_mul_mul_comm, ENNReal.mul_inv_cancel c0 c1, one_mul, mul_comm, div_eq_mul_inv]

/-- The law of the data before the limit on the reference space. -/
theorem law_pre (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (hℓ : IsLocalTime 𝓕 E Z β ℓ P) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P)
    {C : ℝ≥0} (hC : 0 < C) (h3 : HasN3 P σ ρ Z ℓ C) (h0 : ∫⁻ q, tilt 0 (Z q.2 q.1) ∂recPot P ℓ ≠ 0) (h1 : ∫⁻ q, tilt 0 (Z q.2 q.1) ∂recPot P ℓ ≠ ⊤)
    (hu : 0 < u) (huv : u < v) (hR : 0 < R) :
    (cond (tagLaw P ℓ Z) (longSide Z R)).map (preD σ ρ Z u v R) =
      (Mref (angle ρ) u v).withDensity fun q => (∫⁻ q, Fn σ ρ u v R q ∂Mref (angle ρ) u v)⁻¹ * Fn σ ρ u v R q := by
  obtain ⟨K, hK0, hKt, hK⟩ := full hσ hρ hℓ hZ h𝓕 hC h3 hu huv hR
  have hF := measurable_Fn σ ρ u v R
  refine Measure.ext fun A hA => ?_
  have e1 := hK (A.indicator 1) (measurable_one.indicator hA)
  have e2 := hK 1 measurable_one
  simp only [Pi.one_apply, mul_one] at e2
  rw [cond_data hℓ hZ h𝓕 h0 h1 (aem_preD hℓ hZ h𝓕 huv hR) hA, e1, e2, ENNReal.mul_div_mul_left _ _ hK0 hKt, withDensity_apply _ hA,
    lintegral_const_mul _ hF, ← lintegral_indicator hA, div_eq_mul_inv, mul_comm]
  refine congrArg _ (lintegral_congr fun q => ?_)
  by_cases h : q ∈ A
  · rw [indicator_of_mem h, indicator_of_mem h, Pi.one_apply, mul_one]
  · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero]

end Pot

/-! ## The theorem -/

/-- From the data on the reference space to the data of the statement. -/
def toData (q : (ℝ × ℝ) × (ℝ≥0 × PathC)) : ℝ × (ℝ × ℝ≥0 × (Fin 1 → C(ℝ≥0, ℂ))) := (q.1.1, (q.1.2, q.2.1, fun _ => q.2.2))

lemma measurable_toData : Measurable toData :=
  measurable_fst.fst.prodMk (measurable_fst.snd.prodMk (measurable_snd.fst.prodMk (measurable_pi_iff.2 fun _ => measurable_snd.snd)))

lemma seen_one (u v : ℝ≥0) (l : ℝ) (T : ℝ≥0) (e : ℝ≥0 → ℂ) : seen ![u] ![v] l T e = (l, T, fun _ => lastW u v e T) := by
  refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
  rw [Fin.eq_zero i]; rfl

/-- **24.N5a.** -/
theorem n24_N5a : ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ} {𝓕 : Filtration ℝ≥0 mΩ} (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P)
    {β : ℝ} (hβ : 0 < β ∧ β ≤ 1) {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 (fun ω => simMin (path Z ω)) Z β ℓ P)
    {u v : ℝ≥0} (hu : 0 < u) (huv : u < v),
    (∀ R : ℝ≥0, 0 < R → AEMeasurable (scaledData σ ρ Z ![u] ![v] R) (tagLaw P ℓ Z)) ∧
    AEMeasurable (gapData σ ρ ![u] ![v]) (gammaTwo.prod (gapLaw σ ρ)) ∧
    Tendsto (fun R : ℝ≥0 => QuantumZipper.TV.tvDist ((ProbabilityTheory.cond (tagLaw P ℓ Z) (longSide Z R)).map (scaledData σ ρ Z ![u] ![v] R))
      ((gammaTwo.prod (gapLaw σ ρ)).map (gapData σ ρ ![u] ![v]))) atTop (𝓝 0) := by
  intro Ω mΩ P _ σ ρ Z 𝓕 hσ hρ hZ h𝓕 β hβ ℓ hℓ u v hu huv
  have hρ' : -1 < ρ ∧ ρ < 1 := ⟨by linarith [hρ.1], hρ.2⟩
  obtain ⟨C, hC, h3, -⟩ := MoT.S24BRA.n24_N3 hσ hρ hZ h𝓕 hβ hℓ
  have hfin := (MoT.S24BRA.n24_N4b hσ hρ hZ h𝓕 hβ hℓ).2.1 0
  have hz := (S24N17.aem_window hℓ hZ h𝓕).1
  have hmt : ∫⁻ q, tilt 0 (Z q.2 q.1) ∂recPot P ℓ = potInt P ℓ (fun ω T => tilt 0 (Z T ω)) :=
    S24N17.lintegral_recPot hℓ ((measurable_tilt 0).comp_aemeasurable hz)
  have h0 : ∫⁻ q, tilt 0 (Z q.2 q.1) ∂recPot P ℓ ≠ 0 := by rw [hmt]; exact_mod_cast hfin.1.ne'
  have h1 : ∫⁻ q, tilt 0 (Z q.2 q.1) ∂recPot P ℓ ≠ ⊤ := by rw [hmt]; exact_mod_cast hfin.2.ne
  have acT : tagLaw P ℓ Z ≪ recPot P ℓ := (Measure.smul_absolutelyContinuous).trans (withDensity_absolutelyContinuous _ _)
  have ed : ∀ R : ℝ≥0, scaledData σ ρ Z ![u] ![v] R = toData ∘ preD σ ρ Z u v R := fun R => funext fun q => by
    rw [scaledData, seen_one]; rfl
  have eg : gapData σ ρ ![u] ![v] = toData ∘ limD σ ρ u v := funext fun q => by
    rw [gapData, seen_one]; rfl
  refine ⟨fun R hR => ?_, ?_, ?_⟩
  · rw [ed]; exact measurable_toData.comp_aemeasurable ((aem_preD hℓ hZ h𝓕 huv hR).mono_ac acT)
  · rw [eg]; exact (measurable_toData.comp measurable_limD).aemeasurable
  -- the limit density
  have hprob : ∫⁻ q, Gn σ ρ u v q ∂Mref (angle ρ) u v = 1 := by
    have : IsProbabilityMeasure gammaTwo := ⟨S24N5A.gamma_one⟩
    have := (S24J.n24_J1 hσ hρ).2.2
    have h := congrArg (fun μ : Measure ((ℝ × ℝ) × (ℝ≥0 × PathC)) => μ univ) (law_lim hσ hρ hu huv)
    rw [Measure.map_apply measurable_limD .univ, preimage_univ, measure_univ, withDensity_apply _ .univ, Measure.restrict_univ] at h
    exact h.symm
  have hk : 0 < kc σ ρ := (Hi_eq (x := (1, 1)) hσ hρ one_pos one_pos).1
  have hk0 := (ENNReal.ofReal_pos.2 hk).ne'
  have hmass := tendsto_mass hσ hρ hu huv
  rw [mass_Hi hσ hρ hu huv hprob] at hmass
  set I : ℝ≥0 → ℝ≥0∞ := fun R => ∫⁻ q, Fn σ ρ u v R q ∂Mref (angle ρ) u v with hI
  have hev : ∀ᶠ R in atTop, I R ≠ 0 ∧ I R ≠ ⊤ :=
    (hmass.eventually_ne hk0).and (hmass.eventually_ne ENNReal.ofReal_ne_top)
  have hsch := scheffe (M := Mref (angle ρ) u v) (L := (atTop : Filter ℝ≥0)) (f := fun R q => (I R)⁻¹ * Fn σ ρ u v R q) (g := Gn σ ρ u v)
    (fun R => (measurable_Fn σ ρ u v R).const_mul _) (measurable_Gn σ ρ u v)
    (hev.mono fun R hR => by rw [lintegral_const_mul _ (measurable_Fn σ ρ u v R), ENNReal.inv_mul_cancel hR.1 hR.2]) hprob (by
      filter_upwards [tendsto_Fn hσ hρ' hu, ae_Mref hρ' hu] with q hq hq2
      have h4 := ENNReal.Tendsto.mul hmass.inv (Or.inl (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)) hq (Or.inr (ENNReal.inv_ne_top.2 hk0))
      have e := (Hi_eq hσ hρ hq2.1.1 (one_pos.trans hq2.1.2)).2
      rw [e, mul_assoc, ← mul_assoc _ (ENNReal.ofReal (kc σ ρ)), ENNReal.inv_mul_cancel hk0 ENNReal.ofReal_ne_top, one_mul] at h4
      exact h4)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsch (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  have hD := (aem_preD hℓ hZ h𝓕 huv hR).mono_ac (cond_absolutelyContinuous.trans acT : cond (tagLaw P ℓ Z) (longSide Z R) ≪ _)
  rw [ed, eg, ← AEMeasurable.map_map_of_aemeasurable measurable_toData.aemeasurable hD, ← Measure.map_map measurable_toData measurable_limD,
    law_pre hσ hρ' hℓ hZ h𝓕 hC h3 h0 h1 hu huv hR, law_lim hσ hρ hu huv]
  exact tvDist_map_le measurable_toData

end MoT.S24N5A
