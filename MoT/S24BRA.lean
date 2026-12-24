import MoT.Pf.S24_N3
import MoT.Pf.S24_N4
import MoT.Sk24Def

/-!
# 24.N3, 24.N4a, 24.N4b: our forms from the proofs of other forms (bridge)

The words: `recPot`, `bankX`, `bankY`, `longSide = longBank`, `scaledPath = pathScaled` are the same terms on both sides (`recPot_eq`, ...); the weight
`tilt 0` is `tagWeight` (`tagWeight_eq`), so the two laws `ℙ°` are equal (`tagLaw_eq`), without any hypothesis.
Added here: the positivity of `X` and `Y` almost everywhere, and the total variation as `tvDist`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.S24BRA

open MoT.Lev
open QuantumZipper.TV (tvDist)

/-! ## The words -/

section Words

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

omit mΩ in
/-- The weight `e^{-X} Y`, cut at zero, is `tilt 0`. -/
theorem tagWeight_eq (Z : ℝ≥0 → Ω → ℝ × ℝ) : Sec24Rec.tagWeight Z = fun q => tilt 0 (Z q.2 q.1) := by
  funext q
  simp only [Sec24Rec.tagWeight, tilt, Sec24Rec.bankX, Sec24Rec.bankY, neg_neg]
  split_ifs with h
  · rfl
  · exact ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (not_lt.1 h))

/-- The two laws `ℙ°` are equal. -/
theorem tagLaw_eq (P : Measure Ω) (ℓ : ℝ≥0 → Ω → ℝ≥0) (Z : ℝ≥0 → Ω → ℝ × ℝ) : Sec24Rec.tagLaw P ℓ Z = Sk24.tagLaw P ℓ Z := by
  unfold Sec24Rec.tagLaw Sec24Rec.tagPot
  rw [tagWeight_eq]
  rfl

/-- The two laws `ℙ°( · | Y > R)` are equal. -/
theorem tagLawLong_eq (P : Measure Ω) (ℓ : ℝ≥0 → Ω → ℝ≥0) (Z : ℝ≥0 → Ω → ℝ × ℝ) (R : ℝ) :
    Sec24Rec.tagLawLong P ℓ Z R = cond (Sk24.tagLaw P ℓ Z) (Sk24.longSide Z R) := by
  unfold Sec24Rec.tagLawLong
  rw [tagLaw_eq]
  rfl

end Words

/-! ## 24.N3 and 24.N4a -/

/-- **24.N3**, Lemma 24.1, in our form. -/
theorem n24_N3 : ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ} {𝓕 : Filtration ℝ≥0 mΩ} (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P)
    {β : ℝ} (hβ : 0 < β ∧ β ≤ 1) {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 (fun ω => simMin (path Z ω)) Z β ℓ P),
    ∃ C : ℝ≥0, 0 < C ∧
      (∀ s : ℝ≥0, 0 < s → ∀ Φ : ℝ≥0 × C(ℝ≥0, ℂ) → ℝ≥0∞, Measurable Φ →
        potInt P ℓ (fun ω T => if s < T then Φ (T, window (backPath σ ρ (path Z ω) T) s (T - s)) else 0) =
          C * ∫⁻ T in Ioi s, (∫⁻ y in Lev.sector (angle ρ), ENNReal.ofReal (entrance (expo ρ) s y) *
            killedInt (angle ρ) (T - s) y (fun x => Φ (T, x))) ∂leb) ∧
      ∀ ψ : ℂ → ℝ≥0∞, Measurable ψ →
        potInt P ℓ (fun ω T => ψ (whiten σ ρ (-Z T ω))) =
          C * ∫⁻ y in Lev.sector (angle ρ), ψ y * ENNReal.ofReal (potDens (expo ρ) y) := by
  intro Ω mΩ P _ σ ρ Z 𝓕 hσ hρ hZ h𝓕 β hβ ℓ hℓ
  exact Sec24N3.lemma_24_1 hσ hρ hZ h𝓕 hβ hℓ

/-- **24.N4 (a)** in our form. -/
theorem n24_N4a : ∀ {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1),
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x y : ℝ, 0 < x → 0 < y →
      c * (Min.min x y * (x + y) ^ (-expo ρ - 1)) ≤ potDens (expo ρ) (whiten σ ρ (x, y)) ∧
        potDens (expo ρ) (whiten σ ρ (x, y)) ≤ C * (Min.min x y * (x + y) ^ (-expo ρ - 1))) ∧
    ∃ κ : ℝ, 0 < κ ∧ ∀ K : ℝ, 0 < K →
      TendstoUniformlyOn (fun y x => y ^ (expo ρ + 1) * potDens (expo ρ) (whiten σ ρ (x, y)) / x) (fun _ => κ) atTop (Ioc 0 K) := by
  intro σ ρ hσ hρ
  have hρ' : -1 < ρ ∧ ρ < 1 := ⟨by linarith [hρ.1], hρ.2⟩
  obtain ⟨c, C, hc, hC, h⟩ := Sec24N4.potDens_whiten_bounds hσ hρ'
  obtain ⟨κ, hκ, h'⟩ := Sec24N4.potDens_whiten_side hσ hρ'
  refine ⟨⟨c, C, hc, hC, fun x y hx hy => ?_⟩, κ, hκ, fun K _ => h' K⟩
  rw [← mul_assoc, ← mul_assoc]
  exact h x y hx hy

/-! ## 24.N4b -/

/-- Bounds on all sets bound the total variation distance. -/
theorem tvDist_le_of {α : Type*} [MeasurableSpace α] {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {ε : ℝ}
    (h : ∀ A, MeasurableSet A → |(μ A).toReal - (ν A).toReal| ≤ ε) : tvDist μ ν ≤ ENNReal.ofReal ε := by
  refine iSup₂_le fun A hA => sup_le ?_ ?_
  · rw [← ENNReal.ofReal_toReal (measure_ne_top μ A), ← ENNReal.ofReal_toReal (measure_ne_top ν A),
      ← ENNReal.ofReal_sub _ ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (h A hA))
  · rw [← ENNReal.ofReal_toReal (measure_ne_top μ A), ← ENNReal.ofReal_toReal (measure_ne_top ν A),
      ← ENNReal.ofReal_sub _ ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal ((neg_le_abs _).trans' (by linarith) |>.trans (h A hA))

instance (p : ℝ) : SFinite (Sk24.sizeLaw p) := by unfold Sk24.sizeLaw; infer_instance

theorem limit_apply (p : ℝ) {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) :
    (Sk24.gammaTwo.prod (Sk24.sizeLaw p)) A = ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (x * Real.exp (-x)) *
      ∫⁻ l in Ioi (1 : ℝ), ENNReal.ofReal ((p - 1) * l ^ (-p)) * A.indicator 1 (x, l) := by
  have e : ∀ x, Sk24.sizeLaw p (Prod.mk x ⁻¹' A) =
      ∫⁻ l in Ioi (1 : ℝ), ENNReal.ofReal ((p - 1) * l ^ (-p)) * A.indicator 1 (x, l) := fun x => by
    have hx : MeasurableSet (Prod.mk x ⁻¹' A) := measurable_prodMk_left hA
    rw [← lintegral_indicator_one hx, Sk24.sizeLaw, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (measurable_one.indicator hx)]
    rfl
  rw [Measure.prod_apply hA, Sk24.gammaTwo, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (measurable_measure_prodMk_left hA)]
  simp only [Pi.mul_apply, e]

theorem one_lt_expo {ρ : ℝ} (hρ : 0 < ρ ∧ ρ < 1) : 1 < expo ρ := by
  have hθ := Sec24N4.angle_mem ⟨by linarith [hρ.1], hρ.2⟩
  exact (one_lt_div hθ.1).2 hθ.2

theorem gamma_mass : Sk24.gammaTwo univ = 1 := by
  rw [Sk24.gammaTwo, withDensity_apply _ .univ, Measure.restrict_univ]
  have h := Real.Gamma_eq_integral (s := 2) two_pos
  have hi := Real.GammaIntegral_convergent (s := 2) two_pos
  have e : ∀ x : ℝ, Real.exp (-x) * x ^ ((2 : ℝ) - 1) = x * Real.exp (-x) := fun x => by
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, mul_comm]
  simp only [e] at h hi
  rw [← ofReal_integral_eq_lintegral_ofReal hi, ← h, Real.Gamma_two, ENNReal.ofReal_one]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact mul_nonneg (le_of_lt hx) (Real.exp_pos _).le

theorem size_mass {p : ℝ} (hp : 1 < p) : Sk24.sizeLaw p univ = 1 := by
  rw [Sk24.sizeLaw, withDensity_apply _ .univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal ((integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul _), integral_const_mul,
    integral_Ioi_rpow_of_lt (by linarith) one_pos, Real.one_rpow]
  · have : -p + 1 ≠ 0 := by linarith
    rw [show (p - 1) * (-1 / (-p + 1)) = 1 by field_simp; ring, ENNReal.ofReal_one]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact mul_nonneg (by linarith) (Real.rpow_nonneg (zero_le_one.trans (le_of_lt hx)) _)

/-- **24.N4 (b), (c), (d)** in our form. -/
theorem n24_N4b : ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ} {𝓕 : Filtration ℝ≥0 mΩ} (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P)
    {β : ℝ} (hβ : 0 < β ∧ β ≤ 1) {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 (fun ω => simMin (path Z ω)) Z β ℓ P),
    (∀ᵐ q ∂MoT.Sk24.recPot P ℓ, 0 < MoT.Sk24.bankX Z q ∧ 0 < MoT.Sk24.bankY Z q) ∧
    (∀ R : ℝ≥0, 0 < potInt P ℓ (fun ω T => tilt R (Z T ω)) ∧ potInt P ℓ (fun ω T => tilt R (Z T ω)) < ⊤) ∧
    IsProbabilityMeasure (MoT.Sk24.tagLaw P ℓ Z) ∧
    (∃ C : ℝ, 0 < C ∧ Tendsto (fun R : ℝ => R ^ (expo ρ - 1) * (MoT.Sk24.tagLaw P ℓ Z (MoT.Sk24.longSide Z R)).toReal) atTop (𝓝 C)) ∧
    Tendsto (fun R : ℝ => QuantumZipper.TV.tvDist ((ProbabilityTheory.cond (MoT.Sk24.tagLaw P ℓ Z) (MoT.Sk24.longSide Z R)).map fun q => (MoT.Sk24.bankX Z q, MoT.Sk24.bankY Z q / R))
      (MoT.Sk24.gammaTwo.prod (MoT.Sk24.sizeLaw (expo ρ)))) atTop (𝓝 0) := by
  intro Ω mΩ P _ σ ρ Z 𝓕 hσ hρ hZ h𝓕 β hβ ℓ hℓ
  have hρ' : -1 < ρ ∧ ρ < 1 := ⟨by linarith [hρ.1], hρ.2⟩
  obtain ⟨C, hC, -, hend⟩ := n24_N3 hσ hρ hZ h𝓕 hβ hℓ
  have hZm : AEMeasurable (fun q : Ω × ℝ≥0 => Z q.2 q.1) (Sk24.recPot P ℓ) := Sec24Rec.aemeasurable_recPot hZ hℓ
  have hquad : MeasurableSet quadrant :=
    (measurableSet_lt measurable_const measurable_fst).inter (measurableSet_lt measurable_const measurable_snd)
  have hmass := Sec24N4.tagPot_univ_pos_lt_top hσ hρ hZ hℓ hC hend
  have hprob : IsProbabilityMeasure (Sk24.tagLaw P ℓ Z) := by
    rw [← tagLaw_eq]
    exact ⟨by rw [Sec24Rec.tagLaw, Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hmass.1.ne' hmass.2.ne]⟩
  have hZt : AEMeasurable (fun q : Ω × ℝ≥0 => Z q.2 q.1) (Sk24.tagLaw P ℓ Z) :=
    hZm.mono_ac ((withDensity_absolutelyContinuous _ _).smul_left _)
  refine ⟨?_, fun R => ?_, hprob, ?_, ?_⟩
  · -- the end density lives on the quadrant
    have hg : Measurable (quadrantᶜ.indicator (1 : ℝ × ℝ → ℝ≥0∞)) := measurable_one.indicator hquad.compl
    have h1 := Sec24N4.potInt_end (Z := Z) hσ hρ' hend _ hg
    have h2 : ∫⁻ q in quadrant, quadrantᶜ.indicator (1 : ℝ × ℝ → ℝ≥0∞) q * ENNReal.ofReal (potDens (expo ρ) (whiten σ ρ q)) = 0 := by
      refine (setLIntegral_congr_fun (g := fun _ => 0) hquad fun q hq => ?_).trans lintegral_zero
      show quadrantᶜ.indicator (1 : ℝ × ℝ → ℝ≥0∞) q * _ = 0
      rw [indicator_of_notMem (show q ∉ quadrantᶜ from fun h => h hq), zero_mul]
    rw [h2, mul_zero] at h1
    have hm : AEMeasurable (fun q : Ω × ℝ≥0 => quadrantᶜ.indicator (1 : ℝ × ℝ → ℝ≥0∞) (-Z q.2 q.1)) (Sk24.recPot P ℓ) :=
      hg.comp_aemeasurable hZm.neg
    have h3 := (Sec24Rec.lintegral_recPot hℓ (fun ω T => quadrantᶜ.indicator (1 : ℝ × ℝ → ℝ≥0∞) (-Z T ω)) hm).trans h1
    filter_upwards [(lintegral_eq_zero_iff' hm).1 h3] with q hq
    by_contra h
    have h4 : -Z q.2 q.1 ∈ quadrantᶜ := h
    rw [indicator_of_mem h4] at hq
    exact one_ne_zero hq
  · have h1 := Sec24N4.endInt_pos_lt_top hσ hρ (R : ℝ) R.2
    have hs := Sec24N4.sin_angle_pos hρ'
    have hd : 0 < (σ ^ 2 * Real.sin (angle ρ))⁻¹ := by positivity
    have hm : Measurable fun q : ℝ × ℝ => tilt R (-q) := by
      unfold tilt
      exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) (by fun_prop) measurable_const
    have h2 : potInt P ℓ (fun ω T => tilt R (Z T ω)) = C * ENNReal.ofReal (σ ^ 2 * Real.sin (angle ρ))⁻¹ * Sec24Rec.endInt σ ρ R 1 := by
      have h := Sec24N4.potInt_end (Z := Z) hσ hρ' hend _ hm
      simp only [neg_neg] at h
      simp only [h, Sec24Rec.endInt, Pi.one_apply, mul_one]
    rw [h2]
    exact ⟨ENNReal.mul_pos (mul_ne_zero (ENNReal.coe_ne_zero.2 hC.ne') (ENNReal.ofReal_pos.2 hd).ne') h1.1.ne',
      ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top) h1.2⟩
  · have h := Sec24N4.tendsto_tagLaw_longBank hσ hρ hZ hℓ hC hend
    rw [tagLaw_eq] at h
    exact h
  · have h1 : IsProbabilityMeasure Sk24.gammaTwo := ⟨gamma_mass⟩
    have h2 : IsProbabilityMeasure (Sk24.sizeLaw (expo ρ)) := ⟨size_mass (one_lt_expo hρ)⟩
    refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
    obtain ⟨δ, hδ, hδε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
    filter_upwards [Sec24N4.tendsto_tagLawLong_banks hσ hρ hZ hℓ hC hend δ (by exact_mod_cast hδ)] with R hR
    refine (tvDist_le_of (ε := δ) fun A hA => ?_).trans (by rw [ENNReal.ofReal_coe_nnreal]; exact hδε.le)
    have hp : AEMeasurable (fun q => (Sk24.bankX Z q, Sk24.bankY Z q / R)) (cond (Sk24.tagLaw P ℓ Z) (Sk24.longSide Z R)) :=
      (hZt.fst.neg.prodMk (hZt.snd.neg.div_const R)).mono_ac cond_absolutelyContinuous
    rw [Measure.map_apply_of_aemeasurable hp hA, limit_apply _ hA, ← tagLawLong_eq]
    exact hR A hA

end MoT.S24BRA
