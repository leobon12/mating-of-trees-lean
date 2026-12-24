import MoT.S24N17F
import MoT.S24BRA

/-!
# 24.N17: terminal control, `eq:terminal` (text 39-transfer 181-234)

Proof. By 24.N3 and the reversal of planar Brownian motion the path read backwards from its end point `z = A(X,Y)` is the killed motion in the sector,
with the entrance density at its last point. The box of size `a = δ₀ R` at the side of `A(0,Y)` is left before the time `2 R² ε` only with a mass
`≤ K √ε U(z)`, uniformly in `R` and in `z` with `X < σ a / 2`; `P(X ≥ σ a / 2) → 0` by 24.N4b.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.S24N17

open MoT.Lev MoT.Sk24 MoT.Pf.S02_C1 MoT.Pf.S02_C0
open QuantumZipper.TV (tvDist le_tvDist)

/-! ## The normalized law -/

/-- A bound for the tilted measure on `S` is a bound for the conditional law. -/
lemma cond_le {α : Type*} [MeasurableSpace α] {μ₀ : Measure α} (c0 : μ₀ univ ≠ 0) (c1 : μ₀ univ ≠ ⊤) {S B : Set α} (hS : NullMeasurableSet S μ₀)
    {k : ℝ≥0∞} (h : μ₀ (B ∩ S) ≤ k * μ₀ S) (hS0 : μ₀ S ≠ 0) : cond ((μ₀ univ)⁻¹ • μ₀) S B ≤ k := by
  have hS1 : μ₀ S ≠ ⊤ := measure_ne_top_of_subset (subset_univ S) c1
  have i0 : (μ₀ univ)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 c1
  have i1 : (μ₀ univ)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 c0
  rw [ProbabilityTheory.cond, Measure.smul_apply, Measure.restrict_apply₀' (hS.smul_measure _), Measure.smul_apply, Measure.smul_apply,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, ENNReal.mul_inv (.inl i0) (.inl i1), mul_mul_mul_comm, ENNReal.inv_mul_cancel i0 i1, one_mul]
  calc (μ₀ S)⁻¹ * μ₀ (B ∩ S) ≤ (μ₀ S)⁻¹ * (k * μ₀ S) := mul_le_mul_right h _
    _ = k := by rw [mul_left_comm, ENNReal.inv_mul_cancel hS0 hS1, mul_one]

lemma gammaTwo_lt_top : gammaTwo univ < ⊤ := by
  rw [gammaTwo, withDensity_apply _ .univ, Measure.restrict_univ]
  have hi := Real.GammaIntegral_convergent (s := 2) two_pos
  have e : ∀ x : ℝ, Real.exp (-x) * x ^ ((2 : ℝ) - 1) = x * Real.exp (-x) := fun x => by
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, mul_comm]
  simp only [e] at hi
  exact hi.lintegral_lt_top

lemma sizeLaw_lt_top {p : ℝ} (hp : 1 < p) : sizeLaw p univ < ⊤ := by
  rw [sizeLaw, withDensity_apply _ .univ, Measure.restrict_univ]
  exact Integrable.lintegral_lt_top ((integrableOn_Ioi_rpow_of_lt (by linarith : -p < -1) one_pos).const_mul (p - 1))

lemma one_lt_expo {ρ : ℝ} (hρ : 0 < ρ ∧ ρ < 1) : 1 < expo ρ := by
  have h := angle_mem (ρ := ρ) ⟨by linarith [hρ.1], hρ.2⟩
  rw [expo, lt_div_iff₀ h.1, one_mul]; exact h.2

/-- The limit law gives a small mass to large `X`. -/
lemma tail_limit {p r : ℝ} (hp : 1 < p) (hr : 0 < r) :
    Tendsto (fun R : ℝ≥0 => (gammaTwo.prod (sizeLaw p)) {q | r * R ≤ q.1}) atTop (𝓝 0) := by
  have : IsFiniteMeasure gammaTwo := ⟨gammaTwo_lt_top⟩
  have : IsFiniteMeasure (sizeLaw p) := ⟨sizeLaw_lt_top hp⟩
  have hs : ∀ R : ℝ≥0, MeasurableSet {q : ℝ × ℝ | r * R ≤ q.1} := fun R => measurableSet_le measurable_const measurable_fst
  have h := tendsto_measure_iInter_atTop (μ := gammaTwo.prod (sizeLaw p)) (s := fun R : ℝ≥0 => {q : ℝ × ℝ | r * R ≤ q.1})
    (fun R => (hs R).nullMeasurableSet)
    (fun R R' hR q hq => (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 hR) hr.le).trans hq) ⟨0, measure_ne_top _ _⟩
  have e : ⋂ R : ℝ≥0, {q : ℝ × ℝ | r * R ≤ q.1} = ∅ := by
    refine eq_empty_of_forall_notMem fun q hq => ?_
    have h1 := mem_iInter.1 hq ((|q.1| + 1) / r).toNNReal
    have h2 : r * (((|q.1| + 1) / r).toNNReal : ℝ) ≤ q.1 := h1
    rw [Real.coe_toNNReal _ (by positivity), mul_div_cancel₀ _ hr.ne'] at h2
    linarith [le_abs_self q.1]
  rw [e, measure_empty] at h
  exact h

section Main

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ} {𝓕 : Filtration ℝ≥0 mΩ}

/-- The bad event at the size `R`. -/
def Bad (σ ρ : ℝ) (Z : ℝ≥0 → Ω → ℝ × ℝ) (η : ℝ) (ε R : ℝ≥0) : Set (Ω × ℝ≥0) :=
  {q | ∃ u : ℝ≥0, q.2 / R ^ 2 - ε ≤ u ∧ u ≤ q.2 / R ^ 2 ∧ η < ‖scaledPath σ ρ Z R q u - whiten σ ρ (0, bankY Z q / R)‖}

/-- The event with a time `≥ 1/(n+1)`, not scaled. -/
def En (σ ρ : ℝ) (Z : ℝ≥0 → Ω → ℝ × ℝ) (δ x : ℝ) (e : ℝ≥0) (n : ℕ) : Set (Ω × ℝ≥0) :=
  {q | (Continuous (path Z q.1) ∧ Z 0 q.1 = 0) ∧ bankX Z q < x ∧ 1 / ((n : ℝ≥0) + 1) < q.2 ∧ ∃ u : ℝ≥0, 1 / ((n : ℝ≥0) + 1) ≤ u ∧ q.2 - e ≤ u ∧ u ≤ q.2 ∧
    δ < ‖backPath σ ρ (path Z q.1) q.2 u - whiten σ ρ (0, bankY Z q)‖}

omit mΩ in
lemma mono_En (σ ρ : ℝ) (Z : ℝ≥0 → Ω → ℝ × ℝ) (δ x : ℝ) (e : ℝ≥0) : Monotone (En σ ρ Z δ x e) := by
  intro m n hmn q ⟨h1, h2, h3, u, h4, h5⟩
  have h : 1 / ((n : ℝ≥0) + 1) ≤ 1 / ((m : ℝ≥0) + 1) :=
    one_div_le_one_div_of_le (by positivity) (add_le_add (Nat.cast_le.2 hmn) le_rfl)
  exact ⟨h1, h2, h.trans_lt h3, u, h.trans h4, h5⟩

omit [IsProbabilityMeasure P] mΩ in
/-- The bad event is covered. -/
lemma bad_subset {η x : ℝ} {ε R : ℝ≥0} (hR : 0 < R) {q : Ω × ℝ≥0} (hg : Continuous (path Z q.1) ∧ Z 0 q.1 = 0) (hq : q ∈ Bad σ ρ Z η ε R)
    (hY : q ∈ longSide Z R) (hx : bankX Z q < x) : q ∈ ⋃ n, En σ ρ Z (η * R) x (R ^ 2 * ε) n := by
  obtain ⟨ω, T⟩ := q
  obtain ⟨v, h1, h2, h3⟩ := hq
  have hR2 : 0 < R ^ 2 := pow_pos hR 2
  have hRr : (0 : ℝ) < R := hR
  dsimp only at h1 h2 hg
  have hT : 0 < T := by
    refine pos_iff_ne_zero.2 fun h => ?_
    have : (R : ℝ) < -(Z T ω).2 := hY
    rw [h, hg.2] at this
    simp at this
  set u := R ^ 2 * v with hu
  have k1 : T - R ^ 2 * ε ≤ u := by
    rw [tsub_le_iff_right, hu, ← mul_add, mul_comm]
    exact (div_le_iff₀ hR2).1 (tsub_le_iff_right.1 h1)
  have k2 : u ≤ T := by rw [hu, mul_comm]; exact (le_div_iff₀ hR2).1 h2
  have k3 : η * R < ‖backPath σ ρ (path Z ω) T u - whiten σ ρ (0, bankY Z (ω, T))‖ := by
    have e1 : whiten σ ρ (0, bankY Z (ω, T) / R) = whiten σ ρ (0, bankY Z (ω, T)) / (R : ℝ) := by
      simp only [whiten]
      push_cast
      ring
    have e2 : scaledPath σ ρ Z R (ω, T) v = backPath σ ρ (path Z ω) T u / (R : ℝ) := rfl
    rw [e1, e2, ← sub_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hRr, lt_div_iff₀ hRr] at h3
    exact h3
  have hcb : Continuous (backPath σ ρ (path Z ω) T) :=
    (continuous_whiten σ ρ).comp ((hg.1.comp (by fun_prop)).sub continuous_const)
  obtain ⟨u', m0, m1, m2, m3⟩ : ∃ u' : ℝ≥0, 0 < u' ∧ u ≤ u' ∧ u' ≤ T ∧ η * R < ‖backPath σ ρ (path Z ω) T u' - whiten σ ρ (0, bankY Z (ω, T))‖ := by
    rcases eq_or_ne u 0 with h | h
    · have ho : IsOpen {w : ℝ≥0 | η * R < ‖backPath σ ρ (path Z ω) T w - whiten σ ρ (0, bankY Z (ω, T))‖} :=
        isOpen_lt continuous_const (hcb.sub continuous_const).norm
      have hn := ho.mem_nhds (show (0 : ℝ≥0) ∈ _ from by rw [← h]; exact k3)
      obtain ⟨w, hw, hw'⟩ := exists_Ico_subset_of_mem_nhds hn ⟨T, hT⟩
      obtain ⟨w', a1, a2⟩ := exists_between (lt_min hw hT)
      exact ⟨w', a1, by rw [h]; exact a1.le, (a2.trans_le (min_le_right _ _)).le, hw' ⟨a1.le, a2.trans_le (min_le_left _ _)⟩⟩
    · exact ⟨u, pos_iff_ne_zero.2 h, le_rfl, k2, k3⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt m0
  exact mem_iUnion.2 ⟨n, hg, hx, hn.trans_le m2, u', hn.le, k1.trans m1, m2, m3⟩

/-- **24.N17, terminal control**, `eq:terminal`. -/
theorem n24_N17 : ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ} {𝓕 : Filtration ℝ≥0 mΩ} (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P)
    {β : ℝ} (hβ : 0 < β ∧ β ≤ 1) {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 (fun ω => simMin (path Z ω)) Z β ℓ P) {η : ℝ} (hη : 0 < η),
    Tendsto (fun ε : ℝ≥0 => limsup (fun R : ℝ≥0 => ProbabilityTheory.cond (tagLaw P ℓ Z) (longSide Z R)
      {q | ∃ u : ℝ≥0, q.2 / R ^ 2 - ε ≤ u ∧ u ≤ q.2 / R ^ 2 ∧ η < ‖scaledPath σ ρ Z R q u - whiten σ ρ (0, bankY Z q / R)‖}) atTop)
      (𝓝[>] 0) (𝓝 0) := by
  intro Ω mΩ P _ σ ρ Z 𝓕 hσ hρ hZ h𝓕 β hβ ℓ hℓ η hη
  have hρ' : -1 < ρ ∧ ρ < 1 := ⟨by linarith [hρ.1], hρ.2⟩
  obtain ⟨C₀, -, h3, h3'⟩ := MoT.S24BRA.n24_N3 hσ hρ hZ h𝓕 hβ hℓ
  obtain ⟨⟨c, C, hc, hC, hcomp⟩, -⟩ := MoT.S24BRA.n24_N4a (σ := σ) (ρ := ρ) hσ hρ
  obtain ⟨-, hfin, hprob, -, htv⟩ := MoT.S24BRA.n24_N4b hσ hρ hZ h𝓕 hβ hℓ
  have hs := sin_angle_pos hρ'
  set μ := recPot P ℓ with hμ
  set f : Ω × ℝ≥0 → ℝ≥0∞ := fun q => tilt 0 (Z q.2 q.1) with hf
  have hz := (aem_window hℓ hZ h𝓕).1
  have mt : ∀ R : ℝ, Measurable (tilt R) := fun R => by
    unfold tilt; exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) (by fun_prop) measurable_const
  have mf : AEMeasurable f μ := (mt 0).comp_aemeasurable hz
  set μ₀ := μ.withDensity f with hμ₀
  have hc' : μ₀ univ = potInt P ℓ (fun ω T => tilt 0 (Z T ω)) := by
    rw [hμ₀, withDensity_apply _ .univ, Measure.restrict_univ, lintegral_recPot hℓ mf]
  have hf0 := hfin 0
  rw [NNReal.coe_zero, ← hc'] at hf0
  have c0 : μ₀ univ ≠ 0 := hf0.1.ne'
  have c1 : μ₀ univ ≠ ⊤ := hf0.2.ne
  have ht : tagLaw P ℓ Z = (μ₀ univ)⁻¹ • μ₀ := rfl
  have ac : μ₀ ≪ μ := withDensity_absolutelyContinuous _ _
  have ac' : tagLaw P ℓ Z ≪ μ := by rw [ht]; exact Measure.smul_absolutelyContinuous.trans ac
  have mS : ∀ R : ℝ, NullMeasurableSet (longSide Z R) μ := fun R => hz.snd.neg.nullMeasurableSet_preimage measurableSet_Ioi
  have hS : ∀ R : ℝ≥0, μ₀ (longSide Z R) = potInt P ℓ (fun ω T => tilt R (Z T ω)) := fun R => by
    rw [hμ₀, withDensity_apply₀ _ (mS R), ← lintegral_indicator₀ (mS R),
      ← lintegral_recPot hℓ (Φ := fun q => tilt R (Z q.2 q.1)) ((mt R).comp_aemeasurable hz)]
    refine lintegral_congr fun q => ?_
    simp only [indicator, longSide, mem_ofPred_eq, bankY, hf, tilt]
    by_cases h : (R : ℝ) < -(Z q.2 q.1).2
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_left (R.2.trans_lt h)]
    · rw [ite_eq_right h, ite_eq_right h]
  have hgood : ∀ᵐ q ∂μ, Continuous (path Z q.1) ∧ Z 0 q.1 = 0 := recPot_ae hℓ (hZ.cont.and (Pf.S02_C0.ae_eval_zero hZ))
  -- the constants
  set δ₀ : ℝ := min (1 / (4 * σ)) (η * Real.sin (angle ρ) / 3) with hδ₀
  have hd0 : 0 < δ₀ := lt_min (by positivity) (by positivity)
  have hd1 : 4 * (σ * δ₀) ≤ 1 := by
    have := min_le_left (1 / (4 * σ)) (η * Real.sin (angle ρ) / 3)
    rw [← hδ₀, le_div_iff₀ (by positivity)] at this
    linarith
  have hd2 : 3 * δ₀ / Real.sin (angle ρ) ≤ η := by
    have := min_le_right (1 / (4 * σ)) (η * Real.sin (angle ρ) / 3)
    rw [← hδ₀] at this
    rw [div_le_iff₀ hs]; linarith
  set r : ℝ := σ * δ₀ / 2 with hr
  have hr0 : 0 < r := by positivity
  set K : ℝ := C / c * 4 ^ (expo ρ + 1) * (Real.exp 2 * 8) / δ₀ with hK
  -- the part with large `X`
  set g : ℝ≥0 → ℝ≥0∞ := fun R => tvDist ((cond (tagLaw P ℓ Z) (longSide Z R)).map fun q => (bankX Z q, bankY Z q / R))
      (gammaTwo.prod (sizeLaw (expo ρ))) + (gammaTwo.prod (sizeLaw (expo ρ))) {q | r * R ≤ q.1} with hg
  have hglim : Tendsto g atTop (𝓝 0) := by
    simpa using (htv.comp (NNReal.tendsto_coe_atTop.2 tendsto_id)).add (tail_limit (one_lt_expo hρ) hr0)
  have hlarge : ∀ R : ℝ≥0, cond (tagLaw P ℓ Z) (longSide Z R) {q | r * R ≤ bankX Z q} ≤ g R := fun R => by
    have hm : AEMeasurable (fun q => (bankX Z q, bankY Z q / R)) (cond (tagLaw P ℓ Z) (longSide Z R)) :=
      (hz.fst.neg.prodMk (hz.snd.neg.div_const _)).mono_ac (cond_absolutelyContinuous.trans ac')
    have hB : MeasurableSet {q : ℝ × ℝ | r * R ≤ q.1} := measurableSet_le measurable_const measurable_fst
    have h1 := le_tvDist (μ := (cond (tagLaw P ℓ Z) (longSide Z R)).map fun q => (bankX Z q, bankY Z q / R))
      (ν := gammaTwo.prod (sizeLaw (expo ρ))) hB
    rw [Measure.map_apply_of_aemeasurable hm hB] at h1
    exact tsub_le_iff_right.1 h1
  -- the main part
  have hmain : ∀ (ε R : ℝ≥0), 0 < ε → 0 < R →
      cond (tagLaw P ℓ Z) (longSide Z R) (⋃ n, En σ ρ Z (η * R) (r * R) (R ^ 2 * ε) n) ≤ ENNReal.ofReal (K * √(ε : ℝ)) := by
    intro ε R hε hR
    have hRr : (0 : ℝ) < R := hR
    rw [(mono_En σ ρ Z _ _ _).measure_iUnion]
    refine iSup_le fun n => ?_
    rw [ht]
    refine cond_le c0 c1 ((mS R).mono_ac ac) ?_ (by rw [hS]; exact (hfin R).1.ne')
    have he : 0 < R ^ 2 * ε := mul_pos (pow_pos hR 2) hε
    have hn : (0 : ℝ≥0) < 1 / ((n : ℝ≥0) + 1) := by positivity
    obtain ⟨mG, iG⟩ := mass_cells hℓ hZ h𝓕 hσ hρ' h3 h3' hc hC hcomp (R := R) (a := δ₀ * R) (δ := η * R) (mul_pos hd0 hRr)
      (by nlinarith) (by
        rw [← mul_assoc, mul_div_right_comm]
        exact mul_le_mul_of_nonneg_right hd2 hRr.le) hn he
    set G := Gs σ ρ Z (R : ℝ) (δ₀ * R) (η * R) (1 / ((n : ℝ≥0) + 1)) (R ^ 2 * ε) with hGdef
    have hsub : En σ ρ Z (η * R) (r * R) (R ^ 2 * ε) n ∩ longSide Z R ⊆ {q | f q ≤ G q} := by
      rintro ⟨ω, T⟩ ⟨⟨h1, h2, h4, u, h5, h6, h7, h8⟩, hY⟩
      have hY' : (R : ℝ) < -(Z T ω).2 := hY
      have e0 : f (ω, T) = tilt R (Z T ω) := by simp only [hf, tilt]; rw [ite_eq_left (R.2.trans_lt hY'), ite_eq_left hY']
      change f (ω, T) ≤ _
      rw [e0]
      refine cover hσ hρ' h1.1 h1.2 he h4 hY' ?_ h5 h6 h7 h8
      have : -(Z T ω).1 < r * R := h2
      rw [hr] at this
      linarith
    have mE : NullMeasurableSet {q | f q ≤ G q} μ := nullMeasurableSet_le mf mG
    refine (measure_mono hsub).trans ?_
    rw [hμ₀, withDensity_apply₀ _ mE, ← hμ₀, hS]
    refine (lintegral_mono_ae (ae_restrict_mem₀ mE)).trans ((setLIntegral_le_lintegral _ _).trans (iG.trans (le_of_eq ?_)))
    congr 2
    rw [hK, NNReal.coe_mul, NNReal.coe_pow, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hRr.le]
    field_simp
  -- all together
  have hall : ∀ (ε R : ℝ≥0), 0 < ε → 0 < R → cond (tagLaw P ℓ Z) (longSide Z R) (Bad σ ρ Z η ε R) ≤ g R + ENNReal.ofReal (K * √(ε : ℝ)) := by
    intro ε R hε hR
    have hae : ∀ᵐ q ∂cond (tagLaw P ℓ Z) (longSide Z R), (Continuous (path Z q.1) ∧ Z 0 q.1 = 0) ∧ q ∈ longSide Z R := by
      have h1 : ∀ᵐ q ∂cond (tagLaw P ℓ Z) (longSide Z R), Continuous (path Z q.1) ∧ Z 0 q.1 = 0 := (cond_absolutelyContinuous.trans ac').ae_le hgood
      refine h1.and ?_
      exact Measure.ae_smul_measure (ae_restrict_mem₀ ((mS R).mono_ac ac')) _
    refine (measure_mono_ae (t := {q | r * R ≤ bankX Z q} ∪ ⋃ n, En σ ρ Z (η * R) (r * R) (R ^ 2 * ε) n) ?_).trans
      ((measure_union_le _ _).trans (add_le_add (hlarge R) (hmain ε R hε hR)))
    filter_upwards [hae] with q hq hb
    rcases le_or_gt (r * R) (bankX Z q) with h | h
    · exact Or.inl h
    · exact Or.inr (bad_subset hR hq.1 hb hq.2 h)
  have hsup : ∀ ε : ℝ≥0, 0 < ε → limsup (fun R : ℝ≥0 => cond (tagLaw P ℓ Z) (longSide Z R) (Bad σ ρ Z η ε R)) atTop ≤ ENNReal.ofReal (K * √(ε : ℝ)) := by
    intro ε hε
    have hl : Tendsto (fun R => g R + ENNReal.ofReal (K * √(ε : ℝ))) atTop (𝓝 (ENNReal.ofReal (K * √(ε : ℝ)))) := by
      simpa using hglim.add_const (ENNReal.ofReal (K * √(ε : ℝ)))
    rw [← hl.limsup_eq]
    exact limsup_le_limsup ((eventually_gt_atTop 0).mono fun R hR => hall ε R hε hR)
  have hlim : Tendsto (fun ε : ℝ≥0 => ENNReal.ofReal (K * √(ε : ℝ))) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous fun ε : ℝ≥0 => ENNReal.ofReal (K * √(ε : ℝ)) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact hsup ε hε

end Main

end MoT.S24N17
