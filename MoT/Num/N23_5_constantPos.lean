import MoT.Num.N23_5_chaos
import MoT.S03A5K

/-! # 23.5, the constant: the chaos charges what the measure charges

For a measure `ρ` with finite `p`-energy, `p > γ²/4`, and a bump `f` with `∫ f dρ > 0`, the chaos of the free field gives `f`
a positive integral almost surely: the second moment bound gives positive probability (Paley and Zygmund), and the event does
not change when the potential of a test is added to the field, so it has probability `1`. The second statement says that adding
such a potential keeps null sets null. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.N23.ConstantPos

open MoT.S03A1A MoT.S03A1B MoT.S03F1 MoT.S03A5 QuantumZipper.CameronMartin MoT.N23.Chaos
open MoT.S03A12 (potL cont_bulk)

theorem cts_gg : Cts ⊤ gg := ((cont_pl.comp continuous_fst).add (cont_pl.comp continuous_snd)).continuousOn

theorem gauss_gg : IsGauss ⊤ (lk 0 gg) MoT.N23.planeGFF id := by
  rw [lk_zero]; exact isGauss_id.2 gfield

theorem cont_pot (φ : Test (⊤ : Window)) : ContinuousOn (potL (lk 0 (sg gg)) φ) (points (⊤ : Window)) := by
  rw [lk_zero]; exact cont_bulk (sg_cont cont2_gg) φ

/-- The potential of the test `φ`, times `c`, as a field. -/
def vf (φ : Test (⊤ : Window)) (c : ℝ) : Fld (⊤ : Window) :=
  regular ⊤ (fun z => c * potL (lk 0 (sg gg)) φ z)

theorem meas_add (v : Fld (⊤ : Window)) : Measurable fun h : Fld (⊤ : Window) => h + v := by
  refine IGBlueprint.Lib.N2_3R.measurable_fld_iff.2 fun ψ => ?_
  have e : (fun h : Fld (⊤ : Window) => (h + v) ψ) = fun h => h ψ + v ψ := rfl
  rw [e]
  exact (measurable_eval ψ).add_const _

/-- Adding the potential of a test keeps null sets null. -/
theorem quasi (φ : Test (⊤ : Window)) (c : ℝ) :
    Measure.QuasiMeasurePreserving (fun h : Fld (⊤ : Window) => h + vf φ c) MoT.N23.planeGFF MoT.N23.planeGFF := by
  refine ⟨meas_add _, Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_⟩
  rw [Measure.map_apply (meas_add _) hN]
  set X : Test (⊤ : Window) → Fld (⊤ : Window) → ℝ := Yp 1 (id : Fld (⊤ : Window) → Fld (⊤ : Window)) with hX
  obtain ⟨A, hA, hAN⟩ := MoT.S03F2.comap_field_le (id : Fld (⊤ : Window) → Fld (⊤ : Window)) N
    (by rw [MeasurableSpace.comap_id]; exact hN)
  have hXe : (fun (h : Fld (⊤ : Window)) (ψ : Test (⊤ : Window)) => X ψ h) = fun h ψ => (id h) ψ := by
    funext h ψ; show 1 * h ψ = h ψ; rw [one_mul]
  have hXN : (fun (h : Fld (⊤ : Window)) (ψ : Test (⊤ : Window)) => X ψ h) ⁻¹' A = N := by rw [hXe]; exact hAN
  have hXm : ∀ ψ, Measurable (X ψ) := meas_Yp measurable_id
  have hpm : Measurable fun (h : Fld (⊤ : Window)) (ψ : Test (⊤ : Window)) => X ψ h := Measurable.of_eval hXm
  set σ : Test (⊤ : Window) →₀ ℝ := Finsupp.single φ c with hσ
  have hcs : ∀ ψ, covShift X MoT.N23.planeGFF σ ψ = c * covK X MoT.N23.planeGFF ψ φ := by
    intro ψ
    unfold covShift
    by_cases hc : c = 0
    · simp [hσ, hc]
    · rw [hσ, Finsupp.support_single _ hc, Finset.sum_singleton, Finsupp.single_eq_same]
  have key := map_tiltMeasure_path (P := MoT.N23.planeGFF) (X := X) (gauss_Yp cts_gg gauss_gg) hXm
    (cent_Yp cts_gg gauss_gg) σ
  have hpre : (fun h : Fld (⊤ : Window) => h + vf φ c) ⁻¹' N =
      (fun (h : Fld (⊤ : Window)) (ψ : Test (⊤ : Window)) => X ψ h + covShift X MoT.N23.planeGFF σ ψ) ⁻¹' A := by
    have e : (fun (h : Fld (⊤ : Window)) (ψ : Test (⊤ : Window)) => X ψ h + covShift X MoT.N23.planeGFF σ ψ) =
        fun h ψ => X ψ (h + vf φ c) := by
      funext h ψ
      rw [hcs]
      show 1 * h ψ + c * covK X MoT.N23.planeGFF ψ φ = 1 * (h ψ + vf φ c ψ)
      unfold vf
      rw [covK_Yp cts_gg gauss_gg, pair_pot cts_gg cont_pot]; ring
    rw [e, ← hXN]
    rfl
  have hpm' : Measurable fun (h : Fld (⊤ : Window)) (ψ : Test (⊤ : Window)) =>
      X ψ h + covShift X MoT.N23.planeGFF σ ψ := Measurable.of_eval fun ψ => (hXm ψ).add_const _
  rw [hpre, ← Measure.map_apply hpm' hA, ← key, Measure.map_apply hpm hA, hXN]
  exact (withDensity_absolutelyContinuous _ _) h0

/-- The pairing of a potential with the test of scale `s` around `z` is bounded for `z` in a compact set and `s ≥ 0`. -/
theorem vf_bound (φ : Test (⊤ : Window)) (c : ℝ) (K : Set ℂ) (hK : IsCompact K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ K, ∀ s : ℝ, 0 ≤ s → |vf φ c (T s z)| ≤ B := by
  set u : ℂ → ℝ := fun z => c * potL (lk 0 (sg gg)) φ z with hu
  have huc : ContinuousOn u (points (⊤ : Window)) := continuousOn_const.mul (cont_pot φ)
  have hcont : Continuous u := continuousOn_univ.1 (huc.mono fun _ _ => trivial)
  have hK1 : IsCompact (Metric.cthickening 1 K) := hK.cthickening
  obtain ⟨M, hM⟩ := hK1.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun z hz s hs => ?_⟩
  have e1 : vf φ c (T s z) = ∫ v, bulkBump v * u (z + Real.exp (-s) • v) := by
    unfold vf
    rw [MoT.S03A2.reg_apply huc]
    have e2 : (fun w => u w * (T s z) w) = fun w => u w * atScale bulkBump z s w := by
      funext w; rw [T_coe]
    rw [e2, MoT.S03A1B.integral_atScale]
  have hsupp : ∀ v : ℂ, ‖bulkBump v * u (z + Real.exp (-s) • v)‖ ≤ bulkBump v * max M 0 := by
    intro v
    rw [norm_mul, Real.norm_of_nonneg (MoT.S03A1A.isMoll_bulkBump.nonneg v)]
    by_cases hv : 1 ≤ ‖v‖
    · rw [MoT.S03A1A.isMoll_bulkBump.supp v hv]; simp
    refine mul_le_mul_of_nonneg_left ?_ (MoT.S03A1A.isMoll_bulkBump.nonneg v)
    refine (hM _ ?_).trans (le_max_left _ _)
    refine Metric.mem_cthickening_of_dist_le _ z 1 K hz ?_
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have h1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    calc Real.exp (-s) * ‖v‖ ≤ 1 * 1 := mul_le_mul h1 (not_le.1 hv).le (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hint : Integrable fun v => bulkBump v * max M 0 := dns_bulk.int.mul_const _
  rw [e1, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hint (ae_of_all _ hsupp)).trans ?_
  rw [integral_mul_const, dns_bulk.mass, one_mul]

/-- The mean of the density is at least `1`. -/
theorem mean_D (γ s : ℝ) (z : ℂ) : 1 ≤ ∫⁻ h, ENNReal.ofReal (Chaos.D γ s z h) ∂MoT.N23.planeGFF := by
  have hint : Integrable (fun h : Fld (⊤ : Window) => Chaos.D γ s z h) MoT.N23.planeGFF := by
    unfold Chaos.D
    exact (int_exp (T s z) (γ / 2)).const_mul _
  have hpos : ∀ h, 0 ≤ Chaos.D γ s z h := fun h => by unfold Chaos.D; positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hpos), ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  have hQ : 0 ≤ Chaos.Q s z := integral_nonneg fun u =>
    mul_nonneg (MoT.S03A1A.isMoll_bulkBump.nonneg u) Real.posLog_nonneg
  have e : ∫ h, Chaos.D γ s z h ∂MoT.N23.planeGFF = Real.exp (γ ^ 2 / 4 * Chaos.Q s z) := by
    unfold Chaos.D
    rw [integral_const_mul, exp_moment, pair_T, E_self, ← Real.exp_add]
    congr 1; ring
  rw [e]
  exact Real.one_le_exp (by positivity)

/-- Paley and Zygmund, in the form used here. -/
theorem paley {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ≥0∞) (hX : Measurable X)
    (a c : ℝ) (ha : 0 < a) (hc : 0 < c) (h1 : ENNReal.ofReal a ≤ ∫⁻ ω, X ω ∂P) (h2 : ∫⁻ ω, X ω ^ 2 ∂P ≤ ENNReal.ofReal c) :
    ENNReal.ofReal (a ^ 2 / (4 * c)) ≤ P {ω | a / 2 < (X ω).toReal} := by
  set A : Set Ω := {ω | a / 2 < (X ω).toReal} with hA
  have hAm : MeasurableSet A := measurableSet_lt measurable_const hX.ennreal_toReal
  have h2m : Measurable fun ω => X ω ^ 2 := hX.pow_const 2
  have h2fin : ∫⁻ ω, X ω ^ 2 ∂P ≠ ∞ := (lt_of_le_of_lt h2 ENNReal.ofReal_lt_top).ne
  have hfin : ∀ᵐ ω ∂P, X ω < ∞ := by
    filter_upwards [ae_lt_top h2m h2fin] with ω hω
    by_contra hc'
    rw [not_lt, top_le_iff] at hc'
    rw [hc', ENNReal.top_pow two_ne_zero] at hω
    exact lt_irrefl _ hω
  set x : Ω → ℝ := fun ω => (X ω).toReal with hx
  have hsq : ∀ ω, x ω ^ 2 = (X ω ^ 2).toReal := fun ω => by rw [hx, ENNReal.toReal_pow]
  have hxm : Measurable x := hX.ennreal_toReal
  have i2 : Integrable (fun ω => x ω ^ 2) P := by
    simp only [hsq]; exact integrable_toReal_of_lintegral_ne_top h2m.aemeasurable h2fin
  have I2 : ∫ ω, x ω ^ 2 ∂P ≤ c := by
    simp only [hsq]
    rw [integral_toReal h2m.aemeasurable (ae_lt_top h2m h2fin)]
    exact ENNReal.toReal_le_of_le_ofReal hc.le h2
  have i1 : Integrable x P := by
    refine ((integrable_const (1 : ℝ)).add i2).mono' hxm.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    have h0 : 0 ≤ x ω := ENNReal.toReal_nonneg
    rw [Real.norm_of_nonneg h0, Pi.add_apply]
    nlinarith [sq_nonneg (x ω - 1)]
  have h1fin : ∫⁻ ω, X ω ∂P ≠ ∞ := by
    have e : ∫⁻ ω, X ω ∂P = ∫⁻ ω, ENNReal.ofReal (x ω) ∂P :=
      lintegral_congr_ae (hfin.mono fun ω hω => (ENNReal.ofReal_toReal hω.ne).symm)
    rw [e, ← ofReal_integral_eq_lintegral_ofReal i1 (ae_of_all _ fun ω => ENNReal.toReal_nonneg)]
    exact ENNReal.ofReal_ne_top
  have I1 : a ≤ ∫ ω, x ω ∂P := by
    rw [hx, integral_toReal hX.aemeasurable hfin]
    have := ENNReal.toReal_mono h1fin h1
    rwa [ENNReal.toReal_ofReal ha.le] at this
  set t : ℝ := a / (4 * c) with ht
  have ht0 : 0 < t := by positivity
  have i3 : Integrable (A.indicator fun _ => 1 / (4 * t)) P := (integrable_const _).indicator hAm
  have pt : ∀ ω, x ω ≤ a / 2 + t * x ω ^ 2 + A.indicator (fun _ => 1 / (4 * t)) ω := by
    intro ω
    have h0 : 0 ≤ t * x ω ^ 2 := by positivity
    by_cases hω : ω ∈ A
    · rw [indicator_of_mem hω]
      have : x ω ≤ t * x ω ^ 2 + 1 / (4 * t) := by
        have h3 : t * x ω ^ 2 + 1 / (4 * t) - x ω = (2 * t * x ω - 1) ^ 2 / (4 * t) := by
          field_simp; ring
        have h4 : 0 ≤ (2 * t * x ω - 1) ^ 2 / (4 * t) := by positivity
        linarith
      linarith
    · rw [indicator_of_notMem hω]
      have : x ω ≤ a / 2 := not_lt.1 hω
      linarith
  have i12 : Integrable (fun ω => a / 2 + t * x ω ^ 2) P := (integrable_const _).add (i2.const_mul t)
  have h3 := integral_mono (μ := P) i1 (i12.add i3) pt
  simp only [Pi.add_apply] at h3
  rw [integral_add i12 i3, integral_add (integrable_const _) (i2.const_mul t), integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_indicator hAm, setIntegral_const, smul_eq_mul] at h3
  have h4 : t * ∫ ω, x ω ^ 2 ∂P ≤ a / 4 := by
    have := mul_le_mul_of_nonneg_left I2 ht0.le
    refine this.trans (le_of_eq ?_)
    rw [ht]; field_simp
  have h5 : a / 4 ≤ P.real A * (1 / (4 * t)) := by linarith
  have h6 : a ^ 2 / (4 * c) ≤ P.real A := by
    have e : P.real A * (1 / (4 * t)) = P.real A * c / a := by rw [ht]; field_simp
    rw [e, le_div_iff₀ ha] at h5
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  exact (ENNReal.ofReal_le_ofReal h6).trans (le_of_eq (ofReal_measureReal (measure_ne_top _ _)))

/-- **The chaos charges what the measure charges.** -/
theorem pos_chaos (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (ρ : Measure ℂ) (p : ℝ) (hp : γ ^ 2 / 4 < p)
    (hE : MoT.N23.HasFiniteEnergy ρ p) (K : Set ℂ) (hK : IsCompact K) (hKH : K ⊆ IGBlueprint.H) (f : ℂ → ℝ)
    (hf : Continuous f) (hf0 : ∀ z, 0 ≤ f z) (hfK : ∀ z, z ∉ K → f z = 0) (Mf : ℝ≥0) (hfb : ∀ z, f z ≤ Mf)
    (hpos : 0 < ∫ z, f z ∂ρ) :
    ∀ᵐ h ∂MoT.N23.planeGFF, ∃ l : ℝ, 0 < l ∧ Tendsto (fun j => ∫ z, f z ∂MoT.N23.chaosSeq γ h ρ j) atTop (𝓝 l) := by
  have hp0 : 0 < p := lt_of_le_of_lt (by positivity) hp
  have hρK : ρ K < ⊤ := fin_of_energy ρ p hp0 hE K hK hKH
  set ν : Measure ℂ := ρ.restrict K with hν
  have : IsFiniteMeasure ν := ⟨by rw [hν, Measure.restrict_apply_univ]; exact hρK⟩
  have hνK : ∀ᵐ z ∂ν, z ∈ K := ae_restrict_mem hK.measurableSet
  have hI : ∫⁻ z, ∫⁻ w, edist z w ^ (-p) ∂ν ∂ν < ⊤ := hE K hKH hK
  obtain ⟨Y, m, s₀, C, R⟩ := rep γ hγ K hK
  set F : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (f z) with hF
  have hFm : Measurable F := ENNReal.measurable_ofReal.comp hf.measurable
  have hFM : ∀ z, F z ≤ (Mf : ℝ≥0∞) := fun z => by
    rw [hF, ← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal (hfb z)
  set X : ℕ → Fld (⊤ : Window) → ℝ≥0∞ := fun j h => ∫⁻ z, F z * Chaos.al Y m j h z ∂ν with hX
  have hXm : ∀ j, Measurable (X j) := fun j =>
    Measurable.lintegral_prod_right' (f := fun q : Fld (⊤ : Window) × ℂ => F q.2 * Chaos.al Y m j q.1 q.2)
      ((hFm.comp measurable_snd).mul (meas_al R j))
  obtain ⟨J, C', hC', hsq⟩ := sq_bound hγ hp hK R F hFm Mf hFM ν hνK hI
  -- the first moment
  have ifi : Integrable f ν := by
    refine (integrable_const (Mf : ℝ)).mono' hf.measurable.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (hf0 z)]; exact hfb z
  set a : ℝ := ∫ z, f z ∂ρ with ha
  have haν : ∫ z, f z ∂ν = a := setIntegral_eq_integral_of_forall_compl_eq_zero hfK
  have hI0 : ∫⁻ z, F z ∂ν = ENNReal.ofReal a := by
    rw [← haν, ofReal_integral_eq_lintegral_ofReal ifi (ae_of_all _ hf0)]
  have hbig : ∀ᶠ j : ℕ in atTop, s₀ ≤ (2 : ℝ) ^ j :=
    (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))).eventually_ge_atTop s₀
  have hmean : ∀ j : ℕ, s₀ ≤ (2 : ℝ) ^ j → ENNReal.ofReal a ≤ ∫⁻ h, X j h ∂MoT.N23.planeGFF := by
    intro j hj
    have e1 : ∫⁻ h, X j h ∂MoT.N23.planeGFF = ∫⁻ z, ∫⁻ h, F z * Chaos.al Y m j h z ∂MoT.N23.planeGFF ∂ν := by
      simp only [hX]
      exact lintegral_lintegral_swap (f := fun (h : Fld (⊤ : Window)) z => F z * Chaos.al Y m j h z)
        ((hFm.comp measurable_snd).mul (meas_al R j)).aemeasurable
    rw [e1, ← hI0]
    refine lintegral_mono_ae (hνK.mono fun z hz => ?_)
    have mz : Measurable fun h => Chaos.al Y m j h z := (meas_al R j).comp (measurable_id.prodMk measurable_const)
    rw [lintegral_const_mul _ mz]
    refine le_mul_of_one_le_right' ?_
    have m2 : Measurable fun q : Fld (⊤ : Window) × ℝ =>
        ENNReal.ofReal (m (q.2, z)) * wk Y MoT.N23.planeGFF (q.2, z) q.1 := by
      have h1 : Measurable fun q : Fld (⊤ : Window) × ℝ => (q.2, z) := measurable_snd.prodMk measurable_const
      have h2 : Measurable fun q : Fld (⊤ : Window) × ℝ => (q.1, (q.2, z)) := measurable_fst.prodMk h1
      exact (ENNReal.measurable_ofReal.comp (R.meas.comp h1)).mul (R.lf.meas_wk.comp h2)
    have e2 : ∫⁻ h, Chaos.al Y m j h z ∂MoT.N23.planeGFF =
        ∫⁻ s, ∫⁻ h, ENNReal.ofReal (m (s, z)) * wk Y MoT.N23.planeGFF (s, z) h ∂MoT.N23.planeGFF ∂kap j := by
      unfold Chaos.al
      exact lintegral_lintegral_swap (f := fun (h : Fld (⊤ : Window)) s =>
        ENNReal.ofReal (m (s, z)) * wk Y MoT.N23.planeGFF (s, z) h) m2.aemeasurable
    rw [e2]
    have h3 : ∀ᵐ s ∂kap j, (1 : ℝ≥0∞) ≤
        ∫⁻ h, ENNReal.ofReal (m (s, z)) * wk Y MoT.N23.planeGFF (s, z) h ∂MoT.N23.planeGFF := by
      refine (kap_ae j).mono fun s hs => ?_
      refine (mean_D γ s z).trans (le_of_eq (lintegral_congr fun h => ?_))
      exact R.eq s (hj.trans hs) z hz h
    refine le_trans (le_of_eq ?_) (lintegral_mono_ae h3)
    rw [lintegral_one, measure_univ]
  -- positive probability
  set S : Set (Fld (⊤ : Window)) := {h | 0 < liminf (fun j => X j h) atTop} with hS
  have hSm : MeasurableSet S := measurableSet_lt measurable_const (Measurable.liminf hXm)
  have hconv := conv hγ hp hK R F hFm Mf hFM ν hνK hI
  have hfinX : ∀ᵐ h ∂MoT.N23.planeGFF, ∀ j, J ≤ j → X j h < ⊤ := by
    rw [ae_all_iff]
    intro j
    by_cases hj : J ≤ j
    swap
    · exact ae_of_all _ fun _ hj' => absurd hj' hj
    have mm : Measurable fun h => X j h ^ 2 := (hXm j).pow_const 2
    filter_upwards [ae_lt_top mm (lt_of_le_of_lt (hsq j hj) hC').ne] with h hh _
    by_contra hc
    rw [not_lt, top_le_iff] at hc
    rw [hc, ENNReal.top_pow two_ne_zero] at hh
    exact lt_irrefl _ hh
  have hlim : ∀ h : Fld (⊤ : Window), (∀ j, J ≤ j → X j h < ⊤) → ∀ l, Tendsto (fun j => (X j h).toReal) atTop (𝓝 l) →
      liminf (fun j => X j h) atTop = ENNReal.ofReal l := by
    intro h hh l hl
    refine ((ENNReal.tendsto_ofReal hl).congr' ?_).liminf_eq
    filter_upwards [eventually_ge_atTop J] with j hj
    exact ENNReal.ofReal_toReal (hh j hj).ne
  set c : ℝ := C'.toReal + 1 with hc
  have hc0 : 0 < c := by positivity
  set δ : ℝ≥0∞ := ENNReal.ofReal (a ^ 2 / (4 * c)) with hδ
  have hδ0 : 0 < δ := ENNReal.ofReal_pos.2 (by positivity)
  set A : ℕ → Set (Fld (⊤ : Window)) := fun j => {h | a / 2 < (X j h).toReal} with hA
  have hAm : ∀ j, MeasurableSet (A j) := fun j => measurableSet_lt measurable_const (hXm j).ennreal_toReal
  have hAδ : ∀ᶠ j in atTop, δ ≤ MoT.N23.planeGFF (A j) := by
    filter_upwards [hbig, eventually_ge_atTop J] with j hj hjJ
    refine paley _ (X j) (hXm j) a c hpos hc0 (hmean j hj) ((hsq j hjJ).trans ?_)
    refine (ENNReal.ofReal_toReal hC'.ne).symm.le.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hc]; linarith
  set U : ℕ → Set (Fld (⊤ : Window)) := fun n => ⋃ j ≥ n, A j with hU
  have hUm : ∀ n, MeasurableSet (U n) := fun n => MeasurableSet.biUnion (to_countable _) fun j _ => hAm j
  have hUa : Antitone U := fun n n' hn => biUnion_mono (fun j (hj : n' ≤ j) => le_trans hn hj) fun _ _ => subset_rfl
  have hBδ : δ ≤ MoT.N23.planeGFF (⋂ n, U n) := by
    rw [hUa.measure_iInter (fun n => (hUm n).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩]
    refine le_iInf fun n => ?_
    obtain ⟨j, hj1, hj2⟩ := (hAδ.and (eventually_ge_atTop n)).exists
    exact hj1.trans (measure_mono (subset_biUnion_of_mem (u := A) hj2))
  have hSpos : 0 < MoT.N23.planeGFF S := by
    refine lt_of_lt_of_le hδ0 (hBδ.trans (measure_mono_ae ?_))
    filter_upwards [hconv, hfinX] with h h1 h2 hB
    obtain ⟨l, hl⟩ := h1
    have hfr : ∃ᶠ j in atTop, a / 2 ≤ (X j h).toReal := by
      rw [frequently_atTop]
      intro n
      have h3 : h ∈ U n := mem_iInter.1 hB n
      simp only [hU, mem_iUnion] at h3
      obtain ⟨j, hj, h4⟩ := h3
      exact ⟨j, hj, le_of_lt h4⟩
    have hal : a / 2 ≤ l := by
      by_contra hcon
      obtain ⟨j, h3, h4⟩ := (hfr.and_eventually (hl.eventually_lt_const (not_le.1 hcon))).exists
      exact absurd h3 (not_le.2 h4)
    show 0 < liminf (fun j => X j h) atTop
    rw [hlim h h2 l hl]
    exact ENNReal.ofReal_pos.2 (lt_of_lt_of_le (half_pos hpos) hal)
  -- the event does not change under the potentials
  have hshift : ∀ (φ : Test (⊤ : Window)) (c' : ℝ) (h : Fld (⊤ : Window)), h ∈ S → h + vf φ c' ∈ S := by
    intro φ c' h hh
    obtain ⟨B, hB0, hB⟩ := vf_bound φ c' K hK
    set E : ℝ≥0∞ := ENNReal.ofReal (Real.exp (γ / 2 * B)) with hE'
    have hE0 : E ≠ 0 := by rw [hE']; exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
    have hEt : E ≠ ⊤ := ENNReal.ofReal_ne_top
    have hle : ∀ j : ℕ, s₀ ≤ (2 : ℝ) ^ j → X j h ≤ E * X j (h + vf φ c') := by
      intro j hj
      have mz : Measurable fun z => F z * Chaos.al Y m j (h + vf φ c') z :=
        hFm.mul ((meas_al R j).comp (measurable_const.prodMk measurable_id))
      simp only [hX]
      rw [← lintegral_const_mul _ mz]
      refine lintegral_mono_ae (hνK.mono fun z hz => ?_)
      rw [mul_left_comm]
      refine mul_le_mul_right ?_ _
      have e : ∀ h' : Fld (⊤ : Window), Chaos.al Y m j h' z = ∫⁻ s, ENNReal.ofReal (Chaos.D γ s z h') ∂kap j := fun h' =>
        lintegral_congr_ae ((kap_ae j).mono fun s hs => (R.eq s (hj.trans hs) z hz h').symm)
      rw [e h, e (h + vf φ c'), ← lintegral_const_mul' E _ hEt]
      refine lintegral_mono_ae ((kap_ae j).mono fun s hs => ?_)
      have hs0 : 0 ≤ s := le_trans (by positivity) hs
      rw [hE', ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := (abs_le.1 (hB z hz s hs0)).1
      have h2 : (h + vf φ c') (T s z) = h (T s z) + vf φ c' (T s z) := rfl
      unfold Chaos.D
      rw [h2, mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ γ / 2 by linarith [hγ.1])
      linarith
    obtain ⟨b, hb0, hb⟩ := exists_between (show 0 < liminf (fun j => X j h) atTop from hh)
    have hev : ∀ᶠ j in atTop, b / E ≤ X j (h + vf φ c') := by
      filter_upwards [eventually_lt_of_lt_liminf hb, hbig] with j h1 h2
      exact ENNReal.div_le_of_le_mul' (le_of_lt (lt_of_lt_of_le h1 (hle j h2)))
    exact lt_of_lt_of_le (ENNReal.div_pos hb0.ne' hEt) (le_liminf_of_le (h := hev))
  have h01 : MoT.N23.planeGFF S = 0 ∨ MoT.N23.planeGFF S = 1 := by
    refine zero_one cts_gg gauss_gg cont_pot hSm fun φ c' => ae_of_all _ fun h => ?_
    show h + vf φ c' ∈ S ↔ h ∈ S
    refine ⟨fun hh => ?_, hshift φ c' h⟩
    have h1 := hshift φ (-c') _ hh
    have e : h + vf φ c' + vf φ (-c') = h := by
      have e1 : vf φ (-c') = -vf φ c' := by
        refine IGBlueprint.Lib.N25_2.fld_ext fun ψ => ?_
        have e2 : ∀ d : ℝ, vf φ d ψ = d * pair (lk 0 (sy ⊤ gg)) ψ φ := fun d => pair_pot cts_gg cont_pot φ ψ d
        show vf φ (-c') ψ = -(vf φ c' ψ)
        rw [e2, e2]; ring
      rw [e1, add_neg_cancel_right]
    rwa [e] at h1
  have h1 : MoT.N23.planeGFF S = 1 := h01.resolve_left hSpos.ne'
  have hSae : ∀ᵐ h ∂MoT.N23.planeGFF, h ∈ S := by
    rw [ae_iff]
    exact (prob_compl_eq_zero_iff hSm).2 h1
  filter_upwards [hSae, hconv, hfinX] with h h2 h3 h4
  obtain ⟨l, hl⟩ := h3
  have h5 : 0 < liminf (fun j => X j h) atTop := h2
  rw [hlim h h4 l hl] at h5
  refine ⟨l, ENNReal.ofReal_pos.1 h5, hl.congr' ?_⟩
  filter_upwards [chaos_integral R ρ hK hKH f hf.measurable hf0 hfK] with j hj
  exact (hj h).symm

end MoT.N23.ConstantPos
