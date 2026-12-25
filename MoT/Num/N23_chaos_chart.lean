import MoT.Num.N23_5_chaos
import MoT.S03A4E
import MoT.S03A2MB
import MoT.S03S2
import MoT.Num.N23_ChartTwo

/-! # 23.5 and 23.6: the chart rule for the chaos over the content

Text: "the simultaneous change of chart rule" for the chaos `M_h` over the content. The chaos has the parameter `a = γ/2`, the
field has the coordinate change `h ∘ ψ + Q log |ψ'|` with `Q = 2/γ + γ/2`, and the base measure (the `d`-dimensional content,
`d = 1 + γ²/8`) is multiplied by `|ψ'|^d`. The three fit: `a Q = 1 + γ²/4 = d + a²/2`.

`chaosOn γ h ρ`: the approximations of `23.5` for a field `h` on any window; `chaosSeq_eq`: for a field on the plane, `chaosSeq` is
`chaosOn` of the restriction to `ℍ`. `ChaosGood γ h ρ M`: the good event, a property of ONE field and ONE base measure. It is kept by
every chart (`chaos_chart`), every continuous addition (`ChaosGood.add`) and every smaller window (`ChaosGood.restrict`): no
probability in them. `chaos_bands`: almost surely it holds for the free field over an independent base of finite energy. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.N23

/-- The approximations of the chaos with parameter `γ/2` of the field `h` on `U`, with base measure `ρ`: the densities averaged over
`n < s < 2n` with weight `1/n`, `n = 2^j`. The density is zero where the disk of radius `e^{-s}` leaves `U`. -/
def chaosOn (γ : ℝ) {U : Window} (h : Fld U) (ρ : Measure ℂ) (j : ℕ) : Measure ℂ :=
  ρ.withDensity fun z =>
    ENNReal.ofReal (((2 ^ j : ℕ) : ℝ)⁻¹ * ∫ s in ((2 ^ j : ℕ) : ℝ)..(2 * ((2 ^ j : ℕ) : ℝ)), areaDens (γ / 2) h s z)

/-- **The good event for the chaos** of `h` over `ρ` on `U`, with the limit `M`. `fin`: the base is finite on compact parts of `U`.
`lim`: the approximations converge vaguely on `U` to `M`. `bands`: the contributions with the same weight from bands of width `2 L`
around `2^j` and `2^{j+1}` tend locally to zero. `test`: the uniform test estimate, which does not see the base. -/
structure ChaosGood (γ : ℝ) {U : Window} (h : Fld U) (ρ M : Measure ℂ) : Prop where
  fin : ∀ K, IsCompact K → K ⊆ points U → ρ K < ⊤
  lim : QuantumZipper.IsVagueLimitOn (points U) (chaosOn γ h ρ) M
  bands : ∀ (L : ℝ) (K : Set ℂ), IsCompact K → K ⊆ points U →
    Tendsto (fun j : ℕ => ((2 : ℝ≥0∞) ^ j)⁻¹ *
      ∫⁻ s in S03A1B.ends L (2 ^ j), ∫⁻ z in K, ENNReal.ofReal (areaDens (γ / 2) h s z) ∂ρ) atTop (𝓝 0)
  test : Sk03.LocTest h

/-- The base `σ` on `V` and the base `σ'` near `ψ(V)` correspond in dimension `d`: `σ'(ψ(B)) = ∫_B |ψ'|^d dσ` for Borel `B ⊆ V`. -/
def BaseChart (d : ℝ) (ψ : ℂ → ℂ) (V : Window) (σ σ' : Measure ℂ) : Prop :=
  ∀ B ⊆ points V, MeasurableSet B → σ' (ψ '' B) = ∫⁻ z in B, ENNReal.ofReal (‖deriv ψ z‖ ^ d) ∂σ

/-! ## The approximations over an arbitrary base -/

namespace ChartAux

open MoT.S03A2 MoT.S03A1B MoT.S03A4 MoT.Anc

variable {γ : ℝ} {U W : Window} {h : Fld U} {ρ : Measure ℂ}

/-- The approximations on a measurable set, by the density of the scheme. -/
theorem den_eq (γ : ℝ) (h : Fld U) (ρ : Measure ℂ) {K : Set ℂ} (hK : MeasurableSet K) (j : ℕ) :
    (chaosOn γ h ρ j).restrict K = (ρ.restrict K).withDensity fun t => ENNReal.ofReal ((areaS (γ / 2)).den h (2 ^ j) t) := by
  unfold chaosOn Sch.den
  rw [restrict_withDensity hK]
  simp only [areaS_D]

theorem rep (γ : ℝ) (h : Fld U) (ρ : Measure ℂ) [IsFiniteMeasure ρ] : Rep (areaS (γ / 2)) ρ h (points U) (chaosOn γ h ρ) :=
  fun _ hK _ j => den_eq γ h ρ hK.measurableSet j

theorem locFin (hρ : ∀ K, IsCompact K → K ⊆ points U → ρ K < ⊤) : LocFin (points U) (chaosOn γ h ρ) := fun K hK hKU => by
  filter_upwards [two_pow_atTop.eventually ((areaS (γ / 2)).den_bdd h (areaS_fits (γ / 2) U) hK hKU)] with j ⟨C, hC⟩
  rw [← Measure.restrict_apply_univ, den_eq γ h ρ hK.measurableSet j, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  refine (setLIntegral_mono measurable_const fun t ht => ENNReal.ofReal_le_ofReal (hC t ht)).trans_lt ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hρ K hK hKU)

theorem fin_restrict (hρ : ∀ K, IsCompact K → K ⊆ points U → ρ K < ⊤) {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ points U) :
    IsFiniteMeasure (ρ.restrict K) := ⟨by rw [Measure.restrict_apply_univ]; exact hρ K hK hKU⟩

/-- The field `bands` of the good event. -/
def Bands (γ : ℝ) (h : Fld U) (ρ : Measure ℂ) : Prop := ∀ (L : ℝ) (K : Set ℂ), IsCompact K → K ⊆ points U →
  Tendsto (fun j : ℕ => ((2 : ℝ≥0∞) ^ j)⁻¹ *
    ∫⁻ s in ends L (2 ^ j), ∫⁻ z in K, ENNReal.ofReal (areaDens (γ / 2) h s z) ∂ρ) atTop (𝓝 0)

theorem bd_iff_bands (γ : ℝ) (h : Fld U) (ρ : Measure ℂ) [IsFiniteMeasure ρ] : Bd (areaS (γ / 2)) ρ h (points U) ↔ Bands γ h ρ := by
  unfold Bd Bands; simp only [areaS_D]

theorem bands_restrict (H : Bands γ h ρ) (K₀ : Set ℂ) : Bands γ h (ρ.restrict K₀) := fun L K hK hKU =>
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (H L K hK hKU) (fun _ => zero_le) fun j => by
    refine mul_le_mul_right (lintegral_mono fun s => ?_) _
    exact lintegral_mono' (Measure.restrict_mono subset_rfl Measure.restrict_le_self) le_rfl

theorem bands_self (H : ∀ K, IsCompact K → K ⊆ points U → Bands γ h (ρ.restrict K)) : Bands γ h ρ := fun L K hK hKU => by
  have := H K hK hKU L K hK hKU
  simpa only [Measure.restrict_restrict hK.measurableSet, inter_self] using this

theorem locTest_rest (hW : W ≤ U) (H : Sk03.LocTest h) : Sk03.LocTest (restrictField W h) := by
  intro z hz
  obtain ⟨r, hr, hrU, H1⟩ := H z (hW hz)
  obtain ⟨t, ht, htW⟩ := Metric.isOpen_iff.1 W.isOpen z hz
  have h1 : ballW z (min r t) ≤ ballW z r := S03A2M.ball_mono (Metric.ball_subset_ball (min_le_left _ _))
  have h2 : ballW z (min r t) ≤ W := (Metric.ball_subset_ball (min_le_right _ _)).trans htW
  refine ⟨min r t, lt_min hr ht, h2, ?_⟩
  have H2 := S03A2M.unif_rest h1 h1 H1
  rw [S03S2.rest_rest h1 hrU] at H2
  rwa [S03S2.rest_rest h2 hW]

/-- A measure which is finite on compact parts of an open set is s-finite there. -/
theorem sfinite (hρ : ∀ K, IsCompact K → K ⊆ points U → ρ K < ⊤) : SFinite (ρ.restrict (points U)) := by
  obtain ⟨F, hF, hFU, hUF, hFm⟩ := U.isOpen.exists_iUnion_isClosed
  have hUm : MeasurableSet (points U) := U.isOpen.measurableSet
  have hK : ∀ n : ℕ, IsCompact (F n ∩ Metric.closedBall 0 n) := fun n => (isCompact_closedBall _ _).inter_left (hF n)
  have : SigmaFinite (ρ.restrict (points U)) := by
    refine ⟨⟨⟨fun n => F n ∩ Metric.closedBall 0 n ∪ (points U)ᶜ, fun _ => trivial, fun n => ?_, ?_⟩⟩⟩
    · refine (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨?_, ?_⟩)
      · exact (Measure.restrict_apply_le _ _).trans_lt (hρ _ (hK n) (inter_subset_left.trans (hFU n)))
      · rw [Measure.restrict_apply hUm.compl, compl_inter_self, measure_empty]; exact ENNReal.zero_lt_top
    · refine eq_univ_of_forall fun z => ?_
      by_cases hz : z ∈ points U
      · obtain ⟨a, ha⟩ := mem_iUnion.1 (hUF.symm ▸ hz : z ∈ ⋃ n, F n)
        obtain ⟨b, hb⟩ := exists_nat_ge ‖z‖
        refine mem_iUnion.2 ⟨max a b, Or.inl ⟨hFm (le_max_left a b) ha, mem_closedBall_zero_iff.2 (hb.trans ?_)⟩⟩
        exact_mod_cast le_max_right a b
      · exact mem_iUnion.2 ⟨0, Or.inr hz⟩
  infer_instance

theorem has_avg (hρ : ∀ K, IsCompact K → K ⊆ points U → ρ K < ⊤) :
    HasAvg (ρ.restrict (points U)) (points U) (chaosOn γ h ρ) (den' (areaS (γ / 2)) h) := by
  intro K hK hKU
  have := fin_restrict hρ hK hKU
  filter_upwards [hasAvg (areaS_fits (γ / 2) U) (rep γ h (ρ.restrict K)) K hK hKU] with j hj F hF
  have h1 := hj F hF
  have h2 : (chaosOn γ h (ρ.restrict K) j).restrict K = (chaosOn γ h ρ j).restrict K := by
    rw [den_eq γ h _ hK.measurableSet, den_eq γ h _ hK.measurableSet, Measure.restrict_restrict hK.measurableSet, inter_self]
  rw [h2, Measure.restrict_restrict hK.measurableSet, inter_self] at h1
  rw [h1, Measure.restrict_restrict_of_subset hKU]

theorem bands_iff : Bands γ h ρ ↔ ∀ M K, IsCompact K → K ⊆ points U →
    Tendsto (S03A4.band (ρ.restrict (points U)) (den' (areaS (γ / 2)) h) M K) atTop (𝓝 0) := by
  refine forall_congr' fun M => forall_congr' fun K => forall_congr' fun hK => forall_congr' fun hKU => ?_
  have e : S03A4.band (ρ.restrict (points U)) (den' (areaS (γ / 2)) h) M K = fun j : ℕ => ((2 : ℝ≥0∞) ^ j)⁻¹ *
      ∫⁻ s in ends M (2 ^ j), ∫⁻ z in K, ENNReal.ofReal (areaDens (γ / 2) h s z) ∂ρ := by
    funext j
    unfold S03A4.band den'
    rw [Measure.restrict_restrict_of_subset hKU]
    simp only [areaS_D]
  rw [e]

/-! ## The chart -/

variable {V : Window} {ψ : ℂ → ℂ} {σ σ' : Measure ℂ} {d : ℝ}

/-- The density of the change of base. -/
def jc (d : ℝ) (ψ : ℂ → ℂ) (z : ℂ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (d * Real.log ‖deriv ψ z‖))

theorem meas_jc : Measurable (jc d ψ) :=
  (Real.measurable_exp.comp ((Real.measurable_log.comp (measurable_deriv ψ).norm).const_mul d)).ennreal_ofReal

theorem base_set (hψ : Conf ψ V U) (hσ : BaseChart d ψ V σ σ') {B : Set ℂ} (hB : B ⊆ points V) (hBm : MeasurableSet B) :
    σ' (ψ '' B) = ∫⁻ z in B, jc d ψ z ∂σ := by
  rw [hσ B hB hBm]
  refine setLIntegral_congr_fun hBm fun z hz => ?_
  show _ = ENNReal.ofReal _
  rw [Real.rpow_def_of_pos (norm_pos_iff.2 (hψ.deriv_ne (hB hz))), mul_comm]

theorem topo_chart (hψ : Conf ψ V U) (d : ℝ) : Chart 0 (points V) (points U) ψ (jc d ψ) fun z => Real.log ‖deriv ψ z‖ where
  openV := V.isOpen
  maps := hψ.maps
  cont := hψ.diff.continuousOn
  inj := hψ.inj
  opn := conf_opn hψ
  contL := ((hψ.diff.deriv V.isOpen).continuousOn.norm).log fun z hz => norm_ne_zero_iff.2 (hψ.deriv_ne hz)
  jac := fun B _ _ F _ => by simp

theorem jac (hψ : Conf ψ V U) (hσ : BaseChart d ψ V σ σ') :
    ChartTwo.Jac (σ.restrict (points V)) (σ'.restrict (points U)) (points V) ψ (jc d ψ) := by
  intro B hB hBm F hF
  rw [Measure.restrict_restrict_of_subset hB, Measure.restrict_restrict_of_subset ((image_mono hB).trans hψ.maps.image_subset)]
  set ψ₁ : ℂ → ℂ := B.piecewise ψ fun _ => 0 with hψ₁
  have hm : Measurable ψ₁ := (hψ.diff.continuousOn.mono hB).measurable_piecewise continuousOn_const hBm
  have h1 : ∀ z ∈ B, ψ₁ z = ψ z := fun z hz => piecewise_eq_of_mem _ _ _ hz
  have key : σ'.restrict (ψ '' B) = ((σ.restrict B).withDensity (jc d ψ)).map ψ₁ := by
    ext C hC
    have hP : MeasurableSet (ψ₁ ⁻¹' C ∩ B) := (hm hC).inter hBm
    rw [Measure.map_apply hm hC, withDensity_apply _ (hm hC), Measure.restrict_restrict (hm hC),
      ← base_set hψ hσ (inter_subset_right.trans hB) hP, Measure.restrict_apply hC]
    congr 1
    ext w; constructor
    · rintro ⟨hw, z, hz, rfl⟩
      exact ⟨z, ⟨by rw [mem_preimage, h1 z hz]; exact hw, hz⟩, rfl⟩
    · rintro ⟨z, ⟨hz, hzB⟩, rfl⟩
      rw [mem_preimage, h1 z hzB] at hz
      exact ⟨hz, mem_image_of_mem _ hzB⟩
  rw [key, lintegral_map hF hm]
  refine (lintegral_withDensity_eq_lintegral_mul (σ.restrict B) (meas_jc (d := d) (ψ := ψ)) (hF.comp hm)).trans ?_
  refine setLIntegral_congr_fun hBm fun z hz => ?_
  simp only [Pi.mul_apply, Function.comp_apply, h1 z hz]

theorem base_fin (hψ : Conf ψ V U) (hσ : BaseChart d ψ V σ σ') (hf : ∀ K, IsCompact K → K ⊆ points U → σ' K < ⊤) :
    ∀ K, IsCompact K → K ⊆ points V → σ K < ⊤ := by
  intro K hK hKV
  have hL := (topo_chart hψ d).contL.mono hKV
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (f := fun z => Real.exp (-(d * Real.log ‖deriv ψ z‖)))
    (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hL).neg)
  have h1 := hf _ (hK.image_of_continuousOn (hψ.diff.continuousOn.mono hKV)) ((image_mono hKV).trans hψ.maps.image_subset)
  rw [base_set hψ hσ hKV hK.measurableSet] at h1
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := C)) h1)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← setLIntegral_one]
  refine setLIntegral_mono' hK.measurableSet fun z hz => ?_
  have h2 := (le_abs_self _).trans (hC z hz)
  have h3 := (Real.exp_pos _).le.trans h2
  unfold jc
  rw [← ENNReal.ofReal_mul h3, ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (1 : ℝ) = Real.exp (-(d * Real.log ‖deriv ψ z‖)) * Real.exp (d * Real.log ‖deriv ψ z‖) := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    _ ≤ _ := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le

theorem half_Q (hγ : γ ∈ Ioo 0 2) : γ / 2 * Q γ = dim γ + (γ / 2) ^ 2 / 2 := by
  have := gamma_Q hγ
  unfold dim
  linarith [this, show γ / 2 * Q γ = γ * Q γ / 2 by ring, show (γ / 2) ^ 2 / 2 = γ ^ 2 / 8 by ring]

end ChartAux

/-- For a field on the plane, the approximations of `23.5` are those of the restriction of the field to `ℍ`. -/
theorem chaosSeq_eq (γ : ℝ) (h : PlaneField) (ρ : Measure ℂ) : chaosSeq γ h ρ = chaosOn γ (restrictField hWin h) ρ := by
  funext j
  unfold chaosSeq chaosOn
  congr 1; funext z; congr 2
  refine intervalIntegral.integral_congr fun s _ => ?_
  show chaosDens γ h s z = areaDens (γ / 2) (restrictField hWin h) s z
  by_cases hs : Metric.closedBall z (Real.exp (-s)) ⊆ IGBlueprint.H
  · have hp : (s, z) ∈ (S03A2.areaS (γ / 2)).ok hWin := by
      show Metric.closedBall z (Real.exp (-(s + 0))) ⊆ points hWin
      rw [add_zero]; exact hs
    have h1 := (S03A2.areaS (γ / 2)).D_window (V := hWin) (U := ⊤) le_top h hp
    rw [S03A2.areaS_D, S03A2.areaS_D] at h1
    rw [h1]
    unfold chaosDens areaDens
    rw [ite_eq_left hs, ite_eq_left (show Metric.closedBall z (Real.exp (-s)) ⊆ points ⊤ from fun _ _ => trivial)]
    congr 2; ring
  · unfold chaosDens areaDens
    rw [ite_eq_right hs, ite_eq_right (show ¬ Metric.closedBall z (Real.exp (-s)) ⊆ points hWin from hs)]

/-- The limit is unique. -/
theorem ChaosGood.unique {γ : ℝ} {U : Window} {h : Fld U} {ρ M M' : Measure ℂ} (H : ChaosGood γ h ρ M) (H' : ChaosGood γ h ρ M') :
    M = M' := by
  exact S03A2.Vg.unique U.isOpen H.lim H'.lim

/-- **The chart rule for the chaos.** One field `h` on `U`, good over the base `σ'`, and every conformal `ψ : V → U` with a base `σ`
that corresponds to `σ'` in the dimension of the content: the field `h ∘ ψ + Q log |ψ'|` is good over `σ`, and its chaos is the
image of the chaos of `h` under `ψ⁻¹`. -/
theorem chaos_chart {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {U V : Window} {h : Fld U} {σ σ' M : Measure ℂ} (H : ChaosGood γ h σ' M)
    {ψ : ℂ → ℂ} (hψ : Conf ψ V U) (hσ : BaseChart (dim γ) ψ V σ σ') :
    ∃ M' : Measure ℂ, ChaosGood γ (chg γ V ψ h) σ M' ∧ ∀ B ⊆ points V, MeasurableSet B → M' B = M (ψ '' B) := by
  have hc := ChartAux.topo_chart hψ (dim γ)
  have hfV := ChartAux.base_fin hψ hσ H.fin
  have := ChartAux.sfinite hfV
  have := ChartAux.sfinite H.fin
  have hS : ∀ s t, atScale (S03A2.areaS (γ / 2)).φ ((S03A2.areaS (γ / 2)).y s t) (s + (S03A2.areaS (γ / 2)).a) =
      atScale bulkBump ((S03A2.areaS (γ / 2)).e t) s := fun s t => by
    show atScale (S03A2.bmp 2) t (s + 0) = atScale bulkBump t s
    rw [add_zero, S03A2.bmp_two]
  have hcmp := S03A4.sch_cmp (γ := γ) (d := dim γ) (b := (γ / 2) ^ 2 / 2) (I := logEnergy bulkBump) S03A4.isAvg_bulk hS
    (S03A2.areaS_fits (γ / 2) V) (S03A2.areaS_fits (γ / 2) U) hc.maps hc.cont hc.contL (fun s => rfl) (ChartAux.half_Q hγ)
    fun t₀ ht₀ => S03A4.locData_area (γ / 2) hψ H.test ht₀
  have hj := ChartAux.jac hψ hσ
  obtain ⟨M', h1, h2⟩ := ChartTwo.limit_chart hc hj (S03A4.meas_den' h) (S03A4.meas_den' _) hcmp (ChartAux.bands_iff.1 H.bands)
    (ChartAux.locFin H.fin) (ChartAux.has_avg H.fin) (ChartAux.has_avg hfV) H.lim
  exact ⟨M', ⟨hfV, h1, ChartAux.bands_iff.2 (ChartTwo.bands_chart hc hj (S03A4.meas_den' h) (S03A4.meas_den' _) hcmp
    (ChartAux.bands_iff.1 H.bands)), S03A4.locTest_chg γ hψ H.test⟩, h2⟩

/-- **All continuous additions at once.** The addition need only be continuous in `U`. -/
theorem ChaosGood.add {γ : ℝ} {U : Window} {h : Fld U} {ρ M : Measure ℂ} (H : ChaosGood γ h ρ M) {φ : ℂ → ℝ}
    (hφ : ContinuousOn φ (points U)) :
    ChaosGood γ (h + regular U φ) ρ (M.withDensity fun z => ENNReal.ofReal (Real.exp (γ / 2 * φ z))) := by
  have hF := S03A2.areaS_fits (γ / 2) U
  have hu := S03A2.area_u (γ := γ / 2) hφ
  refine ⟨H.fin, ?_, ?_, S03A2M.locTest_add hφ H.test⟩
  · refine S03A2.Vg.weyl U.isOpen (w := fun z => Real.exp (γ / 2 * φ z)) (ρ := ρ)
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hφ)) (fun z => (Real.exp_pos _).le) H.lim
      (ChartAux.locFin H.fin) fun K hK hKU ε hε => ?_
    filter_upwards [S03A2.two_pow_atTop.eventually ((S03A2.areaS (γ / 2)).den_add h hF hu hK hKU hε)] with j hj
    exact ⟨_, _, (S03A2.areaS (γ / 2)).meas_den h _, (S03A2.areaS (γ / 2)).meas_den _ _, (S03A2.areaS (γ / 2)).den_nonneg h _,
      (S03A2.areaS (γ / 2)).den_nonneg _ _, ChartAux.den_eq γ h ρ hK.measurableSet j, ChartAux.den_eq γ _ ρ hK.measurableSet j,
      ae_of_all _ hj⟩
  · refine ChartAux.bands_self fun K hK hKU => ?_
    have := ChartAux.fin_restrict H.fin hK hKU
    exact (ChartAux.bd_iff_bands γ _ _).1 (((ChartAux.bd_iff_bands γ h _).2 (ChartAux.bands_restrict H.bands K)).add hF hu)

/-- **The chaos is local.** On a smaller window it is the restriction. -/
theorem ChaosGood.restrict {γ : ℝ} {U W : Window} (hW : W ≤ U) {h : Fld U} {ρ M : Measure ℂ} (H : ChaosGood γ h ρ M) :
    ChaosGood γ (restrictField W h) ρ (M.restrict (points W)) := by
  have hF := S03A2.areaS_fits (γ / 2) W
  refine ⟨fun K hK hKW => H.fin K hK (hKW.trans hW), ?_, ?_, ChartAux.locTest_rest hW H.test⟩
  · refine (S03A2.Vg.restrict H.lim W.isOpen hW).congr fun K hK hKW => ?_
    obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 (hF.2 K hK hKW)
    filter_upwards [(tendsto_natCast_atTop_atTop.comp S03A2.two_pow_atTop).eventually_ge_atTop s₀] with j hj
    rw [ChartAux.den_eq γ h ρ hK.measurableSet j, ChartAux.den_eq γ _ ρ hK.measurableSet j]
    refine withDensity_congr_ae ((ae_restrict_iff' hK.measurableSet).2 (ae_of_all _ fun t ht => ?_))
    exact congrArg ENNReal.ofReal ((S03A2.areaS (γ / 2)).den_window hW h fun s hs => hs₀ s (hj.trans hs) t ht).symm
  · refine ChartAux.bands_self fun K hK hKW => ?_
    have := ChartAux.fin_restrict H.fin hK (hKW.trans hW)
    exact (ChartAux.bd_iff_bands γ _ _).1 (((ChartAux.bd_iff_bands γ h _).2 (ChartAux.bands_restrict H.bands K)).window hW hF hW)

/-! ## The bands of the free field over an independent base -/

namespace ChartAux

open MoT.S03A2 MoT.S03A1B MoT.S03A5 Chaos

theorem ends_mono {M N n : ℝ} (h : M ≤ N) : ends M n ⊆ ends N n :=
  union_subset_union (Icc_subset_Icc (by linarith) (by linarith)) (Icc_subset_Icc (by linarith) (by linarith))

/-- Compact sets which exhaust the half-plane. -/
def exh (n : ℕ) : Set ℂ := {z | ((n : ℝ) + 1)⁻¹ ≤ z.im} ∩ Metric.closedBall 0 n

theorem exh_compact (n : ℕ) : IsCompact (exh n) :=
  (isCompact_closedBall _ _).inter_left (isClosed_le continuous_const Complex.continuous_im)

theorem exh_sub (n : ℕ) : exh n ⊆ IGBlueprint.H := fun z hz =>
  show 0 < z.im from lt_of_lt_of_le (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹) hz.1

theorem exh_cover {K : Set ℂ} (hK : IsCompact K) (hKH : K ⊆ IGBlueprint.H) : ∃ n, K ⊆ exh n := by
  have h0 : ∀ z ∈ K, 0 < z.im := fun z hz => hKH hz
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (f := fun z => (z.im)⁻¹)
    (Complex.continuous_im.continuousOn.inv₀ fun z hz => (h0 z hz).ne')
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  obtain ⟨n, hn⟩ := exists_nat_ge (max C R)
  refine ⟨n, fun z hz => ⟨?_, mem_closedBall_zero_iff.2 ((hR z hz).trans ((le_max_right _ _).trans hn))⟩⟩
  have h1 : (z.im)⁻¹ ≤ (n : ℝ) + 1 := by
    have := (le_abs_self _).trans (hC z hz)
    linarith [(le_max_left C R).trans hn]
  exact inv_le_of_inv_le₀ (h0 z hz) h1

/-- **The end bands vanish** almost surely on a compact set where the base is finite. -/
theorem bands_ae (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (μA : Measure Curve) [IsProbabilityMeasure μA] (ρ : Curve → Measure ℂ)
    (hρ : Measurable ρ) (K : Set ℂ) (hK : IsCompact K) (L : ℝ) :
    ∀ᵐ q ∂μA.prod planeGFF, ρ q.1 K < ⊤ → Tendsto (fun j : ℕ => ((2 : ℝ≥0∞) ^ j)⁻¹ *
      ∫⁻ s in ends L (2 ^ j), ∫⁻ z in K, ENNReal.ofReal (D γ s z q.2) ∂ρ q.1) atTop (𝓝 0) := by
  obtain ⟨Y, m, s₀, C, H⟩ := Chaos.rep γ hγ K hK
  have mm : Measurable fun a => ρ a K := (Measure.measurable_coe hK.measurableSet).comp hρ
  let nk : Curve → Measure ℂ := fun a => (ρ a K + 1)⁻¹ • (ρ a).restrict K
  have mk : Measurable nk := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [nk, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hs]
    exact ((mm.add measurable_const).inv).mul ((Measure.measurable_coe (hs.inter hK.measurableSet)).comp hρ)
  have nk1 : ∀ a, nk a univ ≤ 1 := fun a => by
    show ((ρ a K + 1)⁻¹ • (ρ a).restrict K) univ ≤ 1
    rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul, mul_comm, ← div_eq_mul_inv]
    exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact le_self_add)
  have nkf : ∀ a, IsFiniteMeasure (nk a) := fun a => ⟨(nk1 a).trans_lt ENNReal.one_lt_top⟩
  let κ : Kernel ((Curve × Fld ⊤) × ℝ) ℂ := ⟨fun q => nk q.1.1, mk.comp (measurable_fst.comp measurable_fst)⟩
  have : IsFiniteKernel κ := ⟨⟨1, ENNReal.one_lt_top, fun q => nk1 q.1.1⟩⟩
  let f : Fld ⊤ → ℝ × ℂ → ℝ≥0∞ := fun h p => ENNReal.ofReal (m p) * wk Y planeGFF p h
  have mf : Measurable fun q : Fld ⊤ × (ℝ × ℂ) => f q.1 q.2 :=
    (ENNReal.measurable_ofReal.comp (H.meas.comp measurable_snd)).mul H.lf.meas_wk
  have Ef : ∀ p, ∫⁻ h, f h p ∂planeGFF ≤ ENNReal.ofReal C := fun p => by
    have hw : Measurable fun h => wk Y planeGFF p h := H.lf.meas_wk.comp (measurable_id.prodMk measurable_const)
    show ∫⁻ h, ENNReal.ofReal (m p) * wk Y planeGFF p h ∂planeGFF ≤ _
    rw [lintegral_const_mul _ hw, lintegral_wk H.lf.gauss H.lf.cent, mul_one]
    exact ENNReal.ofReal_le_ofReal (H.bd p).2
  let Ψ : ℕ → Curve × Fld ⊤ → ℝ≥0∞ := fun j q => ((2 : ℝ≥0∞) ^ j)⁻¹ * ∫⁻ s in ends L (2 ^ j), ∫⁻ z, f q.2 (s, z) ∂nk q.1
  have mΨ : ∀ j, Measurable (Ψ j) := fun j => by
    refine Measurable.const_mul ?_ _
    refine Measurable.lintegral_prod_right' (ν := volume.restrict (ends L (2 ^ j)))
      (f := fun r : (Curve × Fld ⊤) × ℝ => ∫⁻ z, f r.1.2 (r.2, z) ∂nk r.1.1) ?_
    refine Measurable.lintegral_kernel_prod_right (κ := κ)
      (f := fun (r : (Curve × Fld ⊤) × ℝ) z => f r.1.2 (r.2, z)) ?_
    exact mf.comp ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have vol : ∀ j : ℕ, volume (ends L (2 ^ j)) ≤ ENNReal.ofReal (4 * |L|) := fun j => by
    refine (measure_union_le _ _).trans ?_
    rw [Real.volume_Icc, Real.volume_Icc, show 4 * |L| = 2 * |L| + 2 * |L| by ring, ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add (ENNReal.ofReal_le_ofReal (by linarith [le_abs_self L])) (ENNReal.ofReal_le_ofReal (by linarith [le_abs_self L]))
  have EΨ : ∀ j, ∫⁻ q, Ψ j q ∂μA.prod planeGFF ≤ ((2 : ℝ≥0∞) ^ j)⁻¹ * (ENNReal.ofReal C * ENNReal.ofReal (4 * |L|)) := fun j => by
    rw [lintegral_prod _ (mΨ j).aemeasurable]
    have h1 : ∀ a, ∫⁻ h, Ψ j (a, h) ∂planeGFF ≤ ((2 : ℝ≥0∞) ^ j)⁻¹ * (ENNReal.ofReal C * ENNReal.ofReal (4 * |L|)) := fun a => by
      have := nkf a
      have m1 : Measurable fun r : Fld ⊤ × ℝ => ∫⁻ z, f r.1 (r.2, z) ∂nk a :=
        Measurable.lintegral_prod_right' (f := fun r : (Fld ⊤ × ℝ) × ℂ => f r.1.1 (r.1.2, r.2))
          (mf.comp ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
      show ∫⁻ h, (((2 : ℝ≥0∞) ^ j)⁻¹ * ∫⁻ s in ends L (2 ^ j), (∫⁻ z, f h (s, z) ∂nk a)) ∂planeGFF ≤ _
      rw [lintegral_const_mul' _ _ (by simp)]
      refine mul_le_mul_right ?_ _
      rw [lintegral_lintegral_swap (f := fun h s => ∫⁻ z, f h (s, z) ∂nk a) m1.aemeasurable]
      calc ∫⁻ s in ends L (2 ^ j), ∫⁻ h, ∫⁻ z, f h (s, z) ∂nk a ∂planeGFF
          ≤ ∫⁻ _ in ends L (2 ^ j), ENNReal.ofReal C := lintegral_mono fun s => by
            have m2 : Measurable fun r : Fld ⊤ × ℂ => f r.1 (s, r.2) :=
              mf.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
            show ∫⁻ h, ∫⁻ z, f h (s, z) ∂nk a ∂planeGFF ≤ ENNReal.ofReal C
            rw [lintegral_lintegral_swap (f := fun h z => f h (s, z)) m2.aemeasurable]
            refine (lintegral_mono fun z => Ef (s, z)).trans ?_
            rw [lintegral_const]
            exact (mul_le_mul_right (nk1 a) _).trans (mul_one _).le
        _ ≤ _ := by
            rw [setLIntegral_const]
            exact mul_le_mul_right (vol j) _
    refine (lintegral_mono h1).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
  have hsum : ∫⁻ q, ∑' j, Ψ j q ∂μA.prod planeGFF ≠ ⊤ := by
    rw [lintegral_tsum fun j => (mΨ j).aemeasurable]
    refine ((ENNReal.tsum_le_tsum EΨ).trans_lt ?_).ne
    rw [ENNReal.tsum_mul_right]
    refine ENNReal.mul_lt_top ?_ (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
    simp only [ENNReal.inv_pow]
    rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.ofNat_lt_top
  filter_upwards [ae_lt_top (Measurable.tsum mΨ) hsum] with q hq hfin
  have h0 : ρ q.1 K + 1 ≠ 0 := by simp
  have htop : ρ q.1 K + 1 ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hfin.ne, ENNReal.one_ne_top⟩
  have h1 := ENNReal.Tendsto.const_mul (a := ρ q.1 K + 1) (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hq.ne) (Or.inr htop)
  rw [mul_zero] at h1
  refine h1.congr' ?_
  filter_upwards [ends_large L s₀] with j hj
  show (ρ q.1 K + 1) * (((2 : ℝ≥0∞) ^ j)⁻¹ * ∫⁻ s in ends L (2 ^ j), ∫⁻ z, f q.2 (s, z) ∂nk q.1) = _
  rw [mul_left_comm, ← lintegral_const_mul' _ _ htop]
  congr 1
  refine setLIntegral_congr_fun (measurable_ends _ _) fun s hs => ?_
  show (ρ q.1 K + 1) * ∫⁻ z, f q.2 (s, z) ∂((ρ q.1 K + 1)⁻¹ • (ρ q.1).restrict K) = _
  rw [lintegral_smul_measure, smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel h0 htop, one_mul]
  exact setLIntegral_congr_fun hK.measurableSet fun z hz => (H.eq s (hj s hs) z hz q.2).symm

end ChartAux

/-- **Almost every field is good** (limit, vanishing bands and test estimate), under the hypotheses of `n23_5_chaos`: the free
field of the plane, read in `ℍ`, over an independent random base of finite `p`-energy, `p > γ²/4`. With `ChaosGood.add`,
`ChaosGood.restrict` and `chaos_chart` this is one event for all continuous additions, all smaller windows and all charts, also
random ones. -/
theorem chaos_bands (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (g : Ω → PlaneField) (A : Ω → Curve) (ρ : Curve → Measure ℂ) (hρ : Measurable ρ)
    (hg : HasLawOn P g planeGFF) (hA : HasLawOn P A (adjLaw (γ ^ 2) 0 0)) (hi : IndepFun g A P)
    (he : ∀ᵐ a ∂adjLaw (γ ^ 2) 0 0, ∃ p : ℝ, γ ^ 2 / 4 < p ∧ HasFiniteEnergy (ρ a) p) :
    ∀ᵐ x ∂P, ∃ M : Measure ℂ, ChaosGood γ (restrictField hWin (g x)) (ρ (A x)) M := by
  have hμA : IsProbabilityMeasure (adjLaw (γ ^ 2) 0 0) := hA.2 ▸ (Measure.isProbabilityMeasure_map_iff hA.1).2 inferInstance
  have hlaw : P.map (fun x => (A x, g x)) = (adjLaw (γ ^ 2) 0 0).prod planeGFF := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hA.1 hg.1).1 hi.symm, hA.2, hg.2]
  have hpair : AEMeasurable (fun x => (A x, g x)) P := hA.1.prodMk hg.1
  have hB : ∀ᵐ x ∂P, ∀ n N : ℕ, ρ (A x) (ChartAux.exh n) < ⊤ → Tendsto (fun j : ℕ => ((2 : ℝ≥0∞) ^ j)⁻¹ *
      ∫⁻ s in S03A1B.ends N (2 ^ j), ∫⁻ z in ChartAux.exh n, ENNReal.ofReal (Chaos.D γ s z (g x)) ∂ρ (A x)) atTop (𝓝 0) := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun N => ?_
    have h1 := ChartAux.bands_ae γ hγ (adjLaw (γ ^ 2) 0 0) ρ hρ (ChartAux.exh n) (ChartAux.exh_compact n) N
    rw [← hlaw] at h1
    exact ae_of_ae_map hpair h1
  have hT : ∀ᵐ x ∂P, Sk03.LocTest (g x) := by
    have h1 : ∀ᵐ h ∂planeGFF, Sk03.LocTest h := S03A2M.locTest_ae
      ((S03S2.fields (γ := 1) ⟨one_pos, one_lt_two⟩).1 ⊤ S03F1.kerC S03F1.circ .plane S03F1.circ_pin.1)
    rw [← hg.2] at h1
    exact ae_of_ae_map hg.1 h1
  have heP : ∀ᵐ x ∂P, ∃ p : ℝ, γ ^ 2 / 4 < p ∧ HasFiniteEnergy (ρ (A x)) p := by
    rw [← hA.2] at he
    exact ae_of_ae_map hA.1 he
  filter_upwards [Piece.n23_5_chaos γ hγ Ω P g A ρ hρ hg hA hi he, hB, hT, heP] with x ⟨M, hM⟩ hb ht ⟨p, hp, hfe⟩
  have hfin : ∀ K, IsCompact K → K ⊆ points hWin → ρ (A x) K < ⊤ := fun K hK hKH =>
    Chaos.fin_of_energy _ p (lt_of_le_of_lt (by positivity) hp) hfe K hK hKH
  refine ⟨M, hfin, ?_, ?_, ChartAux.locTest_rest (U := ⊤) (W := hWin) le_top ht⟩
  · have h1 := hM (fun _ => 0) continuous_const
    have e1 : regular ⊤ (fun _ : ℂ => (0 : ℝ)) = 0 := by
      ext φ
      rw [S03A2.reg_apply continuousOn_const]
      simp
    simp only [e1, add_zero, mul_zero, Real.exp_zero, ENNReal.ofReal_one, withDensity_const, one_smul] at h1
    rw [chaosSeq_eq] at h1
    exact h1
  · intro L K hK hKH
    obtain ⟨n, hn⟩ := ChartAux.exh_cover hK hKH
    obtain ⟨N, hN⟩ := exists_nat_ge L
    obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 ((S03A2.areaS_fits (γ / 2) hWin).2 K hK hKH)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hb n N (hfin _ (ChartAux.exh_compact n) (ChartAux.exh_sub n))) (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [S03A2.ends_large L s₀] with j hj
    refine mul_le_mul_right ?_ _
    refine (setLIntegral_mono' (S03A2.measurable_ends _ _) fun s hs => ?_).trans (lintegral_mono_set (ChartAux.ends_mono hN))
    refine (setLIntegral_mono' hK.measurableSet fun z hz => ?_).trans (lintegral_mono_set hn)
    have h1 := (S03A2.areaS (γ / 2)).D_window (V := hWin) (U := ⊤) le_top (g x) (hs₀ s (hj s hs) z hz)
    rw [S03A2.areaS_D, S03A2.areaS_D, Chaos.D_area] at h1
    rw [h1]

end MoT.N23
