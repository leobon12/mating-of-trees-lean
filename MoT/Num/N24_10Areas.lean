import MoT.Num.N24_10Scales
import MoT.S24ADDA
import MoT.Sk04JoinB
import MoT.Sk03JoinB

/-!
# 24.10: the areas of the tagged beads at all scales

`obs_ev`: for a test function `φ ≥ 0` which is `1` on an open set of the half-plane, the integral of `φ` against the area of the tagged bead in the chart of 24.6 is
between `κ R²` and `D R²`, up to a small event, for all `R ≥ 1`: for large `R` from the limit 24.6, for bounded `R` from one law.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint IGBlueprint.Lib
open scoped Real ENNReal NNReal BoundedContinuousFunction

namespace MoT.Num.N24_10

open MoT.Sfc MoT.Sk24 MoT.Sk24t
open MoT.S24N12 (dilTag measurable_dilTag dilTag_eq)

variable {Y : Type} [MeasurableSpace Y] {γ : ℝ} {Q : Measure Y} {X : Y → (HField × ℝ) × (Fin 1 → Curve)} {E : ℝ → Measure Y} {H : HField → ℝ}

/-- The integral of `φ` against the area, in the chart of 24.6. -/
def ob (γ : ℝ) (H : HField → ℝ) (φ : C(Sph, ℝ)) (k : HField) : ℝ := ∫ z, φ (pt (Real.exp (H k) * (z - Real.exp 1))) ∂qArea γ k

theorem ob_eq (φ : C(Sph, ℝ)) (R : ℝ) (k : HField) : (tagObs γ (fun _ => φ) H R k).1 0 = (R ^ 2)⁻¹ * ob γ H φ k := rfl

theorem measurable_ob (hγ : γ ∈ Ioo 0 2) (hH : Measurable H) (φ : C(Sph, ℝ)) : Measurable (ob γ H φ) := by
  have e : ob γ H φ = fun k => (tagObs γ (fun _ => φ) H 1 k).1 0 := by
    funext k
    rw [ob_eq]; simp
  rw [e]
  exact (measurable_pi_apply 0).comp (Sk24t.measurable_tagObs hγ (fun _ => φ) hH 1).fst

/-- Finite areas of full support. -/
def Full (γ : ℝ) (k : HField) : Prop := qArea γ k univ < ⊤ ∧ ∀ B ⊆ points hWin, IsOpen B → B.Nonempty → 0 < qArea γ k B

theorem ae_readings (hγ : γ ∈ Ioo 0 2) {c : ℝ} (hc : 0 < c) : ∀ᵐ k ∂beadMeasure γ c, AreaReadings γ k :=
  ((MoT.Sk03.lem3_1 hγ).1 hWin _ ((MoT.Sk03.text_fields hγ).2.2.2.2.2.2.1 c hc).1).mono fun _ hk => MoT.Sk04.areaReadings hk

theorem disk_full (hγ : γ ∈ Ioo (√2) 2) : ∀ᵐ k ∂diskField γ 2, Full γ k := by
  have hγ' : γ ∈ Ioo 0 2 := ⟨(Real.sqrt_nonneg _).trans_lt hγ.1, hγ.2⟩
  have h1 : ∀ᵐ k ∂diskField γ 2, AreaReadings γ k := ae_readings hγ' (dDr_pos hγ')
  filter_upwards [h1, (MoT.S24ADD.thm24_6_finite (show Zip.Range γ from hγ)).2] with k a b
  exact ⟨b, a.diffuse.2⟩

/-- The same for the tagged bead, tag at `e`. -/
theorem bead_full (hγ : γ ∈ Ioo (√2) 2) : ∀ᵐ x ∂tagBead γ, 0 < x.2 ∧ dilTag γ 1 x = atTag γ 1 x ∧ Full γ (atTag γ 1 x) := by
  have hγ' : γ ∈ Ioo 0 2 := ⟨(Real.sqrt_nonneg _).trans_lt hγ.1, hγ.2⟩
  have hR : Zip.Range γ := hγ
  have hac : tagBead γ ≪ markBead γ (cDr γ) :=
    Measure.AbsolutelyContinuous.trans Measure.smul_absolutelyContinuous (withDensity_absolutelyContinuous _ _)
  filter_upwards [hac.ae_le (MoT.S24N15B.ae_mark (ae_readings hγ' (MoT.S24N12.cDr_pos hR))), (MoT.S24ADD.thm24_6_finite hR).1] with x a b
  refine ⟨b.1, dilTag_eq 1 x.1 b.1, b.2.1, fun B hB hO hn => ?_⟩
  have hs : 0 < x.2 * Real.exp (-1) := mul_pos b.1 (Real.exp_pos _)
  have hs' : ((x.2 * Real.exp (-1) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  unfold atTag
  rw [a.chart hWin _ (conf_mul_half hs) B hB hO.measurableSet]
  refine a.diffuse.2 _ ((conf_mul_half hs).maps.mono_left hB).image_subset ?_ (hn.image _)
  exact (Homeomorph.mulLeft₀ _ hs').isOpenMap _ hO

/-- A test function which is `1` on an open set has a positive integral against an area of full support. -/
theorem int_pos {k : HField} (hk : Full γ k) {φ : C(Sph, ℝ)} (h0 : ∀ p, 0 ≤ φ p) {ψ : ℂ → ℂ} (hψ : Continuous ψ) {V : Set ℂ} (hV : IsOpen V)
    (hn : V.Nonempty) (hVH : V ⊆ points hWin) (h1 : ∀ z ∈ V, φ (pt (ψ z)) = 1) : 0 < ∫ z, φ (pt (ψ z)) ∂qArea γ k := by
  have hf : IsFiniteMeasure (qArea γ k) := ⟨hk.1⟩
  have hc : Continuous fun z => φ (pt (ψ z)) := φ.continuous.comp (OnePoint.continuous_coe.comp hψ)
  have hi : Integrable (fun z => φ (pt (ψ z))) (qArea γ k) :=
    Integrable.of_bound hc.aestronglyMeasurable ‖φ‖ (ae_of_all _ fun z => φ.norm_coe_le_norm _)
  have h2 : (qArea γ k).real V ≤ ∫ z, φ (pt (ψ z)) ∂qArea γ k := by
    rw [← integral_indicator_one hV.measurableSet]
    refine integral_mono ((integrable_const 1).indicator hV.measurableSet) hi fun z => ?_
    by_cases hz : z ∈ V
    · simp [hz, h1 z hz]
    · simpa [hz] using h0 _
  exact (ENNReal.toReal_pos (hk.2 V hVH hV hn).ne' (measure_ne_top _ _)).trans_le h2

/-- A continuous cutoff: `1` outside `(1/(n+1), n+2)`, `0` on `[2/(n+1), n+1]`. -/
def tr (n : ℕ) (y : ℝ) : ℝ := max 0 (min 1 (max (2 - (n + 1) * y) (y - (n + 1))))

theorem tr_mem (n : ℕ) (y : ℝ) : 0 ≤ tr n y ∧ tr n y ≤ 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem tr_one {n : ℕ} {y : ℝ} (h : ¬ (((n : ℝ) + 1)⁻¹ < y ∧ y ≤ n + 2)) : tr n y = 1 := by
  have h1 : 1 ≤ max (2 - ((n : ℝ) + 1) * y) (y - (n + 1)) := by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    by_cases h2 : ((n : ℝ) + 1)⁻¹ < y
    · exact le_max_of_le_right (by have := not_le.1 fun h3 => h ⟨h2, h3⟩; linarith)
    · have h3 := mul_le_mul_of_nonneg_left (not_lt.1 h2) hn.le
      rw [mul_inv_cancel₀ hn.ne'] at h3
      exact le_max_of_le_left (by linarith)
  unfold tr
  rw [min_eq_left h1, max_eq_right zero_le_one]

theorem tr_zero {y : ℝ} (hy : 0 < y) : Tendsto (fun n : ℕ => tr n y) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (max (2 / y) y)
  refine tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun n hn => ?_)
  have h1 : (N : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : 2 / y ≤ n + 1 := (le_max_left _ _).trans (hN.trans (by linarith))
  have h3 : y ≤ n + 1 := (le_max_right _ _).trans (hN.trans (by linarith))
  rw [div_le_iff₀ hy] at h2
  exact (max_eq_left ((min_le_right _ _).trans (max_le (by linarith) (by linarith)))).symm

/-- The cutoff `tr n` of the first observation, as a bounded continuous function. -/
def trB (n : ℕ) : Obs →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun o : Obs => tr n (o.1 0))
  (by unfold tr; fun_prop) 1 fun o => by rw [Real.norm_eq_abs, abs_of_nonneg (tr_mem _ _).1]; exact (tr_mem _ _).2

theorem finite_cond' {Z : Type} [MeasurableSpace Z] (μ : Measure Z) (A : Set Z) : IsFiniteMeasure (cond μ A) := ⟨(cond_le_one μ A).trans_lt ENNReal.one_lt_top⟩

/-- **The areas at all scales.** Up to an event of probability `ε`, the integral of `φ` against the area in the chart of 24.6 is between `κ R²` and `D R²`, for every `R ≥ 1`. -/
theorem obs_ev (S : Setup γ Q X E) (hγ : γ ∈ Ioo (√2) 2) (hH : DiskChart γ H) {φ : C(Sph, ℝ)} (h0 : ∀ p, 0 ≤ φ p) {V : Set ℂ} (hV : IsOpen V)
    (hn : V.Nonempty) (hVH : V ⊆ points hWin) (h1 : ∀ z ∈ V, φ (pt z) = 1) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ κ > 0, ∃ D : ℝ, ∀ R ≥ 1, E R {q | ¬ (κ * R ^ 2 < ob γ H φ (dilTag γ 1 (X q).1) ∧ ob γ H φ (dilTag γ 1 (X q).1) ≤ D * R ^ 2)} ≤ ε := by
  have hγ' : γ ∈ Ioo 0 2 := ⟨(Real.sqrt_nonneg _).trans_lt hγ.1, hγ.2⟩
  have hb := S.bead
  have hε2 := ENNReal.half_pos hε.ne'
  have mo : Measurable fun x : HField × ℝ => ob γ H φ (dilTag γ 1 x) := (measurable_ob hγ' hH.1 φ).comp (measurable_dilTag γ 1)
  have mW : ∀ a b : ℝ, MeasurableSet {x : HField × ℝ | ¬ (a < ob γ H φ (dilTag γ 1 x) ∧ ob γ H φ (dilTag γ 1 x) ≤ b)} := fun a b =>
    ((measurableSet_lt measurable_const mo).inter (measurableSet_le mo measurable_const)).compl
  -- the limit
  set μ := cond (diskField γ 2) {h | 1 < perimeter γ h} with hμ
  have hμf : IsFiniteMeasure μ := finite_cond' _ _
  have hpos : ∀ᵐ k ∂μ, 0 < (diskObs γ (fun _ => φ) k).1 0 := by
    refine cond_absolutelyContinuous.ae_le ((disk_full hγ).mono fun k hk => ?_)
    exact int_pos hk h0 continuous_id hV hn hVH h1
  have hlim : Tendsto (fun n : ℕ => ∫ k, trB n (diskObs γ (fun _ => φ) k) ∂μ) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := μ) (F := fun n k => trB n (diskObs γ (fun _ => φ) k)) (f := fun _ => 0) (fun _ => 1)
      (fun n => ((trB n).continuous.measurable.comp (Sk24t.measurable_diskObs hγ' _)).aestronglyMeasurable) (integrable_const 1)
      (fun n => ae_of_all _ fun k => by
        show ‖tr n _‖ ≤ 1
        rw [Real.norm_eq_abs, abs_of_nonneg (tr_mem _ _).1]; exact (tr_mem _ _).2)
      (hpos.mono fun k hk => tr_zero hk)
    simpa using this
  obtain ⟨e, he0, he⟩ : ∃ e : ℝ, 0 < e ∧ ENNReal.ofReal e ≤ ε / 2 := by
    obtain ⟨e, he, he'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε2
    exact ⟨e, by exact_mod_cast he, by rw [ENNReal.ofReal_coe_nnreal]; exact he'.le⟩
  obtain ⟨n, hn1⟩ := (hlim.eventually (gt_mem_nhds he0)).exists
  obtain ⟨R₀, hR₀, hhigh⟩ := S.high (ε / 2) hε2
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.1 (((hH.2 fun _ => φ).2 (trB n)).eventually (gt_mem_nhds hn1))
  set R₂ := max (max R₀ R₁) 1 with hR₂
  have hR₂1 : 1 ≤ R₂ := le_max_right _ _
  -- the bounded scales
  obtain ⟨C, hC, hlow⟩ := S.low R₂
  obtain ⟨c0, c1⟩ := small_div hC hε
  have hj : ∃ j : ℕ, tagBead γ {x | ¬ (((j : ℝ) + 1)⁻¹ < ob γ H φ (dilTag γ 1 x) ∧ ob γ H φ (dilTag γ 1 x) ≤ j + 1)} ≤ ε / (C + 1) := by
    set B : ℕ → Set (HField × ℝ) := fun j => {x | ¬ (((j : ℝ) + 1)⁻¹ < ob γ H φ (dilTag γ 1 x) ∧ ob γ H φ (dilTag γ 1 x) ≤ j + 1)} with hB
    have hanti : Antitone B := fun i j hij x hx hx' => by
      have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
      exact hx ⟨lt_of_le_of_lt (by gcongr) hx'.1, hx'.2.trans (by linarith)⟩
    have h2 := tendsto_measure_iInter_atTop (μ := tagBead γ) (fun j => (mW _ _).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
    have h3 : tagBead γ (⋂ j, B j) = 0 := by
      refine measure_mono_null (fun x hx => ?_) (ae_iff.1 (bead_full hγ))
      rintro ⟨a, b, c⟩
      have h4 : 0 < ob γ H φ (dilTag γ 1 x) := by
        rw [b]
        have hE : ((Real.exp (H (atTag γ 1 x)) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
        have hEp := Real.exp_pos (H (atTag γ 1 x))
        have hψ : Continuous fun z : ℂ => ((Real.exp (H (atTag γ 1 x)) : ℝ) : ℂ) * (z - ((Real.exp 1 : ℝ) : ℂ)) := by fun_prop
        refine int_pos c h0 (ψ := fun z => ((Real.exp (H (atTag γ 1 x)) : ℝ) : ℂ) * (z - ((Real.exp 1 : ℝ) : ℂ))) hψ (hV.preimage hψ) ?_ ?_ fun z hz => h1 _ hz
        · obtain ⟨v, hv⟩ := hn
          refine ⟨v / ((Real.exp (H (atTag γ 1 x)) : ℝ) : ℂ) + ((Real.exp 1 : ℝ) : ℂ), ?_⟩
          show _ * (_ - _) ∈ V
          rw [add_sub_cancel_right, mul_div_cancel₀ _ hE]; exact hv
        · intro z hz
          have h5 : 0 < (((Real.exp (H (atTag γ 1 x)) : ℝ) : ℂ) * (z - ((Real.exp 1 : ℝ) : ℂ))).im := hVH hz
          rw [Complex.im_ofReal_mul, Complex.sub_im, Complex.ofReal_im, sub_zero] at h5
          exact (mul_pos_iff_of_pos_left hEp).1 h5
      obtain ⟨j, hj⟩ := exists_nat_ge (max (ob γ H φ (dilTag γ 1 x))⁻¹ (ob γ H φ (dilTag γ 1 x)))
      refine mem_iInter.1 hx j ⟨?_, ((le_max_right _ _).trans hj).trans (by linarith)⟩
      rw [inv_lt_comm₀ (by positivity) h4]
      exact ((le_max_left _ _).trans hj).trans_lt (by linarith)
    rw [h3] at h2
    exact ((h2.eventually (gt_mem_nhds c0)).exists).imp fun j hj => hj.le
  obtain ⟨j, hj⟩ := hj
  refine ⟨min ((n : ℝ) + 1)⁻¹ (((j : ℝ) + 1)⁻¹ / R₂ ^ 2), lt_min (by positivity) (by positivity), max (n + 2) (j + 1), fun R hR => ?_⟩
  have hR0 : 0 < R := one_pos.trans_le hR
  have hRsq : 1 ≤ R ^ 2 := one_le_pow₀ hR
  rcases le_total R R₂ with h | h
  · refine (hlow R h _).trans ((mul_le_mul' le_rfl ?_).trans c1)
    refine le_trans ?_ hj
    have h2 : tagBead γ {x | ¬ (((j : ℝ) + 1)⁻¹ < ob γ H φ (dilTag γ 1 x) ∧ ob γ H φ (dilTag γ 1 x) ≤ j + 1)} =
        Q (X ⁻¹' ({x | ¬ (((j : ℝ) + 1)⁻¹ < ob γ H φ (dilTag γ 1 x) ∧ ob γ H φ (dilTag γ 1 x) ≤ j + 1)} ×ˢ univ)) := by
      rw [← Measure.map_apply_of_aemeasurable S.meas ((mW _ _).prod MeasurableSet.univ), S.law, Measure.prod_prod, measure_univ, mul_one]
    rw [h2]
    refine measure_mono fun q hq => ⟨fun hq' => hq ⟨lt_of_le_of_lt ?_ hq'.1, hq'.2.trans ?_⟩, mem_univ _⟩
    · calc _ ≤ ((j : ℝ) + 1)⁻¹ / R₂ ^ 2 * R₂ ^ 2 := mul_le_mul (min_le_right _ _) (pow_le_pow_left₀ hR0.le h 2) (by positivity) (by positivity)
        _ = _ := div_mul_cancel₀ _ (by positivity)
    · exact (le_max_right _ _).trans (le_mul_of_one_le_right (le_trans (by positivity) (le_max_right _ _)) hRsq)
  · set W : Set (HField × ℝ) := {x | ¬ (((n : ℝ) + 1)⁻¹ * R ^ 2 < ob γ H φ (dilTag γ 1 x) ∧ ob γ H φ (dilTag γ 1 x) ≤ (n + 2) * R ^ 2)} with hW
    have h2 := hhigh R (((le_max_left _ _).trans (le_max_left _ _)).trans h) (W ×ˢ univ) ((mW _ _).prod MeasurableSet.univ)
    have h3 := hR₁ R (((le_max_right _ _).trans (le_max_left _ _)).trans h)
    rw [Measure.prod_prod, measure_univ, mul_one] at h2
    have h4 : cond (tagBead γ) (longBead γ R) W ≤ ENNReal.ofReal e := by
      refine le_trans ?_ (ENNReal.ofReal_le_ofReal h3.le)
      have hfc : IsFiniteMeasure (cond (tagBead γ) (longBead γ R)) := finite_cond' _ _
      have hnn : ∀ x, 0 ≤ trB n (tagObs γ (fun _ => φ) H R (atTag γ 1 x)) := fun x => (tr_mem _ _).1
      have mT : AEMeasurable (fun x => trB n (tagObs γ (fun _ => φ) H R (atTag γ 1 x))) (cond (tagBead γ) (longBead γ R)) :=
        ((trB n).continuous.measurable.comp_aemeasurable ((hH.2 fun _ => φ).1 R)).mono_ac cond_absolutelyContinuous
      rw [ofReal_integral_eq_lintegral_ofReal (Integrable.of_bound mT.aestronglyMeasurable 1 (ae_of_all _ fun x => (trB n).norm_coe_le_norm _ |>.trans
        (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ zero_le_one _))) (ae_of_all _ hnn), ← lintegral_indicator_one (mW _ _)]
      refine lintegral_mono_ae ?_
      filter_upwards [cond_absolutelyContinuous.ae_le (bead_full hγ)] with x hx
      by_cases hxW : x ∈ W
      · rw [indicator_of_mem hxW]
        have h5 : trB n (tagObs γ (fun _ => φ) H R (atTag γ 1 x)) = 1 := by
          refine tr_one fun h6 => hxW ?_
          rw [ob_eq, ← hx.2.1, inv_mul_eq_div, lt_div_iff₀ (by positivity), div_le_iff₀ (by positivity)] at h6
          exact h6
        rw [h5]; simp
      · rw [indicator_of_notMem hxW]; exact zero_le
    refine (measure_mono fun q hq => ?_).trans (h2.trans ((add_le_add (h4.trans he) le_rfl).trans (ENNReal.add_halves ε).le))
    refine ⟨fun hq' => hq ⟨lt_of_le_of_lt ?_ hq'.1, hq'.2.trans ?_⟩, mem_univ _⟩
    · exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
    · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

end MoT.Num.N24_10
