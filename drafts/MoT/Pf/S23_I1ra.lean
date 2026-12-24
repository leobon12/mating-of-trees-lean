import MoT.Pf.S23_I1rw
import MoT.Pf.S17_N4
import MoT.Pf.S17_N17_3
import MoT.Anc_4_text
import IGBlueprint.Lib.N4_6FieldRandom
import IGBlueprint.Lib.N27_1TotalField
import IGBlueprint.Lib.AeFactor

/-! # 23.I1: the area of the cone field on the whole plane follows all charts

The rooting identity of N17.4 gives the rule of the area for `G - γ log|·|`, `G` the pinned plane field: the fields which break
the rule are not seen by the area of the pinned field, so not by the model field turned at a point. The cone field, seen from its
last zero, is `G - γ log|·| + F` with `F` continuous. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
open IGBlueprint MoT MoT.Sec23 MoT.Sfc MoT.Anc
open LQGMetric

namespace MoT.Pf.S23_I1r
open MoT.Pf.S17_N4 MoT.S17 MoT.Pf.S17_N17_3b MoT.Pf.S17_N17_3

/-! ## The rule of the area under changes of the field -/

lemma reg_zero : regular (⊤ : Window) (fun _ => (0 : ℝ)) = 0 := by
  refine IGBlueprint.Lib.N25_2.fld_ext fun φ => ?_
  rw [regular_apply (locInt_const 0)]
  simp

lemma rule_add {γ : ℝ} {h : Fld (⊤ : Window)} (H : AreaRule γ ⊤ h) {u : ℂ → ℝ} (hu : Continuous u) :
    AreaRule γ ⊤ (h + regular ⊤ u) := by
  intro v hv V ψ hψ
  have hv' : Continuous v := continuousOn_univ.1 hv
  have e : h + regular ⊤ u + regular ⊤ v = h + regular ⊤ (fun w => u w + v w) := by
    rw [regular_add (f := u) (g := v) hu.locallyIntegrable hv'.locallyIntegrable, add_assoc]
  rw [e]
  obtain ⟨h1, h2, h3⟩ := H (fun w => u w + v w) (hu.add hv').continuousOn V ψ hψ
  refine ⟨h1, h2, fun B hB hBm => ?_⟩
  rw [h3 B hB hBm, qArea_add H hu]
  have hm : MeasurableSet (ψ '' B) :=
    hBm.image_of_continuousOn_injOn (hψ.diff.continuousOn.mono hB) (hψ.inj.mono hB)
  have hmu : Measurable fun z => ENNReal.ofReal (Real.exp (γ * u z)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (hu.measurable.const_mul _))
  have hmv : Measurable fun z => ENNReal.ofReal (Real.exp (γ * v z)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (hv'.measurable.const_mul _))
  rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hmu hmv hm]
  refine lintegral_congr fun z => ?_
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, mul_add]

/-- Two pull-backs through the same chart read the field through the same test function. -/
lemma pairing {U V : Window} {f : ℂ → ℂ} {b c : ℂ → ℝ} (hd : DifferentiableOn ℂ f (points V))
    (hi : InjOn f (points V)) (hm : MapsTo f (points V) (points U)) (hb : ContinuousOn b (points V))
    (hc : ContinuousOn c (points V)) (φ : Test V) :
    ∃ ψ : Test U, (∀ h : Fld U, pullAdd V f b h φ = h ψ + ∫ z, b z * φ z) ∧
      (∀ h : Fld U, pullAdd V f c h φ = h ψ + ∫ z, c z * φ z) ∧
      ∀ g : ℂ → ℝ, ∫ z, g z * ψ z = ∫ z, g (f z) * φ z := by
  obtain ⟨P, hPs, hPe, hPi, hPj⟩ := IGBlueprint.Lib.N4_6FieldCompose.pullAdd_rule hd hi hm hb
  obtain ⟨Q', hQs, hQe, -, hQj⟩ := IGBlueprint.Lib.N4_6FieldCompose.pullAdd_rule hd hi hm hc
  have hPQ : P φ = Q' φ := by
    ext y
    by_cases hy : y ∈ f '' points V
    · obtain ⟨z, hz, rfl⟩ := hy
      have hn : ‖deriv f z‖ ^ 2 ≠ 0 :=
        pow_ne_zero _ (norm_ne_zero_iff.2 (QuantumZipper.CA.deriv_ne_zero_of_injOn V.isOpen hd hi hz))
      exact mul_right_cancel₀ hn ((hPj φ z hz).trans (hQj φ z hz).symm)
    · rw [image_eq_zero_of_notMem_tsupport (fun h' => hy (hPs φ h')),
        image_eq_zero_of_notMem_tsupport (fun h' => hy (hQs φ h'))]
  refine ⟨P φ, fun h => hPe h φ, fun h => ?_, fun g => hPi g φ⟩
  rw [hPQ]; exact hQe h φ

lemma int_test {g : ℂ → ℝ} (hg : Continuous g) (φ : Test (⊤ : Window)) :
    Integrable fun z => g z * φ z := int_mul_test hg.locallyIntegrable φ

/-- **The rule of the area goes through a change of chart of the whole plane.** -/
lemma rule_chart {γ : ℝ} {h : Fld (⊤ : Window)} (H : AreaRule γ ⊤ h) {τ σ : ℂ → ℂ} (hτ : Conf τ ⊤ ⊤)
    (hσ : Continuous σ) (hστ : ∀ z, σ (τ z) = z) (hτσ : ∀ z, τ (σ z) = z) :
    AreaRule γ ⊤ (chg γ ⊤ τ h) := by
  have hcorr : Continuous (corr γ τ) := continuousOn_univ.1 (hτ.corr_cont γ)
  have key : ∀ u : ℂ → ℝ, Continuous u →
      chg γ ⊤ τ h + regular ⊤ u = chg γ ⊤ τ (h + regular ⊤ (fun w => u (σ w))) := by
    intro u hu
    refine IGBlueprint.Lib.N25_2.fld_ext fun φ => ?_
    obtain ⟨ψ, h1, -, h3⟩ := pairing (U := ⊤) (V := ⊤) hτ.diff hτ.inj hτ.maps hcorr.continuousOn
      hcorr.continuousOn φ
    show chg γ ⊤ τ h φ + regular ⊤ u φ = _
    unfold chg
    rw [h1, h1, regular_apply hu.locallyIntegrable]
    show _ = h ψ + regular ⊤ (fun w => u (σ w)) ψ + _
    rw [regular_apply (g := fun w => u (σ w)) (hu.comp hσ).locallyIntegrable, h3]
    simp only [hστ]
    ring
  have hmass : ∀ B : Set ℂ, MeasurableSet B → qArea γ (chg γ ⊤ τ h) B = qArea γ h (τ '' B) := by
    intro B hB
    have := (H (fun _ => 0) continuousOn_const ⊤ τ hτ).2.2 B (fun _ _ => mem_univ _) hB
    rw [reg_zero, add_zero] at this
    rw [this]
    simp
  have himg : ∀ S : Set ℂ, τ '' S = σ ⁻¹' S := fun S =>
    congrFun (image_eq_preimage_of_inverse (f := τ) (g := σ) hστ hτσ) S
  have hmap : qArea γ (chg γ ⊤ τ h) = (qArea γ h).map σ := by
    refine Measure.ext fun B hB => ?_
    rw [hmass B hB, Measure.map_apply hσ.measurable hB, himg]
  intro u hu V ψ hψ
  have hu' : Continuous u := continuousOn_univ.1 hu
  have hψτ : Conf (τ ∘ ψ) V ⊤ :=
    ⟨hτ.diff.comp hψ.diff hψ.maps, hτ.inj.comp hψ.inj hψ.maps, fun _ _ => mem_univ _⟩
  rw [key u hu', chg_comp γ hτ hψ]
  obtain ⟨h1, h2, h3⟩ := H (fun w => u (σ w)) (hu'.comp hσ).continuousOn V (τ ∘ ψ) hψτ
  refine ⟨h1, h2, fun B hB hBm => ?_⟩
  have hm : MeasurableSet (ψ '' B) :=
    hBm.image_of_continuousOn_injOn (hψ.diff.continuousOn.mono hB) (hψ.inj.mono hB)
  have hmu : Measurable fun z => ENNReal.ofReal (Real.exp (γ * u z)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (hu'.measurable.const_mul _))
  rw [h3 B hB hBm, hmap, setLIntegral_map hm hmu hσ.measurable, image_comp, himg]

/-! ## The model field, by rooting -/

/-- A normalised bump as a test function. -/
def bumpT (z : ℂ) (n : ℕ) : Test (⊤ : Window) :=
  let c : ContDiffBump z := ⟨1 / (2 * (n + 1)), 1 / (n + 1), by positivity, by
    have : (0 : ℝ) < n + 1 := by positivity
    exact one_div_lt_one_div_of_lt this (by linarith)⟩
  ⟨c.normed volume, c.contDiff_normed, c.hasCompactSupport_normed, subset_univ _⟩

lemma int_bumpT (z : ℂ) (n : ℕ) : ∫ w, bumpT z n w = 1 := ContDiffBump.integral_normed _

lemma tendsto_bumpT {g : ℂ → ℝ} (hg : Continuous g) (z : ℂ) :
    Tendsto (fun n => ∫ w, g w * bumpT z n w) atTop (𝓝 (g z)) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hgδ⟩ := Metric.continuous_iff.1 hg z (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  refine ⟨N, fun n hn => ?_⟩
  have hb0 : ∀ w, 0 ≤ bumpT z n w := fun w => ContDiffBump.nonneg_normed _ _
  have hbi : Integrable (fun w => bumpT z n w) :=
    (bumpT z n).continuous.integrable_of_hasCompactSupport (bumpT z n).hasCompactSupport
  have hgi : Integrable fun w => g w * bumpT z n w := int_test hg _
  have e : (∫ w, g w * bumpT z n w) - g z = ∫ w, (g w - g z) * bumpT z n w := by
    have : (fun w => (g w - g z) * bumpT z n w) =
        fun w => g w * bumpT z n w - g z * bumpT z n w := by funext w; ring
    rw [this, integral_sub hgi (hbi.const_mul _), integral_const_mul, int_bumpT, mul_one]
  have hle : ‖∫ w, (g w - g z) * bumpT z n w‖ ≤ ∫ w, ε / 2 * bumpT z n w := by
    refine norm_integral_le_of_norm_le (hbi.const_mul _) (ae_of_all _ fun w => ?_)
    rw [norm_mul, Real.norm_of_nonneg (hb0 w)]
    by_cases hw : bumpT z n w = 0
    · simp [hw]
    refine mul_le_mul_of_nonneg_right ?_ (hb0 w)
    have hsup : w ∈ Metric.ball z (1 / (n + 1)) := by
      have h1 : w ∈ Function.support (fun x => bumpT z n x) := hw
      have h2 : Function.support (fun x => bumpT z n x) = Metric.ball z (1 / (n + 1)) :=
        ContDiffBump.support_normed_eq _
      rwa [h2] at h1
    have hwd : dist w z < δ := by
      refine lt_of_lt_of_le (Metric.mem_ball.1 hsup) (le_trans ?_ hN.le)
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
    rw [← dist_eq_norm]
    exact (hgδ w hwd).le
  rw [Real.dist_eq, e, ← Real.norm_eq_abs]
  refine lt_of_le_of_lt hle ?_
  rw [integral_const_mul, int_bumpT, mul_one]
  exact half_lt_self hε

/-- The field with the mean against the bump taken out. -/
def nrm (k : Fld (⊤ : Window)) : Fld (⊤ : Window) := shift k (-k (bumpT 0 0))

lemma nrm_shift (k : Fld (⊤ : Window)) (c : ℝ) : nrm (shift k c) = nrm k := by
  refine IGBlueprint.Lib.N25_2.fld_ext fun φ => ?_
  unfold nrm
  rw [shift_apply, shift_apply, shift_apply, shift_apply, int_bumpT]
  ring

lemma measurable_nrm : Measurable nrm :=
  measurable_shift.comp (measurable_id.prodMk (measurable_distOn_apply (bumpT 0 0)).neg)

lemma meas_translate (γ : ℝ) :
    Measurable fun p : ℂ × Fld (⊤ : Window) => chg γ ⊤ (fun w => w - p.1) p.2 := by
  have h := IGBlueprint.Lib.N4_6FieldRandom.measurable_pullAdd_family (Ω := ℂ) (U := ⊤) (V := ⊤)
    (F := fun z w => w - z) (G := fun z w => w + z) (b := fun _ _ => 0)
    (fun _ => (differentiable_id.sub_const _).differentiableOn) (fun _ => sub_left_injective.injOn)
    (fun _ => mapsTo_univ _ _) (fun _ => continuousOn_const) (fun _ z _ => sub_add_cancel z _)
    (fun z => by
      have : {ω : ℂ | z ∈ (fun w => w - ω) '' points (⊤ : Window)} = univ :=
        eq_univ_of_forall fun ω => ⟨z + ω, mem_univ _, add_sub_cancel_right z ω⟩
      rw [this]; exact MeasurableSet.univ)
    (fun z => measurable_const.add measurable_id) measurable_const
  have e : (fun p : ℂ × Fld (⊤ : Window) => chg γ ⊤ (fun w => w - p.1) p.2) =
      fun p => pullAdd ⊤ (fun w => w - p.1) (fun _ => 0) p.2 := by
    funext p
    have hc : corr γ (fun w => w - p.1) = fun _ => 0 := by funext w; simp [corr]
    unfold chg
    rw [hc]
  rw [e]; exact h

lemma conf_sub (z : ℂ) : Conf (fun w => w - z) ⊤ ⊤ :=
  ⟨(differentiable_id.sub_const _).differentiableOn, sub_left_injective.injOn, mapsTo_univ _ _⟩

lemma conf_add (z : ℂ) : Conf (fun w => w + z) ⊤ ⊤ :=
  ⟨(differentiable_id.add_const _).differentiableOn, add_left_injective z |>.injOn, mapsTo_univ _ _⟩

attribute [local irreducible] MoT.chg IGBlueprint.pullAdd IGBlueprint.regular nrm

/-- **The rule of the area for the pinned plane field with a `γ`-logarithmic singularity**, on a Borel set of full measure. -/
theorem model_set {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    ∃ S : Set (Fld (⊤ : Window)), MeasurableSet S ∧ (gaussField ⊤ K : Measure (Fld (⊤ : Window))) Sᶜ = 0 ∧
      ∀ G ∈ S, AreaRule γ ⊤ (G + regular ⊤ (fun z => -γ * Real.log ‖z‖)) := by
  set μ : Measure (Fld (⊤ : Window)) := gaussField ⊤ K with hμ
  have := isGauss_K.1
  rw [← hμ] at this
  have hloc : LocGFF ⊤ μ :=
    (anc_3_text_fields hγ).1 ⊤ S03F1.kerC S03F1.circ S03F1.Flat.plane isPin_circ
  set ν : Measure (Fld (⊤ : Window)) := μ.map nrm with hν
  have hnrm : (fun ω : Fld (⊤ : Window) => id ω + regular ⊤ fun _ => -ω (bumpT 0 0)) = nrm := by
    funext ω
    unfold nrm shift
    rfl
  have hlocν : LocGFF ⊤ ν := by
    have h :=
    ((anc_3_text_closed γ (U := ⊤) (V := ⊤) (μ := μ)).1 (Fld (⊤ : Window)) inferInstance μ id
      (fun ω _ => -ω (bumpT 0 0)) inferInstance aemeasurable_id
      (fun _ => (measurable_distOn_apply (bumpT 0 0)).neg)).1 (fun _ => continuousOn_const)
      (by rw [Measure.map_id]; exact hloc)
    rwa [hnrm] at h
  have hrule : ∀ᵐ k ∂ν, AreaRule γ ⊤ k := (anc_3_1 hγ).1 ⊤ ν hlocν
  set M : Set (Fld (⊤ : Window)) := toMeasurable ν {k | ¬AreaRule γ ⊤ k} with hM
  have hMm : MeasurableSet M := measurableSet_toMeasurable _ _
  have hM0 : ν M = 0 := by rw [hM, measure_toMeasurable]; exact ae_iff.1 hrule
  have hMr : ∀ k ∉ M, AreaRule γ ⊤ k := fun k hk => by
    by_contra h
    exact hk (subset_toMeasurable _ _ h)
  have hG : ∀ᵐ G ∂μ, nrm G ∉ M :=
    ae_of_ae_map measurable_nrm.aemeasurable (measure_eq_zero_iff_ae_notMem.1 hM0)
  set lp : ℂ → ℝ := fun w => γ * logPl w with hlp
  have hlpc : Continuous lp := continuous_lp.const_mul γ
  set F : Fld (⊤ : Window) × ℂ → ℝ≥0∞ := fun p => M.indicator 1 (nrm (p.1 + regular ⊤ lp)) with hF
  have hFm : Measurable F :=
    (measurable_one.indicator hMm).comp (measurable_nrm.comp
      ((IGBlueprint.Lib.N25_2.measurable_add_fld _).comp measurable_fst))
  have hroot := n17_4 γ hγ F hFm
  have hleft : (∫⁻ c : ℝ, ENNReal.ofReal (Real.exp (-γ * c)) *
      ∫⁻ G, ∫⁻ z, F (G + regular ⊤ (fun w => c - γ * Real.log (max ‖w‖ 1)), z)
        ∂qArea γ (G + regular ⊤ (fun w => c - γ * Real.log (max ‖w‖ 1))) ∂μ) = 0 := by
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun c => ?_)
    have h0 : (∫⁻ G, ∫⁻ z, F (G + regular ⊤ (fun w => c - γ * Real.log (max ‖w‖ 1)), z)
        ∂qArea γ (G + regular ⊤ (fun w => c - γ * Real.log (max ‖w‖ 1))) ∂μ) = 0 := by
      refine lintegral_eq_zero_of_ae_eq_zero ?_
      filter_upwards [hG] with G hGM
      have e : G + regular ⊤ (fun w => c - γ * Real.log (max ‖w‖ 1)) + regular ⊤ lp = shift G c := by
        have h1 : Continuous fun w : ℂ => c - γ * Real.log (max ‖w‖ 1) :=
          continuous_const.sub (continuous_lp.const_mul γ)
        have h2 : (fun w : ℂ => (c - γ * Real.log (max ‖w‖ 1)) + lp w) = fun _ => c := by
          funext w; simp only [lp, logPl]; ring
        rw [add_assoc, ← regular_add h1.locallyIntegrable hlpc.locallyIntegrable, h2]
        rfl
      have e2 : ∀ z, F (G + regular ⊤ (fun w => c - γ * Real.log (max ‖w‖ 1)), z) = 0 := fun z => by
        simp only [F, e, nrm_shift, indicator_of_notMem hGM]
      simp [e2]
    simp only [h0, mul_zero, Pi.zero_apply]
  have eμ : gaussField ⊤ (S03F1.pinKer S03F1.kerC S03F1.circ) = μ := rfl
  rw [eμ, hleft] at hroot
  -- the model side
  set f : ℂ → ℝ≥0∞ := fun z =>
    ∫⁻ h, M.indicator 1 (nrm (chg γ ⊤ (fun w => w - z) h + regular ⊤ lp)) ∂modelC γ with hf
  have hjoint : Measurable fun p : ℂ × Fld (⊤ : Window) =>
      M.indicator (1 : Fld (⊤ : Window) → ℝ≥0∞) (nrm (chg γ ⊤ (fun w => w - p.1) p.2 + regular ⊤ lp)) :=
    (measurable_one.indicator hMm).comp (measurable_nrm.comp
      ((IGBlueprint.Lib.N25_2.measurable_add_fld _).comp (meas_translate γ)))
  have hmodel : modelC γ = μ.map fun G => G + regular ⊤ (fun z => -γ * Real.log ‖z‖) := rfl
  have hsf : SFinite (modelC γ) := by rw [hmodel]; infer_instance
  have hfm : Measurable f := hjoint.lintegral_prod_right'
  have hinv : ∀ (z : ℂ) (c : ℝ) (h : Fld (⊤ : Window)),
      F (chg γ ⊤ (fun w => w - z) (shift h c), z) =
        M.indicator 1 (nrm (chg γ ⊤ (fun w => w - z) h + regular ⊤ lp)) := by
    intro z c h
    have e : chg γ ⊤ (fun w => w - z) (shift h c) + regular ⊤ lp =
        shift (chg γ ⊤ (fun w => w - z) h + regular ⊤ lp) c := by
      have h1 : chg γ ⊤ (fun w => w - z) (shift h c) = shift (chg γ ⊤ (fun w => w - z) h) c := by
        refine IGBlueprint.Lib.N25_2.fld_ext fun φ => ?_
        have hcr : Continuous (corr γ fun w => w - z) := continuousOn_univ.1 ((conf_sub z).corr_cont γ)
        obtain ⟨ψ, h1, -, h3⟩ := pairing (U := ⊤) (V := ⊤) (conf_sub z).diff (conf_sub z).inj
          (conf_sub z).maps hcr.continuousOn hcr.continuousOn φ
        rw [shift_apply]
        unfold chg
        rw [h1, h1, shift_apply]
        have h4 : c * ∫ x, ψ x = c * ∫ x, φ x := by
          have := h3 fun _ => c
          rwa [integral_const_mul, integral_const_mul] at this
        rw [h4]; ring
      rw [h1]
      unfold shift
      abel
    simp only [F, e, nrm_shift]
  have hright : ∫⁻ z : ℂ, f z * ∞ = 0 := by
    rw [hroot]
    refine lintegral_congr fun z => ?_
    simp only [hinv]
    rw [lintegral_const, Real.volume_univ]
  have hae : ∀ᵐ z : ℂ, f z = 0 := by
    filter_upwards [(lintegral_eq_zero_iff (hfm.mul_const _)).1 hright] with z hz
    simpa using hz
  obtain ⟨z, hz⟩ := hae.exists
  -- one point is enough
  set T : Fld (⊤ : Window) → Fld (⊤ : Window) := fun G =>
    nrm (chg γ ⊤ (fun w => w - z) (G + regular ⊤ (fun z => -γ * Real.log ‖z‖)) + regular ⊤ lp) with hT
  have hTm : Measurable T := by
    have h1 : Measurable fun G : Fld (⊤ : Window) =>
        (z, G + regular (⊤ : Window) (fun z => -γ * Real.log ‖z‖)) :=
      measurable_const.prodMk (IGBlueprint.Lib.N25_2.measurable_add_fld _)
    have h2 : Measurable fun G : Fld (⊤ : Window) =>
        chg γ ⊤ (fun w => w - z) (G + regular ⊤ (fun z => -γ * Real.log ‖z‖)) :=
      (meas_translate γ).comp h1
    exact measurable_nrm.comp ((IGBlueprint.Lib.N25_2.measurable_add_fld _).comp h2)
  have hTae : ∀ᵐ G ∂μ, T G ∉ M := by
    have hm1 : Measurable fun h : Fld (⊤ : Window) =>
        M.indicator (1 : Fld (⊤ : Window) → ℝ≥0∞) (nrm (chg γ ⊤ (fun w => w - z) h + regular ⊤ lp)) :=
      by
        have h5 : Measurable fun h : Fld (⊤ : Window) => (z, h) := measurable_prodMk_left
        exact Measurable.comp (g := fun p : ℂ × Fld (⊤ : Window) =>
          M.indicator (1 : Fld (⊤ : Window) → ℝ≥0∞) (nrm (chg γ ⊤ (fun w => w - p.1) p.2 + regular ⊤ lp)))
          hjoint h5
    have h1 : f z = ∫⁻ G, M.indicator 1 (T G) ∂μ := by
      simp only [f]
      rw [hmodel, lintegral_map hm1 (IGBlueprint.Lib.N25_2.measurable_add_fld _)]
    rw [h1] at hz
    have h6 : Measurable (M.indicator (1 : Fld (⊤ : Window) → ℝ≥0∞)) := measurable_one.indicator hMm
    have h2 := (lintegral_eq_zero_iff (h6.comp hTm)).1 hz
    filter_upwards [h2] with G hG2 hmem
    simp [indicator_of_mem hmem] at hG2
  refine ⟨T ⁻¹' Mᶜ, hTm hMm.compl, ?_, fun G hGS => ?_⟩
  · rw [preimage_compl, compl_compl]
    exact measure_eq_zero_iff_ae_notMem.2 hTae
  have h1 : AreaRule γ ⊤ (nrm (chg γ ⊤ (fun w => w - z) (G + regular ⊤ (fun z => -γ * Real.log ‖z‖))
      + regular ⊤ lp)) := hMr _ hGS
  set k : Fld (⊤ : Window) := G + regular ⊤ (fun z => -γ * Real.log ‖z‖) with hk
  have h2 : AreaRule γ ⊤ (chg γ ⊤ (fun w => w - z) k) := by
    set c : ℝ := -(chg γ ⊤ (fun w => w - z) k + regular ⊤ lp) (bumpT 0 0) with hc
    have h3 := rule_add h1 (u := fun w => -c - lp w) (continuous_const.sub hlpc)
    have e : nrm (chg γ ⊤ (fun w => w - z) k + regular ⊤ lp) + regular ⊤ (fun w => -c - lp w) =
        chg γ ⊤ (fun w => w - z) k := by
      unfold nrm shift
      rw [← hc, add_assoc, add_assoc, ← regular_add (f := fun _ => c) (locInt_const c)
        (g := fun w => -c - lp w) (continuous_const.sub hlpc).locallyIntegrable,
        ← regular_add hlpc.locallyIntegrable
          (show LocallyIntegrable (fun w => c + (-c - lp w)) volume from
            (continuous_const.add (continuous_const.sub hlpc)).locallyIntegrable)]
      have : (fun w => lp w + (c + (-c - lp w))) = fun _ => (0 : ℝ) := by funext w; ring
      rw [this, reg_zero, add_zero]
    rwa [e] at h3
  have h4 := rule_chart h2 (conf_add z) (σ := fun w => w - z) (continuous_id.sub continuous_const)
    (fun w => add_sub_cancel_right w z) (fun w => sub_add_cancel w z)
  have e : chg γ ⊤ (fun w => w + z) (chg γ ⊤ (fun w => w - z) k) = k := by
    rw [chg_comp γ (conf_sub z) (conf_add z)]
    have : (fun w => w - z) ∘ (fun w => w + z) = id := by
      funext w; simp
    rw [this, chg_id]
  rwa [e] at h4

/-! ## The cone field -/

lemma meas_regC : Measurable fun u : C(ℂ, ℝ) => regular (⊤ : Window) u := by
  refine measurable_distOn_iff.2 fun φ => ?_
  have e : (fun u : C(ℂ, ℝ) => regular (⊤ : Window) u φ) = fun u => ∫ z, u z * φ z := by
    funext u; exact regular_apply u.continuous.locallyIntegrable φ
  rw [e]
  have h : Measurable fun p : C(ℂ, ℝ) × ℂ => p.1 p.2 * φ p.2 :=
    (continuous_eval.measurable).mul (φ.continuous.measurable.comp measurable_snd)
  exact h.stronglyMeasurable.integral_prod_right'.measurable

lemma meas_lz (d : ℝ) : Measurable fun p : TwoSided × ℝ => lastZero 1 d p.1 p.2 := by
  have hf : Measurable fun p : TwoSided × ℝ => condPos 1 d p.1.2.1 p.2.toNNReal :=
    Measurable.comp (g := fun q : (Fin 3 → HalfPath) × ℝ≥0 => condPos 1 d q.1 q.2)
      (f := fun p : TwoSided × ℝ => (p.1.2.1, p.2.toNNReal)) (measurable_condPos 1 d)
      (measurable_fst.snd.fst.prodMk measurable_snd.real_toNNReal)
  have hb : Measurable fun p : TwoSided × ℝ => p.1.1 (-p.2).toNNReal :=
    Measurable.comp (g := fun q : HalfPath × ℝ≥0 => q.1 q.2)
      (f := fun p : TwoSided × ℝ => (p.1.1, (-p.2).toNNReal)) measurable_eval_path
      (measurable_fst.fst.prodMk measurable_snd.neg.real_toNNReal)
  exact Measurable.ite (measurableSet_le measurable_const measurable_snd) hf
    ((hb.const_mul (√1)).add (measurable_snd.const_mul d))

lemma cont_lz (d : ℝ) {b : TwoSided} (hb : Start b) : Continuous (lastZero 1 d b) := by
  unfold lastZero
  have hc : Continuous fun x : ℝ => condPos 1 d b.2.1 x.toNNReal :=
    (continuous_condPos _ _ _).comp continuous_real_toNNReal
  refine continuous_if_le continuous_const continuous_id hc.continuousOn
    (((continuous_const.mul (b.1.continuous.comp (continuous_real_toNNReal.comp continuous_neg))).add
      (continuous_const.mul continuous_id)).continuousOn) ?_
  rintro x rfl
  simp [condPos, hb.1, hb.2]

lemma meas_gz (γ d : ℝ) : Measurable fun p : TwoSided × ℂ => gR γ (lastZero 1 d p.1) p.2 := by
  have hl : Measurable fun p : TwoSided × ℂ => Real.log ‖p.2‖ := Real.measurable_log.comp measurable_snd.norm
  exact ((meas_lz d).comp (measurable_fst.prodMk hl)).sub (measurable_const.mul hl)

lemma moment_gz (γ d : ℝ) {z : ℂ} (hz : ‖z‖ < 1) (hz0 : z ≠ 0) :
    ∫⁻ b, ENNReal.ofReal |gR γ (lastZero 1 d b) z| ∂twoSided ≤
      ENNReal.ofReal (1 + (1 + |d| + |Q γ|) * |Real.log ‖z‖|) := by
  have hlog : Real.log ‖z‖ < 0 := Real.log_neg (norm_pos_iff.2 hz0) hz
  set t := -Real.log ‖z‖ with ht
  have ht0 : 0 < t := by linarith
  have hta : |Real.log ‖z‖| = t := abs_of_neg hlog
  have hw : ∫⁻ b, ENNReal.ofReal |b.1 t.toNNReal| ∂twoSided ≤ ENNReal.ofReal (1 + t) := by
    have h := lintegral_map (μ := twoSided) (f := fun w : HalfPath => ENNReal.ofReal |w t.toNNReal|)
      (g := fun b => b.1) (((continuous_abs.comp (continuous_eval_const t.toNNReal)).measurable).ennreal_ofReal)
      mp_fst.measurable
    rw [mp_fst.map_eq] at h
    rw [← h]
    refine (wiener_abs t.toNNReal).trans_eq ?_
    rw [Real.coe_toNNReal t ht0.le]
  have hpt : ∀ b : TwoSided, ENNReal.ofReal |gR γ (lastZero 1 d b) z| ≤
      ENNReal.ofReal |b.1 t.toNNReal| + ENNReal.ofReal ((|d| + |Q γ|) * t) := by
    intro b
    have hK : 0 ≤ (|d| + |Q γ|) * t := mul_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) ht0.le
    rw [← ENNReal.ofReal_add (abs_nonneg _) hK]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : Real.log ‖z‖ = -t := by rw [ht, neg_neg]
    have h3 : lastZero 1 d b (-t) = b.1 t.toNNReal - d * t := by
      have hn : ¬(0 : ℝ) ≤ -t := by linarith
      simp only [lastZero, hn, ite_false, neg_neg, Real.sqrt_one, one_mul]
      ring
    have e : gR γ (lastZero 1 d b) z = b.1 t.toNNReal - d * t + Q γ * t := by
      rw [gR, h2, h3]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have h4 := abs_sub (b.1 t.toNNReal) (d * t)
    rw [abs_mul d, abs_of_nonneg ht0.le] at h4
    rw [abs_mul (Q γ), abs_of_nonneg ht0.le]
    linarith
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  refine (add_le_add hw le_rfl).trans ?_
  have hK : 0 ≤ (|d| + |Q γ|) * t := mul_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) ht0.le
  rw [← ENNReal.ofReal_add (by linarith) hK, hta]
  exact ENNReal.ofReal_le_ofReal (by linarith)

lemma ae_int_gz (γ d : ℝ) : ∀ᵐ b ∂twoSided, IntegrableOn (gR γ (lastZero 1 d b)) (Metric.closedBall 0 1) := by
  set B : Set ℂ := Metric.closedBall 0 1 with hB
  have hm : Measurable fun p : TwoSided × ℂ => ENNReal.ofReal |gR γ (lastZero 1 d p.1) p.2| :=
    (meas_gz γ d).norm.ennreal_ofReal
  have hlog : IntegrableOn (fun z : ℂ => 1 + (1 + |d| + |Q γ|) * |Real.log ‖z‖|) B := by
    refine (integrableOn_const (hs := (isCompact_closedBall _ _).measure_lt_top.ne)).add (Integrable.const_mul ?_ _)
    exact (QuantumZipper.K3.locallyIntegrable_log_norm.integrableOn_isCompact (isCompact_closedBall _ _)).norm
  have hfin : ∫⁻ b, ∫⁻ z in B, ENNReal.ofReal |gR γ (lastZero 1 d b) z| ∂volume ∂twoSided ≠ ⊤ := by
    rw [lintegral_lintegral_swap hm.aemeasurable]
    refine ne_top_of_le_ne_top (b := ∫⁻ z in B, ENNReal.ofReal (1 + (1 + |d| + |Q γ|) * |Real.log ‖z‖|)) ?_ ?_
    · rw [← ofReal_integral_eq_lintegral_ofReal hlog (ae_of_all _ fun z => by positivity)]
      exact ENNReal.ofReal_ne_top
    · refine setLIntegral_mono_ae' Metric.isClosed_closedBall.measurableSet ?_
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 (Measure.addHaar_sphere volume (0 : ℂ) 1),
        Measure.ae_ne volume (0 : ℂ)] with z hs h0 hz
      refine moment_gz γ d (lt_of_le_of_ne (mem_closedBall_zero_iff.1 hz) fun h => hs ?_) h0
      exact mem_sphere_zero_iff_norm.2 h
  filter_upwards [ae_lt_top (hm.lintegral_prod_right') hfin] with b hb
  have hmb : Measurable fun z => gR γ (lastZero 1 d b) z := (meas_gz γ d).comp measurable_prodMk_left
  refine ⟨hmb.aestronglyMeasurable, ?_⟩
  simpa only [HasFiniteIntegral, ← ofReal_norm, Real.norm_eq_abs] using hb

lemma aemeas_lz (γ d : ℝ) :
    AEMeasurable (fun p => radField γ (lastZero 1 d p.1) p.2) (fieldSample ⊤ latC) := by
  classical
  set S : Set TwoSided := {b | Start b ∧
    ∫⁻ z in Metric.closedBall (0 : ℂ) 1, ENNReal.ofReal |gR γ (lastZero 1 d b) z| < ⊤} with hS
  have hSm : MeasurableSet S := by
    have h : Measurable fun b => ∫⁻ z in Metric.closedBall (0 : ℂ) 1, ENNReal.ofReal |gR γ (lastZero 1 d b) z| :=
      Measurable.lintegral_prod_right' (ν := volume.restrict (Metric.closedBall (0 : ℂ) 1))
        (meas_gz γ d).norm.ennreal_ofReal
    exact meas_start.inter (measurableSet_lt h measurable_const)
  set g : TwoSided → ℝ → ℝ := fun b => if b ∈ S then lastZero 1 d b else fun _ => 0 with hg
  have hloc : ∀ b, LocallyIntegrableOn (gR γ (g b)) (points (⊤ : Window)) := by
    intro b
    refine LocallyIntegrable.locallyIntegrableOn ?_ _
    by_cases h : b ∈ S
    · rw [show g b = lastZero 1 d b by simp [hg, h]]
      refine MoT.Pf.S17_N17_3b.locInt (contOn_gR γ (cont_lz d h.1)) ⟨?_, ?_⟩
      · have hm : Measurable fun z : ℂ => gR γ (lastZero 1 d b) z := (meas_gz γ d).comp measurable_prodMk_left
        exact hm.aestronglyMeasurable
      · rw [hasFiniteIntegral_iff_norm]
        simpa only [Real.norm_eq_abs] using h.2
    · rw [show g b = fun _ => 0 by simp [hg, h]]
      exact locInt0 γ
  have hae : ∀ᵐ b ∂twoSided, b ∈ S := by
    filter_upwards [ae_start, ae_int_gz γ d] with b h1 h2
    refine ⟨h1, ?_⟩
    have h := h2.2
    rw [hasFiniteIntegral_iff_norm] at h
    simpa only [Real.norm_eq_abs] using h
  refine ⟨fun p => p.2 + regular ⊤ (gR γ (g p.1)), ?_, ?_⟩
  swap
  · have h : ∀ᵐ p ∂fieldSample ⊤ latC, p.1 ∈ S := by
      unfold fieldSample
      exact Measure.quasiMeasurePreserving_fst.ae hae
    filter_upwards [h] with p hp
    show p.2 + regular ⊤ (gR γ (lastZero 1 d p.1)) = p.2 + regular ⊤ (gR γ (g p.1))
    rw [show g p.1 = lastZero 1 d p.1 by simp [hg, hp]]
  refine IGBlueprint.Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_
  have hev : Measurable fun p : TwoSided × PlaneField => p.2 φ :=
    (IGBlueprint.Lib.N2_3R.measurable_fld_iff.1 measurable_id φ).comp measurable_snd
  have hgm : Measurable fun x : (TwoSided × PlaneField) × ℂ => gR γ (g x.1.1) x.2 * φ x.2 := by
    have hR : Measurable fun x : (TwoSided × PlaneField) × ℂ => gR γ (lastZero 1 d x.1.1) x.2 :=
      (meas_gz γ d).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    have h0 : Measurable fun x : (TwoSided × PlaneField) × ℂ => gR γ (fun _ => 0) x.2 := by
      unfold gR; fun_prop
    have e : (fun x : (TwoSided × PlaneField) × ℂ => gR γ (g x.1.1) x.2) =
        fun x => if x.1.1 ∈ S then gR γ (lastZero 1 d x.1.1) x.2 else gR γ (fun _ => 0) x.2 := by
      funext x
      by_cases h : x.1.1 ∈ S <;> simp [hg, h]
    refine Measurable.mul ?_ (φ.contDiff.continuous.measurable.comp measurable_snd)
    rw [e]
    exact Measurable.ite (hSm.preimage (measurable_fst.comp measurable_fst)) hR h0
  have e : (fun p : TwoSided × PlaneField => (p.2 + regular ⊤ (gR γ (g p.1))) φ) =
      fun p => p.2 φ + ∫ z, gR γ (g p.1) z * φ z := by
    funext p
    show p.2 φ + regular ⊤ (gR γ (g p.1)) φ = _
    rw [IGBlueprint.Lib.N25_2.regular_apply (hloc p.1)]
  rw [e]
  exact hev.add hgm.stronglyMeasurable.integral_prod_right'.measurable

/-- **The last-zero chart** has the rule of the area. -/
theorem lastZero_rule {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    ∀ᵐ k ∂(fieldSample ⊤ latC).map (fun p => radField γ (lastZero 1 (Q γ - γ) p.1) p.2),
      AreaRule γ ⊤ k := by
  have hQ : γ < Q γ := by
    have h1 : γ / 2 < 2 / γ := by
      rw [div_lt_div_iff₀ two_pos hγ.1]; nlinarith [hγ.1, hγ.2]
    unfold Q QuantumZipper.Qc; linarith
  obtain ⟨Ω, _, P, H, F, hH, hF, hX⟩ := anc_4_text_ambient γ (U := ⊤) (G := latC) (v := 1)
    Lat.cylinder (K := S03F1.kerC) (σ := S03F1.circ) (Or.inl ⟨rfl, rfl, rfl⟩) hQ
  set μ : Measure (Fld (⊤ : Window)) := gaussField ⊤ K with hμ
  have := isGauss_K.1
  rw [← hμ] at this
  have hHμ : P.map H = μ := hH.2
  have : IsProbabilityMeasure (P.map H) := by rw [hHμ]; infer_instance
  have : IsProbabilityMeasure P := Measure.isProbabilityMeasure_of_map hH.1
  set X : Ω → Fld (⊤ : Window) := fun ω => H ω + regular ⊤ (fun z => -γ * Real.log ‖z‖ + F ω z) with hXd
  have hXm : AEMeasurable X P := hX.1
  set ℓ : ℂ → ℝ := fun z => -γ * Real.log ‖z‖ with hℓ
  have hℓL : LocallyIntegrable ℓ volume := by
    have h := (locInt_log_sub 0).smul (-γ)
    simp only [sub_zero] at h
    exact h
  set H' := hH.1.mk H with hH'
  set X' := hXm.mk X with hX'
  set D : Ω → Fld (⊤ : Window) := fun ω => X' ω + -(H' ω + regular ⊤ ℓ) with hD
  have hDm : Measurable D := by
    refine measurable_distOn_iff.2 fun φ => ?_
    show Measurable fun ω => X' ω φ + -(H' ω φ + regular ⊤ ℓ φ)
    exact ((measurable_distOn_apply φ).comp hXm.measurable_mk).add
      (((measurable_distOn_apply φ).comp hH.1.measurable_mk).add measurable_const).neg
  have hXsplit : ∀ ω, X ω = H ω + regular ⊤ ℓ + regular ⊤ (F ω) := by
    intro ω
    have := regular_add (f := ℓ) (g := F ω) hℓL (hF ω).1.locallyIntegrable
    rw [add_assoc, ← this]
  have hgood : ∀ᵐ ω ∂P, H ω = H' ω ∧ X ω = X' ω := hH.1.ae_eq_mk.and hXm.ae_eq_mk
  set N := toMeasurable P {ω | ¬(H ω = H' ω ∧ X ω = X' ω)} with hN
  have hN0 : P N = 0 := by rw [hN, measure_toMeasurable]; exact ae_iff.1 hgood
  set E : Set Ω := Nᶜ with hE
  have hEm : MeasurableSet E := (measurableSet_toMeasurable _ _).compl
  have hEae : ∀ᵐ ω ∂P, ω ∈ E := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with ω hω using hω
  have hDE : ∀ ω ∈ E, D ω = regular ⊤ (F ω) := by
    intro ω hω
    have h1 : H ω = H' ω ∧ X ω = X' ω := by
      by_contra h
      exact hω (subset_toMeasurable _ _ h)
    refine IGBlueprint.Lib.N25_2.fld_ext fun φ => ?_
    show X' ω φ + -(H' ω φ + regular ⊤ ℓ φ) = _
    rw [← h1.1, ← h1.2, hXsplit ω]
    show H ω φ + regular ⊤ ℓ φ + regular ⊤ (F ω) φ + -(H ω φ + regular ⊤ ℓ φ) = _
    ring
  classical
  set Fm : Ω → C(ℂ, ℝ) := fun ω => if ω ∈ E then ⟨F ω, (hF ω).1⟩ else 0 with hFm
  have hFmm : Measurable Fm := by
    refine ContinuousMap.measurable_iff_eval.2 fun z => ?_
    refine measurable_of_tendsto_metrizable (f := fun n => E.indicator fun ω => D ω (bumpT z n))
      (fun n => ((measurable_distOn_apply (bumpT z n)).comp hDm).indicator hEm)
      (tendsto_pi_nhds.2 fun ω => ?_)
    by_cases hω : ω ∈ E
    · simp only [indicator_of_mem hω, Fm, if_pos hω, ContinuousMap.coe_mk]
      refine (tendsto_bumpT (hF ω).1 z).congr fun n => ?_
      rw [hDE ω hω, regular_apply (hF ω).1.locallyIntegrable]
    · simp only [indicator_of_notMem hω, Fm, if_neg hω, ContinuousMap.zero_apply]
      exact tendsto_const_nhds
  obtain ⟨S, hSm, hS0, hS⟩ := model_set hγ
  set π : Fld (⊤ : Window) × C(ℂ, ℝ) → Fld (⊤ : Window) := fun p =>
    p.1 + regular ⊤ ℓ + regular ⊤ p.2 with hπ
  have hπm : Measurable π := by
    refine measurable_distOn_iff.2 fun φ => ?_
    show Measurable fun p : Fld (⊤ : Window) × C(ℂ, ℝ) => p.1 φ + regular ⊤ ℓ φ + regular ⊤ p.2 φ
    exact (((measurable_distOn_apply φ).comp measurable_fst).add measurable_const).add
      ((measurable_distOn_apply φ).comp (meas_regC.comp measurable_snd))
  set Z : Ω → Fld (⊤ : Window) × C(ℂ, ℝ) := fun ω => (H' ω, Fm ω) with hZ
  have hZm : Measurable Z := hH.1.measurable_mk.prodMk hFmm
  have hlaw : (P.map Z).map π =
      (fieldSample ⊤ latC).map (fun p => radField γ (lastZero 1 (Q γ - γ) p.1) p.2) := by
    rw [← hX.2, Measure.map_map hπm hZm]
    refine Measure.map_congr ?_
    filter_upwards [hEae, hgood] with ω hω h1
    show H' ω + regular ⊤ ℓ + regular ⊤ (Fm ω) = X ω
    rw [hXsplit ω, ← h1.1]
    simp only [Fm, if_pos hω, ContinuousMap.coe_mk]
  have hZ0 : (P.map Z) (S ×ˢ univ)ᶜ = 0 := by
    rw [Measure.map_apply hZm (hSm.prod MeasurableSet.univ).compl]
    have h1 : P (H' ⁻¹' Sᶜ) = 0 := by
      rw [← Measure.map_apply hH.1.measurable_mk hSm.compl, ← Measure.map_congr hH.1.ae_eq_mk, hHμ]
      exact hS0
    refine measure_mono_null (t := H' ⁻¹' Sᶜ) (fun ω hω => ?_) h1
    exact fun h2 => hω ⟨h2, mem_univ _⟩
  rw [← hlaw]
  refine IGBlueprint.Lib.AeFactor.ae_map_of_image hπm (hSm.prod MeasurableSet.univ) hZ0 fun p hp => ?_
  exact rule_add (hS p.1 hp.1) p.2.continuous

/-- **A dilation of a radial field** with a locally integrable radial part. -/
lemma chg_dil {γ α T : ℝ} (hα : 0 < α) (hT : α = Real.exp T) {f : ℝ → ℝ} (Y : PlaneField)
    (hg : LocallyIntegrable (gR γ f) volume)
    (hg' : LocallyIntegrable (gR γ fun x => f (T + x)) volume) :
    chg γ ⊤ (mulChart α) (radField γ f Y) =
      radField γ (fun x => f (T + x)) (S03F1.comp ⊤ (mulChart α) Y) := by
  have ha : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
  have hτ : Conf (mulChart α) ⊤ ⊤ := conf_mul_plane ha
  have hcorr : corr γ (mulChart α) = fun _ => Q γ * T := by
    funext z
    have hd : deriv (mulChart α) z = (α : ℂ) := by
      have h := (hasDerivAt_id z).const_mul (α : ℂ)
      rw [mul_one] at h
      exact h.deriv
    rw [corr, hd, Complex.norm_real, Real.norm_of_nonneg hα.le, hT, Real.log_exp]
  have hae : (fun z => gR γ f (mulChart α z)) =ᵐ[volume]
      fun z => gR γ (fun x => f (T + x)) z - Q γ * T := by
    filter_upwards [Measure.ae_ne volume (0 : ℂ)] with z hz
    have hl : Real.log ‖mulChart α z‖ = T + Real.log ‖z‖ := by
      rw [mulChart, norm_mul, Complex.norm_real, Real.norm_of_nonneg hα.le,
        Real.log_mul hα.ne' (norm_ne_zero_iff.2 hz), hT, Real.log_exp]
    simp only [gR, hl]
    ring
  refine IGBlueprint.Lib.N25_2.fld_ext fun φ => ?_
  have h0 : Continuous fun _ : ℂ => (0 : ℝ) := continuous_const
  have hc : Continuous fun _ : ℂ => Q γ * T := continuous_const
  obtain ⟨ψ, h1, h2, h3⟩ := pairing (U := ⊤) (V := ⊤) hτ.diff hτ.inj hτ.maps hc.continuousOn
    h0.continuousOn φ
  unfold chg radField S03F1.comp
  change pullAdd ⊤ (mulChart α) (corr γ (mulChart α)) (Y + regular ⊤ (gR γ f)) φ =
    pullAdd ⊤ (mulChart α) (fun _ => 0) Y φ + regular ⊤ (gR γ fun x => f (T + x)) φ
  rw [hcorr, h1, h2, regular_apply hg']
  show Y ψ + regular ⊤ (gR γ f) ψ + _ = _
  rw [regular_apply hg, h3]
  have h4 : ∫ z, gR γ f (mulChart α z) * φ z =
      (∫ z, gR γ (fun x => f (T + x)) z * φ z) - ∫ z, Q γ * T * φ z := by
    rw [← integral_sub (int_mul_test hg' φ) (int_test hc φ)]
    refine integral_congr_ae ?_
    filter_upwards [hae] with z hz
    rw [hz]; ring
  rw [h4]
  simp only [zero_mul, integral_zero]
  ring

lemma locInt_dil {g : ℂ → ℝ} (hg : LocallyIntegrable g volume) {α : ℝ} (hα : α ≠ 0) :
    LocallyIntegrable (fun z => g (α • z)) volume := by
  rw [locallyIntegrable_iff]
  intro k hk
  have h1 : IntegrableOn g ((fun z : ℂ => α • z) '' k) volume :=
    hg.integrableOn_isCompact (hk.image (continuous_const_smul α))
  have he : MeasurableEmbedding fun z : ℂ => α • z := (Homeomorph.smulOfNeZero α hα).measurableEmbedding
  have h2 : IntegrableOn g ((fun z : ℂ => α • z) '' k) (Measure.map (fun z : ℂ => α • z) volume) := by
    rw [Measure.map_addHaar_smul volume hα]
    unfold IntegrableOn
    rw [Measure.restrict_smul]
    exact h1.smul_measure ENNReal.ofReal_ne_top
  have h3 := (he.integrableOn_map_iff).1 h2
  rwa [preimage_image_eq k (smul_right_injective ℂ hα)] at h3

/-- **The cone field has the rule of the area on the whole plane.** -/
theorem cone_rule {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : ∀ᵐ h ∂coneField γ (4 - γ ^ 2), AreaRule γ ⊤ h := by
  have hd : coneDrift γ (4 - γ ^ 2) = Q γ - γ := (drift_disk hγ.1.ne').2
  have hQ : 0 < Q γ - γ := by
    have h1 : γ / 2 < 2 / γ := by
      rw [div_lt_div_iff₀ two_pos hγ.1]; nlinarith [hγ.1, hγ.2]
    unfold Q QuantumZipper.Qc; linarith
  obtain ⟨-, hlaw⟩ := anc_4_text_lastZero (U := ⊤) (G := latC) (v := 1) Lat.cylinder hQ
  set m := fieldSample ⊤ latC with hm
  have : IsProbabilityMeasure m := by rw [hm]; infer_instance
  set A1 : TwoSided × PlaneField → C(ℝ, ℝ) × PlaneField := fun p =>
    seenFrom (firstHit 1 (Q γ - γ) p.1) p.2 (MoT.Anc.lastTime (firstHit 1 (Q γ - γ) p.1) 0) 0 with hA1
  set A2 : TwoSided × PlaneField → C(ℝ, ℝ) × PlaneField := fun p =>
    (toR (lastZero 1 (Q γ - γ) p.1), p.2) with hA2
  have hA1m : AEMeasurable A1 m := hlaw.1
  have hA12 : m.map A1 = m.map A2 := hlaw.2
  have hstart : ∀ᵐ p ∂m, Start p.1 := by
    have h : MeasurePreserving (fun p : TwoSided × PlaneField => p.1) m twoSided := by
      rw [hm]
      unfold fieldSample
      exact measurePreserving_fst
    exact h.quasiMeasurePreserving.ae ae_start
  -- the law of the last-zero chart, in path and lateral field
  have hcont : ∀ b : TwoSided, Start b → Continuous (lastZero 1 (Q γ - γ) b) := fun b hb => cont_lz _ hb
  have htoR : ∀ f : ℝ → ℝ, Continuous f → (⇑(toR f)) = f := fun f hf => by
    unfold toR
    rw [dif_pos hf]
    rfl
  have hA2m : AEMeasurable A2 m := by
    classical
    set g : TwoSided → ℝ → ℝ := fun b => if Start b then lastZero 1 (Q γ - γ) b else fun _ => 0 with hg
    have hgc : ∀ b, Continuous (g b) := by
      intro b
      by_cases h : Start b
      · simp only [g, if_pos h]; exact hcont b h
      · simp only [g, if_neg h]; exact continuous_const
    refine ⟨fun p => (toR (g p.1), p.2), ?_, ?_⟩
    · refine Measurable.prodMk ?_ measurable_snd
      refine Measurable.comp (g := fun b => toR (g b)) ?_ measurable_fst
      refine ContinuousMap.measurable_iff_eval.2 fun x => ?_
      have e : (fun b => toR (g b) x) = fun b => if Start b then lastZero 1 (Q γ - γ) b x else 0 := by
        funext b
        rw [htoR _ (hgc b)]
        by_cases h : Start b <;> simp [g, h]
      rw [e]
      exact Measurable.ite meas_start ((meas_lz _).comp measurable_prodMk_right) measurable_const
    · filter_upwards [hstart] with p hp
      simp only [A2, g, if_pos hp]
  have hR : ∀ᵐ p ∂m, AreaRule γ ⊤ (radField γ (A2 p).1 (A2 p).2) := by
    have h0 := lastZero_rule hγ
    rw [← hm] at h0
    have hgm : AEMeasurable (fun p => radField γ (lastZero 1 (Q γ - γ) p.1) p.2) m := by
      rw [hm]; exact aemeas_lz γ _
    filter_upwards [ae_of_ae_map hgm h0, hstart] with p hp hs
    simp only [A2, htoR _ (hcont p.1 hs)]
    exact hp
  have hR1 : ∀ᵐ p ∂m, AreaRule γ ⊤ (radField γ (A1 p).1 (A1 p).2) := by
    have h1 : ∀ᵐ y ∂m.map A2, AreaRule γ ⊤ (radField γ y.1 y.2) := by
      rw [Measure.map_congr hA2m.ae_eq_mk]
      refine IGBlueprint.Lib.AeFactor.ae_map_of_ae hA2m.measurable_mk ?_
      filter_upwards [hR, hA2m.ae_eq_mk] with p hp he
      rwa [← he]
    rw [← hA12] at h1
    exact ae_of_ae_map (p := fun y : C(ℝ, ℝ) × PlaneField => AreaRule γ ⊤ (radField γ y.1 y.2)) hA1m h1
  have hcone : ∀ᵐ p ∂m, AreaRule γ ⊤ (coneF γ p) := by
    have hint : ∀ᵐ p ∂m, IntegrableOn (gR γ (R γ p.1)) (Metric.closedBall 0 1) := by
      have h : MeasurePreserving (fun p : TwoSided × PlaneField => p.1) m twoSided := by
        rw [hm]
        unfold fieldSample
        exact measurePreserving_fst
      exact h.quasiMeasurePreserving.ae (ae_int γ)
    filter_upwards [hR1, hstart, hint] with p hp hs hi
    set f := R γ p.1 with hf
    have hfe : firstHit 1 (Q γ - γ) p.1 = f := by
      rw [hf]; unfold R dr; rw [hd]
    have hfc : Continuous f := cont_R γ hs
    set T := MoT.Anc.lastTime f 0 with hT
    have hg : LocallyIntegrable (gR γ f) volume := locInt (contOn_gR γ hfc) hi
    have hTc : Continuous fun x => f (T + x) := hfc.comp (continuous_const.add continuous_id)
    have hg' : LocallyIntegrable (gR γ fun x => f (T + x)) volume := by
      have h1 : LocallyIntegrable (fun z => gR γ f (Real.exp T • z)) volume :=
        locInt_dil hg (Real.exp_pos T).ne'
      have h2 := h1.add (locallyIntegrable_const (μ := volume) (Q γ * T))
      have h3 : (fun z => gR γ f (Real.exp T • z) + Q γ * T) =ᵐ[volume] gR γ (fun x => f (T + x)) := by
        filter_upwards [Measure.ae_ne volume (0 : ℂ)] with z hz
        have hl : Real.log ‖Real.exp T • z‖ = T + Real.log ‖z‖ := by
          rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos T).le,
            Real.log_mul (Real.exp_pos T).ne' (norm_ne_zero_iff.2 hz), Real.log_exp]
        simp only [gR, hl]
        ring
      refine locallyIntegrable_iff.2 fun k hk => ?_
      exact (h2.integrableOn_isCompact hk).congr_fun_ae (ae_restrict_of_ae h3)
    have hA : radField γ (A1 p).1 (A1 p).2 = chg γ ⊤ (mulChart (Real.exp T)) (coneF γ p) := by
      have e1 : (⇑(A1 p).1) = fun x => f (T + x) := by
        show ⇑(toR fun x => firstHit 1 (Q γ - γ) p.1
          (MoT.Anc.lastTime (firstHit 1 (Q γ - γ) p.1) 0 + x) - 0) = _
        rw [hfe, ← hT]
        simp only [sub_zero]
        unfold toR
        rw [dif_pos hTc]
        rfl
      have e2 : (A1 p).2 = S03F1.comp ⊤ (mulChart (Real.exp T)) p.2 := by
        show S03F1.comp ⊤ (mulChart (Real.exp (MoT.Anc.lastTime (firstHit 1 (Q γ - γ) p.1) 0))) p.2 = _
        rw [hfe]
      rw [e1, e2]
      exact (chg_dil (Real.exp_pos T) rfl p.2 hg hg').symm
    rw [hA] at hp
    set c : ℝ := Real.exp T with hc
    have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos T).ne'
    have hci : ((c⁻¹ : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_inv]; exact inv_ne_zero hc0
    have h1 := rule_chart hp (conf_mul_plane hci) (σ := mulChart (c : ℂ))
      (continuous_const.mul continuous_id)
      (fun z => by simp [mulChart, hc0]) (fun z => by simp [mulChart, hc0])
    rw [chg_comp γ (conf_mul_plane hc0) (conf_mul_plane hci)] at h1
    have e : mulChart (c : ℂ) ∘ mulChart ((c⁻¹ : ℝ) : ℂ) = id := by
      funext z; simp [mulChart, hc0]
    rwa [e, chg_id] at h1
  obtain ⟨F, hFm, hFae⟩ := aemeas_coneF γ
  rw [coneField_eq, ← hm, Measure.map_congr hFae]
  refine IGBlueprint.Lib.AeFactor.ae_map_of_ae hFm ?_
  filter_upwards [hcone, hFae] with p hp he
  rwa [← he]

end MoT.Pf.S23_I1r

open MoT.Pf.S23_I1r MoT.Pf.S17_N4 MoT.Pf.S17_N17_3b

theorem i23_1_area (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    ∀ᵐ h ∂coneField γ (4 - γ ^ 2),
      (∀ (V : Window) (ψ : ℂ → ℂ), Conf ψ V ⊤ → ∀ B ⊆ points V, MeasurableSet B →
        qArea γ (chg γ V ψ h) B = qArea γ h (ψ '' B)) ∧ qArea γ h = planeArea γ h := by
  filter_upwards [cone_rule hγ] with h H
  have hall : ∀ (V : Window) (ψ : ℂ → ℂ), Conf ψ V ⊤ → ∀ B ⊆ points V, MeasurableSet B →
      qArea γ (chg γ V ψ h) B = qArea γ h (ψ '' B) := by
    intro V ψ hψ B hB hBm
    have := (H (fun _ => 0) continuousOn_const V ψ hψ).2.2 B hB hBm
    rw [reg_zero, add_zero] at this
    rw [this]
    simp
  refine ⟨hall, ?_⟩
  have hD : points deletedPlane = ({0} : Set ℂ)ᶜ := points_D
  have hconf : Conf id deletedPlane ⊤ :=
    ⟨differentiableOn_id, injOn_id _, fun _ _ => mem_univ _⟩
  have hid : chg γ deletedPlane id h = restrictField deletedPlane h := by
    unfold chg
    rw [IGBlueprint.Lib.N21_2Fin.pullAdd_congr_window (b := fun _ => 0) h (fun _ _ => rfl)
      (fun z _ => by simp [corr, deriv_id]), IGBlueprint.Lib.N21_2.pullAdd_id_restrict le_D]
  have h0 : qArea γ h {0} = 0 := by
    have := (H (fun _ => 0) continuousOn_const ⊤ id (conf_id ⊤)).2.1.1 0
    rwa [reg_zero, add_zero, MoT.chg_id] at this
  refine Measure.ext fun B hB => ?_
  have hBD : MeasurableSet (B ∩ points deletedPlane) := hB.inter deletedPlane.isOpen.measurableSet
  have h1 := hall deletedPlane id hconf (B ∩ points deletedPlane) inter_subset_right hBD
  rw [hid, image_id] at h1
  unfold planeArea
  have h2 : qArea γ (restrictField deletedPlane h) (points deletedPlane)ᶜ = 0 := qArea_compl γ _
  have h3 : qArea γ h (points deletedPlane)ᶜ = 0 := by
    rw [hD, compl_compl]; exact h0
  rw [← measure_inter_conull h2, h1, measure_inter_conull h3]
