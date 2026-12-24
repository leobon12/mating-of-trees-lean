import MoT.S24N15CG
import MoT.S24N15CH
import MoT.S24N15CF

/-!
# 24.N15c: no mass is lost (text 24.6, `36-disklimit.tex` 136-195; (c), N15)

The structure `AtMax` is a hypothesis.

The proof. For almost every `m` all that `AtMax` says holds at the levels `M_n = b⁻¹ log R_n + m` which are positive. The disk field `h_n` with maximum
`D + m` and the sample `S (·, M_n)` has for each `n` exactly the law of the limit (`fresh`). So it is enough that what is observed of the bead and of `h_n`
differ by a quantity which tends to `0` in probability (`slutsky`). In the coordinate `e^L (ζ - e)` the scaled measures are on `|z| < e^L` equal to
`e^{λ δ(e^{-L} z)}` times those of `h_n` (`near`), so they are close on each bounded set, as `L → ∞` in probability and `δ → 0` at the tag. The tails: by
`near'` they are at most a constant times those of the field with the sample `S'`, whose law under `Q₀` is fixed, and `Q ≪ Q₀`. As the total mass is finite,
they are small, uniformly in `n`. So the decay 4.L5a is not needed. The rest is `far / R → 0`, and the opening mark `-e^L e` tends to `∞`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal BoundedContinuousFunction Real Classical Uniformity

namespace MoT.S24N15C

open MoT.Anc MoT.For MoT.Sk24t MoT.S06O2

local instance : SecondCountableTopology Sph := Lib.CurveBorel.sph_secondCountable
local instance : BorelSpace Sph := ⟨rfl⟩

variable {γ : ℝ} {H : HField → ℝ} {Ω : Type} [MeasurableSpace Ω] {Q₀ Q : Measure Ω} {J : Ω → ℝ≥0∞} {T : Ω × ℝ → HField × ℝ} {D : Ω → ℝ}
  {S S' : Ω × ℝ → TwoSided × HField} {δ : Ω → ℂ → ℝ} {farA farL : Ω → ℝ≥0∞}

/-- What `AtMax` says at one level `M`. -/
structure Level (γ : ℝ) (H : HField → ℝ) (Q₀ Q : Measure Ω) (T : Ω × ℝ → HField × ℝ) (D : Ω → ℝ) (S S' : Ω × ℝ → TwoSided × HField) (δ : Ω → ℂ → ℝ)
    (farA farL : Ω → ℝ≥0∞) (M : ℝ) : Prop where
  lims : ∀ᵐ ω ∂Q, Lims γ (modFld γ (T (ω, M)))
  fresh : HasLawOn Q (fun ω => (D ω, S (ω, M))) ((Q.map D).prod (fieldSample hWin latH))
  stat : HasLawOn Q₀ (fun ω => S' (ω, M)) (fieldSample hWin latH)
  time : ∀ᵐ ω ∂Q, 0 < maxTime (dDr γ) (S (ω, M)).1 M ∧ H (modFld γ (T (ω, M))) = maxTime (dDr γ) (S (ω, M)).1 M
  near : ∀ᵐ ω ∂Q, zoomFld γ (H (modFld γ (T (ω, M)))) (modFld γ (T (ω, M))) =
    restrictField (bigW (H (modFld γ (T (ω, M))))) (beadOf γ (dDr γ) 2 (S (ω, M), D ω + M)) +
      regular (bigW (H (modFld γ (T (ω, M))))) fun z => δ ω ((Real.exp (-H (modFld γ (T (ω, M)))) : ℂ) * z)
  near' : ∀ᵐ ω ∂Q, zoomFld γ (H (modFld γ (T (ω, M)))) (modFld γ (T (ω, M))) =
    restrictField (bigW (H (modFld γ (T (ω, M))))) (beadOf γ (dDr γ) 2 (S' (ω, M), D ω + M)) +
      regular (bigW (H (modFld γ (T (ω, M))))) fun z => epsF γ ((Real.exp (-H (modFld γ (T (ω, M)))) : ℂ) * z)
  far : ∀ᵐ ω ∂Q, qArea γ (modFld γ (T (ω, M))) {z | 1 ≤ ‖z - (Real.exp 1 : ℝ)‖} = farA ω ∧
    qLen γ (modFld γ (T (ω, M))) nearTagᶜ = farL ω ∧ farA ω < ⊤ ∧ farL ω < ⊤

theorem level_of (hγ : Zip.Range γ) (h : AtMax γ H Q₀ Q J T D S S' δ farA farL) : ∀ᵐ M ∂expLaw (dDr γ), Level γ H Q₀ Q T D S S' δ farA farL M := by
  have := h.prob
  have h1 : ∀ᵐ p ∂Q.prod (expLaw (dDr γ)), Lims γ (modFld γ (T p)) := by
    refine ae_of_ae_map (p := fun q => Lims γ (modFld γ q)) h.mT.aemeasurable ?_
    rw [h.law]
    exact Measure.smul_absolutelyContinuous.ae_le (mod_ae hγ)
  filter_upwards [slice h1, h.fresh, h.stat, slice h.time, slice h.near, slice h.near', slice h.far] with M a1 a2 a3 a4 a5 a6 a7
  refine ⟨a1, a2, a3, a4, ?_, ?_, a7⟩
  · filter_upwards [a4, a5] with ω b1 b2
    rw [b1.2]; exact b2
  · filter_upwards [a4, a6] with ω b1 b2
    rw [b1.2]; exact b2

theorem fin_area (hγ : γ ∈ Ioo 0 2) : ∀ᵐ s ∂fieldSample hWin latH, qArea γ (beadOf γ (dDr γ) 2 (s, 0)) univ < ⊤ := by
  have h0 := hγ.1
  have hm : 0 < min 1 (2 / γ ^ 2) := lt_min one_pos (by positivity)
  exact (S04C1.size_area hγ _).fin (half_pos hm) (S04C1.area_fin hγ (dDr_pos hγ) ⟨half_pos hm, half_lt_self hm⟩)

theorem fin_len (hγ : γ ∈ Ioo 0 2) : ∀ᵐ s ∂fieldSample hWin latH, qLen γ (beadOf γ (dDr γ) 2 (s, 0)) univ < ⊤ :=
  ((S04C1.size_per hγ _).fin one_pos (S04C1.per_fin hγ (dDr_pos hγ) ⟨one_pos, le_rfl⟩)).mono fun s hs => by rwa [← len_univ]

/-- **24.N15, third part**: no mass is lost. -/
theorem n15c (hγ : Zip.Range γ) (h : AtMax γ H Q₀ Q J T D S S' δ farA farL) (φ : ℕ → C(Sph, ℝ)) (Φ : Obs →ᵇ ℝ) (R : ℕ → ℝ)
    (hR : Tendsto R atTop atTop) :
    ∀ᵐ m : ℝ, Tendsto (fun n => ∫ ω, Φ (tagObs γ φ H (R n) (modFld γ (T (ω, (γ / 2)⁻¹ * Real.log (R n) + m)))) ∂Q) atTop
      (𝓝 (∫ x, ∫ s, Φ (diskObs γ φ (beadOf γ (dDr γ) 2 (s, x + m))) ∂fieldSample hWin latH ∂Q.map D)) := by
  have h2 := range_two hγ
  have h0 := h2.1
  have hd := dDr_pos h2
  have := h.prob₀
  have := h.prob
  have : IsProbabilityMeasure (Q.map D) := inferInstance
  have hac : Q ≪ Q₀ := by rw [h.bias]; exact withDensity_absolutelyContinuous _ _
  filter_upwards [level_ae hd (level_of hγ h) fun n => (γ / 2)⁻¹ * Real.log (R n)] with m hm
  set M : ℕ → ℝ := fun n => (γ / 2)⁻¹ * Real.log (R n) + m with hMd
  have hM : Tendsto M atTop atTop :=
    tendsto_atTop_add_const_right _ _ ((Real.tendsto_log_atTop.comp hR).const_mul_atTop (inv_pos.2 (half_pos h0)))
  have hev : ∀ᶠ n in atTop, 0 < R n ∧ Level γ H Q₀ Q T D S S' δ farA farL (M n) := by
    filter_upwards [hR.eventually_gt_atTop 0, hM.eventually_gt_atTop 0] with n a b using ⟨a, hm n b⟩
  set k : ℕ → Ω → HField := fun n ω => modFld γ (T (ω, M n)) with hk
  set L : ℕ → Ω → ℝ := fun n ω => H (k n ω) with hLd
  have mk : ∀ n, Measurable (k n) := fun n => (measurable_modFld γ).comp (h.mT.comp measurable_prodMk_right)
  -- the laws of the samples
  have hs : ∀ᶠ n in atTop, AEMeasurable (fun ω => S (ω, M n)) Q ∧ Q.map (fun ω => S (ω, M n)) = fieldSample hWin latH := hev.mono fun n a => by
    refine ⟨a.2.fresh.1.snd, ?_⟩
    have e := congrArg (Measure.map Prod.snd) a.2.fresh.2
    rwa [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable a.2.fresh.1, Measure.map_snd_prod, measure_univ, one_smul] at e
  have hs' : ∀ᶠ n in atTop, AEMeasurable (fun ω => S' (ω, M n)) Q₀ ∧ Q₀.map (fun ω => S' (ω, M n)) = fieldSample hWin latH :=
    hev.mono fun n a => a.2.stat
  have hb : ∀ᶠ n in atTop, AEMeasurable (fun ω => (S (ω, M n)).1) Q ∧ Q.map (fun ω => (S (ω, M n)).1) = twoSided := hs.mono fun n a => by
    refine ⟨a.1.fst, ?_⟩
    have e := congrArg (Measure.map Prod.fst) a.2
    rwa [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable a.1, fieldSample, Measure.map_fst_prod, measure_univ, one_smul] at e
  have hL : ∀ K : ℝ, Tendsto (fun n => Q {ω | L n ω ≤ K}) atTop (𝓝 0) := time_inf hb hM (hev.mono fun n a => a.2.time)
  have hgood : ∀ᶠ n in atTop, ∀ᵐ ω ∂Q, Good γ (S (ω, M n)) ∧ Good γ (S' (ω, M n)) := by
    filter_upwards [hs, hs'] with n a b
    exact (ae_of_ae_map a.1 (by rw [a.2]; exact good_ae h2)).and (hac.ae_le (ae_of_ae_map b.1 (by rw [b.2]; exact good_ae h2)))
  have hδ : ∀ᵐ ω ∂Q, ContinuousOn (δ ω) (halfX ∩ Metric.ball 0 1) ∧ Tendsto (δ ω) (𝓝[halfX] 0) (𝓝 0) := h.small.mono fun ω a =>
    ⟨a.1.mono fun z hz => ⟨hz.1.1, hz.1.2, mem_ball_zero_iff.1 hz.2⟩, a.2⟩
  have hfar : ∀ᵐ ω ∂Q, farA ω < ⊤ ∧ farL ω < ⊤ := by
    obtain ⟨n, a⟩ := hev.exists
    exact a.2.far.mono fun ω b => b.2.2
  -- the two families of measures
  have fitA : ∀ᶠ n in atTop, ∀ᵐ ω ∂Q, Fit (ENNReal.ofReal (R n ^ (2 : ℝ))⁻¹ • (qArea γ (k n ω)).map (toTag (L n ω)))
      (ENNReal.ofReal (Real.exp (γ * (D ω + m))) • qArea γ (beadOf γ (dDr γ) 2 (S (ω, M n), 0)))
      (ENNReal.ofReal (Real.exp (γ * (D ω + m))) • qArea γ (beadOf γ (dDr γ) 2 (S' (ω, M n), 0))) halfX (fun z => γ * δ ω z) (L n ω)
      (Real.exp (γ * (γ / 2 * Real.log 2))) (ENNReal.ofReal (R n ^ (2 : ℝ))⁻¹ * farA ω) := by
    filter_upwards [hev, hgood] with n a b
    filter_upwards [a.2.lims, b, a.2.near, a.2.near', a.2.far, hδ] with ω c1 c2 c3 c4 c5 c6
    rw [← c5.1]
    exact fit_area h2 c1.area c2.1 c2.2 a.1 c6.1 c3 c4
  have fitL : ∀ᶠ n in atTop, ∀ᵐ ω ∂Q, Fit (ENNReal.ofReal (R n ^ (1 : ℝ))⁻¹ • (qLen γ (k n ω)).map (toTagR (L n ω)))
      (ENNReal.ofReal (Real.exp (γ / 2 * (D ω + m))) • qLen γ (beadOf γ (dDr γ) 2 (S (ω, M n), 0)))
      (ENNReal.ofReal (Real.exp (γ / 2 * (D ω + m))) • qLen γ (beadOf γ (dDr γ) 2 (S' (ω, M n), 0))) {0}ᶜ (fun x : ℝ => γ / 2 * δ ω x) (L n ω)
      (Real.exp (γ / 2 * (γ / 2 * Real.log 2))) (ENNReal.ofReal (R n ^ (1 : ℝ))⁻¹ * farL ω) := by
    filter_upwards [hev, hgood] with n a b
    filter_upwards [a.2.lims, b, a.2.near, a.2.near', a.2.far, hδ] with ω c1 c2 c3 c4 c5 c6
    rw [← c5.2.1]
    exact fit_len h2 c1.len c1.atom c2.1 c2.2 a.1 c6.1 c3 c4
  have hc0 : ∀ p : ℝ, 0 < p → Tendsto (fun n => (R n ^ p)⁻¹) atTop (𝓝 0) := fun p hp => tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop hp).comp hR)
  have hgA : ∀ᵐ ω ∂Q, ContinuousOn (fun z => γ * δ ω z) (halfX ∩ Metric.ball 0 1) ∧ Tendsto (fun z => γ * δ ω z) (𝓝[halfX] 0) (𝓝 0) :=
    hδ.mono fun ω a => ⟨continuousOn_const.mul a.1, by simpa using a.2.const_mul γ⟩
  have hgL : ∀ᵐ ω ∂Q, ContinuousOn (fun x : ℝ => γ / 2 * δ ω x) ({0}ᶜ ∩ Metric.ball 0 1) ∧ Tendsto (fun x : ℝ => γ / 2 * δ ω x) (𝓝[{0}ᶜ] 0) (𝓝 0) := by
    have hmp : ∀ x : ℝ, x ≠ 0 → (x : ℂ) ∈ halfX := fun x hx => ⟨by simp, Complex.ofReal_ne_zero.2 hx⟩
    refine hδ.mono fun ω a => ⟨continuousOn_const.mul (a.1.comp (by fun_prop) fun x hx => ⟨hmp x hx.1, ?_⟩), ?_⟩
    · rw [mem_ball_zero_iff, Complex.norm_real]; exact mem_ball_zero_iff.1 hx.2
    · have h3 : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[{0}ᶜ] 0) (𝓝[halfX] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun x hx => hmp x hx⟩
        have := (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
        rwa [Complex.ofReal_zero] at this
      simpa using (a.2.comp h3).const_mul (γ / 2)
  have mA : ∀ B, MeasurableSet B → AEMeasurable (fun s => qArea γ (beadOf γ (dDr γ) 2 (s, 0)) B) (fieldSample hWin latH) := fun B hB =>
    ((Measure.measurable_coe hB).comp (S03A2M.area_borel γ hWin).1).comp_aemeasurable (S04C1.aem_zero γ _)
  have mL : ∀ B, MeasurableSet B → AEMeasurable (fun s => qLen γ (beadOf γ (dDr γ) 2 (s, 0)) B) (fieldSample hWin latH) := fun B hB =>
    ((Measure.measurable_coe hB).comp (S33P1.measurable_qLen γ)).comp_aemeasurable (S04C1.aem_zero γ _)
  have mY : ∀ lam : ℝ, Measurable fun ω => lam * (D ω + m) := fun lam => (h.mD.add_const m).const_mul lam
  -- what is observed
  let G : (TwoSided × HField) × ℝ → Obs := fun x => diskObs γ φ (beadOf γ (dDr γ) 2 (x.1, x.2 + m))
  have mG : AEMeasurable G ((fieldSample hWin latH).prod (Q.map D)) := (measurable_diskObs γ φ).comp_aemeasurable (aem_level γ (dDr γ) m (Q.map D))
  let X : ℕ → Ω → Obs := fun n ω => G (S (ω, M n), D ω)
  let Y : ℕ → Ω → Obs := fun n ω => tagObs γ φ H (R n) (k n ω)
  have hX : ∀ᶠ n in atTop, AEMeasurable (X n) Q ∧ Q.map (X n) = ((fieldSample hWin latH).prod (Q.map D)).map G := hev.mono fun n a => by
    have e1 : AEMeasurable (fun ω => (S (ω, M n), D ω)) Q := a.2.fresh.1.snd.prodMk a.2.fresh.1.fst
    have e2 : Q.map (fun ω => (S (ω, M n), D ω)) = (fieldSample hWin latH).prod (Q.map D) := by
      have := congrArg (Measure.map Prod.swap) a.2.fresh.2
      rwa [AEMeasurable.map_map_of_aemeasurable measurable_swap.aemeasurable a.2.fresh.1, Measure.prod_swap] at this
    have mG' : AEMeasurable G (Q.map fun ω => (S (ω, M n), D ω)) := by rw [e2]; exact mG
    exact ⟨mG'.comp_aemeasurable e1, by rw [← e2, AEMeasurable.map_map_of_aemeasurable mG' e1]; rfl⟩
  have hY : ∀ n, Measurable (Y n) := fun n => (measurable_tagObs γ φ h.mH (R n)).comp (mk n)
  have hlim : ∫ x, ∫ s, Φ (diskObs γ φ (beadOf γ (dDr γ) 2 (s, x + m))) ∂fieldSample hWin latH ∂Q.map D =
      ∫ e, Φ e ∂((fieldSample hWin latH).prod (Q.map D)).map G := by
    rw [integral_map mG Φ.continuous.measurable.aestronglyMeasurable, integral_prod_symm]
    exact (integrable_const ‖Φ‖).mono' (Φ.continuous.measurable.comp_aemeasurable mG).aestronglyMeasurable
      (Eventually.of_forall fun x => Φ.norm_coe_le_norm _)
  rw [hlim]
  have : IsProbabilityMeasure (((fieldSample hWin latH).prod (Q.map D)).map G) := inferInstance
  let _ : MetricSpace Sph := Lib.CurveBorel.sphMetric
  refine slutsky (X := X) (Y := Y) isTightMeasureSet_singleton hX (Eventually.of_forall fun n => (hY n).aemeasurable) ?_ Φ
  have pA : ∀ i, Measurable fun z : ℂ => φ i (pt z) := fun i => (φ i).continuous.measurable.comp measurable_pt
  have pL : ∀ i, Measurable fun x : ℝ => φ i (realPt x) := fun i => (φ i).continuous.measurable.comp measurable_realPt
  refine diag_prod (diag_pi fun i => ?_) (diag_prod (diag_pi fun i => ?_) (diag_prod ?_ (diag_pole rfl hL)))
  · refine diag_of (hX.mono fun n a => ⟨(measurable_pi_apply i).comp_aemeasurable a.1.fst, ((measurable_pi_apply i).comp (hY n).fst).aemeasurable⟩) ?_
      fun hme ε hε => conv hac mA (fin_area h2) hs hs' (mY γ) halfX_meas halfX_cone hgA hL (hc0 2 two_pos) (hfar.mono fun _ a => a.1) (Real.exp_pos _).le
        fitA (norm_nonneg (φ i)) (pA i) (fun _ _ => pA i) (fun x => (φ i).norm_coe_le_norm _) (fun _ _ x => (φ i).norm_coe_le_norm _)
        (fun _ _ _ _ => rfl) hme hε
    filter_upwards [hev, hgood] with n a b
    filter_upwards [b] with ω c
    refine ⟨tag_area a.1 φ i (pA i), ?_⟩
    rw [← c.1.area_scale]; rfl
  · refine diag_of (hX.mono fun n a => ⟨(measurable_pi_apply i).comp_aemeasurable a.1.snd.fst, ((measurable_pi_apply i).comp (hY n).snd.fst).aemeasurable⟩) ?_
      fun hme ε hε => conv hac mL (fin_len h2) hs hs' (mY (γ / 2)) (measurableSet_singleton (0 : ℝ)).compl (fun c hc x hx => smul_ne_zero hc.ne' hx) hgL hL
        (hc0 1 one_pos) (hfar.mono fun _ a => a.2) (Real.exp_pos _).le
        fitL (norm_nonneg (φ i)) (pL i) (fun _ _ => pL i) (fun x => (φ i).norm_coe_le_norm _) (fun _ _ x => (φ i).norm_coe_le_norm _)
        (fun _ _ _ _ => rfl) hme hε
    filter_upwards [hev, hgood] with n a b
    filter_upwards [b] with ω c
    refine ⟨tag_len a.1 φ i (pL i), ?_⟩
    rw [← c.1.len_scale]; rfl
  · refine diag_of (hX.mono fun n a => ⟨a.1.snd.snd.fst, (hY n).snd.snd.fst.aemeasurable⟩) ?_
      fun hme ε hε => conv hac mL (fin_len h2) hs hs' (mY (γ / 2)) (measurableSet_singleton (0 : ℝ)).compl (fun c hc x hx => smul_ne_zero hc.ne' hx) hgL hL
        (hc0 1 one_pos) (hfar.mono fun _ a => a.2) (Real.exp_pos _).le
        fitL zero_le_one (measurable_const (a := (1 : ℝ))) (fun n ω => measurable_sideF (L n ω)) (fun x => by simp) (fun n ω => sideF_le (L n ω))
        (fun n ω => sideF_ball (L n ω)) hme hε
    filter_upwards [hev, hgood] with n a b
    filter_upwards [b] with ω c
    refine ⟨tag_side a.1 φ, ?_⟩
    rw [← c.1.len_scale, integral_const, smul_eq_mul, mul_one, measureReal_def, ← len_univ]
    rfl

end MoT.S24N15C
