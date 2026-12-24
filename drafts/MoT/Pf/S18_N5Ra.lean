import MoT.Pf.S18_N5R
import MoT.Pf.S18_N7w
import MoT.SrfGroup
import IGBlueprint.Lib.N22_1MarkovCore
import IGBlueprint.Lib.N22_1AdmissibleBall
import IGBlueprint.Lib.N27_3_FlatDiff
import QuantumZipper.Proofs.LQG.CoordChangeMain

/-!
# 18.N18.5: the change of the field

A length which vanishes in one chart of a small disk field vanishes for the cone field read through `ψ`: the field is
dominated by a disk field plus a continuous function, the disk field is Markov in a smaller disk, and a continuous
addition does not change the null sets of the length.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT MoT.Sfc MoT.Anc

namespace MoT.Pf.S18_N5

/-- The segment on which the charts meet the line. -/
abbrev seg : Set ℝ := Ioo (-1) 1

lemma flatEdge_hWin {J : Set ℝ} (hJ : IsOpen J) : FlatEdge hWin J :=
  ⟨hJ, fun _ _ => ⟨1, one_pos, inter_comm _ _⟩⟩

lemma integrable_mul_test {U : Window} {g : ℂ → ℝ} (hg : ContinuousOn g (points U)) (φ : Test U) :
    Integrable fun z => g z * φ z := by
  have hsupp : Function.support (fun z => g z * φ z) ⊆ tsupport φ := fun z hz =>
    subset_tsupport _ (right_ne_zero_of_mul hz)
  refine (integrableOn_iff_integrable_of_support_subset hsupp).1 ?_
  exact ((hg.mono φ.tsupport_subset).mul φ.contDiff.continuous.continuousOn).integrableOn_compact
    φ.hasCompactSupport

lemma regular_add_cont {U : Window} {g v : ℂ → ℝ} (hg : ContinuousOn g (points U))
    (hv : ContinuousOn v (points U)) :
    regular U (fun z => g z + v z) = regular U g + regular U v := by
  have hl : ∀ {f : ℂ → ℝ}, ContinuousOn f (points U) → LocallyIntegrableOn f (points U) :=
    fun hf => hf.locallyIntegrableOn U.isOpen.measurableSet
  refine DFunLike.ext _ _ fun φ => ?_
  change _ = regular U g φ + regular U v φ
  rw [IGBlueprint.Lib.N25_2.regular_apply (hl (f := fun z => g z + v z) (hg.add hv)),
    IGBlueprint.Lib.N25_2.regular_apply (hl hg), IGBlueprint.Lib.N25_2.regular_apply (hl hv),
    ← integral_add (integrable_mul_test hg φ) (integrable_mul_test hv φ)]
  congr 1
  funext z
  ring

/-- A continuous addition to the correction of a pullback is added to the pulled back field. -/
lemma pullAdd_add_fun {U : Window} (h : Fld U) {G : ℂ → ℂ} (hd : DifferentiableOn ℂ G (points hWin))
    (hi : InjOn G (points hWin)) (hm : MapsTo G (points hWin) (points U)) {b r : ℂ → ℝ}
    (hb : ContinuousOn b (points hWin)) (hr : ContinuousOn r (points hWin)) :
    pullAdd hWin G (fun z => b z + r z) h = pullAdd hWin G b h + regular hWin r := by
  have hHo : IsOpen (points hWin) := hWin.isOpen
  obtain ⟨P, hPs, hP, -, hPd⟩ := IGBlueprint.Lib.N4_6FieldCompose.pullAdd_rule hd hi hm hb
  obtain ⟨P', hPs', hP', -, hPd'⟩ := IGBlueprint.Lib.N4_6FieldCompose.pullAdd_rule hd hi hm (hb.add hr)
  have hPP : ∀ φ : Test hWin, P' φ = P φ := by
    intro φ
    refine DFunLike.ext _ _ fun y => ?_
    by_cases hy : y ∈ G '' points hWin
    · obtain ⟨z, hz, rfl⟩ := hy
      have h0 : ‖deriv G z‖ ^ 2 ≠ 0 :=
        pow_ne_zero _ (norm_ne_zero_iff.2 (QuantumZipper.CA.deriv_ne_zero_of_injOn hHo hd hi hz))
      exact mul_right_cancel₀ h0 ((hPd' φ z hz).trans (hPd φ z hz).symm)
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hPs' φ h)),
        image_eq_zero_of_notMem_tsupport (fun h => hy (hPs φ h))]
  refine DFunLike.ext _ _ fun φ => ?_
  change pullAdd hWin G (b + r) h φ = pullAdd hWin G b h φ + regular hWin r φ
  rw [hP' h φ, hP h φ, hPP,
    IGBlueprint.Lib.N25_2.regular_apply (hr.locallyIntegrableOn hHo.measurableSet), add_assoc]
  congr 1
  rw [← integral_add (integrable_mul_test hb φ) (integrable_mul_test hr φ)]
  congr 1
  funext z
  simp only [Pi.add_apply]
  ring

/-- A function which is continuous up to the segment does not change the null sets of the length there. -/
lemma qLen_null_add {γ : ℝ} (hγ : 0 < γ) {Y : HField} {w : ℂ → ℝ}
    (hw : ContinuousOn w (points hWin ∪ onLine seg)) {C : Set ℝ} (h0 : qLenOn γ seg Y C = 0) :
    qLenOn γ seg (Y + regular hWin w) C = 0 := by
  by_cases H : ∃ ν, QuantumZipper.IsVagueLimitOnR seg (lenSeq γ (Y + regular hWin w)) ν
  swap
  · rw [show qLenOn γ seg (Y + regular hWin w) = 0 from dite_eq_right H]
    rfl
  obtain ⟨ν, e, hν⟩ : ∃ ν, qLenOn γ seg (Y + regular hWin w) = ν ∧
      QuantumZipper.IsVagueLimitOnR seg (lenSeq γ (Y + regular hWin w)) ν :=
    ⟨H.choose, dite_eq_left H, H.choose_spec⟩
  rw [e]
  by_cases hν0 : ν seg = 0
  · have : ν univ = 0 := by
      rw [← union_compl_self seg]
      exact measure_union_null hν0 hν.1
    rw [Measure.measure_univ_eq_zero.1 this]
    rfl
  have hwH : ContinuousOn w (points hWin) := hw.mono subset_union_left
  have hb : ∀ x ∈ seg, ContinuousWithinAt w (closure (points hWin)) (x : ℂ) := by
    intro x hx
    refine (hw (x : ℂ) (Or.inr ⟨x, hx, rfl⟩)).mono_of_mem_nhdsWithin ?_
    have hn : Complex.re ⁻¹' seg ∈ 𝓝 (x : ℂ) :=
      (isOpen_Ioo.preimage Complex.continuous_re).mem_nhds (by simpa using hx)
    refine mem_nhdsWithin_iff_exists_mem_nhds_inter.2 ⟨_, hn, fun z hz => ?_⟩
    have hz0 : 0 ≤ z.im := by
      have : closure (points hWin) ⊆ {z : ℂ | 0 ≤ z.im} :=
        closure_minimal (fun y (hy : 0 < y.im) => hy.le) (isClosed_le continuous_const Complex.continuous_im)
      exact this hz.2
    rcases hz0.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨z.re, hz.1, Complex.ext (by simp) (by simpa using h)⟩
  obtain ⟨hm, hu⟩ := MoT.Pf.S18_N7.smooth_values hwH hb
  set a : HField → ℕ → ℝ → ℝ := fun h j x => ((2 ^ j : ℕ) : ℝ)⁻¹ *
    ∫ s in ((2 ^ j : ℕ) : ℝ)..(2 * ((2 ^ j : ℕ) : ℝ)), lenDens γ h s x with ha
  have hseq : ∀ h : HField, lenSeq γ h = fun j => volume.withDensity fun x => ENNReal.ofReal (a h j x) :=
    fun _ => rfl
  have hdens : ∀ s x : ℝ, lenDens γ (Y + regular hWin w) s x
      = lenDens γ Y s x * Real.exp (γ / 2 * ∫ z, w z * atScale edgeBump x s z) := by
    intro s x
    have e1 : (Y + regular hWin w) (asTest hWin (atScale edgeBump x s))
        = Y (asTest hWin (atScale edgeBump x s)) + ∫ z, w z * atScale edgeBump x s z := by
      change Y _ + regular hWin w _ = _
      rw [IGBlueprint.Lib.N25_2.regular_apply (hwH.locallyIntegrableOn hWin.isOpen.measurableSet)]
      congr 2
      funext z
      rw [MoT.Pf.S18_N7.asTest_atScale]
    unfold lenDens
    rw [e1, mul_add (γ / 2), Real.exp_add, ← mul_assoc]
  set w' : ℝ → ℝ := seg.piecewise (fun x => -(γ / 2) * w x) (fun _ => 0) with hw'
  have hwr : ContinuousOn (fun x : ℝ => -(γ / 2) * w x) seg :=
    continuousOn_const.mul (hw.comp Complex.continuous_ofReal.continuousOn
      fun x hx => Or.inr ⟨x, hx, rfl⟩)
  have hw'm : Measurable w' := hwr.measurable_piecewise continuousOn_const measurableSet_Ioo
  have hw'c : ContinuousOn w' seg := hwr.congr fun x hx => piecewise_eq_of_mem _ _ _ hx
  have hfac := MoT.Pf.S18_N7.vague_factor (J := seg) isOpen_Ioo (a := a (Y + regular hWin w)) (a' := a Y)
    (ν := ν) (hseq (Y + regular hWin w) ▸ hν) hν0 hw'm hw'c (by
      intro K hK hKJ ε hε
      have hγ2 : 0 < γ / 2 := by positivity
      have ht : Tendsto (fun j : ℕ => ((2 ^ j : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
      obtain ⟨S, hS⟩ := eventually_atTop.1 (hu K hK hKJ (ε / (γ / 2)) (div_pos hε hγ2))
      filter_upwards [ht.eventually_ge_atTop S] with j hj x hx
      set n : ℝ := ((2 ^ j : ℕ) : ℝ) with hn
      have hn0 : 0 ≤ n := Nat.cast_nonneg _
      have hnn : n ≤ 2 * n := by linarith
      obtain ⟨m, hmc, hme⟩ := hm x
      have hbd : ∀ s ∈ Icc n (2 * n), γ / 2 * w x - ε ≤ γ / 2 * m s ∧ γ / 2 * m s ≤ γ / 2 * w x + ε := by
        intro s hs
        have h1 := abs_le.1 (hS s (hj.trans hs.1) x hx)
        rw [← hme] at h1
        have h2 : γ / 2 * (ε / (γ / 2)) = ε := mul_div_cancel₀ _ hγ2.ne'
        have h3 := mul_le_mul_of_nonneg_left h1.1 hγ2.le
        have h4 := mul_le_mul_of_nonneg_left h1.2 hγ2.le
        rw [mul_neg, h2, mul_sub] at h3
        rw [h2, mul_sub] at h4
        constructor <;> linarith
      set f : ℝ → ℝ := fun s => lenDens γ Y s x with hf
      have hf0 : ∀ s, 0 ≤ f s := fun s => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
      have hgc : Continuous fun s => Real.exp (γ / 2 * m s) := (continuous_const.mul hmc).rexp
      have hZ : (fun s => lenDens γ (Y + regular hWin w) s x) = fun s => f s * Real.exp (γ / 2 * m s) := by
        funext s
        rw [hdens, hme]
      have key : Real.exp (γ / 2 * w x - ε) * (∫ s in n..2 * n, f s)
            ≤ (∫ s in n..2 * n, f s * Real.exp (γ / 2 * m s)) ∧
          (∫ s in n..2 * n, f s * Real.exp (γ / 2 * m s))
            ≤ Real.exp (γ / 2 * w x + ε) * ∫ s in n..2 * n, f s := by
        by_cases hfi : IntervalIntegrable f volume n (2 * n)
        · have hfg := hfi.mul_continuousOn (g := fun s => Real.exp (γ / 2 * m s)) hgc.continuousOn
          rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
          refine ⟨intervalIntegral.integral_mono_on hnn (hfi.const_mul _) hfg fun s hs => ?_,
            intervalIntegral.integral_mono_on hnn hfg (hfi.const_mul _) fun s hs => ?_⟩
          · rw [mul_comm (f s)]
            exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (hbd s hs).1) (hf0 s)
          · rw [mul_comm (f s)]
            exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (hbd s hs).2) (hf0 s)
        · have hfg : ¬ IntervalIntegrable (fun s => f s * Real.exp (γ / 2 * m s)) volume n (2 * n) := by
            intro h
            apply hfi
            have := h.mul_continuousOn (g := fun s => (Real.exp (γ / 2 * m s))⁻¹)
              (hgc.inv₀ fun s => (Real.exp_pos _).ne').continuousOn
            exact this.congr fun s _ => mul_inv_cancel_right₀ (Real.exp_pos _).ne' _
          rw [intervalIntegral.integral_undef hfi, intervalIntegral.integral_undef hfg]
          simp
      have hw'x : w' x = -(γ / 2) * w x := piecewise_eq_of_mem _ _ _ (hKJ hx)
      have hA : a Y j x = n⁻¹ * ∫ s in n..2 * n, f s := rfl
      have hB : a (Y + regular hWin w) j x = n⁻¹ * ∫ s in n..2 * n, f s * Real.exp (γ / 2 * m s) := by
        rw [← hZ]
      have k1 := mul_le_mul_of_nonneg_left key.1 (inv_nonneg.2 hn0)
      have k2 := mul_le_mul_of_nonneg_left key.2 (inv_nonneg.2 hn0)
      rw [mul_left_comm, ← hA, ← hB] at k1
      rw [mul_left_comm n⁻¹, ← hA, ← hB] at k2
      rw [hw'x]
      have cancel : ∀ p q t : ℝ, p + q = 0 → Real.exp p * (Real.exp q * t) = t := by
        intro p q t h
        rw [← mul_assoc, ← Real.exp_add, h, Real.exp_zero, one_mul]
      exact ⟨(mul_le_mul_of_nonneg_left k2 (Real.exp_pos (-(γ / 2) * w x - ε)).le).trans_eq
          (cancel _ _ _ (by ring)),
        (cancel (-(γ / 2) * w x + ε) (γ / 2 * w x - ε) _ (by ring)).symm.trans_le
          (mul_le_mul_of_nonneg_left k1 (Real.exp_pos _).le)⟩)
  rw [← hseq Y] at hfac
  have H' : ∃ ν, QuantumZipper.IsVagueLimitOnR seg (lenSeq γ Y) ν := ⟨_, hfac⟩
  have e' : qLenOn γ seg Y = ν.withDensity fun x => ENNReal.ofReal (Real.exp (w' x)) := by
    rw [show qLenOn γ seg Y = H'.choose from dite_eq_left H']
    exact QuantumZipper.CoordChange.isVagueLimitOnR_unique isOpen_Ioo H'.choose_spec hfac
  rw [e', withDensity_apply_eq_zero' hw'm.exp.ennreal_ofReal.aemeasurable] at h0
  refine measure_mono_null ?_ h0
  intro x hx
  exact ⟨(ENNReal.ofReal_pos.2 (Real.exp_pos (w' x))).ne', hx⟩

/-- **The change of the field.** If the length of `C` vanishes for every zero boundary field of a disk read in the chart
`φ`, it vanishes for the cone field read in the chart `ψ ∘ φ`. -/
lemma null_transfer {γ W : ℝ} (hγ : 0 < γ)
    (h3m : ∀ (U : Window) (J : Set ℝ), FlatEdge U J → Measurable (edgeLen γ J : Fld U → Measure ℝ))
    {V : Window} {ψ : ℂ → ℂ} (hψ : Conf ψ V ⊤) {z : ℂ} {r : ℝ}
    (hB : Metric.ball z r ⊆ points V)
    (hdom : DomGFF (ballW z r)
      (((coneField γ W).map (chg γ V ψ)).map (restrictField (ballW z r))))
    {φ : ℂ → ℂ} (hd : DifferentiableOn ℂ φ (points hWin)) (hi : InjOn φ (points hWin))
    (hc : ContinuousOn φ (points hWin ∪ onLine seg)) {c : ℂ} {ρ ρ₀ : ℝ} (hρ : ρ₀ < ρ)
    (hm : MapsTo φ (points hWin) (Metric.closedBall c ρ₀)) (hcB : Metric.closedBall c ρ ⊆ Metric.ball z r)
    {C : Set ℝ} (hC : MeasurableSet C)
    (hnull : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (Z : Ω → Fld (ballW c ρ)),
      GFF P Z (fun _ => 0) → ∀ᵐ ω ∂P, qLenOn γ seg (chg γ hWin φ (Z ω)) C = 0) :
    ∀ᵐ h ∂coneField γ W, qLenOn γ seg (chg γ hWin (fun w => ψ (φ w)) h) C = 0 := by
  have hHo : IsOpen (points hWin) := hWin.isOpen
  have hm' : MapsTo φ (points hWin) (points (ballW c ρ)) := fun w hw => by
    exact Metric.closedBall_subset_ball hρ (hm hw)
  have hB'B : ballW c ρ ≤ ballW z r := Metric.ball_subset_closedBall.trans hcB
  have hBV : ballW z r ≤ V := hB
  have hmB : MapsTo φ (points hWin) (points (ballW z r)) := fun w hw => hB'B (hm' hw)
  have hφB : Conf φ hWin (ballW z r) := ⟨hd, hi, hmB⟩
  have hφV : Conf φ hWin V := ⟨hd, hi, fun w hw => hBV (hmB hw)⟩
  have hφB' : Conf φ hWin (ballW c ρ) := ⟨hd, hi, hm'⟩
  set S : Set (Fld (ballW z r)) := {Y | qLenOn γ seg (chg γ hWin φ Y) C = 0} with hS
  have hSm : MeasurableSet S := by
    have h1 : Measurable fun Y : Fld (ballW z r) => edgeLen γ seg (chg γ hWin φ Y) C :=
      (Measure.measurable_coe hC).comp
        ((h3m hWin seg (flatEdge_hWin isOpen_Ioo)).comp (measurable_chg γ hφB))
    simp only [edgeLen_half] at h1
    exact h1 (measurableSet_singleton 0)
  have hadm : LQGMetric.ZBAdmissible (ballW z r) := by
    refine IGBlueprint.Lib.N22_1.zbAdmissible_of_disjoint_ball (c := z + ((|r| + 1 : ℝ) : ℂ)) (R := 1)
      one_pos ?_
    refine Metric.ball_disjoint_ball ?_
    rw [dist_self_add_right, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith [le_abs_self r]
  have key : ∀ᵐ T ∂gffLaw (ballW z r) (fun _ => 0),
      ∀ v : ℂ → ℝ, ContinuousOn v (points (ballW z r)) → T + regular (ballW z r) v ∈ S := by
    obtain ⟨Z, K, hZm, -, hZ, -, hK, hdec⟩ :=
      IGBlueprint.Lib.N25_2.proper_markov (m := fun _ => 0) hadm
        (InnerProductSpace.harmonicOnNhd_const 0) hB'B
    have hP := IGBlueprint.Lib.N25_2.isProbabilityMeasure_gffLaw hadm
      (m := fun _ => 0) locallyIntegrableOn_zero
    have hG : GFF (gffLaw (ballW z r) fun _ => 0) Z (fun _ => 0) := by
      refine (IGBlueprint.Lib.N25_2.gff_iff (m := fun _ => 0) locallyIntegrableOn_zero).2 ⟨hP, hZm, ?_⟩
      simpa only [IGBlueprint.Lib.N25_2.regular_zero, sub_zero] using hZ
    filter_upwards [hnull _ _ Z hG, hK] with T h0 hHK v hv
    obtain ⟨g, hg, hrep⟩ := hHK
    have hgc : ContinuousOn g (points (ballW c ρ)) := IGBlueprint.Lib.N25_2.continuousOn_of_harmonic hg
    have hvc : ContinuousOn v (points (ballW c ρ)) := hv.mono hB'B
    have hKg : K T = regular (ballW c ρ) g := by
      refine DFunLike.ext _ _ fun ξ => ?_
      rw [IGBlueprint.Lib.N25_2.regular_apply (hgc.locallyIntegrableOn (ballW c ρ).isOpen.measurableSet)]
      exact hrep ξ ξ.tsupport_subset
    have hsum : ContinuousOn (fun y => g y + v y) (points (ballW c ρ)) := hgc.add hvc
    have hres : restrictField (ballW c ρ) (T + regular (ballW z r) v)
        = Z T + regular (ballW c ρ) (fun y => g y + v y) := by
      rw [IGBlueprint.Lib.N4_1.restrictField_add hB'B,
        IGBlueprint.Lib.N4_1.restrictField_regular hB'B (hv.locallyIntegrableOn (ballW z r).isOpen.measurableSet),
        hdec, hKg, regular_add_cont hgc hvc, add_assoc]
    have hw : ContinuousOn (fun w => g (φ w) + v (φ w)) (points hWin ∪ onLine seg) := by
      have hmc : MapsTo φ (points hWin ∪ onLine seg) (Metric.closedBall c ρ₀) := by
        rintro w (hw | ⟨x, hx, rfl⟩)
        · exact hm hw
        have hcl : (x : ℂ) ∈ closure (points hWin) := by
          show (x : ℂ) ∈ closure {y : ℂ | 0 < y.im}
          rw [Complex.closure_setOfPred_lt_im]
          simp
        have : (𝓝[points hWin] (x : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
        refine Metric.isClosed_closedBall.mem_of_tendsto
          ((hc (x : ℂ) (Or.inr ⟨x, hx, rfl⟩)).mono subset_union_left) ?_
        exact eventually_nhdsWithin_of_forall hm
      exact hsum.comp hc (hmc.mono_right (Metric.closedBall_subset_ball hρ))
    have hcorr := hφB'.corr_cont γ
    have hchg : chg γ hWin φ (T + regular (ballW z r) v)
        = chg γ hWin φ (Z T) + regular hWin (fun w => g (φ w) + v (φ w)) := by
      unfold chg
      rw [← IGBlueprint.Lib.N27_3.pullAdd_restrict_any hm' hB'B hd hi hcorr, hres,
        IGBlueprint.Lib.N27_1.TotalField.pullAdd_add_regular hd hi hm' hcorr
          (hsum.comp hd.continuousOn hm') (hsum.locallyIntegrableOn (ballW c ρ).isOpen.measurableSet)]
      exact pullAdd_add_fun (Z T) hd hi hm' hcorr (hsum.comp hd.continuousOn hm')
    show qLenOn γ seg (chg γ hWin φ (T + regular (ballW z r) v)) C = 0
    rw [hchg]
    exact qLen_null_add hγ hw h0
  obtain ⟨Ω, _, P, Z, u, hZ, hu, hae, hac⟩ := hdom
  have hZ' := (IGBlueprint.Lib.N25_2.gff_iff (m := fun _ => 0) locallyIntegrableOn_zero).1 hZ
  have hzb : LQGMetric.IsZeroBoundaryGFF (ballW z r) Z P := by
    simpa only [IGBlueprint.Lib.N25_2.regular_zero, sub_zero] using hZ'.2.2
  have hlaw := IGBlueprint.Lib.N25_2.map_eq_gffLaw_zero hadm hzb
  rw [← hlaw] at key
  have h1 : ∀ᵐ ω ∂P, Z ω + regular (ballW z r) (u ω) ∈ S := by
    filter_upwards [ae_of_ae_map hZ'.2.1.aemeasurable key] with ω h
    exact h (u ω) (hu ω)
  have h2 := hac.ae_le ((ae_map_iff hae hSm).2 h1)
  have h3 := ae_of_ae_map (IGBlueprint.Lib.N25_2.measurable_restrictField hBV).aemeasurable h2
  have h4 := ae_of_ae_map (measurable_chg γ hψ).aemeasurable h3
  filter_upwards [h4] with h hh
  have e : chg γ hWin (fun w => ψ (φ w)) h
      = chg γ hWin φ (restrictField (ballW z r) (chg γ V ψ h)) := by
    rw [show (fun w => ψ (φ w)) = ψ ∘ φ from rfl, ← chg_comp γ hψ hφV h]
    unfold chg
    rw [IGBlueprint.Lib.N27_3.pullAdd_restrict_any hmB hBV hd hi (hφV.corr_cont γ)]
  rw [e]
  exact hh

end MoT.Pf.S18_N5
