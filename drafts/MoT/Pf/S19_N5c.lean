import MoT.SrfGroup
import IGBlueprint.Lib.N61_1U

/-!
# Node 19.N19.5, helper: the dilations of a decorated field form a Borel action

The dilates of a test function depend continuously on the factor in the topology of test functions, and the dilates of a
curve depend continuously on the factor in the matching distance. So `(t, p) ↦ mulDec γ (exp t) p` is jointly Borel.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical Distributions BoundedContinuousFunction

namespace MoT.Pf.S19_N5c

open MoT

/-- The dilate `y ↦ e^{-2t} φ(e^{-t} y)` of a function. -/
def dil (t : ℝ) (φ : ℂ → ℝ) : ℂ → ℝ := fun y => Real.exp (-t) ^ 2 * φ (Real.exp (-t) • y)

lemma iteratedFDeriv_dil (i : ℕ) {φ : ℂ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (t : ℝ) (y : ℂ) :
    iteratedFDeriv ℝ i (dil t φ) y =
      (Real.exp (-t) ^ 2 * Real.exp (-t) ^ i) • iteratedFDeriv ℝ i φ (Real.exp (-t) • y) := by
  have hi : ContDiff ℝ i φ := hφ.of_le (by exact_mod_cast le_top)
  have hc : ContDiff ℝ i fun z : ℂ => φ (Real.exp (-t) • z) := hi.comp (contDiff_const_smul _)
  have e : dil t φ = (Real.exp (-t) ^ 2) • fun z : ℂ => φ (Real.exp (-t) • z) := rfl
  rw [e, iteratedFDeriv_const_smul_apply hc.contDiffAt, iteratedFDeriv_comp_const_smul _ hi, smul_smul]

lemma continuous_eval_dil (h : Fld hWin) (φ : Test hWin) (P : ℝ → Test hWin)
    (hP : ∀ t, (P t : ℂ → ℝ) = dil t φ) : Continuous fun t => h (P t) := by
  refine continuous_iff_continuousAt.2 fun t₀ => ?_
  set I : Set ℝ := Icc (t₀ - 1) (t₀ + 1) with hI
  set S : Set ℂ := (fun p : ℝ × ℂ => Real.exp p.1 • p.2) '' (I ×ˢ tsupport (φ : ℂ → ℝ)) with hS
  have hSc : IsCompact S :=
    (isCompact_Icc.prod φ.hasCompactSupport.isCompact).image (by fun_prop)
  set K : TopologicalSpace.Compacts ℂ := ⟨S, hSc⟩ with hK
  have hKV : (K : Set ℂ) ⊆ (hWin : Set ℂ) := by
    rintro _ ⟨⟨s, z⟩, ⟨-, hz⟩, rfl⟩
    have hz' : 0 < z.im := φ.tsupport_subset hz
    show 0 < (Real.exp s • z).im
    rw [Complex.smul_im]
    exact smul_pos (Real.exp_pos s) hz'
  have hsupp : ∀ t ∈ I, Function.support (dil t φ) ⊆ (K : Set ℂ) := by
    intro t ht y hy
    have h0 : (φ : ℂ → ℝ) (Real.exp (-t) • y) ≠ 0 := right_ne_zero_of_mul hy
    refine ⟨(t, Real.exp (-t) • y), ⟨ht, subset_tsupport _ h0⟩, ?_⟩
    show Real.exp t • Real.exp (-t) • y = y
    rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  have hsm : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (dil t φ) := fun t =>
    contDiff_const.mul (φ.contDiff.comp (contDiff_const_smul _))
  let F : I → 𝓓^{⊤}_{K}(ℂ, ℝ) := fun t =>
    ContDiffMapSupportedIn.of_support_subset (hsm t.1) (hsupp t.1 t.2)
  have hF : Continuous F := by
    refine (ContDiffMapSupportedIn.continuous_iff_comp F).2 fun i => ?_
    set G : ℝ → ℂ → ℂ [×i]→L[ℝ] ℝ := fun t y =>
      (Real.exp (-t) ^ 2 * Real.exp (-t) ^ i) • iteratedFDeriv ℝ i φ (Real.exp (-t) • y) with hG
    have hGc : Continuous fun p : ℝ × ℂ => G p.1 p.2 := by
      have hd : Continuous (iteratedFDeriv ℝ i (φ : ℂ → ℝ)) :=
        φ.contDiff.continuous_iteratedFDeriv (by exact_mod_cast le_top)
      exact (by fun_prop : Continuous fun p : ℝ × ℂ => Real.exp (-p.1) ^ 2 * Real.exp (-p.1) ^ i).smul
        (hd.comp (by fun_prop))
    have hval : ∀ (t : I) (y : ℂ), ContDiffMapSupportedIn.structureMapCLM ℝ (⊤ : ℕ∞) i (F t) y = G t.1 y := by
      intro t y
      rw [ContDiffMapSupportedIn.structureMapCLM_top_apply]
      exact iteratedFDeriv_dil i φ.contDiff t.1 y
    have hzero : ∀ t ∈ I, ∀ y ∉ S, G t y = 0 := by
      intro t ht y hy
      have : y ∉ tsupport (iteratedFDeriv ℝ i (dil t φ)) := fun hc =>
        hy (closure_minimal (hsupp t ht) hSc.isClosed (tsupport_iteratedFDeriv_subset i hc))
      have := image_eq_zero_of_notMem_tsupport this
      rwa [iteratedFDeriv_dil i φ.contDiff t y] at this
    refine continuous_iff_continuousAt.2 fun t₁ => Metric.tendsto_nhds.2 fun ε hε => ?_
    have huni : ∀ᶠ t in 𝓝 (t₁ : ℝ), ∀ y ∈ S, dist (G t y) (G t₁ y) < ε / 2 := by
      refine hSc.eventually_forall_of_forall_eventually fun y _ => ?_
      have hc : Continuous fun p : ℝ × ℂ => dist (G p.1 p.2) (G t₁ p.2) :=
        hGc.dist (hGc.comp (continuous_const.prodMk continuous_snd))
      have h0 : dist (G t₁ y) (G t₁ y) < ε / 2 := by rw [dist_self]; positivity
      exact hc.continuousAt.eventually_lt_const h0
    filter_upwards [(continuous_subtype_val.tendsto t₁).eventually huni] with t ht
    refine lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (by positivity : (0 : ℝ) ≤ ε / 2)).2 fun y => ?_)
      (by linarith)
    simp only [Function.comp_apply, hval]
    by_cases hy : y ∈ S
    · exact (ht y hy).le
    · rw [hzero t.1 t.2 y hy, hzero t₁.1 t₁.2 y hy, dist_self]; positivity
  have hPF : ∀ t : I, P t.1 = TestFunction.ofSupportedIn hKV (F t) := fun t =>
    DFunLike.coe_injective (by rw [hP]; rfl)
  have hon : ContinuousOn (fun t => h (P t)) I := by
    rw [continuousOn_iff_continuous_restrict]
    refine ((map_continuous h).comp ((TestFunction.continuous_ofSupportedIn hKV).comp hF)).congr fun t => ?_
    exact (congrArg h (hPF t)).symm
  exact hon.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

lemma measurable_dilField (γ : ℝ) :
    Measurable fun x : ℝ × Fld hWin => chg γ hWin (mulChart (Real.exp x.1 : ℂ)) x.2 := by
  refine Lib.N25_2.measurable_fld_iff.2 fun φ => ?_
  have hconf : ∀ t : ℝ, Conf (mulChart (Real.exp t : ℂ)) hWin hWin := fun t => conf_mul_half (Real.exp_pos t)
  have rule := fun t => Lib.N4_6FieldCompose.pullAdd_rule (hconf t).diff (hconf t).inj (hconf t).maps
    ((hconf t).corr_cont γ)
  choose P hsub heval hint hpt using rule
  have hd : ∀ (t : ℝ) (z : ℂ), deriv (mulChart (Real.exp t : ℂ)) z = (Real.exp t : ℂ) := by
    intro t z
    exact ((hasDerivAt_id z).const_mul (Real.exp t : ℂ)).deriv.trans (mul_one _)
  have hn : ∀ t : ℝ, ‖(Real.exp t : ℂ)‖ = Real.exp t := fun t => by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos t).le]
  have hPval : ∀ t, (P t φ : ℂ → ℝ) = dil t φ := by
    intro t
    funext y
    have hback : (Real.exp t : ℂ) * (Real.exp (-t) • y) = y := by
      rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
        Complex.ofReal_one, one_mul]
    by_cases hy : 0 < y.im
    · have hz : Real.exp (-t) • y ∈ points hWin := by
        show 0 < (Real.exp (-t) • y).im
        rw [Complex.smul_im]
        exact smul_pos (Real.exp_pos _) hy
      have h1 := hpt t φ _ hz
      rw [hd, hn] at h1
      have h2 : mulChart (Real.exp t : ℂ) (Real.exp (-t) • y) = y := hback
      rw [h2] at h1
      show P t φ y = Real.exp (-t) ^ 2 * φ (Real.exp (-t) • y)
      rw [← h1, Real.exp_neg]
      field_simp
    · have h1 : P t φ y = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun hc => hy ?_
        obtain ⟨z, hz, rfl⟩ := hsub t φ hc
        exact (hconf t).maps hz
      have h2 : (φ : ℂ → ℝ) (Real.exp (-t) • y) = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun hc => hy ?_
        have h3 : 0 < (Real.exp (-t) • y).im := φ.tsupport_subset hc
        rw [Complex.smul_im] at h3
        exact (smul_pos_iff_of_pos_left (Real.exp_pos _)).1 h3
      show P t φ y = Real.exp (-t) ^ 2 * φ (Real.exp (-t) • y)
      rw [h1, h2, mul_zero]
  have e : (fun x : ℝ × Fld hWin => chg γ hWin (mulChart (Real.exp x.1 : ℂ)) x.2 φ) =
      fun x => x.2 (P x.1 φ) + ∫ z, (Q γ * x.1) * φ z := by
    funext x
    refine (heval x.1 x.2 φ).trans ?_
    congr 1
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [corr, hd, hn, Real.log_exp]
  rw [e]
  have h1 : Measurable fun x : ℝ × Fld hWin => x.2 (P x.1 φ) := by
    refine (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable (u := fun (t : ℝ) (h : Fld hWin) => h (P t φ))
      (fun h => continuous_eval_dil h φ (fun t => P t φ) hPval)
      (fun t => (Lib.N25_2.measurable_eval (P t φ)).stronglyMeasurable)).measurable
  have h2 : Measurable fun x : ℝ × Fld hWin => ∫ z, (Q γ * x.1) * φ z := by
    simp only [integral_const_mul]
    exact (measurable_const.mul measurable_fst).mul measurable_const
  exact h1.add h2

/-! ### Curves -/

lemma sdist_dil_le (s t : ℝ) (x : Sph) :
    sdist (atInfinity (mulChart (Real.exp s : ℂ)) x) (atInfinity (mulChart (Real.exp t : ℂ)) x) ≤
      2 * Real.arcsin |1 - Real.exp (t - s)| := by
  induction x using OnePoint.rec with
  | infty =>
    have : sdist (atInfinity (mulChart (Real.exp s : ℂ)) OnePoint.infty)
        (atInfinity (mulChart (Real.exp t : ℂ)) OnePoint.infty) = 0 := Lib.CurveBorel.sdist_self pole
    rw [this]
    exact mul_nonneg zero_le_two (Real.arcsin_nonneg.2 (abs_nonneg _))
  | coe z =>
    set w : ℂ := (Real.exp s : ℂ) * z with hw
    set l : ℝ := Real.exp (t - s) with hl
    have h2 : (Real.exp t : ℂ) * z = (l : ℂ) * w := by
      rw [hw, hl, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, sub_add_cancel]
    show 2 * Real.arcsin (‖w - (Real.exp t : ℂ) * z‖ /
        (Real.sqrt (1 + ‖w‖ ^ 2) * Real.sqrt (1 + ‖(Real.exp t : ℂ) * z‖ ^ 2))) ≤ 2 * Real.arcsin |1 - l|
    refine mul_le_mul_of_nonneg_left (Real.monotone_arcsin ?_) zero_le_two
    rw [h2]
    have h3 : ‖w - (l : ℂ) * w‖ = |1 - l| * ‖w‖ := by
      rw [show w - (l : ℂ) * w = ((1 - l : ℝ) : ℂ) * w by push_cast; ring, norm_mul, Complex.norm_real,
        Real.norm_eq_abs]
    have h4 : ‖w‖ ≤ Real.sqrt (1 + ‖w‖ ^ 2) := by
      rw [Real.le_sqrt (norm_nonneg _) (by positivity)]; linarith
    have h5 : (1 : ℝ) ≤ Real.sqrt (1 + ‖(l : ℂ) * w‖ ^ 2) := by
      rw [Real.one_le_sqrt]; nlinarith [sq_nonneg ‖(l : ℂ) * w‖]
    rw [h3, div_le_iff₀ (by positivity)]
    refine mul_le_mul_of_nonneg_left (h4.trans ?_) (abs_nonneg _)
    exact le_mul_of_one_le_right (Real.sqrt_nonneg _) h5

-- the imports put a second, equal topology on curves; here the one of the matching distance is meant
attribute [-instance] IGBlueprint.curveTopology in
lemma continuous_dilCurve (c : Curve) : Continuous fun t : ℝ => c.map (atInfinity (mulChart (Real.exp t : ℂ))) := by
  have hg : ∀ t : ℝ, Continuous (atInfinity (mulChart (Real.exp t : ℂ))) := fun t =>
    continuous_mulSph (Complex.ofReal_ne_zero.2 (Real.exp_pos t).ne')
  refine continuous_iff_continuousAt.2 fun s => tendsto_iff_dist_tendsto_zero.2 ?_
  have hb : ∀ t, dist (c.map (atInfinity (mulChart (Real.exp t : ℂ))))
      (c.map (atInfinity (mulChart (Real.exp s : ℂ)))) ≤ 2 * Real.arcsin |1 - Real.exp (s - t)| := by
    intro t
    rw [Lib.N61_1.map_eq_ofRaw (hg t), Lib.N61_1.map_eq_ofRaw (hg s), Lib.CurveBorel.dist_ofRaw]
    exact (Lib.CurveBorel.matchCost_le_mc _ _ (OrderIso.refl _)).trans
      (Lib.CurveBorel.mc_le _ _ _ fun u => sdist_dil_le t s _)
  refine squeeze_zero (fun t => dist_nonneg) hb ?_
  have : Continuous fun t : ℝ => 2 * Real.arcsin |1 - Real.exp (s - t)| :=
    continuous_const.mul (Real.continuous_arcsin.comp (by fun_prop))
  have h0 := this.tendsto s
  simpa using h0

attribute [-instance] IGBlueprint.curveTopology in
lemma measurable_dilCurve :
    Measurable fun x : ℝ × Curve => x.2.map (atInfinity (mulChart (Real.exp x.1 : ℂ))) :=
  (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
    (u := fun (t : ℝ) (c : Curve) => c.map (atInfinity (mulChart (Real.exp t : ℂ))))
    continuous_dilCurve
    (fun t => (Lib.N61_1.measurable_cmap
      (continuous_mulSph (Complex.ofReal_ne_zero.2 (Real.exp_pos t).ne'))).stronglyMeasurable)).measurable

/-- **The dilations of a decorated field are jointly Borel.** -/
theorem measurable_act (γ : ℝ) {n : ℕ} :
    Measurable fun x : ℝ × Dec hWin n => mulDec γ (Real.exp x.1 : ℂ) x.2 := by
  have hf : Measurable fun x : ℝ × Dec hWin n => (x.1, (x.2.1 : Fld hWin)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have h1 : Measurable fun x : ℝ × Dec hWin n => chg γ hWin (mulChart (Real.exp x.1 : ℂ)) x.2.1 :=
    Measurable.comp (g := fun y : ℝ × Fld hWin => chg γ hWin (mulChart (Real.exp y.1 : ℂ)) y.2)
      (f := fun x : ℝ × Dec hWin n => (x.1, (x.2.1 : Fld hWin))) (measurable_dilField γ) hf
  have h2 : ∀ i, Measurable fun x : ℝ × Dec hWin n =>
      (x.2.2 i).map (atInfinity (mulChart (Real.exp x.1 : ℂ)⁻¹)) := by
    intro i
    have e : (fun x : ℝ × Dec hWin n => (x.2.2 i).map (atInfinity (mulChart (Real.exp x.1 : ℂ)⁻¹))) =
        fun x => (x.2.2 i).map (atInfinity (mulChart (Real.exp (-x.1) : ℂ))) := by
      funext x
      rw [Real.exp_neg, Complex.ofReal_inv]
    rw [e]
    have hg : Measurable fun x : ℝ × Dec hWin n => (-x.1, x.2.2 i) :=
      measurable_fst.neg.prodMk ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))
    exact Measurable.comp (g := fun y : ℝ × Curve => y.2.map (atInfinity (mulChart (Real.exp y.1 : ℂ))))
      (f := fun x : ℝ × Dec hWin n => (-x.1, x.2.2 i)) measurable_dilCurve hg
  have h3 : Measurable fun x : ℝ × Dec hWin n =>
      fun i => (x.2.2 i).map (atInfinity (mulChart (Real.exp x.1 : ℂ)⁻¹)) := measurable_pi_iff.2 h2
  exact Measurable.prodMk h1 h3

/-- Two decorated fields are the same bead exactly when the second is a dilate of the first. -/
lemma sameDisk_iff (γ : ℝ) {n : ℕ} (p q : Dec hWin n) :
    SameDisk γ p q ↔ ∃ t : ℝ, mulDec γ (Real.exp t : ℂ) p = q := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨Real.log a, by rw [Real.exp_log ha]⟩
  · rintro ⟨t, rfl⟩
    exact ⟨Real.exp t, Real.exp_pos t, rfl⟩

end MoT.Pf.S19_N5c
