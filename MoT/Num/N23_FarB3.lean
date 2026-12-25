import MoT.Num.N23_FarBDef
import MoT.Num.N23_DriftSuper
import QuantumZipper.Proofs.Thm11.NonSwallowing
import QuantumZipper.Proofs.Thm18.LWFarDefs

/-! # From the drift to the process, two points

`dynkin_le` (in `N23_DriftSuper`) is Dynkin's inequality between two stopping times for a state with a bounded Lipschitz drift.
Here it is applied to two points under the Loewner flow. The drift of the state is made bounded and Lipschitz by the tamed flow
`tamedZ`: on a compact set of the state space both imaginary parts are at least some `c > 0`, the imaginary part of a point
decreases in time, and so up to the time at which the state leaves the compact set the tamed flow is the Loewner flow. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace MoT.N23

open QuantumZipper QuantumZipper.FrozenMart

/-- The drift of the second coordinate of the state of one point, with the tamed flow. -/
private def farB3L (c : ℝ) (z : ℂ) : ℝ := -((tamedZField c z).im) ^ 2

private def farB3Phi (c : ℝ) (z : ℂ) : ℂ × ℝ := (tamedZField c z, farB3L c z)

private def farB3Drift (c : ℝ) (x : E2) : E2 := (farB3Phi c x.1.1, farB3Phi c x.2.1)

private theorem farB3_lip {c : ℝ} (hc : 0 < c) : ∃ L : ℝ≥0, LipschitzWith L (farB3Drift c) := by
  have hpair : LipschitzWith 1 (fun z : ℂ => ((z, 0) : ℂ × ℝ)) :=
    LipschitzWith.of_dist_le_mul fun x y => by simp [Prod.dist_eq]
  have hZ : LipschitzWith (1 * (Real.toNNReal (4 / c ^ 2 + 8 / c ^ 3) * 1)) (tamedZField c) :=
    LipschitzWith.prod_fst.comp ((lipschitzWith_fzDrift hc).comp hpair)
  set Z := 1 * (Real.toNNReal (4 / c ^ 2 + 8 / c ^ 3) * 1) with hZdef
  have h4 : 0 ≤ 4 / c := by positivity
  have hL : LipschitzWith (Real.toNNReal (4 / c) * Z) (farB3L c) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have h1 := hZ.dist_le_mul x y
    have hx := (Complex.abs_im_le_norm _).trans (norm_tamedZField_le hc x)
    have hy := (Complex.abs_im_le_norm _).trans (norm_tamedZField_le hc y)
    have hd : |(tamedZField c x).im - (tamedZField c y).im| ≤ dist (tamedZField c x) (tamedZField c y) := by
      rw [dist_eq_norm, ← Complex.sub_im]
      exact Complex.abs_im_le_norm _
    have hs : |(tamedZField c x).im + (tamedZField c y).im| ≤ 4 / c := by
      refine (abs_add_le _ _).trans ((add_le_add hx hy).trans (le_of_eq ?_))
      ring
    rw [NNReal.coe_mul, Real.coe_toNNReal _ h4, Real.dist_eq]
    have e : farB3L c x - farB3L c y =
        -(((tamedZField c x).im - (tamedZField c y).im) * ((tamedZField c x).im + (tamedZField c y).im)) := by
      simp only [farB3L]; ring
    rw [e, abs_neg, abs_mul, mul_assoc, mul_comm (4 / c)]
    exact mul_le_mul (hd.trans h1) hs (abs_nonneg _) (by positivity)
  have hPhi : LipschitzWith (max Z (Real.toNNReal (4 / c) * Z)) (farB3Phi c) := hZ.prodMk hL
  exact ⟨_, (hPhi.comp (LipschitzWith.prod_fst.comp LipschitzWith.prod_fst)).prodMk
    (hPhi.comp (LipschitzWith.prod_fst.comp LipschitzWith.prod_snd))⟩

private theorem farB3_bound {c : ℝ} (hc : 0 < c) (x : E2) : ‖farB3Drift c x‖ ≤ 2 / c + (2 / c) ^ 2 := by
  have h : ∀ z, ‖farB3Phi c z‖ ≤ 2 / c + (2 / c) ^ 2 := by
    intro z
    have h1 := norm_tamedZField_le hc z
    have h2 := (Complex.abs_im_le_norm _).trans h1
    have h0 : 0 ≤ 2 / c := by positivity
    rw [Prod.norm_def]
    refine max_le (h1.trans (le_add_of_nonneg_right (sq_nonneg _))) ?_
    simp only [farB3Phi, farB3L, norm_neg, Real.norm_eq_abs, abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) h2 2).trans (le_add_of_nonneg_left h0)
  rw [Prod.norm_def]
  exact max_le (h _) (h _)

/-- Where the taming does not act, the tamed drift of one point is the drift of the flow. -/
private theorem farB3Phi_eq {c : ℝ} {z : ℂ} (h : c ≤ z.im) : farB3Phi c z = (2 / z, -4 * z.im ^ 2 / ‖z‖ ^ 4) := by
  have e : tamedZField c z = 2 / z := by rw [tamedZField, FwdHolo.proj_of_le h]
  refine Prod.ext e ?_
  show -((tamedZField c z).im) ^ 2 = -4 * z.im ^ 2 / ‖z‖ ^ 4
  rw [e, FwdClock.im_two_div]
  ring

/-- While a point is at height at least `c`, the tamed flow is the Loewner flow, and the integral of the tamed drift is the
logarithm of the conformal radius. -/
private theorem farB3_agree {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) {c : ℝ} (hc : 0 < c) {a : ℂ} (ha : 0 < a.im)
    {T : ℝ} (hT : 0 ≤ T) (him : c ≤ (fwdMap W T a).im) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    tamedZ W c a t = fwdMap W t a ∧
      Real.log a.im + (∫ r in (0 : ℝ)..t, farB3L c (tamedZ W c a r)) = FwdClock.fwdLogCR W t a := by
  have hne : fwdMap W T a ≠ 0 := by
    intro h
    rw [h, Complex.zero_im] at him
    linarith
  have hsol : ∃ u, IsForwardSol W a T u := by
    by_contra h
    exact hne (dite_eq_right h)
  obtain ⟨u0, hu0⟩ := hsol
  have hu := FwdClock.isForwardSol_fwdMap hW ha hu0
  have hanti : AntitoneOn (fun s => (fwdMap W s a).im) (Icc 0 T) := by
    refine FwdClock.antitoneOn_Icc_of_hasDerivWithinAt (fun s hs => FwdClock.sol_hasDerivWithinAt_im hu hs) fun s _ => ?_
    rw [FwdClock.im_two_div]
    have := FwdClock.sol_im_pos hW ha hu (t := s) (Ioo_subset_Icc_self ‹_›)
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  have himt : ∀ s ∈ Icc (0 : ℝ) T, c ≤ (fwdMap W s a).im := fun s hs => him.trans (hanti hs ⟨hT, le_rfl⟩ hs.2)
  have hZ := tamedZ_eq_fwdMap hW hc hT ha ⟨u0, hu0⟩ himt
  refine ⟨hZ t ht, ?_⟩
  have hd : ∀ s ∈ Icc (0 : ℝ) T, HasDerivWithinAt (fun r => FwdClock.fwdLogCR W r a) (farB3L c (tamedZ W c a s)) (Icc 0 T) s := by
    intro s hs
    refine (FwdClock.hasDerivWithinAt_fwdLogCR hW ha ⟨u0, hu0⟩ hs).congr_deriv ?_
    rw [hZ s hs]
    exact (congrArg Prod.snd (farB3Phi_eq (himt s hs))).symm
  have hcont : ContinuousOn (fun s => farB3L c (tamedZ W c a s)) (Icc 0 T) :=
    ((((Complex.continuous_im.comp (continuous_tamedZField hc)).pow 2).neg).comp_continuousOn
      (continuousOn_tamedZ hW hc hT a) :)
  have hftc : (∫ r in (0 : ℝ)..t, farB3L c (tamedZ W c a r)) =
      FwdClock.fwdLogCR W t a - FwdClock.fwdLogCR W 0 a := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun s => FwdClock.fwdLogCR W s a) ht.1
      (fun s hs => ?_) (fun s hs => ?_) ?_
    · exact ((hd s ⟨hs.1, hs.2.trans ht.2⟩).continuousWithinAt).mono (Icc_subset_Icc_right ht.2)
    · exact (hd s ⟨hs.1.le, hs.2.le.trans ht.2⟩).hasDerivAt (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))
    · exact (hcont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have h0 : FwdClock.fwdLogCR W 0 a = Real.log a.im := by
    have e : fwdMap W 0 a = a := by
      have := FwdHolo.sol_zero hu hT
      simpa [hW0] using this
    simp [FwdClock.fwdLogCR, logDerivFwd, e]
  rw [hftc, h0]
  ring

private theorem farB3_pair {f : ℝ → ℂ × ℝ} {g : ℝ → ℂ × ℝ} (hf : Continuous f) (hg : Continuous g) (x y : ℝ) :
    (∫ r in x..y, ((f r, g r) : E2)) = (∫ r in x..y, f r, ∫ r in x..y, g r) := by
  have h := (hf.prodMk hg).intervalIntegrable (μ := volume) x y
  exact Prod.ext ((ContinuousLinearMap.fst ℝ (ℂ × ℝ) (ℂ × ℝ)).intervalIntegral_comp_comm h).symm
    ((ContinuousLinearMap.snd ℝ (ℂ × ℝ) (ℂ × ℝ)).intervalIntegral_comp_comm h).symm

/-- The state of one point with the tamed flow. -/
private def farB3V {Ω : Type*} [MeasurableSpace Ω] (κ c : ℝ) (B : ℝ≥0 → Ω → ℝ) (a : ℂ) (t : ℝ≥0) (ω : Ω) : ℂ × ℝ :=
  (fzZ κ c B a t ω, Real.log a.im + ∫ r in (0 : ℝ)..t, farB3L c (fzZ κ c B a r.toNNReal ω))

private theorem farB3_path {Ω : Type*} [MeasurableSpace Ω] {κ c : ℝ} {B : ℝ≥0 → Ω → ℝ} (hBc : ∀ ω, Continuous (B · ω)) (hc : 0 < c)
    (a : ℂ) (ω : Ω) : Continuous fun r : ℝ => fzZ κ c B a r.toNNReal ω :=
  (continuous_tamedZ_nnreal (continuous_drive_path hBc ω) hc a).comp continuous_real_toNNReal

/-- The equation of the state of one point. -/
private theorem farB3V_eq {Ω : Type*} [MeasurableSpace Ω] {κ c : ℝ} {B : ℝ≥0 → Ω → ℝ} (hBc : ∀ ω, Continuous (B · ω)) (hc : 0 < c)
    (a : ℂ) (ω : Ω) (t : ℝ≥0) :
    farB3V κ c B a t ω = (a, Real.log a.im) + (∫ r in (0 : ℝ)..t, farB3Phi c (fzZ κ c B a r.toNNReal ω))
      + B t ω • fzNoise κ := by
  have hZc := farB3_path (κ := κ) hBc hc a ω
  have h1 : Continuous fun r : ℝ => tamedZField c (fzZ κ c B a r.toNNReal ω) := (continuous_tamedZField hc).comp hZc
  have h2 : Continuous fun r : ℝ => farB3L c (fzZ κ c B a r.toNNReal ω) :=
    (((Complex.continuous_im.comp (continuous_tamedZField hc)).pow 2).neg).comp hZc
  have hint := (h1.prodMk h2).intervalIntegrable (μ := volume) 0 t
  have hfst : (∫ r in (0 : ℝ)..t, farB3Phi c (fzZ κ c B a r.toNNReal ω)).1 =
      ∫ r in (0 : ℝ)..t, tamedZField c (fzZ κ c B a r.toNNReal ω) :=
    ((ContinuousLinearMap.fst ℝ ℂ ℝ).intervalIntegral_comp_comm hint).symm
  have hsnd : (∫ r in (0 : ℝ)..t, farB3Phi c (fzZ κ c B a r.toNNReal ω)).2 =
      ∫ r in (0 : ℝ)..t, farB3L c (fzZ κ c B a r.toNNReal ω) :=
    ((ContinuousLinearMap.snd ℝ ℂ ℝ).intervalIntegral_comp_comm hint).symm
  refine Prod.ext ?_ ?_
  · simp only [farB3V, Prod.fst_add, Prod.smul_fst, fzNoise, hfst]
    have hZ : fzZ κ c B a t ω = a - (drive κ B ω) t + ∫ s in (0 : ℝ)..t, 2 / FwdHolo.proj c (tamedZ (drive κ B ω) c a s) :=
      tamedZ_eq (continuous_drive_path hBc ω) hc a t.coe_nonneg
    have hi : (∫ r in (0 : ℝ)..t, tamedZField c (fzZ κ c B a r.toNNReal ω)) =
        ∫ s in (0 : ℝ)..t, 2 / FwdHolo.proj c (tamedZ (drive κ B ω) c a s) := by
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le t.coe_nonneg] at hr
      simp only [fzZ, tamedZField, Real.coe_toNNReal r hr.1]
    rw [hZ, hi]
    simp only [drive, Real.toNNReal_coe, Complex.real_smul]
    push_cast
    ring
  · simp only [farB3V, Prod.snd_add, Prod.smul_snd, fzNoise, smul_zero, add_zero, hsnd]

/-- **The same for two points under the Loewner flow** driven by `√κ B`, for every smooth function `F` of the state with
`LF ≤ 0` on a compact set `K` in which the state stays from `σ` to `τ`. -/
theorem flow_le {κ : ℝ} (hκ : 0 < κ) {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ} (hS : Thm18Asm.LWFar.SMSetup P B 𝓕)
    {F : E2 → ℝ} (hF : ContDiffOn ℝ 3 F fzO2) {K : Set E2} (hK : IsCompact K) (hKO : K ⊆ fzO2)
    (hLF : ∀ x ∈ K, dynkinGen farDrift (fzNoise2 κ) F x ≤ 0) {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im)
    {σ τ : Ω → ℝ≥0} (hσ : IsStoppingTime 𝓕 (fun ω => (σ ω : WithTop ℝ≥0)))
    (hτ : IsStoppingTime 𝓕 (fun ω => (τ ω : WithTop ℝ≥0))) (T : ℝ≥0) (hστ : ∀ ω, σ ω ≤ τ ω) (hτT : ∀ ω, τ ω ≤ T)
    {A : Set Ω} (hA : MeasurableSet[hσ.measurableSpace] A)
    (hUK : ∀ ω ∈ A, ∀ t : ℝ≥0, σ ω ≤ t → t ≤ τ ω → farState (drive κ B ω) z w t ∈ K) :
    IntegrableOn (fun ω => F (farState (drive κ B ω) z w (σ ω))) A P ∧
      IntegrableOn (fun ω => F (farState (drive κ B ω) z w (τ ω))) A P ∧
      ∫ ω in A, F (farState (drive κ B ω) z w (τ ω)) ∂P ≤ ∫ ω in A, F (farState (drive κ B ω) z w (σ ω)) ∂P := by
  -- both heights are at least `c` on `K`
  obtain ⟨c, hc, hcK⟩ : ∃ c > 0, ∀ x ∈ K, c ≤ x.1.1.im ∧ c ≤ x.2.1.im := by
    rcases K.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · have hm : Continuous fun x : E2 => min x.1.1.im x.2.1.im :=
        (Complex.continuous_im.comp (continuous_fst.comp continuous_fst)).min
          (Complex.continuous_im.comp (continuous_fst.comp continuous_snd))
      obtain ⟨x0, hx0, hmin⟩ := hK.exists_isMinOn h hm.continuousOn
      exact ⟨min x0.1.1.im x0.2.1.im, lt_min (hKO hx0).1 (hKO hx0).2.1, fun x hx => le_min_iff.1 (hmin hx)⟩
  set U : ℝ≥0 → Ω → E2 := fun t ω => (farB3V κ c B z t ω, farB3V κ c B w t ω) with hUdef
  have hU : ∀ ω (t : ℝ≥0), U t ω = ((z, Real.log z.im), (w, Real.log w.im))
      + (∫ r in (0 : ℝ)..t, farB3Drift c (U r.toNNReal ω)) + B t ω • fzNoise2 κ := by
    intro ω t
    have hcont : ∀ a : ℂ, Continuous fun r : ℝ => farB3Phi c (fzZ κ c B a r.toNNReal ω) := fun a =>
      ((continuous_tamedZField hc).prodMk (((Complex.continuous_im.comp (continuous_tamedZField hc)).pow 2).neg)).comp
        (farB3_path hS.cont hc a ω)
    have hi : (∫ r in (0 : ℝ)..t, farB3Drift c (U r.toNNReal ω)) =
        (∫ r in (0 : ℝ)..t, farB3Phi c (fzZ κ c B z r.toNNReal ω),
          ∫ r in (0 : ℝ)..t, farB3Phi c (fzZ κ c B w r.toNNReal ω)) :=
      farB3_pair (hcont z) (hcont w) 0 t
    rw [hi]
    exact Prod.ext (farB3V_eq hS.cont hc z ω t) (farB3V_eq hS.cont hc w ω t)
  -- up to the time `τ` the tamed state is the state of the flow
  have hagree : ∀ ω ∈ A, ∀ t : ℝ≥0, t ≤ τ ω → U t ω = farState (drive κ B ω) z w t := by
    intro ω hω t ht
    have hτK := hcK _ (hUK ω hω (τ ω) (hστ ω) le_rfl)
    have hW := continuous_drive_path (κ := κ) hS.cont ω
    have hW0 : drive κ B ω 0 = 0 := by simp [drive, hS.zero ω]
    have h1 : ∀ a : ℂ, 0 < a.im → c ≤ (fwdMap (drive κ B ω) (τ ω) a).im →
        farB3V κ c B a t ω = (fwdMap (drive κ B ω) t a, FwdClock.fwdLogCR (drive κ B ω) t a) := by
      intro a ha him
      have htm : (t : ℝ) ∈ Icc (0 : ℝ) (τ ω) := ⟨t.coe_nonneg, by exact_mod_cast ht⟩
      have h := farB3_agree hW hW0 hc ha (τ ω).coe_nonneg him htm
      refine Prod.ext h.1 ?_
      show Real.log a.im + (∫ r in (0 : ℝ)..t, farB3L c (fzZ κ c B a r.toNNReal ω)) = _
      rw [← h.2]
      congr 1
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le t.coe_nonneg] at hr
      simp only [fzZ, Real.coe_toNNReal r hr.1]
    exact Prod.ext (h1 z hz hτK.1) (h1 w hw hτK.2)
  -- on `K` the tamed drift is the drift of the flow
  have hLF' : ∀ x ∈ K, dynkinGen (farB3Drift c) (fzNoise2 κ) F x ≤ 0 := by
    intro x hx
    have hb : farB3Drift c x = farDrift x :=
      Prod.ext (farB3Phi_eq (hcK x hx).1) (farB3Phi_eq (hcK x hx).2)
    have h := hLF x hx
    rwa [dynkinGen, ← hb] at h
  have hBad : ∀ t, Measurable[𝓕 t] (B t) := by
    intro t
    have h1 : Measurable[𝓕 t] (fun ω (r : Set.Iic t) => B r ω) := by
      rw [hS.natural t]
      exact comap_measurable _
    have h2 : Measurable fun g : Set.Iic t → ℝ => g ⟨t, le_refl t⟩ := measurable_pi_apply _
    exact h2.comp h1
  obtain ⟨Lb, hLb⟩ := farB3_lip hc
  have h := dynkin_le hS.brownian.toIsPreBrownianReal hS.cont 𝓕 hBad (fun t => (hS.natural t).le) hLb
    (farB3_bound hc) hU isOpen_fzO2 hK hKO hF hLF' hσ hτ T hστ hτT hA
    (fun ω hω t h1 h2 => by rw [hagree ω hω t h2]; exact hUK ω hω t h1 h2)
  have hA' : MeasurableSet A := hσ.measurableSpace_le _ hA
  have eσ : EqOn (fun ω => F (U (σ ω) ω)) (fun ω => F (farState (drive κ B ω) z w (σ ω))) A := fun ω hω =>
    congrArg F (hagree ω hω (σ ω) (hστ ω))
  have eτ : EqOn (fun ω => F (U (τ ω) ω)) (fun ω => F (farState (drive κ B ω) z w (τ ω))) A := fun ω hω =>
    congrArg F (hagree ω hω (τ ω) le_rfl)
  refine ⟨h.1.congr_fun eσ hA', h.2.1.congr_fun eτ hA', ?_⟩
  rw [← setIntegral_congr_fun hA' eσ, ← setIntegral_congr_fun hA' eτ]
  exact h.2.2

end MoT.N23
