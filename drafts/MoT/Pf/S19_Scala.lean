import MoT.SfcCone
import MoT.Pf.S17_N7c
import IGBlueprint.Lib.N1_1Lift
import IGBlueprint.Lib.CurvePartClock
import IGBlueprint.Lib.N47_2FinPasClk
import IGBlueprint.Lib.N4_7Inv
import QuantumZipper.Proofs.LQG.LocalRule

/-!
# 19.N19.7, scaling, first part: the length of a walk under `h + b` and under a change of the plane

Adding the constant `b` to the field multiplies the common length of a walk by `exp (γ b / 2)`. A similarity `z ↦ a z` applied
to the field and undone on the curves keeps the increment of the lengths between two walks.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Sfc
open scoped NNReal ENNReal Real Classical unitInterval

namespace MoT.Pf.S19_Scal

open IGBlueprint.Lib

/-! ## The densities of `h + b` -/

theorem mollifier_contDiff : ContDiff ℝ (⊤ : ℕ∞) radialMollifier := by
  have e : radialMollifier = fun z : ℂ => expNegInvGlue (1 - ‖z‖ ^ 2) := by
    funext z
    unfold radialMollifier expNegInvGlue
    have hn := norm_nonneg z
    by_cases h : ‖z‖ < 1
    · rw [ite_eq_left h, ite_eq_right (by nlinarith)]
    · rw [ite_eq_right h, ite_eq_left (by nlinarith)]
  rw [e]
  exact expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))

theorem mollifier_eq_zero {z : ℂ} (h : 1 ≤ ‖z‖) : radialMollifier z = 0 := by
  unfold radialMollifier
  exact ite_eq_right (not_lt.2 h)

theorem mollifier_nonneg (z : ℂ) : 0 ≤ radialMollifier z := by
  unfold radialMollifier
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

/-- The integral of a scaled and moved mollifier is positive. -/
theorem integral_moll_pos (k : ℝ) (hk : 1 ≤ k) (p : ℂ) : 0 < ∫ w : ℂ, radialMollifier (k * (w - p)) := by
  have hk0 : (0 : ℝ) < k := one_pos.trans_le hk
  have hc : Continuous fun w : ℂ => radialMollifier (k * (w - p)) :=
    mollifier_contDiff.continuous.comp (continuous_const.mul (continuous_id.sub continuous_const))
  refine hc.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := p) ?_ (fun w => mollifier_nonneg _) ?_
  · refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall p 1) fun w hw => ?_
    by_contra h
    rw [Metric.mem_closedBall, dist_eq_norm, not_le] at h
    refine hw (mollifier_eq_zero ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hk0.le]
    nlinarith [norm_nonneg (w - p)]
  · rw [sub_self, mul_zero]
    unfold radialMollifier
    rw [ite_eq_left (by simp)]
    exact (Real.exp_pos _).ne'

theorem integral_edge : ∫ w : ℂ, edgeBump w = 1 := by
  have h := integral_moll_pos 4 (by norm_num) (Complex.I / 2)
  simp only [Complex.ofReal_ofNat] at h
  unfold edgeBump
  rw [integral_div]
  exact div_self h.ne'

theorem integral_atScale (ρ : ℂ → ℝ) (x : ℂ) (s : ℝ) : ∫ w, atScale ρ x s w = ∫ w, ρ w := by
  unfold atScale
  rw [integral_const_mul, integral_sub_right_eq_self (μ := volume) (fun w => ρ ((Real.exp s : ℂ) * w)) x]
  have : (fun w : ℂ => ρ ((Real.exp s : ℂ) * w)) = fun w => ρ (Real.exp s • w) := by
    funext w
    rw [Complex.real_smul]
  rw [this, Measure.integral_comp_smul, Complex.finrank_real_complex, smul_eq_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Real.exp s ^ 2)⁻¹), ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero 2 (Real.exp_pos s).ne'), one_mul]

theorem asTest_atScale {U : Window} {ρ : ℂ → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) {K : Set ℂ} (hK : IsCompact K)
    (hsupp : ∀ w, ρ w ≠ 0 → w ∈ K) {x : ℂ} {s : ℝ} (hsub : ∀ w ∈ K, x + (Real.exp (-s) : ℂ) * w ∈ points U) (z : ℂ) :
    asTest U (atScale ρ x s) z = atScale ρ x s z := by
  set L : ℂ → ℂ := fun w => x + (Real.exp (-s) : ℂ) * w
  have hL : IsCompact (L '' K) := hK.image (by fun_prop)
  have hmem : ∀ w, atScale ρ x s w ≠ 0 → w ∈ L '' K := fun w hw => by
    refine ⟨(Real.exp s : ℂ) * (w - x), hsupp _ fun h0 => hw (by rw [atScale, h0, mul_zero]), ?_⟩
    have he : (Real.exp (-s) : ℂ) * (Real.exp s : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one]
    show x + (Real.exp (-s) : ℂ) * ((Real.exp s : ℂ) * (w - x)) = w
    rw [← mul_assoc, he]; ring
  have hts : tsupport (atScale ρ x s) ⊆ L '' K := closure_minimal hmem hL.isClosed
  refine IGBlueprint.Lib.N4_7Inv.asTest_apply_of _ ?_ (HasCompactSupport.of_support_subset_isCompact hL hmem)
    (hts.trans ?_) z
  · have hlin : ContDiff ℝ (⊤ : ℕ∞) fun w : ℂ => (Real.exp s : ℂ) * (w - x) :=
      contDiff_const.mul (contDiff_id.sub contDiff_const)
    exact contDiff_const.mul (hρ.comp hlin)
  · rintro _ ⟨w, hw, rfl⟩
    exact hsub w hw

/-- A constant paired with a scaled bump of total mass one. -/
theorem const_atScale {U : Window} (c : ℝ) {ρ : ℂ → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (h1 : ∫ w, ρ w = 1)
    {K : Set ℂ} (hK : IsCompact K) (hsupp : ∀ w, ρ w ≠ 0 → w ∈ K) {x : ℂ} {s : ℝ}
    (hsub : ∀ w ∈ K, x + (Real.exp (-s) : ℂ) * w ∈ points U) :
    regular U (fun _ => c) (asTest U (atScale ρ x s)) = c := by
  rw [Lib.N25_2.regular_apply (continuousOn_const.locallyIntegrableOn U.isOpen.measurableSet)]
  simp only [asTest_atScale hρ hK hsupp hsub]
  rw [integral_const_mul, integral_atScale, h1, mul_one]

theorem lenDens_const (γ c : ℝ) (h : HField) (s x : ℝ) :
    lenDens γ (h + regular hWin fun _ => c) s x = Real.exp (γ / 2 * c) * lenDens γ h s x := by
  unfold lenDens
  have e : (h + regular hWin fun _ => c) (asTest hWin (atScale edgeBump x s)) =
      h (asTest hWin (atScale edgeBump x s)) + c := by
    change h _ + regular hWin (fun _ => c) _ = _
    congr 1
    refine const_atScale (ρ := edgeBump) c
      ((mollifier_contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).div_const _)
      integral_edge (isCompact_closedBall (Complex.I / 2) (1 / 4)) (fun w hw => ?_) (fun w hw => ?_)
    · by_contra h'
      rw [Metric.mem_closedBall, dist_eq_norm, not_le] at h'
      refine hw ?_
      rw [edgeBump, mollifier_eq_zero (by rw [norm_mul]; simp; linarith), zero_div]
    · rw [Metric.mem_closedBall, dist_eq_norm] at hw
      have h2 := (Complex.abs_im_le_norm _).trans hw
      rw [Complex.sub_im, Complex.div_ofNat_im, Complex.I_im, abs_le] at h2
      show 0 < ((x : ℂ) + (Real.exp (-s) : ℂ) * w).im
      rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul]
      exact mul_pos (Real.exp_pos _) (by linarith [h2.1])
  rw [e, mul_add (γ / 2), Real.exp_add (γ / 2 * h _)]
  ring

theorem lenSeq_const (γ c : ℝ) (h : HField) :
    lenSeq γ (h + regular hWin fun _ => c) = fun j => ENNReal.ofReal (Real.exp (γ / 2 * c)) • lenSeq γ h j := by
  funext j
  unfold lenSeq lenApp
  rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  funext z
  rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  simp_rw [lenDens_const]
  rw [intervalIntegral.integral_const_mul]
  ring

theorem vagueR_smul {U : Set ℝ} {μs : ℕ → Measure ℝ} {μ : Measure ℝ} (H : QuantumZipper.IsVagueLimitOnR U μs μ)
    {k : ℝ≥0∞} (hk : k ≠ ⊤) : QuantumZipper.IsVagueLimitOnR U (fun j => k • μs j) (k • μ) := by
  refine ⟨by rw [Measure.smul_apply, H.1, smul_zero], fun K hK hKU => ?_, fun f hf hc hs => ?_⟩
  · rw [Measure.smul_apply]
    exact ENNReal.mul_lt_top hk.lt_top (H.2.1 K hK hKU)
  · simp only [integral_smul_measure]
    exact (H.2.2 f hf hc hs).const_smul _

/-! ## The charts of a shore -/

theorem exists_time (A : Curve) (hA : A.start ≠ A.finish) (Φ : Sph ≃ₜ Sph) :
    ∃ e : ℝ ≃o ℝ, e 0 = 0 ∧ e 1 = 1 ∧ ∀ t, (A.map Φ).run (e t) = Φ (A.run t) := by
  set p : RawCurve := ⟨fun u => Φ (A.rep u), Φ.continuous.comp A.rep.continuous⟩ with hp
  have hrun : ∀ u : I, A.run u = A.rep u := fun u => by
    unfold Curve.run
    rw [dite_eq_left u.2]
  have hmap : A.map Φ = Curve.ofRaw p := by
    unfold Curve.map Curve.ofFun
    congr 1
    have h : ∃ q : RawCurve, ∀ u, q u = (Φ ∘ A.run) u := ⟨p, fun u => by simp [hp, hrun]⟩
    refine ContinuousMap.ext fun u => ?_
    rw [Classical.epsilon_spec h u]
    simp [hp, hrun]
  have hne : A.rep 0 ≠ A.rep 1 := by
    have h0 := hrun 0
    have h1 := hrun 1
    rw [Icc.coe_zero] at h0
    rw [Icc.coe_one] at h1
    rw [← h0, ← h1]
    exact hA
  have hL : 0 < Curve.clock p 1 := by
    rcases (N4_3Rep.clock_nonneg p 1).lt_or_eq with h | h
    · exact h
    · exfalso
      have h01 := N4_3Rep.eq_of_clock_eq p (zero_le_one : (0 : I) ≤ 1)
        (by rw [N4_3Rep.clock_zero, ← h])
      exact hne (Φ.injective h01)
  set f : I → I := N4_3Rep.Phi p with hf
  have hinj : Function.Injective f := by
    intro a b hab
    wlog h : a ≤ b generalizing a b
    · exact (this hab.symm (le_of_not_ge h)).symm
    have hc : ∀ t : I, a ≤ t → t ≤ b → A.rep t = A.rep a := fun t h1 h2 =>
      Φ.injective (N1_1.const_of_Phi_eq hL h hab ⟨h1, h2⟩)
    rcases h.lt_or_eq with hlt | heq
    · obtain ⟨t, h1, h2, hne⟩ := N1_1.rep_ne_on_interval A (N1_1.Lc_pos_of_ne hA) hlt
      exact absurd (hc t h1 h2) hne
    · exact heq
  have hmono : StrictMono f := (N4_3Rep.Phi_mono p).strictMono_of_injective hinj
  have hsurj : Function.Surjective f := N4_3Rep.Phi_surj p hL
  have hf1 : f 1 = 1 := N4_3Rep.Phi_one p hL
  have hf0 : f 0 = 0 := by
    obtain ⟨a, ha⟩ := hsurj 0
    have h' := hmono.monotone (show (0 : I) ≤ a from a.2.1)
    rw [ha] at h'
    exact le_antisymm h' (f 0).2.1
  let g : ℝ → ℝ := fun t => if h : t ∈ I then (f ⟨t, h⟩ : ℝ) else t
  have hgI : ∀ t (h : t ∈ I), g t = f ⟨t, h⟩ := fun t h => dite_eq_left h
  have hgO : ∀ t, t ∉ I → g t = t := fun t h => dite_eq_right h
  have hg : StrictMono g := by
    intro s t hst
    by_cases hs : s ∈ I <;> by_cases ht : t ∈ I
    · rw [hgI s hs, hgI t ht]
      exact hmono (show (⟨s, hs⟩ : I) < ⟨t, ht⟩ from hst)
    · rw [hgI s hs, hgO t ht]
      have : 1 < t := by
        by_contra h
        exact ht ⟨hs.1.trans hst.le, not_lt.1 h⟩
      exact lt_of_le_of_lt (f _).2.2 this
    · rw [hgO s hs, hgI t ht]
      have : s < 0 := by
        by_contra h
        exact hs ⟨not_lt.1 h, hst.le.trans ht.2⟩
      exact lt_of_lt_of_le this (f _).2.1
    · rw [hgO s hs, hgO t ht]
      exact hst
  have hgs : Function.Surjective g := by
    intro y
    by_cases hy : y ∈ I
    · obtain ⟨a, ha⟩ := hsurj ⟨y, hy⟩
      exact ⟨a, by rw [hgI a a.2, Subtype.coe_eta, ha]⟩
    · exact ⟨y, hgO y hy⟩
  have h0I : (0 : ℝ) ∈ I := unitInterval.zero_mem
  have h1I : (1 : ℝ) ∈ I := unitInterval.one_mem
  have hg0 : g 0 = 0 := by
    rw [hgI 0 h0I]
    exact congrArg Subtype.val hf0
  have hg1 : g 1 = 1 := by
    rw [hgI 1 h1I]
    exact congrArg Subtype.val hf1
  refine ⟨hg.orderIsoOfSurjective g hgs, hg0, hg1, fun t => ?_⟩
  show (A.map Φ).run (g t) = Φ (A.run t)
  have hin : ∀ u : I, (A.map Φ).run (f u) = Φ (A.run u) := fun u => by
    have : (A.map Φ).run (f u) = (A.map Φ).rep (f u) := by
      unfold Curve.run
      rw [dite_eq_left (f u).2]
    rw [this, hmap, hrun]
    exact N1_1.rep_ofRaw_Phi hL u
  by_cases ht : t ∈ I
  · rw [hgI t ht]
    exact hin ⟨t, ht⟩
  · rw [hgO t ht]
    have hout : ∀ B : Curve, B.run t = B.run (if t < 0 then 0 else 1) := by
      intro B
      have h01 : B.run (if t < 0 then 0 else 1) = B.rep (if t < 0 then 0 else 1) := by
        unfold Curve.run
        split_ifs <;> simp
      rw [h01]
      unfold Curve.run
      rw [dite_eq_right ht]
      split_ifs <;> rfl
    rw [hout, hout A]
    split_ifs
    · have := hin 0
      rwa [hf0] at this
    · have := hin 1
      rwa [hf1] at this

/-- A shore chart of a curve which ends at `∞` is a conformal map of the half-plane into the plane. -/
theorem conf_chart {A : Curve} (hA : A.finish = pole) {i : Side} {F : SphereMap} {J : Set ℝ} {u : ℝ → ℝ}
    (h : ShoreChart A i F J u) :
    Conf (localCoord F) hWin ⊤ ∧ ∀ z ∈ points hWin, F (pt z) ≠ pole := by
  obtain ⟨U, hU, ⟨⟨hh, -, hbij, -, hd⟩, -⟩⟩ := h.comp
  have hpole : pole ∈ A.trace := ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [← hA]; rfl⟩
  have hsub : U ⊆ A.traceᶜ := by
    obtain ⟨z, hz, rfl⟩ := hU
    exact connectedComponentIn_subset _ _
  have hhalf : ∀ z ∈ points hWin, pt z ∈ half := fun z hz => ⟨z, hz, rfl⟩
  have hne : ∀ z ∈ points hWin, F (pt z) ≠ pole := fun z hz e => hsub (hbij.mapsTo (hhalf z hz)) (e ▸ hpole)
  refine ⟨⟨fun z hz => (hd z (hhalf z hz) (hne z hz)).differentiableWithinAt, fun z hz w hw e => ?_,
    fun _ _ => trivial⟩, hne⟩
  obtain ⟨x, hx⟩ := OnePoint.ne_infty_iff_exists.1 (hne z hz)
  obtain ⟨y, hy⟩ := OnePoint.ne_infty_iff_exists.1 (hne w hw)
  have hxy : x = y := by
    unfold localCoord at e
    simp only [Function.comp_apply, ← hx, ← hy] at e
    exact e
  have : F (pt z) = F (pt w) := by rw [← hx, ← hy, hxy]
  exact OnePoint.coe_injective (hbij.injOn (hhalf z hz) (hhalf w hw) this)

theorem chart_move {A B : Curve} {Φ : Sph ≃ₜ Sph} {e : ℝ ≃o ℝ} (h0 : e 0 = 0) (h1 : e 1 = 1)
    (hrun : ∀ t, B.run (e t) = Φ (A.run t)) {a v : ℂ} (hΦ : ∀ z, Φ (pt z) = pt (a * z + v)) (hpole : Φ pole = pole)
    {i : Side} {F : SphereMap} {J : Set ℝ} {u : ℝ → ℝ} (h : ShoreChart A i F J u) :
    ShoreChart B i (Φ ∘ F) J (e ∘ u) := by
  obtain ⟨⟨U, hU, ⟨⟨hh, hUr, hbij, hcF, hd⟩, hcl⟩⟩, ho, hco, hcv, hmo, hm, hv⟩ := h
  have himI : e '' unitInterval = unitInterval := by
    show e '' Icc 0 1 = Icc 0 1
    rw [e.image_Icc, h0, h1]
  have htr : B.trace = Φ '' A.trace := by
    unfold Curve.trace
    conv_lhs => rw [← himI]
    rw [image_image, image_image]
    exact image_congr fun t _ => hrun t
  refine ⟨⟨Φ '' U, ?_, ⟨⟨hh, ⟨Φ.isOpenMap _ hUr.1, hUr.2.image _ Φ.continuous.continuousOn⟩, ?_, ?_, ?_⟩,
    Φ.continuous.comp_continuousOn hcl⟩⟩, ho, hco, e.continuous.comp_continuousOn hcv, ?_, ?_, ?_⟩
  · obtain ⟨z, hz, rfl⟩ := hU
    refine ⟨Φ z, ?_, ?_⟩
    · rw [htr, ← image_compl_eq Φ.bijective]
      exact mem_image_of_mem _ hz
    · rw [htr, ← image_compl_eq Φ.bijective]
      exact Φ.image_connectedComponentIn hz
  · exact (Φ.injective.injOn.bijOn_image).comp hbij
  · exact Φ.continuous.comp_continuousOn hcF
  · intro z hz hne
    have hne' : F (pt z) ≠ pole := fun h => hne (by rw [Function.comp_apply, h, hpole])
    have hev : ∀ᶠ w in 𝓝 z, localCoord (Φ ∘ F) w = a * localCoord F w + v := by
      have hopen : IsOpen (pt ⁻¹' (half : Set Sph)) := hh.1.preimage OnePoint.continuous_coe
      have hcont : ContinuousAt (fun w => F (pt w)) z :=
        (hcF.continuousAt (hh.1.mem_nhds hz)).comp OnePoint.continuous_coe.continuousAt
      filter_upwards [hcont.eventually_ne hne'] with w hw
      obtain ⟨y, hy⟩ := OnePoint.ne_infty_iff_exists.1 hw
      show value (Φ (F (pt w))) = a * value (F (pt w)) + v
      rw [← hy]
      show value (Φ (pt y)) = a * value (pt y) + v
      rw [hΦ]
      rfl
    exact (((hd z hz hne').const_mul a).add_const v).congr_of_eventuallyEq hev
  · cases i
    · exact e.strictMono.comp_strictMonoOn (show StrictMonoOn u J from hmo)
    · exact e.strictMono.comp_strictAntiOn (show StrictAntiOn u J from hmo)
  · intro x hx
    have := hm hx
    refine ⟨?_, ?_⟩
    · show 0 < e (u x)
      rw [← h0]; exact e.strictMono this.1
    · show e (u x) < 1
      rw [← h1]; exact e.strictMono this.2
  · intro x hx
    show Φ (F (realPt x)) = B.run (e (u x))
    rw [hv x hx, hrun]

/-! ## The increment of the lengths under `h + b` -/

theorem qLenOn_shift (γ b : ℝ) {V : Set ℝ} (hV : IsOpen V) (h : HField) :
    qLenOn γ V (shift h b) = ENNReal.ofReal (Real.exp (γ / 2 * b)) • qLenOn γ V h := by
  set k : ℝ≥0∞ := ENNReal.ofReal (Real.exp (γ / 2 * b)) with hk
  have k0 : k ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have kt : k ≠ ⊤ := ENNReal.ofReal_ne_top
  have hs : lenSeq γ (shift h b) = fun j => k • lenSeq γ h j := lenSeq_const γ b h
  have hs' : lenSeq γ h = fun j => k⁻¹ • lenSeq γ (shift h b) j := by
    funext j
    rw [hs, smul_smul, ENNReal.inv_mul_cancel k0 kt, one_smul]
  have fwd : ∀ ν, QuantumZipper.IsVagueLimitOnR V (lenSeq γ h) ν →
      QuantumZipper.IsVagueLimitOnR V (lenSeq γ (shift h b)) (k • ν) := fun ν H => by
    rw [hs]
    exact vagueR_smul H kt
  by_cases he : ∃ ν, QuantumZipper.IsVagueLimitOnR V (lenSeq γ h) ν
  · have he' : ∃ ν, QuantumZipper.IsVagueLimitOnR V (lenSeq γ (shift h b)) ν := ⟨_, fwd _ he.choose_spec⟩
    unfold qLenOn
    rw [dite_eq_left he, dite_eq_left he']
    exact QuantumZipper.LocalRule.isVagueLimitOnR_unique hV he'.choose_spec (fwd _ he.choose_spec)
  · have he' : ¬ ∃ ν, QuantumZipper.IsVagueLimitOnR V (lenSeq γ (shift h b)) ν := by
      rintro ⟨ν, H⟩
      refine he ⟨k⁻¹ • ν, ?_⟩
      rw [hs']
      exact vagueR_smul H (ENNReal.inv_ne_top.2 k0)
    unfold qLenOn
    rw [dite_eq_right he, dite_eq_right he', smul_zero]

theorem isCommonLength_shift {γ b : ℝ} {g : PlaneField} {A : Curve} (hA : A.finish = pole) {m : Measure ℝ}
    (hm : IsCommonLength γ g A m) :
    IsCommonLength γ (shift g b) A (ENNReal.ofReal (Real.exp (γ / 2 * b)) • m) := by
  intro i
  refine ⟨by rw [Measure.smul_apply, (hm i).1, smul_zero], fun F J u hc => ?_⟩
  rw [Measure.restrict_smul, (hm i).2 F J u hc, MoT.Pf.S17_N7.chg_shift' (conf_chart hA hc).1,
    qLenOn_shift γ b hc.isOpen, Measure.restrict_smul, Measure.map_smul]
  exact hc.cont.aemeasurable hc.isOpen.measurableSet

/-- The increment of the lengths is multiplied by `exp (γ b / 2)`. -/
theorem netLen_shift {γ b : ℝ} {g : PlaneField} {A B : Curve} (hA : A.finish = pole) (hB : B.finish = pole)
    (cA : IsCommonLength γ g A (wallLen γ g A)) (cB : IsCommonLength γ g B (wallLen γ g B)) :
    netLen γ (shift g b) A B = Real.exp (γ / 2 * b) * netLen γ g A B := by
  unfold netLen
  split_ifs
  · rw [mul_zero]
  rw [wallLen_eq (isCommonLength_shift hA cA), wallLen_eq (isCommonLength_shift hB cB), Measure.smul_apply,
    Measure.smul_apply, smul_eq_mul, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_pos _).le]
  ring

/-! ## The increment of the lengths under a change of the plane -/

def aff (a v : ℂ) (ha : a ≠ 0) : Sph ≃ₜ Sph := ((Homeomorph.mulLeft₀ a ha).trans (Homeomorph.addRight v)).onePointCongr

theorem aff_pt (a v : ℂ) (ha : a ≠ 0) (z : ℂ) : aff a v ha (pt z) = pt (a * z + v) := rfl

theorem aff_pole (a v : ℂ) (ha : a ≠ 0) : aff a v ha pole = pole := rfl

theorem aff_eq (a : ℂ) (ha : a ≠ 0) : ⇑(aff a 0 ha) = atInfinity (mulChart a) := by
  funext z
  induction z using OnePoint.rec with
  | infty => rfl
  | coe w =>
    show pt (a * w + 0) = pt (a * w)
    rw [add_zero]

theorem conf_affine {a : ℂ} (ha : a ≠ 0) (v : ℂ) : Conf (fun z => a * z + v) ⊤ ⊤ where
  diff := ((differentiable_id.const_mul a).add_const v).differentiableOn
  inj := fun _ _ _ _ e => mul_left_cancel₀ ha (add_right_cancel e)
  maps _ _ := trivial

/-- A common length of a curve for the changed field gives one of the moved curve for the field. -/
theorem isCommonLength_move {γ : ℝ} {h : PlaneField} {A' : Curve} {a v : ℂ} (ha : a ≠ 0) (hf : A'.finish = pole)
    {e : ℝ ≃o ℝ} (e0 : e 0 = 0) (e1 : e 1 = 1) (hrun : ∀ t, (A'.map (aff a v ha)).run (e t) = aff a v ha (A'.run t))
    {ν : Measure ℝ} (hL : IsCommonLength γ (chg γ ⊤ (fun z => a * z + v) h) A' ν) :
    IsCommonLength γ h (A'.map (aff a v ha)) (ν.map e) := by
  set g := chg γ ⊤ (fun z => a * z + v) h with hgdef
  set Φ := aff a v ha with hΦ
  set A := A'.map Φ with hA
  have hfin : A.finish = pole := by
    have := hrun 1
    rw [e1] at this
    show A.run 1 = pole
    rw [this, show A'.run 1 = pole from hf]
    rfl
  have hback : ∀ t, A'.run (e.symm t) = Φ.symm (A.run t) := fun t => by
    have := hrun (e.symm t)
    rw [e.apply_symm_apply] at this
    rw [this, Φ.symm_apply_apply]
  have hΦpole : Φ pole = pole := aff_pole a v ha
  have hsymm : ∀ z, Φ.symm (pt z) = pt (a⁻¹ * z + -(a⁻¹ * v)) := fun z => by
    rw [Φ.symm_apply_eq, hΦ, aff_pt]
    congr 1
    field_simp
    ring
  have hsymmpole : Φ.symm pole = pole := by rw [Φ.symm_apply_eq, hΦpole]
  have es0 : e.symm 0 = 0 := by rw [e.symm_apply_eq, e0]
  have es1 : e.symm 1 = 1 := by rw [e.symm_apply_eq, e1]
  set m : Measure ℝ := ν.map e with hm
  have hem : Measurable e := e.continuous.measurable
  have hmap : ∀ s, MeasurableSet s → m s = ν (e ⁻¹' s) := fun s hs => Measure.map_apply hem hs
  have hpre : ∀ s : Set ℝ, e ⁻¹' s = e.symm '' s := fun s => by
    ext t
    constructor
    · exact fun ht => ⟨e t, ht, e.symm_apply_apply t⟩
    · rintro ⟨x, hx, rfl⟩
      rwa [mem_preimage, e.apply_symm_apply]
  intro i
  constructor
  · have hsub : e ⁻¹' (seen A i)ᶜ ⊆ (seen A' i)ᶜ := by
      intro t ht hmem
      obtain ⟨F, J, u, hc, x, hx, rfl⟩ := hmem
      exact ht ⟨_, J, _, chart_move e0 e1 hrun (fun z => aff_pt a v ha z) hΦpole hc, x, hx, rfl⟩
    have hms : MeasurableSet (seen A i) := by
      have : seen A i = ⋃ p : {p : SphereMap × Set ℝ × (ℝ → ℝ) // ShoreChart A i p.1 p.2.1 p.2.2},
          p.1.2.2 '' p.1.2.1 := by
        ext t
        simp only [seen, mem_ofPred_eq, mem_iUnion]
        exact ⟨fun ⟨F, J, u, q1, q2⟩ => ⟨⟨(F, J, u), q1⟩, q2⟩, fun ⟨p, hp⟩ => ⟨_, _, _, p.2, hp⟩⟩
      rw [this]
      exact (isOpen_iUnion fun p => p.2.isOpen_image).measurableSet
    rw [hmap _ hms.compl]
    exact measure_mono_null hsub (hL i).1
  · intro F J u hc
    have hc' : ShoreChart A' i (Φ.symm ∘ F) J (e.symm ∘ u) := chart_move es0 es1 hback hsymm hsymmpole hc
    have key := (hL i).2 _ _ _ hc'
    have hcf := conf_chart (hf) hc'
    have hcF := conf_chart hfin hc
    have heq : EqOn ((fun z => a * z + v) ∘ localCoord (Φ.symm ∘ F)) (localCoord F) (points hWin) := by
      intro z hz
      obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 (hcF.2 z hz)
      show a * value (Φ.symm (F (pt z))) + v = value (F (pt z))
      rw [← hw]
      show a * value (Φ.symm (pt w)) + v = value (pt w)
      rw [hsymm]
      show a * (a⁻¹ * w + -(a⁻¹ * v)) + v = w
      field_simp
      ring
    have hchg : chg γ hWin (localCoord (Φ.symm ∘ F)) g = chg γ hWin (localCoord F) h := by
      rw [hgdef, MoT.chg_comp γ (conf_affine ha v) hcf.1]
      refine IGBlueprint.Lib.N21_2Fin.pullAdd_congr_window h heq fun z hz => ?_
      have hd := heq.deriv hWin.isOpen hz
      simp only [corr, hd]
    rw [hchg] at key
    have hJ : MeasurableSet J := hc.isOpen.measurableSet
    have hmJ : MeasurableSet (u '' J) := (hc.isOpen_image).measurableSet
    have hae : AEMeasurable (e.symm ∘ u) ((qLenOn γ J (chg γ hWin (localCoord F) h)).restrict J) :=
      e.symm.continuous.measurable.comp_aemeasurable (hc.cont.aemeasurable hJ)
    rw [hm, Measure.restrict_map hem hmJ, hpre, ← image_comp, key,
      AEMeasurable.map_map_of_aemeasurable hem.aemeasurable hae]
    congr 1
    funext x
    exact e.apply_symm_apply (u x)

/-- The part of the moved curve from the moved time is the moved part. -/
theorem part_move {A : Curve} {Φ : Sph ≃ₜ Sph} {e : ℝ ≃o ℝ} (h1 : e 1 = 1) (hrun : ∀ t, (A.map Φ).run (e t) = Φ (A.run t))
    {s : ℝ} (hs : s < 1) : (A.map Φ).part (e s) 1 = (A.part s 1).map Φ := by
  have hc : Continuous A.run := IGBlueprint.Lib.N17_2Window.continuous_run A
  have hcm : Continuous (A.map Φ).run := IGBlueprint.Lib.N17_2Window.continuous_run _
  have hes : e s < 1 := by rw [← h1]; exact e.strictMono hs
  have r : (A.part s 1).map Φ = Curve.ofFun (fun u => Φ (A.run (s + (1 - s) * u))) :=
    IGBlueprint.Lib.N47_2Fin.map_ofFun (F := fun u => A.run (s + (1 - s) * u)) (hc.comp (by fun_prop)).continuousOn
      Φ.continuous.continuousOn
  set φ : ℝ → ℝ := fun u => (e (s + (1 - s) * u) - e s) / (1 - e s) with hφ
  have hd : (0 : ℝ) < 1 - e s := by linarith
  have hφm : Monotone φ := fun u v huv => by
    refine div_le_div_of_nonneg_right (sub_le_sub_right (e.monotone ?_) _) hd.le
    have := mul_le_mul_of_nonneg_left huv (show (0 : ℝ) ≤ 1 - s by linarith)
    linarith
  have h0 : φ 0 = 0 := by simp [hφ]
  have h1' : φ 1 = 1 := by
    have : s + (1 - s) * 1 = 1 := by ring
    simp only [hφ, this, h1]
    exact div_self hd.ne'
  have he : (fun u => Φ (A.run (s + (1 - s) * u))) = (fun u => (A.map Φ).run (e s + (1 - e s) * u)) ∘ φ := by
    funext u
    have : e s + (1 - e s) * φ u = e (s + (1 - s) * u) := by
      rw [hφ]
      field_simp
      ring
    rw [Function.comp_apply, this, hrun]
  rw [r, he]
  refine (IGBlueprint.Lib.N5_2.ofFun_comp (F := fun u => (A.map Φ).run (e s + (1 - e s) * u))
    (hcm.comp (by fun_prop)).continuousOn (fun u hu => ?_) ?_ (hφm.monotoneOn _) h0 h1').symm
  · exact ⟨h0 ▸ hφm hu.1, h1' ▸ hφm hu.2⟩
  · exact (((e.continuous.comp (by fun_prop)).sub continuous_const).div_const _).continuousOn

theorem part_map_symm (A : Curve) (s : ℝ) (Φ : Sph ≃ₜ Sph) : ((A.part s 1).map Φ).map Φ.symm = A.part s 1 := by
  have hc : Continuous fun u => A.run (s + (1 - s) * u) :=
    (IGBlueprint.Lib.N17_2Window.continuous_run A).comp (by fun_prop)
  have r : (A.part s 1).map Φ = Curve.ofFun (fun u => Φ (A.run (s + (1 - s) * u))) :=
    IGBlueprint.Lib.N47_2Fin.map_ofFun (F := fun u => A.run (s + (1 - s) * u)) hc.continuousOn Φ.continuous.continuousOn
  rw [r, IGBlueprint.Lib.N47_2Fin.map_ofFun (F := fun u => Φ (A.run (s + (1 - s) * u)))
    (Φ.continuous.comp hc).continuousOn Φ.symm.continuous.continuousOn]
  unfold Curve.part
  congr 1
  funext u
  exact Φ.symm_apply_apply _

/-- The first permanent merger of two moved curves. -/
theorem merger_move {A B : Curve} {Φ : Sph ≃ₜ Sph} {eA eB : ℝ ≃o ℝ} (a0 : eA 0 = 0) (a1 : eA 1 = 1) (b0 : eB 0 = 0)
    (b1 : eB 1 = 1) (arun : ∀ t, (A.map Φ).run (eA t) = Φ (A.run t)) (brun : ∀ t, (B.map Φ).run (eB t) = Φ (B.run t))
    (hm : IsLeast (A.tailPairs B) (A.merger B)) :
    (A.map Φ).merger (B.map Φ) = (eA (A.merger B).1, eB (A.merger B).2) := by
  have mem : ∀ (e : ℝ ≃o ℝ), e 0 = 0 → e 1 = 1 → ∀ t, e t ∈ Ioo (0 : ℝ) 1 ↔ t ∈ Ioo (0 : ℝ) 1 := fun e e0 e1 t => by
    constructor
    · rintro ⟨p, q⟩
      exact ⟨e.lt_iff_lt.1 (by rwa [e0]), e.lt_iff_lt.1 (by rwa [e1])⟩
    · rintro ⟨p, q⟩
      exact ⟨e0 ▸ e.strictMono p, e1 ▸ e.strictMono q⟩
  have key : ∀ p : ℝ × ℝ, (eA p.1, eB p.2) ∈ (A.map Φ).tailPairs (B.map Φ) ↔ p ∈ A.tailPairs B := by
    intro p
    have aux : p.1 < 1 → p.2 < 1 → ((A.map Φ).part (eA p.1) 1 = (B.map Φ).part (eB p.2) 1 ↔
        A.part p.1 1 = B.part p.2 1) := fun h1 h2 => by
      rw [part_move a1 arun h1, part_move b1 brun h2]
      refine ⟨fun h => ?_, fun h => by rw [h]⟩
      have := congrArg (fun C : Curve => C.map Φ.symm) h
      simpa only [part_map_symm] using this
    constructor
    · rintro ⟨h1, h2, h3⟩
      have h1' := (mem eA a0 a1 _).1 h1
      have h2' := (mem eB b0 b1 _).1 h2
      exact ⟨h1', h2', (aux h1'.2 h2'.2).1 h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨(mem eA a0 a1 _).2 h1, (mem eB b0 b1 _).2 h2, (aux h1.2 h2.2).2 h3⟩
  have least : IsLeast ((A.map Φ).tailPairs (B.map Φ)) (eA (A.merger B).1, eB (A.merger B).2) := by
    refine ⟨(key _).2 hm.1, fun q hq => ?_⟩
    have e : q = (eA (eA.symm q.1), eB (eB.symm q.2)) := by simp
    rw [e] at hq ⊢
    have := hm.2 ((key (eA.symm q.1, eB.symm q.2)).1 hq)
    exact ⟨eA.monotone this.1, eB.monotone this.2⟩
  exact (Classical.epsilon_spec (p := IsLeast ((A.map Φ).tailPairs (B.map Φ))) ⟨_, least⟩).unique least

/-- **The increment of the lengths does not see a similarity** applied to the field and undone on the curves. -/
theorem netLen_dil {γ : ℝ} {g : PlaneField} {A B : Curve} {a : ℂ} (ha : a ≠ 0) (hAf : A.finish = pole)
    (hBf : B.finish = pole) (hAs : A.start ≠ A.finish) (hBs : B.start ≠ B.finish) (hAB : A.start ≠ B.start)
    (hm : IsLeast (A.tailPairs B) (A.merger B)) (cA : IsCommonLength γ g A (wallLen γ g A))
    (cB : IsCommonLength γ g B (wallLen γ g B)) :
    netLen γ (chg γ ⊤ (mulChart a) g) (A.map (atInfinity (mulChart a⁻¹))) (B.map (atInfinity (mulChart a⁻¹))) =
      netLen γ g A B := by
  have hi : a⁻¹ ≠ 0 := inv_ne_zero ha
  set Φ := aff a⁻¹ 0 hi with hΦ
  rw [← aff_eq a⁻¹ hi, ← hΦ]
  set g' := chg γ ⊤ (mulChart a) g with hg'
  have hback : chg γ ⊤ (fun z => a⁻¹ * z + 0) g' = g := by
    have h1 : Conf (mulChart a) ⊤ ⊤ :=
      ⟨(differentiable_id.const_mul a).differentiableOn, (mul_right_injective₀ ha).injOn, fun _ _ => trivial⟩
    rw [hg', MoT.chg_comp γ h1 (conf_affine hi 0)]
    have : mulChart a ∘ (fun z => a⁻¹ * z + 0) = id := by
      funext z
      simp [mulChart, mul_inv_cancel_left₀ ha]
    rw [this, chg_id]
  obtain ⟨eA, a0, a1, arun⟩ := exists_time A hAs Φ
  obtain ⟨eB, b0, b1, brun⟩ := exists_time B hBs Φ
  have cA' : IsCommonLength γ g' (A.map Φ) ((wallLen γ g A).map eA) :=
    isCommonLength_move (h := g') hi hAf a0 a1 arun (by rw [hback]; exact cA)
  have cB' : IsCommonLength γ g' (B.map Φ) ((wallLen γ g B).map eB) :=
    isCommonLength_move (h := g') hi hBf b0 b1 brun (by rw [hback]; exact cB)
  have hne : A ≠ B := fun h => hAB (by rw [h])
  have hne' : A.map Φ ≠ B.map Φ := fun h => by
    have s : ∀ (C : Curve) (e : ℝ ≃o ℝ), e 0 = 0 → (∀ t, (C.map Φ).run (e t) = Φ (C.run t)) →
        (C.map Φ).start = Φ C.start := fun C e e0 hr => by
      have := hr 0
      rwa [e0] at this
    have := s A eA a0 arun
    rw [h, s B eB b0 brun] at this
    exact hAB (Φ.injective this).symm
  unfold netLen
  rw [ite_eq_right hne', ite_eq_right hne, merger_move a0 a1 b0 b1 arun brun hm, wallLen_eq cA', wallLen_eq cB',
    Measure.map_apply eA.continuous.measurable measurableSet_Icc,
    Measure.map_apply eB.continuous.measurable measurableSet_Icc]
  have pre : ∀ (e : ℝ ≃o ℝ), e 0 = 0 → ∀ x, e ⁻¹' Icc 0 (e x) = Icc 0 x := fun e e0 x => by
    ext t
    have h := e.le_iff_le (x := 0) (y := t)
    rw [e0] at h
    simp only [mem_preimage, mem_Icc, e.le_iff_le, h]
  rw [pre eA a0, pre eB b0]

end MoT.Pf.S19_Scal
