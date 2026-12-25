import MoT.Num.N23_C4Const
import QuantumZipper.Proofs.Thm11.ClockIntegrable
import QuantumZipper.Proofs.Thm18.G1PkgTrace

/-! # Measurability, and the three cases

The curve is almost surely continuous, no given point is swallowed, and the two radii are continuous and strictly decreasing. So the
events of the cases are, up to a null event, unions over rational times, and the three cases follow from the first time at which both
radii are at most `c₁`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped NNReal ENNReal Topology

namespace MoT.N23

open QuantumZipper

/-! ## Two decreasing functions -/

/-- The first time at which both functions are at most `c₁`. -/
theorem two_radii_cases {F G : ℝ → ℝ} (hF : ContinuousOn F (Ici 0)) (hG : ContinuousOn G (Ici 0)) {c c₁ : ℝ}
    (hcc : c ≤ c₁) (hF0 : c₁ < F 0) (h : ∃ t : ℝ, 0 ≤ t ∧ F t < c ∧ G t < c) :
    (∃ t : ℝ, 0 ≤ t ∧ F t ∈ Icc c c₁ ∧ G t ∈ Icc c c₁) ∨ (∃ s : ℝ, 0 ≤ s ∧ F s < c ∧ c₁ < G s) ∨
      (∃ s : ℝ, 0 ≤ s ∧ G s < c ∧ c₁ < F s) := by
  obtain ⟨N, hN, hFN, hGN⟩ := h
  set M : ℝ → ℝ := fun t => max (F t) (G t) with hM
  have hMc : ContinuousOn M (Ici 0) := hF.sup hG
  set S : Set ℝ := Icc 0 N ∩ M ⁻¹' Iic c₁ with hS
  have hSc : IsCompact S := by
    refine isCompact_Icc.of_isClosed_subset ?_ inter_subset_left
    exact (hMc.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hSn : S.Nonempty := ⟨N, ⟨hN, le_rfl⟩, max_le (hFN.le.trans hcc) (hGN.le.trans hcc)⟩
  obtain ⟨t, ht, htl⟩ := hSc.exists_isLeast hSn
  have ht0 : 0 < t := by
    rcases eq_or_lt_of_le ht.1.1 with h0 | h0
    · exact absurd ((le_max_left (F t) (G t)).trans (show max (F t) (G t) ≤ c₁ from ht.2)) (not_le.2 (by rw [← h0]; exact hF0))
    · exact h0
  have hbef : ∀ s : ℝ, 0 ≤ s → s < t → c₁ < M s := fun s hs hst => by
    by_contra h1
    exact absurd (htl ⟨⟨hs, hst.le.trans ht.1.2⟩, not_lt.1 h1⟩) (not_le.2 hst)
  have hnear : ∀ K : ℝ → ℝ, ContinuousOn K (Ici 0) → K t < c → ∃ s : ℝ, 0 ≤ s ∧ s < t ∧ K s < c := fun K hK hKt => by
    have h1 : ∀ᶠ s in 𝓝 t, K s < c := (hK.continuousAt (Ici_mem_nhds ht0)).eventually_lt_const hKt
    have h2 : ∀ᶠ s in 𝓝[<] t, K s < c ∧ 0 < s ∧ s < t := by
      filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds (Ioi_mem_nhds ht0), self_mem_nhdsWithin] with s h3 h4 h5
      exact ⟨h3, h4, h5⟩
    obtain ⟨s, h3, h4, h5⟩ := h2.exists
    exact ⟨s, h4.le, h5, h3⟩
  have hFt : F t ≤ c₁ := (le_max_left (F t) (G t)).trans (show max (F t) (G t) ≤ c₁ from ht.2)
  have hGt : G t ≤ c₁ := (le_max_right _ _).trans ht.2
  by_cases h1 : F t < c
  · obtain ⟨s, hs, hst, h2⟩ := hnear F hF h1
    refine Or.inr (Or.inl ⟨s, hs, h2, ?_⟩)
    rcases lt_max_iff.1 (hbef s hs hst) with h3 | h3
    · exact absurd h3 (not_lt.2 (h2.le.trans hcc))
    · exact h3
  · by_cases h1' : G t < c
    · obtain ⟨s, hs, hst, h2⟩ := hnear G hG h1'
      refine Or.inr (Or.inr ⟨s, hs, h2, ?_⟩)
      rcases lt_max_iff.1 (hbef s hs hst) with h3 | h3
      · exact h3
      · exact absurd h3 (not_lt.2 (h2.le.trans hcc))
    · exact Or.inl ⟨t, ht0.le, ⟨not_lt.1 h1, hFt⟩, not_lt.1 h1', hGt⟩

/-- An open condition on a continuous function of `t ≥ 0` holds at a rational time as soon as it holds at some time. -/
theorem exists_rat_of_open {X : Type} [TopologicalSpace X] {F : ℝ → X} (hF : ContinuousOn F (Ici 0)) {O : Set X} (hO : IsOpen O)
    {t : ℝ} (ht : 0 ≤ t) (h : F t ∈ O) : ∃ q : ℚ, 0 ≤ q ∧ F (q : ℝ) ∈ O := by
  have hc : Continuous fun s : ℝ => F (max s 0) :=
    hF.comp_continuous (continuous_id.max continuous_const) fun s => le_max_right s 0
  obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open (hO.preimage hc) ⟨t, by show F (max t 0) ∈ O; rwa [max_eq_left ht]⟩
  refine ⟨max q 0, le_max_right _ _, ?_⟩
  have h1 : (((max q 0 : ℚ)) : ℝ) = max (q : ℝ) 0 := by push_cast; rfl
  rw [h1]
  exact hq

/-- The same with a rational time before a given positive time. -/
theorem exists_rat_lt_of_open {X : Type} [TopologicalSpace X] {F : ℝ → X} (hF : ContinuousOn F (Ici 0)) {O : Set X} (hO : IsOpen O)
    {t : ℝ} (ht : 0 < t) (h : F t ∈ O) : ∃ q : ℚ, 0 ≤ q ∧ (q : ℝ) < t ∧ F (q : ℝ) ∈ O := by
  have h1 : ∀ᶠ s in 𝓝 t, F s ∈ O := (hF.continuousAt (Ici_mem_nhds ht)).eventually_mem (hO.mem_nhds h)
  obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 h1
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt hab.1 ht)
  have hq0 : (0 : ℝ) < q := (le_max_right _ _).trans_lt hq1
  exact ⟨q, by exact_mod_cast hq0.le, hq2, hsub ⟨(le_max_left _ _).trans_lt hq1, hq2.trans hab.2⟩⟩

/-! ## Good paths -/

/-- What holds for almost every path: it is continuous, starts at `0`, has a continuous trace, and swallows none of two points. -/
structure GoodPath (f : ℂ → ℂ) (U : ℝ → ℝ) (z w : ℂ) : Prop where
  cont : Continuous U
  zero : U 0 = 0
  left : ∀ t : ℝ, 0 ≤ t → f z ∉ fwdHull U t
  right : ∀ t : ℝ, 0 ≤ t → f w ∉ fwdHull U t
  tr : ContinuousOn (trace U) (Ici 0)
  tr0 : trace U 0 = 0

theorem ae_notMem_hull {κ : ℝ} (hκ : κ ∈ Ioo 0 4) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : ℝ≥0 → Ω → ℝ} (hG : IsBrownianReal G P) (hGm : ∀ t, Measurable (G t)) (hGc : ∀ ω, Continuous (G · ω)) {a : ℂ}
    (ha : 0 < a.im) : ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → a ∉ fwdHull (drive κ G ω) t := by
  have h : ∀ n : ℕ, ∀ᵐ ω ∂P, a ∉ fwdHull (drive κ G ω) n := fun n =>
    measure_eq_zero_iff_ae_notMem.1 (NonSwallow.prob_mem_fwdHull_eq_zero hG.toIsPreBrownianReal hGm hGc hκ.1 hκ.2.le ha n)
  filter_upwards [ae_all_iff.2 h] with ω hω t _ hmem
  obtain ⟨n, hn⟩ := exists_nat_ge t
  exact hω n ⟨hmem.1, hmem.2.trans (ENNReal.ofReal_le_ofReal hn)⟩

/-- A version with continuous paths, and the good paths. -/
theorem exists_good {κ : ℝ} (hκ : κ ∈ Ioo 0 4) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {f : ℂ → ℂ} {z w : ℂ} (hz : 0 < (f z).im) (hw : 0 < (f w).im) :
    ∃ G : ℝ≥0 → Ω → ℝ, (∀ t, Measurable (G t)) ∧ (∀ ω, Continuous (G · ω)) ∧ (∀ ω, G 0 ω = 0) ∧ IsBrownianReal G P ∧
      (∀ᵐ ω ∂P, drive κ G ω = drive κ B ω) ∧ ∀ᵐ ω ∂P, GoodPath f (drive κ G ω) z w := by
  obtain ⟨G, hGm, hGc, hG0, hG, hae⟩ := RS.exists_good_version0 hB
  refine ⟨G, hGm, hGc, hG0, hG, hae.mono fun ω h => funext fun t => by simp only [drive, h], ?_⟩
  obtain ⟨δ, hδ, hg⟩ := RS.ae_sleTrace_good hG hκ.1 (by linarith [hκ.2])
  filter_upwards [hg, ae_notMem_hull hκ hG hGm hGc hz, ae_notMem_hull hκ hG hGm hGc hw] with ω h1 h2 h3
  exact ⟨NonSwallow.continuous_drive_ns hGc κ ω, by simp [drive, hG0], h2, h3, h1.2.1, h1.1⟩

/-- The radius is continuous and strictly decreasing for a point that is never swallowed. -/
theorem slitRad_anti {f : ℂ → ℂ} {U : ℝ → ℝ} (hU : Continuous U) {z : ℂ} (hz : 0 < (f z).im) (hd : 0 < ‖deriv f z‖)
    (hs : ∀ t : ℝ, 0 ≤ t → f z ∉ fwdHull U t) :
    ContinuousOn (slitRad f U z) (Ici 0) ∧ StrictAntiOn (slitRad f U z) (Ici 0) := by
  have hsol : ∀ t : ℝ, 0 ≤ t → ∃ u, IsForwardSol U (f z) t u := fun t ht => exists_isForwardSol_of_not_mem_fwdHull ht hz (hs t ht)
  have hder : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt (fun s => FwdClock.fwdLogCR U s (f z))
      (-4 * (fwdMap U t (f z)).im ^ 2 / ‖fwdMap U t (f z)‖ ^ 4) (Icc 0 (t + 1)) t := fun t ht =>
    FwdClock.hasDerivWithinAt_fwdLogCR hU hz (hsol (t + 1) (by linarith)) ⟨ht, by linarith⟩
  have hcont : ContinuousOn (fun s => FwdClock.fwdLogCR U s (f z)) (Ici 0) := fun t ht => by
    refine (hder t ht).continuousWithinAt.mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (show t < t + 1 by linarith))] with s h1 h2
    exact ⟨h1, h2.le⟩
  have hanti : StrictAntiOn (fun s => FwdClock.fwdLogCR U s (f z)) (Ici 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 0) hcont fun t ht => ?_
    rw [interior_Ici] at ht
    have ht0 : (0 : ℝ) < t := ht
    rw [((hder t ht0.le).hasDerivAt (Icc_mem_nhds ht0 (by linarith))).deriv]
    obtain ⟨u, hu⟩ := hsol t ht0.le
    have him : 0 < (fwdMap U t (f z)).im :=
      FwdClock.sol_im_pos hU hz (FwdClock.isForwardSol_fwdMap hU hz hu) ⟨ht0.le, le_rfl⟩
    have hne : 0 < ‖fwdMap U t (f z)‖ := norm_pos_iff.2 fun e => by rw [e] at him; simp at him
    have h1 : 0 < (fwdMap U t (f z)).im ^ 2 := by positivity
    exact div_neg_of_neg_of_pos (by linarith) (by positivity)
  refine ⟨(Real.continuous_exp.comp_continuousOn hcont).div_const _, fun s hs' t ht hst => ?_⟩
  exact div_lt_div_of_pos_right (Real.exp_lt_exp.2 (hanti hs' ht hst)) hd

/-! ## Measurability -/

/-- The radius at a fixed time is measurable: the derivative of the Loewner map is a limit of difference quotients. -/
theorem aemeasurable_slitRad {κ : ℝ} (hκ : κ ∈ Ioo 0 4) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : ℝ≥0 → Ω → ℝ} (hG : IsBrownianReal G P) (hGm : ∀ t, Measurable (G t)) (hGc : ∀ ω, Continuous (G · ω)) {f : ℂ → ℂ} {z : ℂ}
    (hz : 0 < (f z).im) {t : ℝ} (ht : 0 ≤ t) : AEMeasurable (fun ω => slitRad f (drive κ G ω) z t) P := by
  set a := f z with ha
  have hW : ∀ ω, Continuous (drive κ G ω) := NonSwallow.continuous_drive_ns hGc κ
  have hmap : ∀ b : ℂ, 0 < b.im → AEMeasurable (fun ω => fwdMap (drive κ G ω) t b) P := fun b hb => by
    have h1 := (ClockInt.measurable_fwdMap_dom hGm hGc κ ht ⟨ht, le_rfl⟩).comp (measurable_const.prodMk (measurable_id (α := Ω)) :
      Measurable fun ω : Ω => (b, ω))
    refine ⟨_, h1, ?_⟩
    filter_upwards [ae_notMem_hull hκ hG hGm hGc hb] with ω hω
    exact (indicator_of_mem (show ((b, ω) : ℂ × Ω) ∈ {p : ℂ × Ω | p.1 ∈ H \ fwdHull (drive κ G p.2) t} from ⟨hb, hω t ht⟩)
      (fun p : ℂ × Ω => fwdMap (drive κ G p.2) t p.1)).symm
  set h : ℕ → ℂ := fun n => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) with hh
  have h0 : ∀ n, h n ≠ 0 := fun n => by
    rw [hh]; exact Complex.ofReal_ne_zero.2 (by positivity)
  have hlim : Tendsto h atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall h0⟩
    have := (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [hh, Function.comp_def] using this
  have him : ∀ n, 0 < (a + h n).im := fun n => by
    rw [Complex.add_im, hh, Complex.ofReal_im, add_zero]; exact hz
  have hderiv : AEMeasurable (fun ω => deriv (fwdMap (drive κ G ω) t) a) P := by
    refine aemeasurable_of_tendsto_metrizable_ae atTop
      (f := fun n ω => (h n)⁻¹ • (fwdMap (drive κ G ω) t (a + h n) - fwdMap (drive κ G ω) t a))
      (fun n => ((hmap _ (him n)).sub (hmap _ hz)).const_smul (h n)⁻¹) ?_
    filter_upwards [ae_notMem_hull hκ hG hGm hGc hz] with ω hω
    have h1 := FwdHolo.hasDerivAt_fwdMap (hW ω) ht ⟨hz, hω t ht⟩
    have h2 := (hasDerivAt_iff_tendsto_slope_zero.1 h1).comp hlim
    rw [← h1.deriv] at h2
    exact h2
  have key : (fun ω => slitRad f (drive κ G ω) z t) =ᵐ[P]
      fun ω => (fwdMap (drive κ G ω) t a).im / ‖deriv (fwdMap (drive κ G ω) t) a‖ / ‖deriv f z‖ := by
    filter_upwards [ae_notMem_hull hκ hG hGm hGc hz] with ω hω
    obtain ⟨u, hu⟩ := exists_isForwardSol_of_not_mem_fwdHull ht hz (hω t ht)
    have hpos : 0 < (fwdMap (drive κ G ω) t a).im :=
      FwdClock.sol_im_pos (hW ω) hz (FwdClock.isForwardSol_fwdMap (hW ω) hz hu) ⟨ht, le_rfl⟩
    rw [slitRad, FwdClock.fwdLogCR, Real.exp_sub, Real.exp_log hpos, FwdClock.norm_deriv_fwdMap (hW ω) ht ⟨hz, hω t ht⟩]
  exact (((Complex.measurable_im.comp_aemeasurable (hmap a hz)).div hderiv.norm).div_const _).congr key.symm

/-- The curve at a fixed time is measurable. -/
theorem measurable_trace_drive {κ : ℝ} {Ω : Type} [MeasurableSpace Ω] {G : ℝ≥0 → Ω → ℝ} (hGm : ∀ t, Measurable (G t))
    (hGc : ∀ ω, Continuous (G · ω)) (hG0 : ∀ ω, G 0 ω = 0) {t : ℝ} (ht : 0 ≤ t) :
    Measurable fun ω => trace (drive κ G ω) t := by
  have h1 : Measurable fun ω => Thm18Asm.G1Pkg.traceSel κ (fun s => G s ω) t :=
    (measurable_pi_apply t).comp ((Thm18Asm.G1Pkg.measurable_traceSel κ).comp (measurable_pi_iff.2 hGm))
  convert h1 using 2 with ω
  exact (Thm18Asm.G1Pkg.traceSel_eq (hGc ω) (hG0 ω) ht).symm

/-- The image of the disc is open and lies in the upper half-plane. -/
theorem isOpen_disc_image {D : Set ℂ} {f : ℂ → ℂ} (hD : IsOpen D) (hf : DifferentiableOn ℂ f D) (hfb : BijOn f D {u | 0 < u.im})
    (z : ℂ) (e : ℝ) : IsOpen (f '' (ball z e ∩ D)) :=
  CA.Koebe.isOpen_image_of_injOn hD hf hfb.injOn inter_subset_right (isOpen_ball.inter hD)

theorem hits_iff_rat {D : Set ℂ} {f : ℂ → ℂ} {U : ℝ → ℝ} (hD : IsOpen D) (hf : DifferentiableOn ℂ f D)
    (hfb : BijOn f D {u | 0 < u.im}) (hU : ContinuousOn (trace U) (Ici 0)) (z : ℂ) (e : ℝ) :
    Hits D f U z e ↔ ∃ q : ℚ, 0 ≤ q ∧ trace U (q : ℝ) ∈ f '' (ball z e ∩ D) := by
  constructor
  · rintro ⟨_, h1, t, ht, rfl⟩
    exact exists_rat_of_open hU (isOpen_disc_image hD hf hfb z e) ht h1
  · rintro ⟨q, hq, h⟩
    exact ⟨_, h, q, mem_Ici.2 (by exact_mod_cast hq), rfl⟩

variable {κ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
  {D : Set ℂ} {f : ℂ → ℂ} {z w : ℂ}

theorem nullMeasurable_hits (hκ : κ ∈ Ioo 0 4) (hB : IsBrownianReal B P) (hD : IsOpen D) (hf : DifferentiableOn ℂ f D)
    (hfb : BijOn f D {u | 0 < u.im}) (e : ℝ) : NullMeasurableSet {ω | Hits D f (drive κ B ω) z e} P := by
  obtain ⟨G, hGm, hGc, hG0, hG, hae⟩ := RS.exists_good_version0 hB
  obtain ⟨δ, hδ, hg⟩ := RS.ae_sleTrace_good hG hκ.1 (by linarith [hκ.2])
  have h1 : MeasurableSet (⋃ q : ℚ, {ω | 0 ≤ q ∧ trace (drive κ G ω) (q : ℝ) ∈ f '' (ball z e ∩ D)}) := by
    refine MeasurableSet.iUnion fun q => ?_
    by_cases hq : 0 ≤ q
    · simp only [hq, true_and]
      exact measurable_trace_drive hGm hGc hG0 (by exact_mod_cast hq) (isOpen_disc_image hD hf hfb z e).measurableSet
    · simp [hq]
  refine h1.nullMeasurableSet.congr ?_
  filter_upwards [hae, hg] with ω h2 h3
  have h4 : drive κ G ω = drive κ B ω := funext fun t => by simp only [drive, h2]
  have h5 := hits_iff_rat (U := drive κ G ω) hD hf hfb h3.2.1 z e
  refine propext (Iff.trans mem_iUnion ?_)
  simp only [mem_setOf_eq]
  rw [← h4]
  exact h5.symm

theorem caseB_iff_rat {c c₁ : ℝ} {U : ℝ → ℝ} (hz : ContinuousOn (slitRad f U z) (Ici 0)) (hw : ContinuousOn (slitRad f U w) (Ici 0)) :
    CaseB f U z w c c₁ ↔ ∃ q : ℚ, 0 ≤ q ∧ slitRad f U z (q : ℝ) < c ∧ c₁ < slitRad f U w (q : ℝ) := by
  constructor
  · rintro ⟨s, hs, h1, h2⟩
    exact exists_rat_of_open (hz.prodMk hw) ((isOpen_Iio (a := c)).prod (isOpen_Ioi (a := c₁))) hs ⟨h1, h2⟩
  · rintro ⟨q, hq, h⟩
    exact ⟨q, by exact_mod_cast hq, h⟩

/-- An event given by rational times, for the good version. -/
theorem nullMeasurable_rat {G : ℝ≥0 → Ω → ℝ} {p : ℚ → Ω → Prop} (h : ∀ q : ℚ, 0 ≤ q → NullMeasurableSet {ω | p q ω} P) :
    NullMeasurableSet {ω | ∃ q : ℚ, 0 ≤ q ∧ p q ω} P := by
  have e : {ω | ∃ q : ℚ, 0 ≤ q ∧ p q ω} = ⋃ q : ℚ, {ω | 0 ≤ q ∧ p q ω} := by ext; simp
  rw [e]
  refine NullMeasurableSet.iUnion fun q => ?_
  by_cases hq : 0 ≤ q
  · simpa only [hq, true_and] using h q hq
  · simp [hq]

theorem TwoPoints.facts (h : TwoPoints D f z w) :
    0 < (f z).im ∧ 0 < ‖deriv f z‖ ∧ 1 / 2 ≤ (f z).im / ‖deriv f z‖ := by
  have hz : z ∈ D := h.left (mem_ball_self one_pos)
  exact ⟨h.bij.mapsTo hz, norm_pos_iff.2 (CA.Koebe.deriv_ne_zero_of_injOn h.isOpen h.holo h.bij.injOn hz),
    half_le_slitRad_zero h.holo h.bij h.left⟩

theorem GoodPath.radii {U : ℝ → ℝ} (hU : GoodPath f U z w) (h : TwoPoints D f z w) :
    (ContinuousOn (slitRad f U z) (Ici 0) ∧ StrictAntiOn (slitRad f U z) (Ici 0)) ∧
      (ContinuousOn (slitRad f U w) (Ici 0) ∧ StrictAntiOn (slitRad f U w) (Ici 0)) :=
  ⟨slitRad_anti hU.cont h.facts.1 h.facts.2.1 hU.left, slitRad_anti hU.cont h.symm.facts.1 h.symm.facts.2.1 hU.right⟩

theorem nullMeasurable_caseB (hκ : κ ∈ Ioo 0 4) (hB : IsBrownianReal B P) (h : TwoPoints D f z w) (c c₁ : ℝ) :
    NullMeasurableSet {ω | CaseB f (drive κ B ω) z w c c₁} P := by
  obtain ⟨G, hGm, hGc, hG0, hG, hae, hgood⟩ := exists_good (z := z) (w := w) hκ hB h.facts.1 h.symm.facts.1
  have h1 : NullMeasurableSet {ω | ∃ q : ℚ, 0 ≤ q ∧
      (slitRad f (drive κ G ω) z (q : ℝ) < c ∧ c₁ < slitRad f (drive κ G ω) w (q : ℝ))} P :=
    nullMeasurable_rat (G := G) fun q hq =>
      (nullMeasurableSet_lt (aemeasurable_slitRad hκ hG hGm hGc h.facts.1 (by exact_mod_cast hq)) aemeasurable_const).inter
        (nullMeasurableSet_lt aemeasurable_const (aemeasurable_slitRad hκ hG hGm hGc h.symm.facts.1 (by exact_mod_cast hq)))
  refine h1.congr ?_
  filter_upwards [hae, hgood] with ω h2 h3
  have h4 := h3.radii h
  exact propext (h2 ▸ (caseB_iff_rat h4.1.1 h4.2.1).symm)

/-- The main part of case B with rational times: the disc is met while the radius of `w` is still above `c₁/8`, and this radius
gets below `c₁/8`. -/
theorem mainB_iff_rat (h : TwoPoints D f z w) {U : ℝ → ℝ} (hU : GoodPath f U z w) {c c₁ : ℝ} (hc₁ : 0 < c₁) (e : ℝ) :
    MainB D f U z w c c₁ e ↔ CaseB f U z w c c₁ ∧ (∃ q : ℚ, 0 ≤ q ∧ slitRad f U w (q : ℝ) < c₁ / 8) ∧
      ∃ q : ℚ, 0 ≤ q ∧ (trace U (q : ℝ) ∈ f '' (ball z e ∩ D) ∧ c₁ / 8 < slitRad f U w (q : ℝ)) := by
  obtain ⟨⟨hzc, hza⟩, hwc, hwa⟩ := hU.radii h
  constructor
  · rintro ⟨s, t, hs, hst, h1, h2, h3, _, h4, u, hu, rfl⟩
    have ht : 0 ≤ t := hs.trans hst
    refine ⟨⟨s, hs, h1, h2⟩, ?_, ?_⟩
    · refine exists_rat_of_open hwc isOpen_Iio (t := t + 1) (by linarith) ?_
      have h5 := hwa (mem_Ici.2 ht) (mem_Ici.2 (by linarith : (0 : ℝ) ≤ t + 1)) (by linarith)
      rw [h3] at h5
      exact h5
    · have hu0 : 0 < u := by
        rcases eq_or_lt_of_le hu.1 with h5 | h5
        · exfalso
          obtain ⟨v, hv, hv2⟩ := h4
          have h6 : 0 < (f v).im := h.bij.mapsTo hv.2
          rw [hv2, ← h5, hU.tr0] at h6
          simp at h6
        · exact h5
      obtain ⟨q, hq0, hqu, hq⟩ := exists_rat_lt_of_open hU.tr (isOpen_disc_image h.isOpen h.holo h.bij z e) hu0 h4
      refine ⟨q, hq0, hq, ?_⟩
      have hq0' : (0 : ℝ) ≤ q := by exact_mod_cast hq0
      rw [← h3]
      exact hwa (mem_Ici.2 hq0') (mem_Ici.2 ht) (hqu.trans_le hu.2)
  · rintro ⟨⟨s, hs, h1, h2⟩, ⟨q', hq', h3⟩, q, hq, h4, h5⟩
    have hq'0 : (0 : ℝ) ≤ q' := by exact_mod_cast hq'
    have hq0 : (0 : ℝ) ≤ q := by exact_mod_cast hq
    have hsq : s < q' := by
      by_contra h6
      have := hwa.antitoneOn (mem_Ici.2 hq'0) (mem_Ici.2 hs) (not_lt.1 h6)
      linarith
    obtain ⟨t, ht, h6⟩ := intermediate_value_Icc' hsq.le (hwc.mono fun x hx => hs.trans hx.1)
      (show c₁ / 8 ∈ Icc (slitRad f U w q') (slitRad f U w s) from ⟨h3.le, by linarith⟩)
    refine ⟨s, t, hs, ht.1, h1, h2, h6, _, h4, q, ⟨hq0, ?_⟩, rfl⟩
    by_contra h7
    have := hwa (mem_Ici.2 (hs.trans ht.1)) (mem_Ici.2 hq0) (not_le.1 h7)
    linarith

theorem nullMeasurable_mainB (hκ : κ ∈ Ioo 0 4) (hB : IsBrownianReal B P) (h : TwoPoints D f z w) {c c₁ : ℝ} (hc₁ : 0 < c₁)
    (e : ℝ) : NullMeasurableSet {ω | MainB D f (drive κ B ω) z w c c₁ e} P := by
  obtain ⟨G, hGm, hGc, hG0, hG, hae, hgood⟩ := exists_good (z := z) (w := w) hκ hB h.facts.1 h.symm.facts.1
  have hw : ∀ q : ℚ, 0 ≤ q → AEMeasurable (fun ω => slitRad f (drive κ G ω) w (q : ℝ)) P := fun q hq =>
    aemeasurable_slitRad hκ hG hGm hGc h.symm.facts.1 (by exact_mod_cast hq)
  have h1 : NullMeasurableSet {ω | ∃ q : ℚ, 0 ≤ q ∧ slitRad f (drive κ G ω) w (q : ℝ) < c₁ / 8} P :=
    nullMeasurable_rat (G := G) fun q hq => nullMeasurableSet_lt (hw q hq) aemeasurable_const
  have h2 : NullMeasurableSet {ω | ∃ q : ℚ, 0 ≤ q ∧
      (trace (drive κ G ω) (q : ℝ) ∈ f '' (ball z e ∩ D) ∧ c₁ / 8 < slitRad f (drive κ G ω) w (q : ℝ))} P :=
    nullMeasurable_rat (G := G) fun q hq =>
      (measurable_trace_drive hGm hGc hG0 (by exact_mod_cast hq)
        (isOpen_disc_image h.isOpen h.holo h.bij z e).measurableSet).nullMeasurableSet.inter
        (nullMeasurableSet_lt aemeasurable_const (hw q hq))
  refine ((nullMeasurable_caseB hκ hG h c c₁).inter (h1.inter h2)).congr ?_
  filter_upwards [hae, hgood] with ω h3 h4
  exact propext (h3 ▸ (mainB_iff_rat h h4 hc₁ e).symm)

/-- **The three cases.** Almost surely, if the curve meets both small discs, one of the cases holds: both radii in `[c, c₁]` at one
time, or `z` first, or `w` first. Two of them never hold together. -/
theorem ae_cases (hκ : κ ∈ Ioo 0 4) (hB : IsBrownianReal B P) (h : TwoPoints D f z w) {c c₁ e : ℝ} (he : 0 < e)
    (hec : 10000 * e ≤ c) (hcc : 100 * c ≤ c₁) (hc₁ : 100 * c₁ ≤ 1) :
    ∀ᵐ ω ∂P, (Hits D f (drive κ B ω) z e → Hits D f (drive κ B ω) w e →
        CaseA f (drive κ B ω) z w c c₁ ∨ CaseB f (drive κ B ω) z w c c₁ ∨ CaseB f (drive κ B ω) w z c c₁) ∧
      ¬(CaseA f (drive κ B ω) z w c c₁ ∧ CaseB f (drive κ B ω) z w c c₁) ∧
      ¬(CaseA f (drive κ B ω) z w c c₁ ∧ CaseB f (drive κ B ω) w z c c₁) ∧
      ¬(CaseB f (drive κ B ω) z w c c₁ ∧ CaseB f (drive κ B ω) w z c c₁) := by
  obtain ⟨G, hGm, hGc, hG0, hG, hae, hgood⟩ := exists_good (z := z) (w := w) hκ hB h.facts.1 h.symm.facts.1
  have hc0 : 0 < c := by linarith
  have hcl : c ≤ c₁ := by linarith
  filter_upwards [hae, hgood, hits_reach hκ hB h.isOpen h.holo h.bij (h.left (mem_ball_self one_pos))
    (h.right (mem_ball_self one_pos))] with ω h2 h3 h4
  rw [h2] at h3
  set U := drive κ B ω with hUdef
  obtain ⟨⟨hzc, hza⟩, hwc, hwa⟩ := h3.radii h
  have aux : ∀ (F K : ℝ → ℝ), AntitoneOn F (Ici 0) → AntitoneOn K (Ici 0) → ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → c ≤ F t → K t ≤ c₁ →
      F s < c → c₁ < K s → False := fun F K hF hK t s ht hs h5 h6 h7 h8 => by
    rcases le_total t s with h9 | h9
    · -- after `t` the first function may be small, but the second one is at most `c₁`
      have := hK (mem_Ici.2 ht) (mem_Ici.2 hs) h9
      linarith
    · have := hF (mem_Ici.2 hs) (mem_Ici.2 ht) h9
      linarith
  refine ⟨fun h5 h6 => ?_, ?_, ?_, ?_⟩
  · obtain ⟨t, ht, -, -, h7, h8⟩ := h4 0 e e le_rfl he he h5 h6
    refine two_radii_cases hzc hwc hcl ?_ ⟨t, ht, by linarith, by linarith⟩
    rw [slitRad_zero f h3.zero h.facts.1]
    linarith [h.facts.2.2]
  · rintro ⟨⟨t, ht, h5, h6⟩, s, hs, h7, h8⟩
    exact aux _ _ hza.antitoneOn hwa.antitoneOn t s ht hs h5.1 h6.2 h7 h8
  · rintro ⟨⟨t, ht, h5, h6⟩, s, hs, h7, h8⟩
    exact aux _ _ hwa.antitoneOn hza.antitoneOn t s ht hs h6.1 h5.2 h7 h8
  · rintro ⟨⟨t, ht, h5, h6⟩, s, hs, h7, h8⟩
    rcases le_total t s with h9 | h9
    · have := hza.antitoneOn (mem_Ici.2 ht) (mem_Ici.2 hs) h9
      linarith
    · have := hwa.antitoneOn (mem_Ici.2 hs) (mem_Ici.2 ht) h9
      linarith

end MoT.N23
