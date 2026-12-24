import MoT.Pf.S02_C5
import MoT.S02C9G
import MoT.Sk02xDef

/-!
# 2.C10b, part B: the marks stay in the quadrant, and the gap measure cut by the size of the end point

* `Gd`: the marks which start at zero, have positive lifetime, are in the open quadrant before the end and constant after it. It is
  measurable; `ae_Gd`: almost every mark is in it (2.C4 `gap_isAnc`, 2.C5 `ae_gap_increment`); `ae_shape_Gd`: also for every size.
* `slice`: the integral over the marks with end point on the axis `b` at distance in `A`, from the polar form `IsShape`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev MoT.Sec2 MoT.S02C9 MoT.Sk02x MoT.Pf.S02_C0
open scoped NNReal ENNReal Real

namespace MoT.S02C10B

/-- The marks of the quadrant. -/
def Gd : Set Mk := {q | (q.1 0 = 0 ∧ 0 < q.2) ∧ (∀ u, 0 < u → u < q.2 → q.1 u ∈ quadrant) ∧ ∀ u, q.2 ≤ u → q.1 u = endp q}

lemma isOpen_quadrant : IsOpen quadrant :=
  (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)

/-- A dense sequence of ages. -/
abbrev dq : ℕ → ℝ≥0 := TopologicalSpace.denseSeq ℝ≥0

lemma measurableSet_Gd : MeasurableSet Gd := by
  refine ((((show Continuous fun q : Mk => q.1 0 by fun_prop).measurable (measurableSet_singleton 0)).inter
    (measurableSet_lt measurable_const measurable_snd))).inter (MeasurableSet.inter ?_ ?_)
  · have e : {q : Mk | ∀ u, 0 < u → u < q.2 → q.1 u ∈ quadrant} =
        ⋂ (r : ℕ) (r' : ℕ), {q : Mk | 0 < dq r → dq r' < q.2 → MapsTo q.1 (Icc (dq r) (dq r')) quadrant} := by
      ext q
      simp only [mem_iInter, mem_ofPred_eq]
      refine ⟨fun h r r' hr hr' u hu => h u (hr.trans_le hu.1) (hu.2.trans_lt hr'), fun h u h0 hu => ?_⟩
      obtain ⟨_, ⟨r, rfl⟩, hr0, hr⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_between h0
      obtain ⟨_, ⟨r', rfl⟩, hr', hr2⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_between hu
      exact h r r' hr0 hr2 ⟨hr.le, hr'.le⟩
    change MeasurableSet {q : Mk | ∀ u, 0 < u → u < q.2 → q.1 u ∈ quadrant}
    rw [e]
    refine MeasurableSet.iInter fun r => MeasurableSet.iInter fun r' => ?_
    refine MeasurableSet.imp (MeasurableSet.const _) (MeasurableSet.imp (measurableSet_lt measurable_const measurable_snd) ?_)
    exact measurable_fst (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc isOpen_quadrant).measurableSet
  · have e : {q : Mk | ∀ u, q.2 ≤ u → q.1 u = endp q} = ⋂ u : ℝ≥0, {q : Mk | q.1 (max u q.2) = endp q} := by
      ext q
      simp only [mem_iInter, mem_ofPred_eq]
      exact ⟨fun h u => h _ (le_max_right _ _), fun h u hu => by simpa [max_eq_left hu] using h u⟩
    change MeasurableSet {q : Mk | ∀ u, q.2 ≤ u → q.1 u = endp q}
    rw [e]
    exact (isClosed_iInter fun u => isClosed_eq (by fun_prop) continuous_endp).measurableSet

lemma smul_quadrant {c : ℝ} (hc : 0 < c) {z : ℝ × ℝ} (hz : z ∈ quadrant) : c • z ∈ quadrant :=
  ⟨mul_pos hc hz.1, mul_pos hc hz.2⟩

lemma scale_apply (c : ℝ≥0) (q : Mk) (u : ℝ≥0) : (scaleMark c q).1 u = (c : ℝ) • q.1 (u / c ^ 2) := by
  rw [scaleMark_eq]; rfl

lemma endp_scale {c : ℝ≥0} (hc : 0 < c) (q : Mk) : endp (scaleMark c q) = (c : ℝ) • endp q := by
  change (scaleMark c q).1 (c ^ 2 * q.2) = _
  rw [scale_apply, mul_div_cancel_left₀ _ (pow_ne_zero 2 hc.ne')]
  rfl

lemma scale_Gd {c : ℝ≥0} (hc : 0 < c) (q : Mk) : scaleMark c q ∈ Gd ↔ q ∈ Gd := by
  have h2 : 0 < c ^ 2 := pow_pos hc 2
  have hcr : (0 : ℝ) < c := hc
  have key : ∀ (d : ℝ≥0) (q : Mk), 0 < d → q ∈ Gd → scaleMark d q ∈ Gd := by
    rintro d q hd ⟨⟨h1, h3⟩, h4, h5⟩
    have hd2 : 0 < d ^ 2 := pow_pos hd 2
    refine ⟨⟨?_, mul_pos hd2 h3⟩, fun u hu hu' => ?_, fun u hu => ?_⟩
    · rw [scale_apply, zero_div, h1, smul_zero]
    · rw [scale_apply]
      exact smul_quadrant hd (h4 _ (div_pos hu hd2) ((div_lt_iff₀' hd2).2 hu'))
    · rw [scale_apply, endp_scale hd, h5 _ ((le_div_iff₀' hd2).2 hu)]
  refine ⟨fun h => ?_, key c q hc⟩
  have h6 := key c⁻¹ _ (inv_pos.2 hc) h
  have e : scaleMark c⁻¹ (scaleMark c q) = q := by
    refine Prod.ext (ContinuousMap.ext fun u => ?_) ?_
    · rw [scale_apply, scale_apply, smul_smul, inv_pow, div_inv_eq_mul, mul_div_cancel_right₀ _ h2.ne', NNReal.coe_inv,
        inv_mul_cancel₀ hcr.ne', one_smul]
    · change c⁻¹ ^ 2 * (c ^ 2 * q.2) = q.2
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hc.ne', one_pow, one_mul]
  rwa [e] at h6

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ}
  {𝓕 : Filtration ℝ≥0 mΩ}

/-- The path of a gap is in the open quadrant before its end. -/
theorem ae_Gd (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P) {β : ℝ}
    {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 (fun ω => ancFree (path Z ω)) Z β ℓ P) {n : Measure Mk} [SigmaFinite n]
    (hn : IsPoisson (fun ω => markMeasure (gapLabels (path ℓ ω)) (gapMark (path ℓ ω) (path Z ω))) (leb.prod n) P) :
    ∀ᵐ q ∂n, q ∈ Gd := by
  have hρ' : -1 < ρ ∧ ρ < 1 := ⟨by linarith [hρ.1], hρ.2⟩
  have hreg := Pf.S02_C5.lemma_2_3 hσ hρ' hZ h𝓕
  refine ae_of_marks (J := fun ω => gapLabels (path ℓ ω)) (m := fun ω => gapMark (path ℓ ω) (path Z ω)) hn measurableSet_Gd ?_
  filter_upwards [hZ.cont, hℓ.clock, hreg.zero_mem, Pf.S02_C4.ae_no_gap_zero hσ hZ] with ω hz hcl h0 hno v hv
  have hg := S32L5.gap_of_label hcl h0 hv
  have ha : 0 < invL (path ℓ ω) v := by
    refine pos_iff_ne_zero.2 fun h => hno (invR (path ℓ ω) v) ?_
    rwa [h] at hg
  refine ⟨⟨mark_zero hz v, tsub_pos_of_lt hv⟩, fun u hu hu' => ?_, fun u hu => ?_⟩
  · change u < invR (path ℓ ω) v - invL (path ℓ ω) v at hu'
    have h1 := (Pf.S02_C4.gap_isAnc hz hg ha).1 (invL (path ℓ ω) v + u) ⟨lt_add_of_pos_right _ hu, lt_tsub_iff_left.1 hu'⟩
    have h2 := h1.2 _ ⟨h1.1, le_rfl⟩
    rw [mark_apply hz, min_eq_left hu'.le]
    exact ⟨sub_pos.2 h2.1, sub_pos.2 h2.2⟩
  · change invR (path ℓ ω) v - invL (path ℓ ω) v ≤ u at hu
    change _ = (gapMark (path ℓ ω) (path Z ω) v).1 (invR (path ℓ ω) v - invL (path ℓ ω) v)
    rw [mark_apply hz, mark_apply hz, min_eq_right hu, min_self]

/-! ## The polar form -/

variable {c : ℝ} {n : Measure Mk} {μ : Bool → Measure Mk}

lemma measurable_axPt (b : Bool) : Measurable (axPt b) := by
  cases b
  · exact measurable_const.prodMk measurable_id
  · exact measurable_id.prodMk measurable_const

lemma cr_axPt (b : Bool) (x : ℝ) : cr b (axPt b x) = x ∧ cr (!b) (axPt b x) = 0 := by cases b <;> exact ⟨rfl, rfl⟩

lemma ae_endp (hμ : IsShape ρ c n μ) (b : Bool) {x : ℝ} (hx : 0 < x) : ∀ᵐ q ∂shapeLaw μ (axPt b x), endp q = axPt b x := by
  rw [shapeLaw_axPt μ b hx]
  refine (ae_map_iff (measurable_scaleMark _).aemeasurable (measurable_endp (measurableSet_singleton _))).2 ?_
  filter_upwards [hμ.endpt b] with q hq
  change endp (scaleMark _ q) = _
  rw [endp_scale (Real.toNNReal_pos.2 hx), hq, Real.coe_toNNReal x hx.le]
  cases b <;> simp [axPt]

lemma mem_Ax_axPt (b b' : Bool) {x : ℝ} (hx : 0 < x) {q : Mk} (hq : endp q = axPt b' x) : q ∈ Ax b ↔ b' = b := by
  have h := cr_axPt b' x
  change (0 < cr b (endp q) ∧ cr (!b) (endp q) = 0) ↔ _
  rw [hq]
  constructor
  · rintro ⟨h1, -⟩
    by_contra hne
    have hb : b = !b' := by cases b <;> cases b' <;> simp_all
    rw [hb, h.2] at h1
    exact lt_irrefl _ h1
  · rintro rfl
    exact ⟨by rwa [h.1], h.2⟩

/-- The density of the size of the end point. -/
def dens (ρ c x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (c * cStable (expo ρ) * x ^ (-1 - expo ρ))

lemma measurable_dens (ρ c : ℝ) : Measurable (dens ρ c) := by unfold dens; fun_prop

theorem slice (hμ : IsShape ρ c n μ) (b : Bool) {A : Set ℝ} (hA : MeasurableSet A) (hA0 : A ⊆ Ioi 0) {g : Mk → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ q, {q | q ∈ Ax b ∧ cr b (endp q) ∈ A}.indicator g q ∂n = ∫⁻ x in A, dens ρ c x * ∫⁻ q, g q ∂shapeLaw μ (axPt b x) := by
  have hS : MeasurableSet {q : Mk | q ∈ Ax b ∧ cr b (endp q) ∈ A} :=
    (measurableSet_Ax b).inter (((cr b).measurable.comp measurable_endp) hA)
  have h1 : ∀ x ∈ Ioi (0 : ℝ), ∫⁻ q, {q : Mk | q ∈ Ax b ∧ cr b (endp q) ∈ A}.indicator g q ∂shapeLaw μ (axPt b x) =
      A.indicator (fun x => ∫⁻ q, g q ∂shapeLaw μ (axPt b x)) x := by
    intro x hx
    by_cases hxA : x ∈ A
    · rw [indicator_of_mem hxA]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_endp hμ b hx] with q hq
      have hm : q ∈ {q : Mk | q ∈ Ax b ∧ cr b (endp q) ∈ A} := ⟨(mem_Ax_axPt b b hx hq).2 rfl, by rwa [hq, (cr_axPt b x).1]⟩
      exact indicator_of_mem hm _
    · rw [indicator_of_notMem hxA, ← lintegral_zero (μ := shapeLaw μ (axPt b x))]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_endp hμ b hx] with q hq
      exact indicator_of_notMem (fun h => hxA (by have := h.2; rwa [hq, (cr_axPt b x).1] at this)) _
  have h2 : ∀ x ∈ Ioi (0 : ℝ), ∫⁻ q, {q : Mk | q ∈ Ax b ∧ cr b (endp q) ∈ A}.indicator g q ∂shapeLaw μ (axPt (!b) x) = 0 := by
    intro x hx
    rw [← lintegral_zero (μ := shapeLaw μ (axPt (!b) x))]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_endp hμ (!b) hx] with q hq
    exact indicator_of_notMem (fun h => by simpa using (mem_Ax_axPt b (!b) hx hq).1 h.1) _
  have h3 : ∀ a : Bool → ℝ≥0∞, ∑ b', a b' = a b + a (!b) := by intro a; cases b <;> simp [add_comm]
  have h4 : ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (c * cStable (expo ρ) * x ^ (-1 - expo ρ)) *
      ∫⁻ q, {q : Mk | q ∈ Ax b ∧ cr b (endp q) ∈ A}.indicator g q ∂shapeLaw μ (axPt (!b) x) = 0 := by
    rw [setLIntegral_congr_fun (g := fun _ => 0) measurableSet_Ioi (fun x hx => by
      change _ * _ = (0 : ℝ≥0∞)
      rw [h2 x hx, mul_zero]), lintegral_zero]
  have h5 : ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (c * cStable (expo ρ) * x ^ (-1 - expo ρ)) *
      ∫⁻ q, {q : Mk | q ∈ Ax b ∧ cr b (endp q) ∈ A}.indicator g q ∂shapeLaw μ (axPt b x) =
      ∫⁻ x in Ioi (0 : ℝ), A.indicator (fun x => dens ρ c x * ∫⁻ q, g q ∂shapeLaw μ (axPt b x)) x := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    rw [h1 x hx]
    by_cases hxA : x ∈ A
    · rw [indicator_of_mem hxA, indicator_of_mem hxA]; rfl
    · rw [indicator_of_notMem hxA, indicator_of_notMem hxA, mul_zero]
  rw [hμ.decomp _ (hg.indicator hS), h3, h4, add_zero, h5, lintegral_indicator hA, Measure.restrict_restrict hA,
    inter_eq_left.2 hA0]

/-- The marks of every size are in the quadrant before their end. -/
theorem ae_shape_Gd (hc : 0 < c) (hcs : 0 < cStable (expo ρ)) (hμ : IsShape ρ c n μ) (hn : ∀ᵐ q ∂n, q ∈ Gd) (b : Bool) {l : ℝ}
    (hl : 0 < l) : ∀ᵐ q ∂shapeLaw μ (axPt b l), q ∈ Gd := by
  have hm : Measurable (Gdᶜ.indicator (1 : Mk → ℝ≥0∞)) := measurable_one.indicator measurableSet_Gd.compl
  have h1 := slice hμ b measurableSet_Ioi subset_rfl hm
  have h0 : ∫⁻ q, {q | q ∈ Ax b ∧ cr b (endp q) ∈ Ioi (0 : ℝ)}.indicator (Gdᶜ.indicator (1 : Mk → ℝ≥0∞)) q ∂n = 0 := by
    rw [← lintegral_zero (μ := n)]
    refine lintegral_congr_ae ?_
    filter_upwards [hn] with q hq
    have h : Gdᶜ.indicator (1 : Mk → ℝ≥0∞) q = 0 := indicator_of_notMem (not_not_intro hq) _
    exact indicator_apply_eq_zero.2 fun _ => h
  have := hμ.prob
  have hms : Measurable fun x : ℝ => shapeLaw μ (axPt b x) := (measurable_shapeLaw μ).comp (measurable_axPt b)
  have hms' : Measurable fun x : ℝ => dens ρ c x * ∫⁻ q, Gdᶜ.indicator (1 : Mk → ℝ≥0∞) q ∂shapeLaw μ (axPt b x) :=
    (measurable_dens ρ c).mul ((Measure.measurable_lintegral hm).comp hms)
  rw [h0, eq_comm, lintegral_eq_zero_iff hms'] at h1
  obtain ⟨x, hx, hx0⟩ : ∃ x : ℝ, dens ρ c x * ∫⁻ q, Gdᶜ.indicator (1 : Mk → ℝ≥0∞) q ∂shapeLaw μ (axPt b x) = 0 ∧ 0 < x := by
    have : (ae (volume.restrict (Ioi (0 : ℝ)))).NeBot := ae_neBot.2 (by simp)
    obtain ⟨x, hx⟩ := (h1.and (ae_restrict_mem measurableSet_Ioi)).exists
    exact ⟨x, hx⟩
  have hd : dens ρ c x ≠ 0 := (ENNReal.ofReal_pos.2 (mul_pos (mul_pos hc hcs) (Real.rpow_pos_of_pos hx0 _))).ne'
  rw [mul_eq_zero, or_iff_right hd, lintegral_indicator_one measurableSet_Gd.compl, shapeLaw_axPt μ b hx0,
    Measure.map_apply (measurable_scaleMark _) measurableSet_Gd.compl] at hx
  rw [shapeLaw_axPt μ b hl, ae_iff]
  change (μ b).map (scaleMark l.toNNReal) Gdᶜ = 0
  rw [Measure.map_apply (measurable_scaleMark _) measurableSet_Gd.compl]
  refine measure_mono_null (fun q hq => ?_) hx
  exact fun h => hq ((scale_Gd (Real.toNNReal_pos.2 hl) q).2 ((scale_Gd (Real.toNNReal_pos.2 hx0) q).1 h))

end MoT.S02C10B
