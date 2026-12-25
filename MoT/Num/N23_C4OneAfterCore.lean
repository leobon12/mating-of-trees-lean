import MoT.Num.N23_C4Restart

/-! # The one-point estimate after a stopping time: the proof

`OnePointWith κ c₀ C₀ α` is the estimate for the probability that a chordal curve meets a disc of radius `ε` about a point, with the
constants `c₀`, `C₀` and the rate `α`; it is a hypothesis here. The disc is `4` times smaller than the radius `slitRad` of what is
left of the domain at the stopping time `σ`.

* `exists_condHit`: a measurable `g`, the conditional probability of a hit given the past of a finite `σ`, which satisfies the
  estimate with the radius and the image of the point at the time `σ`;
* `one_after_finite`: the estimate, integrated over an event of the past of a finite stopping time;
* `one_after_core`: the same for a stopping time which is finite on the event only, by cutting `σ` at the times `n`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped NNReal ENNReal Topology

namespace MoT.N23.OneAfter

open QuantumZipper QuantumZipper.Thm18Asm MoT.N23.C4Sine

/-! ## The main term -/

/-- The main term of the estimate, for what is left of the domain at time `t`. -/
def mainTerm (κ : ℝ) (f : ℂ → ℂ) (U : ℝ → ℝ) (w : ℂ) (ε t : ℝ) : ℝ :=
  (ε / slitRad f U w t) ^ (1 - κ / 8) * sine (fwdMap U t (f w)) ^ (8 / κ - 1)

theorem sine_mem {z : ℂ} (hz : 0 < z.im) : 0 ≤ sine z ∧ sine z ≤ 1 := by
  constructor
  · show 0 ≤ z.im / ‖z‖
    exact div_nonneg hz.le (norm_nonneg z)
  · show z.im / ‖z‖ ≤ 1
    exact div_le_one_of_le₀ ((le_abs_self _).trans (Complex.abs_im_le_norm z)) (norm_nonneg z)

theorem measurable_sine : Measurable sine := by
  show Measurable fun z : ℂ => z.im / ‖z‖
  exact Complex.measurable_im.div measurable_norm

theorem mainTerm_mem {κ ε t : ℝ} {f : ℂ → ℂ} {U : ℝ → ℝ} {w : ℂ} (hκ : κ ∈ Ioo 0 4) (hε : 0 < ε)
    (hr : 4 * ε ≤ slitRad f U w t) (hZ : 0 < (fwdMap U t (f w)).im) :
    0 ≤ mainTerm κ f U w ε t ∧ mainTerm κ f U w ε t ≤ 1 := by
  have h1 : 0 < slitRad f U w t := by linarith
  have h2 : 0 ≤ ε / slitRad f U w t := (div_pos hε h1).le
  have h3 : ε / slitRad f U w t ≤ 1 := (div_le_one h1).2 (by linarith)
  have h4 : 0 ≤ 1 - κ / 8 := by linarith [hκ.2]
  have h5 : 0 ≤ 8 / κ - 1 := by
    rw [sub_nonneg, le_div_iff₀ hκ.1]
    linarith [hκ.2]
  obtain ⟨h6, h7⟩ := sine_mem hZ
  unfold mainTerm
  exact ⟨mul_nonneg (Real.rpow_nonneg h2 _) (Real.rpow_nonneg h6 _),
    (mul_le_of_le_one_left (Real.rpow_nonneg h6 _) (Real.rpow_le_one h2 h3 h4)).trans (Real.rpow_le_one h6 h7 h5)⟩

theorem ratio_mem {ε r α : ℝ} (hε : 0 < ε) (hr : 4 * ε ≤ r) (hα : 0 < α) :
    0 ≤ (2 * ε / r) ^ α ∧ (2 * ε / r) ^ α ≤ 1 := by
  have h1 : 0 < r := by linarith
  have h2 : 0 ≤ 2 * ε / r := by positivity
  exact ⟨Real.rpow_nonneg h2 _, Real.rpow_le_one h2 ((div_le_one h1).2 (by linarith)) hα.le⟩

/-! ## Cutting a stopping time -/

section Cut

/-- The time `σ`, cut at the time `n`. -/
def cutAt {Ω : Type} (σ : Ω → WithTop ℝ≥0) (n : ℕ) (ω : Ω) : ℝ≥0 := (min (σ ω) ((n : ℝ≥0) : WithTop ℝ≥0)).untopD 0

/-- The part of `A` on which `σ ≤ n`. -/
def cutSet {Ω : Type} (σ : Ω → WithTop ℝ≥0) (A : Set Ω) (n : ℕ) : Set Ω := A ∩ {ω | σ ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0)}

theorem coe_untop {x : WithTop ℝ≥0} (h : x ≠ ⊤) : ((x.untopD 0 : ℝ≥0) : WithTop ℝ≥0) = x := by
  cases x with
  | top => exact absurd rfl h
  | coe a => rfl

theorem coe_cutAt {Ω : Type} (σ : Ω → WithTop ℝ≥0) (n : ℕ) (ω : Ω) :
    ((cutAt σ n ω : ℝ≥0) : WithTop ℝ≥0) = min (σ ω) ((n : ℝ≥0) : WithTop ℝ≥0) := by
  have h : min (σ ω) ((n : ℝ≥0) : WithTop ℝ≥0) ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _)
  exact coe_untop h

theorem cutAt_of_mem {Ω : Type} {σ : Ω → WithTop ℝ≥0} {A : Set Ω} {n : ℕ} {ω : Ω} (h : ω ∈ cutSet σ A n) :
    cutAt σ n ω = (σ ω).untopD 0 := by
  obtain ⟨-, h1⟩ := h
  have h2 : σ ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0) := h1
  rw [cutAt, min_eq_left h2]

theorem cutSet_subset {Ω : Type} (σ : Ω → WithTop ℝ≥0) (A : Set Ω) (n : ℕ) : cutSet σ A n ⊆ A := by
  intro ω hω
  obtain ⟨h1, -⟩ := hω
  exact h1

theorem monotone_cutSet {Ω : Type} (σ : Ω → WithTop ℝ≥0) (A : Set Ω) : Monotone (cutSet σ A) := by
  intro m n h ω hω
  obtain ⟨h1, h2⟩ := hω
  have h3 : σ ω ≤ ((m : ℝ≥0) : WithTop ℝ≥0) := h2
  have h4 : ((m : ℝ≥0) : WithTop ℝ≥0) ≤ ((n : ℝ≥0) : WithTop ℝ≥0) := by
    rw [WithTop.coe_le_coe]
    exact_mod_cast h
  have h5 : σ ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0) := h3.trans h4
  exact ⟨h1, h5⟩

theorem mem_iUnion_cutSet {Ω : Type} {σ : Ω → WithTop ℝ≥0} {A : Set Ω} {ω : Ω} (h : ω ∈ A → σ ω ≠ ⊤) :
    (ω ∈ ⋃ n, cutSet σ A n) ↔ ω ∈ A := by
  constructor
  · intro hω
    obtain ⟨n, hn⟩ := mem_iUnion.1 hω
    exact cutSet_subset σ A n hn
  · intro hω
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (h hω)
    obtain ⟨n, hn⟩ := exists_nat_ge r
    refine mem_iUnion.2 ⟨n, hω, ?_⟩
    show σ ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0)
    rw [← hr]
    exact WithTop.coe_le_coe.2 hn

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {σ : Ω → WithTop ℝ≥0} {A : Set Ω}

theorem isStoppingTime_cutAt (hσ : IsStoppingTime 𝓕 σ) (n : ℕ) :
    IsStoppingTime 𝓕 (fun ω => ((cutAt σ n ω : ℝ≥0) : WithTop ℝ≥0)) := by
  have e : (fun ω => ((cutAt σ n ω : ℝ≥0) : WithTop ℝ≥0)) = fun ω => min (σ ω) ((n : ℝ≥0) : WithTop ℝ≥0) :=
    funext fun ω => coe_cutAt σ n ω
  rw [e]
  exact hσ.min_const (n : ℝ≥0)

theorem past_congr {τ τ' : Ω → WithTop ℝ≥0} (e : τ = τ') (hτ : IsStoppingTime 𝓕 τ) (hτ' : IsStoppingTime 𝓕 τ') {E : Set Ω}
    (h : MeasurableSet[hτ.measurableSpace] E) : MeasurableSet[hτ'.measurableSpace] E := by
  subst e
  exact h

/-- What is known at the time `σ` and lies in `σ ≤ n` is known at the time `min σ n`. -/
theorem measurableSet_cutSet (hσ : IsStoppingTime 𝓕 σ) (n : ℕ) (hA : MeasurableSet[hσ.measurableSpace] A) :
    MeasurableSet[(isStoppingTime_cutAt hσ n).measurableSpace] (cutSet σ A n) := by
  have h1 : MeasurableSet[hσ.measurableSpace] (A ∩ {ω | σ ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0)}) :=
    hA.inter (hσ.measurableSet_le' (n : ℝ≥0))
  exact past_congr (funext fun ω => (coe_cutAt σ n ω).symm) (hσ.min_const (n : ℝ≥0)) (isStoppingTime_cutAt hσ n)
    ((hσ.measurableSet_inter_le_const_iff A (n : ℝ≥0)).1 h1)

theorem measurable_untop (hσ : IsStoppingTime 𝓕 σ) : Measurable fun ω => (σ ω).untopD 0 := hσ.measurable'.untopD 0

theorem tendsto_cutSet (hAσ : ∀ᵐ ω ∂P, ω ∈ A → σ ω ≠ ⊤) (E : Set Ω) :
    Tendsto (fun n => P (cutSet σ A n ∩ E)) atTop (𝓝 (P (A ∩ E))) := by
  have h0 : Monotone fun n => cutSet σ A n ∩ E := fun m n h => inter_subset_inter_left E (monotone_cutSet σ A h)
  have h1 := tendsto_measure_iUnion_atTop (μ := P) h0
  have h2 : P (⋃ n, cutSet σ A n ∩ E) = P (A ∩ E) := by
    refine measure_congr (eventuallyEqSet_iff.2 ?_)
    filter_upwards [hAσ] with ω h
    constructor
    · intro hω
      obtain ⟨n, hn⟩ := mem_iUnion.1 hω
      exact ⟨cutSet_subset σ A n hn.1, hn.2⟩
    · intro hω
      obtain ⟨n, hn⟩ := mem_iUnion.1 ((mem_iUnion_cutSet h).2 hω.1)
      exact mem_iUnion.2 ⟨n, hn, hω.2⟩
  rw [← h2]
  exact h1

theorem tendsto_setIntegral_cutSet {F : Ω → ℝ} (hcm : ∀ n, MeasurableSet (cutSet σ A n)) (hAσ : ∀ᵐ ω ∂P, ω ∈ A → σ ω ≠ ⊤)
    (hF : IntegrableOn F A P) : Tendsto (fun n => ∫ ω in cutSet σ A n, F ω ∂P) atTop (𝓝 (∫ ω in A, F ω ∂P)) := by
  have h1 : ∫ ω in ⋃ n, cutSet σ A n, F ω ∂P = ∫ ω in A, F ω ∂P := by
    refine setIntegral_congr_set (eventuallyEqSet_iff.2 ?_)
    filter_upwards [hAσ] with ω h
    exact mem_iUnion_cutSet h
  have h2 : IntegrableOn F (⋃ n, cutSet σ A n) P := hF.mono_set (iUnion_subset (cutSet_subset σ A))
  rw [← h1]
  exact tendsto_setIntegral_of_monotone hcm (monotone_cutSet σ A) h2

end Cut

/-! ## The estimate -/

variable {κ c₀ C₀ α : ℝ} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
  {𝓕 : Filtration ℝ≥0 mΩ} {D : Set ℂ} {f : ℂ → ℂ} {w : ℂ} {ε : ℝ}

/-- The main term and the error term are integrable over an event on which the disc is `4` times smaller than the radius. -/
theorem integrable_main (hκ : κ ∈ Ioo 0 4) (hα : 0 < α) (hS : LWFar.SMSetup P B 𝓕) (hD : IsOpen D) (hf : DifferentiableOn ℂ f D)
    (hfb : BijOn f D {u | 0 < u.im}) (hw : w ∈ D) (hε : 0 < ε) {τ : Ω → ℝ≥0} (hτ : Measurable τ) {A : Set Ω} (hA : MeasurableSet A)
    (hAε : ∀ᵐ ω ∂P, ω ∈ A → 4 * ε ≤ slitRad f (drive κ B ω) w (τ ω)) :
    IntegrableOn (fun ω => mainTerm κ f (drive κ B ω) w ε (τ ω)) A P ∧
      IntegrableOn (fun ω => mainTerm κ f (drive κ B ω) w ε (τ ω) * (2 * ε / slitRad f (drive κ B ω) w (τ ω)) ^ α) A P := by
  have hfw : 0 < (f w).im := hfb.mapsTo hw
  have hd : 0 < ‖deriv f w‖ := norm_pos_iff.2 (CA.Koebe.deriv_ne_zero_of_injOn hD hf hfb.injOn hw)
  obtain ⟨hr, hZ⟩ := aemeasurable_state_at hκ hS.brownian hS.meas hS.cont (f := f) (w := w) hfw hd hτ
  have hX : AEMeasurable (fun ω => mainTerm κ f (drive κ B ω) w ε (τ ω)) P := by
    show AEMeasurable (fun ω => (ε / slitRad f (drive κ B ω) w (τ ω)) ^ (1 - κ / 8) *
      sine (fwdMap (drive κ B ω) (τ ω) (f w)) ^ (8 / κ - 1)) P
    exact ((hr.const_div ε).pow_const (1 - κ / 8)).mul ((measurable_sine.comp_aemeasurable hZ).pow_const (8 / κ - 1))
  have hY : AEMeasurable (fun ω => mainTerm κ f (drive κ B ω) w ε (τ ω) *
      (2 * ε / slitRad f (drive κ B ω) w (τ ω)) ^ α) P := hX.mul ((hr.const_div (2 * ε)).pow_const α)
  have hb : ∀ᵐ ω ∂P.restrict A,
      (0 ≤ mainTerm κ f (drive κ B ω) w ε (τ ω) ∧ mainTerm κ f (drive κ B ω) w ε (τ ω) ≤ 1) ∧
        (0 ≤ (2 * ε / slitRad f (drive κ B ω) w (τ ω)) ^ α ∧ (2 * ε / slitRad f (drive κ B ω) w (τ ω)) ^ α ≤ 1) := by
    refine (ae_restrict_iff' hA).2 ?_
    filter_upwards [hAε, ae_notMem_hull hκ hS.brownian hS.meas hS.cont hfw] with ω h1 h2 hω
    have hmem : f w ∈ H \ fwdHull (drive κ B ω) (τ ω) := ⟨hfw, h2 _ (NNReal.coe_nonneg (τ ω))⟩
    have hpos : 0 < (fwdMap (drive κ B ω) (τ ω) (f w)).im :=
      FwdHolo.mapsTo_fwdMap (drive_continuous (hS.cont ω)) (NNReal.coe_nonneg (τ ω)) hmem
    exact ⟨mainTerm_mem hκ hε (h1 hω) hpos, ratio_mem hε (h1 hω) hα⟩
  constructor
  · refine Integrable.of_bound hX.restrict.aestronglyMeasurable 1 ?_
    filter_upwards [hb] with ω h
    exact (Real.norm_of_nonneg h.1.1).trans_le h.1.2
  · refine Integrable.of_bound hY.restrict.aestronglyMeasurable 1 ?_
    filter_upwards [hb] with ω h
    exact (Real.norm_of_nonneg (mul_nonneg h.1.1 h.2.1)).trans_le ((mul_le_of_le_one_left h.2.1 h.1.2).trans h.2.2)

/-- **The conditional probability of a hit after a finite stopping time.** There is one measurable `g` for all events of the past: its
integral over an event, on which the disc is `4` times smaller than the radius, is the probability of a hit on this event, and `g`
satisfies the one-point estimate with the radius and the image of the point at the time `σ`. -/
theorem exists_condHit (hκ : κ ∈ Ioo 0 4) (h1 : OnePointWith κ c₀ C₀ α) (hS : LWFar.SMSetup P B 𝓕) (hD : IsOpen D)
    (hf : DifferentiableOn ℂ f D) (hfb : BijOn f D {u | 0 < u.im}) (hw : w ∈ D) (hε : 0 < ε) {σ : Ω → ℝ≥0}
    (hσ : IsStoppingTime 𝓕 (fun ω => (σ ω : WithTop ℝ≥0))) :
    ∃ g : Ω → ℝ≥0∞, Measurable g ∧ (∀ ω, g ω ≤ 1) ∧
      (∀ A : Set Ω, MeasurableSet[hσ.measurableSpace] A →
        (∀ᵐ ω ∂P, ω ∈ A → 4 * ε ≤ slitRad f (drive κ B ω) w (σ ω)) →
        P (A ∩ {ω | Hits D f (drive κ B ω) w ε}) = ∫⁻ ω in A, g ω ∂P) ∧
      ∀ᵐ ω ∂P, 4 * ε ≤ slitRad f (drive κ B ω) w (σ ω) →
        |(g ω).toReal - c₀ * mainTerm κ f (drive κ B ω) w ε (σ ω)| ≤
          C₀ * (mainTerm κ f (drive κ B ω) w ε (σ ω) * (2 * ε / slitRad f (drive κ B ω) w (σ ω)) ^ α) := by
  have hfw : 0 < (f w).im := hfb.mapsTo hw
  have hfree := ae_notMem_hull hκ hS.brownian hS.meas hS.cont hfw
  obtain ⟨hgm, hform⟩ := restart_formula hκ hS hσ (V := fun ω => target D f w ε (drive κ B ω) (σ ω))
    (fun ω => isOpen_target hD hf hfb (drive_continuous (hS.cont ω)) (drive_zero (hS.zero ω)) (NNReal.coe_nonneg (σ ω)))
    (measurableSet_target hS κ hσ hD hf hfb w ε)
  refine ⟨_, hgm, fun ω => prob_le_one, fun A hA hAε => ?_, ?_⟩
  · have e : P (A ∩ {ω | Hits D f (drive κ B ω) w ε}) = P (A ∩ {ω | ∃ u : ℝ, 0 ≤ u ∧
        sleTrace κ (StrongMarkov.smShift B σ) ω u ∈ target D f w ε (drive κ B ω) (σ ω)}) := by
      refine measure_congr (eventuallyEqSet_iff.2 ?_)
      filter_upwards [hAε, hfree, ae_hits_iff hκ hS hσ D f w ε] with ω h2 h3 h4
      have key : ω ∈ A → (Hits D f (drive κ B ω) w ε ↔ ∃ u : ℝ, 0 ≤ u ∧
          sleTrace κ (StrongMarkov.smShift B σ) ω u ∈ target D f w ε (drive κ B ω) (σ ω)) := fun hω => by
        have h5 : ε ≤ slitRad f (drive κ B ω) w (σ ω) / 2 := by linarith [h2 hω]
        exact h4 ((ball_subset_ball h5).trans (ball_subset_slitDom hD hf hfb (drive_continuous (hS.cont ω))
          (drive_zero (hS.zero ω)) (NNReal.coe_nonneg (σ ω)) hw (h3 _ (NNReal.coe_nonneg (σ ω)))))
      exact ⟨fun h => ⟨h.1, (key h.1).1 h.2⟩, fun h => ⟨h.1, (key h.1).2 h.2⟩⟩
    exact e.trans (hform A hA)
  · filter_upwards [hfree] with ω h3 h4
    exact one_point_left h1 (isBrownian_restart hS hσ) hD hf hfb (drive_continuous (hS.cont ω)) (drive_zero (hS.zero ω))
      (NNReal.coe_nonneg (σ ω)) hw (h3 _ (NNReal.coe_nonneg (σ ω))) hε h4

/-- **The one-point estimate after a finite stopping time**, integrated over an event of the past. -/
theorem one_after_finite (hκ : κ ∈ Ioo 0 4) (h1 : OnePointWith κ c₀ C₀ α) (hS : LWFar.SMSetup P B 𝓕) (hD : IsOpen D)
    (hf : DifferentiableOn ℂ f D) (hfb : BijOn f D {u | 0 < u.im}) (hw : w ∈ D) (hε : 0 < ε) {σ : Ω → ℝ≥0}
    (hσ : IsStoppingTime 𝓕 (fun ω => (σ ω : WithTop ℝ≥0))) {A : Set Ω} (hA : MeasurableSet[hσ.measurableSpace] A)
    (hAε : ∀ᵐ ω ∂P, ω ∈ A → 4 * ε ≤ slitRad f (drive κ B ω) w (σ ω)) :
    |P.real (A ∩ {ω | Hits D f (drive κ B ω) w ε}) - c₀ * ∫ ω in A, mainTerm κ f (drive κ B ω) w ε (σ ω) ∂P| ≤
      C₀ * ∫ ω in A, mainTerm κ f (drive κ B ω) w ε (σ ω) * (2 * ε / slitRad f (drive κ B ω) w (σ ω)) ^ α ∂P := by
  have hAm : MeasurableSet A := hσ.measurableSpace_le A hA
  obtain ⟨iX, iY⟩ := integrable_main hκ h1.2.2.1 hS hD hf hfb hw hε (StrongMarkov.measurable_of_isStoppingTime hσ) hAm hAε
  obtain ⟨g, hgm, hg1, hint, hb⟩ := exists_condHit hκ h1 hS hD hf hfb hw hε hσ
  have ig : Integrable (fun ω => (g ω).toReal) (P.restrict A) := by
    refine Integrable.of_bound hgm.ennreal_toReal.aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
    have h2 : (g ω).toReal ≤ (1 : ℝ≥0∞).toReal := ENNReal.toReal_mono ENNReal.one_ne_top (hg1 ω)
    rw [ENNReal.toReal_one] at h2
    exact (Real.norm_of_nonneg ENNReal.toReal_nonneg).trans_le h2
  have e1 : P.real (A ∩ {ω | Hits D f (drive κ B ω) w ε}) = ∫ ω in A, (g ω).toReal ∂P := by
    have h2 := integral_toReal (μ := P.restrict A) hgm.aemeasurable (ae_of_all _ fun ω => (hg1 ω).trans_lt ENNReal.one_lt_top)
    rw [← hint A hA hAε] at h2
    exact h2.symm
  have e2 : ∫ ω in A, (g ω).toReal ∂P - c₀ * ∫ ω in A, mainTerm κ f (drive κ B ω) w ε (σ ω) ∂P =
      ∫ ω in A, ((g ω).toReal - c₀ * mainTerm κ f (drive κ B ω) w ε (σ ω)) ∂P := by
    rw [integral_sub ig (iX.integrable.const_mul c₀), integral_const_mul]
  rw [e1, e2, ← Real.norm_eq_abs, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (iY.integrable.const_mul C₀) ?_
  filter_upwards [ae_restrict_of_ae hb, (ae_restrict_iff' hAm).2 hAε] with ω h2 h3
  exact (Real.norm_eq_abs _).trans_le (h2 h3)

/-- **The one-point estimate after a stopping time**, integrated over an event of the past on which `σ` is finite. -/
theorem one_after_core (hκ : κ ∈ Ioo 0 4) (h1 : OnePointWith κ c₀ C₀ α) (hS : LWFar.SMSetup P B 𝓕) (hD : IsOpen D)
    (hf : DifferentiableOn ℂ f D) (hfb : BijOn f D {u | 0 < u.im}) (hw : w ∈ D) (hε : 0 < ε) {σ : Ω → WithTop ℝ≥0}
    (hσ : IsStoppingTime 𝓕 σ) {A : Set Ω} (hA : MeasurableSet[hσ.measurableSpace] A) (hAσ : ∀ᵐ ω ∂P, ω ∈ A → σ ω ≠ ⊤)
    (hAε : ∀ᵐ ω ∂P, ω ∈ A → 4 * ε ≤ slitRad f (drive κ B ω) w ((σ ω).untopD 0).toReal) :
    |P.real (A ∩ {ω | Hits D f (drive κ B ω) w ε}) -
        c₀ * ∫ ω in A, mainTerm κ f (drive κ B ω) w ε ((σ ω).untopD 0).toReal ∂P| ≤
      C₀ * ∫ ω in A, mainTerm κ f (drive κ B ω) w ε ((σ ω).untopD 0).toReal *
        (2 * ε / slitRad f (drive κ B ω) w ((σ ω).untopD 0).toReal) ^ α ∂P := by
  have hAm : MeasurableSet A := hσ.measurableSpace_le A hA
  have hcm : ∀ n, MeasurableSet (cutSet σ A n) := fun n => hAm.inter (𝓕.le (n : ℝ≥0) _ (hσ (n : ℝ≥0)))
  obtain ⟨iX, iY⟩ := integrable_main hκ h1.2.2.1 hS hD hf hfb hw hε (measurable_untop hσ) hAm hAε
  have key : ∀ n : ℕ, |P.real (cutSet σ A n ∩ {ω | Hits D f (drive κ B ω) w ε}) -
        c₀ * ∫ ω in cutSet σ A n, mainTerm κ f (drive κ B ω) w ε ((σ ω).untopD 0).toReal ∂P| ≤
      C₀ * ∫ ω in cutSet σ A n, mainTerm κ f (drive κ B ω) w ε ((σ ω).untopD 0).toReal *
        (2 * ε / slitRad f (drive κ B ω) w ((σ ω).untopD 0).toReal) ^ α ∂P := by
    intro n
    have hAn : ∀ᵐ ω ∂P, ω ∈ cutSet σ A n → 4 * ε ≤ slitRad f (drive κ B ω) w (cutAt σ n ω) := by
      filter_upwards [hAε] with ω h hω
      rw [cutAt_of_mem hω]
      exact h (cutSet_subset σ A n hω)
    have h2 := one_after_finite hκ h1 hS hD hf hfb hw hε (σ := cutAt σ n) (isStoppingTime_cutAt hσ n)
      (measurableSet_cutSet hσ n hA) hAn
    have e1 : ∫ ω in cutSet σ A n, mainTerm κ f (drive κ B ω) w ε (cutAt σ n ω) ∂P =
        ∫ ω in cutSet σ A n, mainTerm κ f (drive κ B ω) w ε ((σ ω).untopD 0).toReal ∂P :=
      setIntegral_congr_fun (hcm n) fun ω hω =>
        congrArg (fun r : ℝ≥0 => mainTerm κ f (drive κ B ω) w ε r) (cutAt_of_mem hω)
    have e2 : ∫ ω in cutSet σ A n, mainTerm κ f (drive κ B ω) w ε (cutAt σ n ω) *
          (2 * ε / slitRad f (drive κ B ω) w (cutAt σ n ω)) ^ α ∂P =
        ∫ ω in cutSet σ A n, mainTerm κ f (drive κ B ω) w ε ((σ ω).untopD 0).toReal *
          (2 * ε / slitRad f (drive κ B ω) w ((σ ω).untopD 0).toReal) ^ α ∂P :=
      setIntegral_congr_fun (hcm n) fun ω hω =>
        congrArg (fun r : ℝ≥0 => mainTerm κ f (drive κ B ω) w ε r * (2 * ε / slitRad f (drive κ B ω) w r) ^ α) (cutAt_of_mem hω)
    rw [e1, e2] at h2
    exact h2
  have t0 := (ENNReal.tendsto_toReal (measure_ne_top P (A ∩ {ω | Hits D f (drive κ B ω) w ε}))).comp
    (tendsto_cutSet hAσ {ω | Hits D f (drive κ B ω) w ε})
  have t1 : Tendsto (fun n => P.real (cutSet σ A n ∩ {ω | Hits D f (drive κ B ω) w ε})) atTop
      (𝓝 (P.real (A ∩ {ω | Hits D f (drive κ B ω) w ε}))) := t0
  have t2 := tendsto_setIntegral_cutSet hcm hAσ iX
  have t3 := tendsto_setIntegral_cutSet hcm hAσ iY
  exact le_of_tendsto_of_tendsto' ((t1.sub (t2.const_mul c₀)).abs) (t3.const_mul C₀) key

end MoT.N23.OneAfter
