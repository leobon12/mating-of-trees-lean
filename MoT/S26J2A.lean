import MoT.Sk26Exp
import MoT.SkBDef

/-!
# 26.J2, part A: tools

* `intervalRec_shift`, `intervalRec_comp`: the record of a shifted curve, and of fewer labels.
* `ae_offset`: a property of almost every pair (sample, time) at random starts with a uniform offset. The same as in `Sk26JoinB`, repeated because
  pieces do not import a join file.
* `selected_map_ac`, `exper_map_ac`: the sample of the selected jump, and that of an experiment, have laws absolutely continuous to the given one.
* `aem_invL`: the opening time of the gap of a random label is measurable up to null sets.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S26J2

open MoT.Sfc MoT.Lev MoT.Sk26

/-! ## Records -/

theorem intervalRec_shift {ι : Type*} (lab : ι → ℝ) (s t c : ℝ) (f : ℝ → ℂ) :
    Sec23.intervalRec lab s t (fun u => f (u - c)) = Sec23.intervalRec (fun i => lab i - c) (s - c) (t - c) f := by
  have h1 : (fun u => f (u - c)) '' Icc s t = f '' Icc (s - c) (t - c) := by
    rw [← image_image f (fun u => u - c), image_sub_const_Icc]
  have h2 : ∀ x : ℝ, x ∈ Ioo s t ↔ x - c ∈ Ioo (s - c) (t - c) := fun x => by simp
  funext p
  unfold Sec23.intervalRec
  simp only [h1, h2]

theorem intervalRec_comp {ι κ : Type*} (lab : ι → ℝ) (g : κ → ι) (s t : ℝ) (f : ℝ → ℂ) (p : κ × κ × κ) :
    Sec23.intervalRec (fun k => lab (g k)) s t f p = Sec23.intervalRec lab s t f (g p.1, g p.2.1, g p.2.2) := rfl

/-- The record with the labels `x + k`, from the record with labels relative to the beginning `x + i` of the interval. -/
theorem intervalRec_eq_recAt (x : ℝ) (i i' : ℚ) (f : ℝ → ℂ) (p : ℚ × ℚ × ℚ) :
    Sec23.intervalRec (fun k : ℚ => x + (k : ℝ)) (x + i) (x + i') f p =
      SkB.recAt (x + i) ((i' - i : ℚ) : ℝ) f (p.1 - i, p.2.1 - i, p.2.2 - i) := by
  have e : (fun k : ℚ => x + (k : ℝ)) = fun k : ℚ => (fun q : ℚ => x + (i : ℝ) + (q : ℝ)) (k - i) := by
    funext k; push_cast; ring
  have e' : x + (i' : ℝ) = x + (i : ℝ) + ((i' - i : ℚ) : ℝ) := by push_cast; ring
  rw [e, e']
  rfl

/-! ## Random starts -/

/-- A property of almost every pair (sample, time) holds at `S + Δ + q` for all rational `q`, if the sample has an absolutely continuous law, `S` is any
random time, and `Δ` is uniform on `[0,1]`, independent of both. -/
theorem ae_offset {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W] {P : Measure Ω} [SFinite P] {Q : Measure W} [SFinite Q] {f : W → Ω}
    (hf : AEMeasurable f Q) (hac : Q.map f ≪ P) {S : W → ℝ} (hS : AEMeasurable S Q) {G : Ω × ℝ → Prop} (hG : ∀ᵐ p ∂P.prod volume, G p) :
    ∀ᵐ p ∂Q.prod (volume.restrict (Icc (0 : ℝ) 1)), ∀ q : ℚ, G (f p.1, S p.1 + p.2 + q) := by
  obtain ⟨A, hA, hAm, hA0⟩ := exists_measurable_superset_of_null (ae_iff.1 hG)
  have h1 : ∀ᵐ x ∂P, volume (Prod.mk x ⁻¹' A) = 0 := (Measure.measure_prod_null hAm).1 hA0
  have h2 : ∀ᵐ w ∂Q, volume (Prod.mk (f w) ⁻¹' A) = 0 := ae_of_ae_map hf (hac.ae_le h1)
  rw [ae_all_iff]
  intro q
  have hac' : (Q.prod (volume.restrict (Icc (0 : ℝ) 1))).map (fun p : W × ℝ => (hf.mk f p.1, hS.mk S p.1 + p.2 + (q : ℝ))) A = 0 := by
    have hm' : Measurable fun p : W × ℝ => (hf.mk f p.1, hS.mk S p.1 + p.2 + (q : ℝ)) :=
      (hf.measurable_mk.comp measurable_fst).prodMk (((hS.measurable_mk.comp measurable_fst).add measurable_snd).add_const _)
    rw [Measure.map_apply hm' hAm, Measure.measure_prod_null (hm' hAm)]
    filter_upwards [h2, hf.ae_eq_mk, hS.ae_eq_mk] with w hw e1 e2
    refine le_antisymm ((Measure.restrict_apply_le _ _).trans ?_) zero_le
    have e : Prod.mk w ⁻¹' ((fun p : W × ℝ => (hf.mk f p.1, hS.mk S p.1 + p.2 + (q : ℝ))) ⁻¹' A) =
        (fun t => t + (S w + q)) ⁻¹' (Prod.mk (f w) ⁻¹' A) := by
      ext t
      simp only [mem_preimage, ← e1, ← e2]
      rw [show S w + t + (q : ℝ) = t + (S w + q) by ring]
    rw [e, measure_preimage_add_right]
    exact hw.le
  have hm' : Measurable fun p : W × ℝ => (hf.mk f p.1, hS.mk S p.1 + p.2 + (q : ℝ)) :=
    (hf.measurable_mk.comp measurable_fst).prodMk (((hS.measurable_mk.comp measurable_fst).add measurable_snd).add_const _)
  rw [Measure.map_apply hm' hAm] at hac'
  have e1 : ∀ᵐ p ∂Q.prod (volume.restrict (Icc (0 : ℝ) 1)), f p.1 = hf.mk f p.1 := Measure.quasiMeasurePreserving_fst.ae hf.ae_eq_mk
  have e2 : ∀ᵐ p ∂Q.prod (volume.restrict (Icc (0 : ℝ) 1)), S p.1 = hS.mk S p.1 := Measure.quasiMeasurePreserving_fst.ae hS.ae_eq_mk
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hac', e1, e2] with p hp h3 h4
  by_contra h
  refine hp ?_
  rw [mem_preimage, ← h3, ← h4]
  exact hA h

/-! ## The clocks -/

section Clock

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem invL_le {F : Set ℝ≥0} {ℓ : ℝ≥0 → ℝ≥0} (h : IsClock F ℓ) (v t : ℝ≥0) : invL ℓ v ≤ t ↔ v ≤ ℓ t := by
  constructor
  · intro h1
    have hm : invL ℓ v ∈ {t | v ≤ ℓ t} :=
      (isClosed_le continuous_const h.cont).csInf_mem (h.top.eventually_ge_atTop v).exists (OrderBot.bddBelow _)
    exact le_trans hm (h.mono h1)
  · exact fun h1 => csInf_le (OrderBot.bddBelow _) h1

theorem invR_lt {F : Set ℝ≥0} {ℓ : ℝ≥0 → ℝ≥0} (h : IsClock F ℓ) (s q : ℝ≥0) : invR ℓ s < q ↔ s < ℓ q := by
  constructor
  · intro h1
    obtain ⟨t, ht, h2⟩ := exists_lt_of_csInf_lt (h.top.eventually_gt_atTop s).exists h1
    exact lt_of_lt_of_le ht (h.mono h2.le)
  · intro h1
    have h2 : {t | s < ℓ t} ∈ 𝓝 q := (isOpen_lt continuous_const h.cont).mem_nhds h1
    have hq : 0 < q := pos_iff_ne_zero.2 fun e => by rw [e, h.zero] at h1; exact not_lt_zero h1
    obtain ⟨l, hl, h3⟩ := exists_Ioc_subset_of_mem_nhds h2 ⟨0, hq⟩
    obtain ⟨m, h4, h5⟩ := exists_between hl
    exact (csInf_le (OrderBot.bddBelow _) (h3 ⟨h4, h5.le⟩)).trans_lt h5

/-- Off a null set of the first component, a time which is defined by the clock at rational times is measurable in (sample, label). -/
theorem aem_of_rat {ℓ : ℝ≥0 → Ω → ℝ≥0} (hm : ∀ t, AEMeasurable (ℓ t) P) {μ : Measure (Ω × ℝ≥0)} (hμ : μ.map Prod.fst ≪ P)
    (T : Ω × ℝ≥0 → ℝ≥0) (r : ℝ≥0 → ℝ≥0 → Prop) (hr : MeasurableSet {p : ℝ≥0 × ℝ≥0 | r p.1 p.2})
    (hT : ∀ᵐ ω ∂P, ∀ v t, T (ω, v) < t ↔ ∃ q : ℚ≥0, (q : ℝ≥0) < t ∧ r v (ℓ q ω)) : AEMeasurable T μ := by
  classical
  obtain ⟨A, hA, hAm, hA0⟩ := exists_measurable_superset_of_null
    (ae_iff.1 (hT.and (ae_all_iff.2 fun q : ℚ≥0 => (hm (q : ℝ≥0)).ae_eq_mk)))
  have hA' : ∀ ω ∉ A, (∀ v t, T (ω, v) < t ↔ ∃ q : ℚ≥0, (q : ℝ≥0) < t ∧ r v (ℓ q ω)) ∧ ∀ q : ℚ≥0, ℓ q ω = (hm (q : ℝ≥0)).mk _ ω :=
    fun ω h => not_not.1 fun h' => h (hA h')
  have hae : ∀ᵐ q ∂μ, q.1 ∉ A := ae_of_ae_map measurable_fst.aemeasurable (hμ.ae_le (measure_eq_zero_iff_ae_notMem.1 hA0))
  have hN : MeasurableSet {q : Ω × ℝ≥0 | q.1 ∈ A} := measurable_fst hAm
  refine ⟨fun q => if q.1 ∈ A then 0 else T q, measurable_of_Iio fun t => ?_, hae.mono fun q hq => by simp [hq]⟩
  have hE : MeasurableSet (⋃ (q : ℚ≥0) (_ : (q : ℝ≥0) < t), {p : Ω × ℝ≥0 | r p.2 ((hm (q : ℝ≥0)).mk _ p.1)}) :=
    MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ =>
      (measurable_snd.prodMk ((hm (q : ℝ≥0)).measurable_mk.comp measurable_fst)) hr
  rcases eq_or_ne t 0 with rfl | h0
  · convert MeasurableSet.empty; ext q; simp
  have e : (fun q : Ω × ℝ≥0 => if q.1 ∈ A then 0 else T q) ⁻¹' Iio t =
      {q | q.1 ∈ A} ∪ ({q | q.1 ∈ A}ᶜ ∩ ⋃ (q : ℚ≥0) (_ : (q : ℝ≥0) < t), {p : Ω × ℝ≥0 | r p.2 ((hm (q : ℝ≥0)).mk _ p.1)}) := by
    ext ⟨ω, v⟩
    by_cases h : ω ∈ A
    · simp [h, pos_iff_ne_zero.2 h0]
    · have h1 := (hA' ω h).1 v t
      simp only [(hA' ω h).2] at h1
      simp [h, h1]
  rw [e]
  exact hN.union (hN.compl.inter hE)

theorem rat_btwn {a b : ℝ≥0} (h : a < b) : ∃ q : ℚ≥0, a < (q : ℝ≥0) ∧ (q : ℝ≥0) < b := by
  obtain ⟨q, h0, h1, h2⟩ := (NNReal.lt_iff_exists_rat_btwn a b).1 h
  lift q to ℚ≥0 using h0
  have e : Real.toNNReal ((q : ℚ) : ℝ) = (q : ℝ≥0) := NNReal.coe_injective (by rw [Real.coe_toNNReal _ (by positivity)]; rfl)
  rw [e] at h1 h2
  exact ⟨q, h1, h2⟩

theorem aem_invL {F : Ω → Set ℝ≥0} {ℓ : ℝ≥0 → Ω → ℝ≥0} (hm : ∀ t, AEMeasurable (ℓ t) P) (hc : ∀ᵐ ω ∂P, IsClock (F ω) (path ℓ ω))
    {μ : Measure (Ω × ℝ≥0)} (hμ : μ.map Prod.fst ≪ P) : AEMeasurable (fun q : Ω × ℝ≥0 => invL (path ℓ q.1) q.2) μ := by
  refine aem_of_rat hm hμ _ (fun v x => v ≤ x) (measurableSet_le measurable_fst measurable_snd) ?_
  filter_upwards [hc] with ω hω v t
  constructor
  · intro h
    obtain ⟨q, h1, h2⟩ := rat_btwn h
    exact ⟨q, h2, (invL_le hω v q).1 h1.le⟩
  · rintro ⟨q, h1, h2⟩
    exact ((invL_le hω v q).2 h2).trans_lt h1

theorem aem_invR {F : Ω → Set ℝ≥0} {ℓ : ℝ≥0 → Ω → ℝ≥0} (hm : ∀ t, AEMeasurable (ℓ t) P) (hc : ∀ᵐ ω ∂P, IsClock (F ω) (path ℓ ω))
    {μ : Measure (Ω × ℝ≥0)} (hμ : μ.map Prod.fst ≪ P) : AEMeasurable (fun q : Ω × ℝ≥0 => invR (path ℓ q.1) q.2) μ := by
  refine aem_of_rat hm hμ _ (fun v x => v < x) (measurableSet_lt measurable_fst measurable_snd) ?_
  filter_upwards [hc] with ω hω v t
  constructor
  · intro h
    obtain ⟨q, h1, h2⟩ := rat_btwn h
    exact ⟨q, h2, (invR_lt hω v q).1 h1⟩
  · rintro ⟨q, h1, h2⟩
    exact ((invR_lt hω v q).2 h2).trans h1

end Clock

/-! ## Absolute continuity -/

section Laws

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {Z : ℝ≥0 → Ω → ℝ × ℝ} {ℓ : ℝ≥0 → Ω → ℝ≥0}

/-- What is almost sure for the sample is almost sure under the law of the selected jump, if there are such jumps. -/
theorem selected_map_ac {j : Side} {δ : ℝ} {m : ℝ≥0} {N : Measure (Ω × ℝ≥0)} (hN : IsSelected P ℓ Z j δ m N) (h0 : selInt P ℓ Z j δ m 1 ≠ 0) :
    N.map Prod.fst ≪ P := by
  refine Measure.AbsolutelyContinuous.mk fun A hAm hA0 => ?_
  rw [Measure.map_apply measurable_fst hAm]
  have hM : MeasurableSet (Prod.fst ⁻¹' A : Set (Ω × ℝ≥0)) := measurable_fst hAm
  have h1 := hN.int ((Prod.fst ⁻¹' A).indicator 1) (measurable_one.indicator hM)
  have h2 : selInt P ℓ Z j δ m ((Prod.fst ⁻¹' A).indicator 1) = 0 := by
    unfold selInt
    rw [lintegral_eq_zero_of_ae_eq_zero]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hA0] with ω hω
    simp [hω]
  rw [h2, lintegral_indicator_one hM] at h1
  exact (mul_eq_zero.1 h1).resolve_right h0

/-- The sample of an experiment has a law absolutely continuous to the given one ("a density given by the weighted local-time integral"). -/
theorem exper_map_ac [IsProbabilityMeasure P] {F : Ω → Set ℝ≥0} (hm : ∀ t, AEMeasurable (ℓ t) P) (hc : ∀ᵐ ω ∂P, IsClock (F ω) (path ℓ ω)) (R : ℝ) :
    (expLaw P ℓ Z R).map (fun q => q.1.1) ≪ P := by
  have hs : SFinite leb := by unfold leb; infer_instance
  refine Measure.AbsolutelyContinuous.mk fun A hAm hA0 => ?_
  have hf : Measurable fun q : Exper Ω => q.1.1 := measurable_fst.comp measurable_fst
  rw [Measure.map_apply hf hAm]
  have hrec : Sk24.recPot P ℓ (Prod.fst ⁻¹' A) = 0 := by
    have h1 : AEMeasurable (fun q : Ω × ℝ≥0 => (q.1, invR (path ℓ q.1) q.2)) (P.prod leb) :=
      measurable_fst.aemeasurable.prodMk (aem_invR hm hc Measure.quasiMeasurePreserving_fst.absolutelyContinuous)
    rw [Sk24.recPot, Measure.map_apply_of_aemeasurable h1 (measurable_fst hAm)]
    exact Measure.quasiMeasurePreserving_fst.preimage_null hA0
  have htag : Sk24.tagLaw P ℓ Z (Prod.fst ⁻¹' A) = 0 := by
    rw [Sk24.tagLaw, Measure.smul_apply, withDensity_absolutelyContinuous _ _ hrec, smul_zero]
  have hexp : Sk24.tagExp P ℓ Z ((fun q => q.1.1) ⁻¹' A) = 0 := by
    have e : ((fun q : Exper Ω => q.1.1) ⁻¹' A) = (Prod.fst ⁻¹' A) ×ˢ univ := by ext; simp
    rw [Sk24.tagExp, e, Measure.prod_prod, htag, zero_mul]
  exact ProbabilityTheory.cond_absolutelyContinuous hexp

end Laws

end MoT.S26J2
