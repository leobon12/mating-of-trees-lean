import MoT.S26TR11D
import MoT.Pf.S26_Tr10

/-!
# 26.Tr11, part H: good events from 24.6

`prob_zero`: 26.Tr10 for measurable bad events. `good_seq`: on the coupling, along a sequence of good events, the observations of 24.6 of the tagged beads
converge to those of a field which has any given almost sure property of the limit law.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal BoundedContinuousFunction Real Classical

namespace MoT.S26TR11

open MoT.Sfc MoT.Lev MoT.Sk24 MoT.Sk26 MoT.Sk24t

theorem prob_zero {X : Type} [MeasurableSpace X] {Q : Measure X} [IsProbabilityMeasure Q] {B : ℕ → Set X} (hB : ∀ n, NullMeasurableSet (B n) Q)
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∃ A : ℕ → Set X, (∀ n, MeasurableSet (A n)) ∧ (∀ n, Q (A n)ᶜ ≤ ε) ∧
      ∀ᵐ w ∂Q, ∀ s : ℕ → ℕ, StrictMono s → (∀ k, w ∈ A (s k)) → ∃ t : ℕ → ℕ, StrictMono t ∧ ∀ᶠ k in atTop, w ∉ B (s (t k))) :
    Tendsto (fun n => Q (B n)) atTop (𝓝 0) := by
  have h1 := Pf.S26_Tr10.tendstoInMeasure_of_good_events Q (fun n => (B n).indicator fun _ => (1 : ℝ)) (fun _ => 0)
    (fun n => (aemeasurable_const.indicator₀ (hB n)).aestronglyMeasurable) aestronglyMeasurable_const (fun ε hε => by
      obtain ⟨A, a1, a2, a3⟩ := h ε hε
      refine ⟨A, a1, a2, a3.mono fun w hw s hs hA => ?_⟩
      obtain ⟨t, ht, h2⟩ := hw s hs hA
      exact ⟨t, ht, tendsto_const_nhds.congr' (h2.mono fun k hk => (indicator_of_notMem hk _).symm)⟩)
  have h2 := tendstoInMeasure_iff_dist.1 h1 1 one_pos
  refine h2.congr fun n => congrArg Q ?_
  ext w
  by_cases hw : w ∈ B n
  · simp [hw]
  · simp [hw]

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {h : Ω → PlaneField} {ξ : Ω → Contour} {m : ℝ≥0 → Ω → ℝ≥0}
  {R : ℕ → ℝ≥0} {Q : Measure (Joint Ω)} {O : ℕ → Joint Ω → HField × ℝ}

/-- The limit law of 24.6 on fields. -/
def limF (γ : ℝ) : Measure HField := ProbabilityTheory.cond (diskField γ 2) {h | 1 < perimeter γ h}

theorem prob_limF (hγ : γ ∈ Ioo 0 2) : IsProbabilityMeasure (limF γ) := by
  obtain ⟨h1, h2, -⟩ := Lim.per_cond hγ
  exact cond_isProbabilityMeasure_of_finite h1.ne' h2.ne

/-- **Good events.** -/
theorem good_seq [IsProbabilityMeasure Q] (hγ : Zip.Range γ) (D : TagData γ h ξ m R Q O) {H : HField → ℝ} {φ : ℕ → C(Sph, ℝ)}
    (hae : ∀ r : ℝ, AEMeasurable (fun q => tagObs γ φ H r (atTag γ 1 q)) (tagBead γ))
    (hlim : ∀ Φ : Obs →ᵇ ℝ, Tendsto (fun r : ℝ => ∫ q, Φ (tagObs γ φ H r (atTag γ 1 q)) ∂ProbabilityTheory.cond (tagBead γ) (longBead γ r)) atTop
      (𝓝 (∫ h, Φ (diskObs γ φ h) ∂limF γ))) {p : HField → Prop} (hp : ∀ᵐ k ∂limF γ, p k) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ A : ℕ → Set (Joint Ω), (∀ n, MeasurableSet (A n)) ∧ (∀ n, Q (A n)ᶜ ≤ ε) ∧
      ∀ᵐ w ∂Q, ∀ s : ℕ → ℕ, StrictMono s → (∀ k, w ∈ A (s k)) → ∃ t : ℕ → ℕ, StrictMono t ∧ ∃ k₀, p k₀ ∧
        Tendsto (fun k => tagObs γ φ H (R (s (t k))) (atTag γ 1 (O (s (t k)) w))) atTop (𝓝 (diskObs γ φ k₀)) := by
  have hγ' := Lim.range_two hγ
  have := prob_limF hγ'
  have hdm := Lim.measurable_diskObs hγ' φ
  have : IsProbabilityMeasure ((limF γ).map (diskObs γ φ)) := (Measure.isProbabilityMeasure_map_iff hdm.aemeasurable).2 inferInstance
  -- the observations and their measurable versions
  have hZ : ∀ n, AEMeasurable (fun w => tagObs γ φ H (R n) (atTag γ 1 (O n w))) Q := fun n => by
    refine AEMeasurable.comp_aemeasurable (g := fun q => tagObs γ φ H (R n) (atTag γ 1 q)) ?_ (D.meas n)
    refine (hae (R n)).mono_ac (Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_)
    rw [Measure.map_apply_of_aemeasurable (D.meas n) hA]
    exact measure_eq_zero_iff_ae_notMem.2 ((D.prop (measure_eq_zero_iff_ae_notMem.1 h0)).mono fun w hw => hw n)
  have hZe : ∀ᵐ w ∂Q, ∀ n, tagObs γ φ H (R n) (atTag γ 1 (O n w)) = (hZ n).mk _ w := ae_all_iff.2 fun n => (hZ n).ae_eq_mk
  have hlaw : TendstoInDistribution (fun n => (hZ n).mk _) atTop id (fun _ => Q) ((limF γ).map (diskObs γ φ)) := by
    refine ⟨fun n => (hZ n).measurable_mk.aemeasurable, aemeasurable_id, ?_⟩
    refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun Φ => ?_
    have h1 : ∀ n, ∫ e, Φ e ∂(Q.map ((hZ n).mk _)) = ∫ w, Φ (tagObs γ φ H (R n) (atTag γ 1 (O n w))) ∂Q := fun n => by
      rw [integral_map (hZ n).measurable_mk.aemeasurable Φ.continuous.measurable.aestronglyMeasurable]
      exact integral_congr_ae ((hZ n).ae_eq_mk.mono fun w hw => (congrArg Φ hw).symm)
    have h2 : ∫ e, Φ e ∂((limF γ).map (diskObs γ φ)).map id = ∫ k, Φ (diskObs γ φ k) ∂limF γ := by
      rw [Measure.map_id, integral_map hdm.aemeasurable Φ.continuous.measurable.aestronglyMeasurable]
    show Tendsto (fun n => ∫ e, Φ e ∂(Q.map ((hZ n).mk _))) atTop (𝓝 (∫ e, Φ e ∂((limF γ).map (diskObs γ φ)).map id))
    simp only [h1, h2]
    -- scaled to be bounded by one
    set K : ℝ := ‖Φ‖ + 1 with hK
    have hK0 : 0 < K := by positivity
    have h3 := D.lim (fun r q => K⁻¹ * Φ (tagObs γ φ H r (atTag γ 1 q))) (K⁻¹ * ∫ k, Φ (diskObs γ φ k) ∂limF γ)
      (fun r => (Φ.continuous.measurable.comp_aemeasurable (hae r)).const_mul _) (fun r x => ?_) ?_
    · have h4 := h3.const_mul K
      simpa only [integral_const_mul, mul_inv_cancel_left₀ hK0.ne'] using h4
    · rw [abs_mul, abs_of_pos (inv_pos.2 hK0), inv_mul_le_iff₀ hK0, mul_one]
      exact (Φ.norm_coe_le_norm _).trans (by linarith)
    · simp only [integral_const_mul]
      exact (hlim Φ).const_mul _
  -- the good values
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hg : ∀ᵐ e ∂(limF γ).map (diskObs γ φ), ∃ k, p k ∧ diskObs γ φ k = e := S16C3B.ae_map_exists hdm hp
  obtain ⟨T, h1, h2, h3⟩ := exists_measurable_superset_of_null (ae_iff.1 hg)
  obtain ⟨A, a1, a2, a3⟩ := Pf.S26_Tr10.good_events Q (fun n => (hZ n).mk _) (fun _ _ => ()) (fun n => (hZ n).measurable_mk) (fun _ => measurable_const)
    ((limF γ).map (diskObs γ φ)) hlaw (by simpa only [range_const] using isTightMeasureSet_singleton) Tᶜ h2.compl (by rwa [compl_compl]) ε hε
  refine ⟨A, a1, a2, hZe.mono fun w hw s hs hA => ?_⟩
  obtain ⟨t, ht, -, z, hz, -, h4⟩ := a3 w s hs hA
  obtain ⟨k₀, hk, hkz⟩ : ∃ k, p k ∧ diskObs γ φ k = z := by_contra fun hn => hz (h1 hn)
  refine ⟨t, ht, k₀, hk, ?_⟩
  rw [hkz]
  exact h4.congr fun k => (hw _).symm

/-- Events given by a Borel relation with an unknown are measurable for the completed law. -/
theorem null_bad {X E Y : Type} [MeasurableSpace X] {Q : Measure X} [SFinite Q] [MeasurableSpace E] [StandardBorelSpace E] [MeasurableSpace Y]
    [StandardBorelSpace Y] {f : X → E} (hf : AEMeasurable f Q) {S : Set (E × Y)} (hS : MeasurableSet S) : NullMeasurableSet {x | ∃ y, (f x, y) ∈ S} Q := by
  let _ := upgradeStandardBorel E
  have h1 : AnalyticSet (Prod.fst '' S) := hS.analyticSet_image measurable_fst
  have h2 := QuantumZipper.Thm18Asm.G4Core.analyticSet_nullMeasurableSet_of_sFinite h1 (Q.map f)
  obtain ⟨T, hT, hST⟩ := h2
  have h3 : {x | ∃ y, (f x, y) ∈ S} =ᵐ[Q] f ⁻¹' T := by
    filter_upwards [ae_of_ae_map hf hST.mem_iff] with x hx
    refine propext (Iff.trans ?_ hx)
    constructor
    · rintro ⟨y, hy⟩; exact ⟨_, hy, rfl⟩
    · rintro ⟨⟨e, y⟩, hy, rfl⟩; exact ⟨y, hy⟩
  exact (hf.nullMeasurableSet_preimage hT).congr h3.symm

end MoT.S26TR11
