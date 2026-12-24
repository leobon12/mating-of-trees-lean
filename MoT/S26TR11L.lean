import MoT.S26TR11LC

/-!
# 26.Tr11: Proposition 24.6, the disk limit

Repeated from the join `Sk24tJoin` (which a piece does not import), with the proved versions of the pieces where they exist.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal BoundedContinuousFunction Real Classical

namespace MoT.S26TR11.Lim

open MoT.Sk24t MoT.Anc MoT.For

local instance : SecondCountableTopology Sph := Lib.CurveBorel.sph_secondCountable
local instance : BorelSpace Sph := ⟨rfl⟩

/-- Passage between two samples of the same field: `f` under `T` and `g` under `P` have the same law; `O R` is what is observed, `long R` the event. -/
theorem transfer {X Y K E : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace K] [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {T : Measure X} {P : Measure Y} {f : X → K} {g : Y → K} (hf : AEMeasurable f T) (hg : AEMeasurable g P)
    (he : T.map f = P.map g) {O : ℝ → K → E} (hO : ∀ R, Measurable (O R)) {ℓ : E → ℝ} (hℓ : Continuous ℓ) {long : ℝ → Set X}
    (hanti : ∀ R R', R ≤ R' → long R' ⊆ long R) (hev : ∀ R, 0 < R → long R =ᵐ[T] f ⁻¹' {k | 1 < ℓ (O R k)})
    (hpos : ∀ᶠ R in atTop, 0 < P {y | 1 < ℓ (O R (g y))}) :
    (∀ R, 0 < T (long R)) ∧ ∀ (Φ : E →ᵇ ℝ) (a : ℝ),
      Tendsto (fun R => ∫ y, Φ (O R (g y)) ∂ProbabilityTheory.cond P {y | 1 < ℓ (O R (g y))}) atTop (𝓝 a) →
      Tendsto (fun R => ∫ x, Φ (O R (f x)) ∂ProbabilityTheory.cond T (long R)) atTop (𝓝 a) := by
  have hA (R) : MeasurableSet {k : K | 1 < ℓ (O R k)} := measurableSet_lt measurable_const (hℓ.measurable.comp (hO R))
  refine ⟨fun R => ?_, fun Φ a h => h.congr' ?_⟩
  · obtain ⟨R', h1, h2⟩ := (hpos.and (eventually_ge_atTop (max R 1))).exists
    have h3 : 0 < R' := one_pos.trans_le ((le_max_right _ _).trans h2)
    refine lt_of_lt_of_le ?_ (measure_mono (hanti R R' ((le_max_left _ _).trans h2)))
    rw [measure_congr (hev R' h3), ← Measure.map_apply_of_aemeasurable hf (hA R'), he, Measure.map_apply_of_aemeasurable hg (hA R')]
    exact h1
  · filter_upwards [eventually_gt_atTop 0] with R hR
    have hΦ : Measurable fun k => Φ (O R k) := Φ.continuous.measurable.comp (hO R)
    rw [cond_congr (hev R hR), int_cond hf (hA R) hΦ, he]
    exact int_cond hg (hA R) hΦ

theorem limit_eq {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (φ : ℕ → C(Sph, ℝ)) (Φ : Obs →ᵇ ℝ) :
    ∫ e, Φ e ∂ProbabilityTheory.cond (((fieldSample hWin latH).prod (maxInt 2 (dDr γ))).map (beadObs γ φ)) {e | 1 < sideOf e} =
      ∫ h, Φ (diskObs γ φ h) ∂ProbabilityTheory.cond (diskField γ 2) {h | 1 < perimeter γ h} := by
  rw [map_beadObs hγ]
  exact (int_cond (measurable_diskObs hγ φ).aemeasurable (measurableSet_lt measurable_const continuous_sideOf.measurable)
    Φ.continuous.measurable).symm

/-- The event `y > R` read from the observation. -/
theorem long_ae {γ : ℝ} (hγ : Zip.Range γ) (φ : ℕ → C(Sph, ℝ)) (H : HField → ℝ) {R : ℝ} (hR : 0 < R) :
    Sk24.longBead γ R =ᵐ[Sk24.tagBead γ] atTag γ 1 ⁻¹' {k | 1 < sideOf (tagObs γ φ H R k)} := by
  obtain ⟨-, -, ⟨hmm, hTm, hTe⟩, hban, hinv⟩ := S24N12.n12 hγ
  have hPac : IGBlueprint.normalize (tagMod γ) ≪ tagMod γ := Measure.smul_absolutelyContinuous
  have hfin' : ∀ᵐ k ∂(Sk24.tagBead γ).map (atTag γ 1), bankTotal γ k .right < ⊤ := by
    rw [hTe]
    refine bank_fin (hmm.mono_ac hPac) ?_
    filter_upwards [hPac.ae_le hban] with p hp
    have e := hp.2.2.2.2.2.2
    exact e ▸ ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.div_lt_top hp.2.2.2.2.1.ne hp.2.1.ne')
  filter_upwards [ae_of_ae_map hTm hfin', hinv] with p h1 h2
  have h3 := long_iff h1 hR
  have h4 : ENNReal.ofReal R < bankTotal γ p.1 .right ↔ ENNReal.ofReal R < bankTotal γ (atTag γ 1 p) .right := by rw [h2.2 .right]
  exact propext (h4.trans h3)

/-- **Proposition 24.6** without its clause on the marks: see `Sk24t.thm24_6`. -/
theorem thm24_6 {γ : ℝ} (hγ : Zip.Range γ) :
    IsProbabilityMeasure (Sk24.tagBead γ) ∧ (∀ R : ℝ, 0 < Sk24.tagBead γ (Sk24.longBead γ R)) ∧
    (∃ H : HField → ℝ, Measurable H ∧ ∀ φ : ℕ → C(Sph, ℝ),
      (∀ R : ℝ, AEMeasurable (fun q => tagObs γ φ H R (atTag γ 1 q)) (Sk24.tagBead γ)) ∧
      ∀ Φ : Obs →ᵇ ℝ, Tendsto (fun R : ℝ => ∫ q, Φ (tagObs γ φ H R (atTag γ 1 q)) ∂ProbabilityTheory.cond (Sk24.tagBead γ) (Sk24.longBead γ R)) atTop
        (𝓝 (∫ h, Φ (diskObs γ φ h) ∂ProbabilityTheory.cond (diskField γ 2) {h | 1 < perimeter γ h}))) ∧
    ProbabilityTheory.cond (diskField γ 2) {h | 1 < perimeter γ h} = (Sk24.sizeLaw (4 / γ ^ 2)).bind (diskAt γ 2) := by
  have hγ' := range_two hγ
  obtain ⟨-, ⟨hm0, hmt⟩, ⟨hmm, hTm, hTe⟩, -⟩ := S24N12.n12 hγ
  obtain ⟨H, hH, main⟩ := limit_sample hγ
  have hPp := prob_norm hm0 hmt
  have tr (φ : ℕ → C(Sph, ℝ)) := transfer hTm (hmm.mono_ac Measure.smul_absolutelyContinuous) hTe (measurable_tagObs hγ' φ hH) continuous_sideOf
    (long := Sk24.longBead γ) (fun R R' h p hp => lt_of_le_of_lt (ENNReal.ofReal_le_ofReal h) hp) (fun R hR => long_ae hγ φ H hR) (main φ).1
  refine ⟨?_, (tr fun _ => 0).1, ⟨H, hH, fun φ => ⟨fun R => (measurable_tagObs hγ' φ hH R).comp_aemeasurable hTm, fun Φ => ?_⟩⟩,
    (per_cond hγ').2.2⟩
  · have h1 : IsProbabilityMeasure ((Sk24.tagBead γ).map (atTag γ 1)) := by
      rw [hTe]; infer_instance
    exact Measure.isProbabilityMeasure_of_map hTm
  · rw [← limit_eq hγ' φ Φ]
    exact (tr φ).2 Φ _ ((main φ).2 Φ)

end MoT.S26TR11.Lim
