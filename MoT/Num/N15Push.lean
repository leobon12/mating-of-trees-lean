import MoT.Num.N15Far
import MoT.Num.N15Palm

/-!
# 15.2: the Palm measure and the pushed fields

* `lift_ac`: a finite measure `ρ ≪ μ.map Ψ` is the image of a measure `≪ μ`.
* `base_push`: the law of the experiment (chord, field) and its image under the push are mutually absolutely continuous.
* `kernel_push`: almost surely the measures `m_h` for the pushed field and for the field are proportional.
* `palm_push`: a set which is null for the pushed Palm measure is null for the Palm measure.
* `slice_null`: null sets of a product, read on slices.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Num.N15

open MoT.Anc MoT.Anc8 MoT.S08A MoT.S15A6 MoT.Sk15

/-- A finite measure which is absolutely continuous with respect to an image measure is itself an image. -/
theorem lift_ac {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} [IsFiniteMeasure μ] {Ψ : X → Y} (hΨ : Measurable Ψ)
    {ρ : Measure Y} [IsFiniteMeasure ρ] (h : ρ ≪ μ.map Ψ) : ∃ ρ' : Measure X, ρ' ≪ μ ∧ ρ'.map Ψ = ρ := by
  have hg : Measurable (ρ.rnDeriv (μ.map Ψ)) := Measure.measurable_rnDeriv _ _
  refine ⟨μ.withDensity fun x => ρ.rnDeriv (μ.map Ψ) (Ψ x), withDensity_absolutelyContinuous _ _, ?_⟩
  refine Measure.ext fun B hB => ?_
  rw [Measure.map_apply hΨ hB, withDensity_apply _ (hΨ hB), ← setLIntegral_map hB hg hΨ, ← withDensity_apply _ hB,
    Measure.withDensity_rnDeriv_eq _ _ h]

variable {γ w ε : ℝ} {f : Test hWin}

/-- The push on the experiment. -/
def pushPair (f : Test hWin) (t : ℝ) (q : Stage × HField) : Stage × HField := (q.1, push f t q.2)

theorem pushPair_meas (f : Test hWin) (t : ℝ) : Measurable (pushPair f t) := measurable_fst.prodMk ((meas_push' f t).comp measurable_snd)

/-- The experiment and the pushed experiment have the same null sets. -/
theorem base_push (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hf : semiMean f ≠ 0) (t : ℝ) :
    base γ w ≪ (base γ w).map (pushPair f t) ∧ (base γ w).map (pushPair f t) ≪ base γ w := by
  have := prob_fwd hγ hw
  have e : (base γ w).map (pushPair f t) = (fwdLaw γ w).prod ((modelH (w / γ)).map (push f t)) := by
    have h := Measure.map_prod_map (fwdLaw γ w) (modelH (w / γ)) measurable_id (meas_push' f t)
    rw [Measure.map_id] at h
    exact h.symm
  have : IsProbabilityMeasure ((modelH (w / γ)).map (push f t)) := ⟨by
    rw [Measure.map_apply (meas_push' f t) MeasurableSet.univ, preimage_univ, measure_univ]⟩
  rw [e]
  exact ⟨Measure.AbsolutelyContinuous.rfl.prod (push_ac hf _ t), Measure.AbsolutelyContinuous.rfl.prod (push_ac' hf _ t)⟩

/-- The measures on the contacts for the pushed field and for the field have the same null sets. -/
theorem kernel_push (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hf : semiMean f ≠ 0) (hs : ∀ z, z ∉ farStrip ε → f z = 0) {M : Stage × HField → Measure ℝ}
    (hM : IsContactKernel γ w M) (t : ℝ) : ∀ᵐ q ∂base γ w, ∃ C : ℝ≥0∞, M (pushPair f t q) = C • M q := by
  have := prob_fwd hγ hw
  have h1 : ∀ᵐ q ∂base γ w, IsContactCount γ w (pushPair f t q).1 (pushPair f t q).2 (M (pushPair f t q)) :=
    ae_of_ae_map (pushPair_meas f t).aemeasurable ((base_push hγ hw hf t).2.ae_le hM.2)
  have h2 : ∀ᵐ q ∂base γ w, ∀ t : ℝ, qLen γ (push f t q.2) = ENNReal.ofReal (Real.exp (γ / 2 * t)) • qLen γ q.2 :=
    Measure.quasiMeasurePreserving_snd.ae (push_len hγ (w / γ) hs)
  filter_upwards [h1, h2, hM.2] with q h3 h4 h5
  exact ⟨_, MoT.Num.N15.isContactCount_unique h3 (count_push h4 h5 t)⟩

/-- **Null sets of the Palm measure.** `B` is a Borel set of pairs which is null after the push. -/
theorem palm_push (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hf : semiMean f ≠ 0) (hs : ∀ z, z ∉ farStrip ε → f z = 0) {M : Stage × HField → Measure ℝ}
    (hM : IsContactKernel γ w M) (t : ℝ) {B : Set ((Stage × HField) × ℝ)} (hB : MeasurableSet B)
    (h : ∀ᵐ q ∂base γ w, M q {x | x ∈ Ioo (0 : ℝ) 1 ∧ (pushPair f t q, x) ∈ B} = 0) : ∀ᵐ q ∂base γ w, M q {x | x ∈ Ioo (0 : ℝ) 1 ∧ (q, x) ∈ B} = 0 := by
  have := prob_fwd hγ hw
  obtain ⟨M', hM', he⟩ := hM.1
  have hM2 : ∀ᵐ q ∂base γ w, IsFiniteMeasure ((M' q).restrict (Ioo 0 1)) := by
    filter_upwards [he, hM.2] with q h1 h2
    rw [← h1]
    exact ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono fun x hx => hx.2.le).trans_lt (h2.2.1 1)⟩
  obtain ⟨D, κ, hK⟩ := exists_kernel hM'.aemeasurable (hM2.mono fun q hq => by
    have := hq.measure_univ_lt_top; rwa [Measure.restrict_apply_univ] at this)
  have := hK.fin
  have hφ : Measurable fun q => D q * κ q (Prod.mk q ⁻¹' B) := hK.meas.mul (Kernel.measurable_kernel_prodMk_left hB)
  have e : ∀ᵐ q ∂base γ w, M q {x | x ∈ Ioo (0 : ℝ) 1 ∧ (q, x) ∈ B} = D q * κ q (Prod.mk q ⁻¹' B) := by
    filter_upwards [he, hK.eq] with q h1 h2
    have h3 : M q {x | x ∈ Ioo (0 : ℝ) 1 ∧ (q, x) ∈ B} = (M' q).restrict (Ioo 0 1) (Prod.mk q ⁻¹' B) := by
      rw [Measure.restrict_apply (measurable_prodMk_left hB), h1, inter_comm]; rfl
    rw [h3, h2]; rfl
  have h1 : ∀ᵐ q ∂base γ w, D (pushPair f t q) * κ (pushPair f t q) (Prod.mk (pushPair f t q) ⁻¹' B) = 0 := by
    filter_upwards [h, kernel_push hγ hw hf hs hM t, ae_of_ae_map (pushPair_meas f t).aemeasurable ((base_push hγ hw hf t).2.ae_le e)] with q h2 ⟨C, h3⟩ h4
    rw [← h4, h3, Measure.smul_apply, h2, smul_zero]
  have h2 : ∀ᵐ q ∂(base γ w).map (pushPair f t), D q * κ q (Prod.mk q ⁻¹' B) = 0 :=
    (ae_map_iff (pushPair_meas f t).aemeasurable (hφ (measurableSet_singleton 0))).2 h1
  filter_upwards [e, (base_push hγ hw hf t).1.ae_le h2] with q h3 h4
  rw [h3]; exact h4

/-- Null sets for a product `(u, s), r` read by the slices in `u`. -/
theorem slice_null {R : Type} [MeasurableSpace R] {P : Measure R} [SFinite P] {B : Set ((ℝ × ℝ) × R)} (hB : MeasurableSet B)
    (h0 : (((volume : Measure ℝ).prod (volume.restrict (Ioi (0 : ℝ)))).prod P) B = 0) :
    MeasurableSet {z : ℝ × R | volume {u : ℝ | ((u, z.1), z.2) ∈ B} ≠ 0} ∧
      ∀ᵐ r ∂P, ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), volume {u : ℝ | ((u, s), r) ∈ B} = 0 := by
  constructor
  · have m : Measurable fun q : ℝ × (ℝ × R) => ((q.1, q.2.1), q.2.2) :=
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd)
    exact (measurable_measure_prodMk_right (μ := (volume : Measure ℝ)) (m hB)) (measurableSet_singleton 0).compl
  · rw [Measure.prod_apply_symm hB, lintegral_eq_zero_iff (measurable_measure_prodMk_right hB)] at h0
    filter_upwards [h0] with r hr
    have hBr : MeasurableSet ((fun x : ℝ × ℝ => (x, r)) ⁻¹' B) := measurable_prodMk_right hB
    have hr : ((volume : Measure ℝ).prod (volume.restrict (Ioi (0 : ℝ)))) ((fun x : ℝ × ℝ => (x, r)) ⁻¹' B) = 0 := hr
    rw [Measure.prod_apply_symm hBr, lintegral_eq_zero_iff (measurable_measure_prodMk_right hBr)] at hr
    exact hr

end MoT.Num.N15
