import MoT.S27UCR
import MoT.S27UCN

/-!
# 27.U3a: given the two forests, the fillings do not depend on the chain of the half with its chords (`41-unforest` 48-55, 184-195)

1. The forests are read from the chain with chords (`S27UD.forests_read`, 27.G4), so label and side of a disk are functions of this chain.
2. By 25.Fl2 (chain) the fillings of the disks are, given wedge and chords, independent rooted fillings which use only side and disk (parts P, Q). So the
   mean of `e^{-B(F)}` given wedge and chords is a function of the two lists of disks.
3. The sample is compared with the model on a standard Borel space (part N): a good sample and a good point of the model with the same half have the same
   lists (parts F to O).
4. Laplace functionals determine the conditional law (part A). A general sample is an image of the one on the standard Borel space (here).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S27UC

open MoT.For MoT.Lev MoT.Sfc MoT.Sk26 MoT.Sk27

/-- **27.U3a.** -/
theorem n27_U3a : ∀ {γ : ℝ} (hγ : γ ∈ Ioo (√2) 2) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} {σ : ℝ}
    {ℓ : ℝ≥0 → Ω → ℝ≥0} (hS : Sample γ σ P h ξ ℓ) {κ : ℝ≥0} (hκ : 0 < κ) {C : Ω → Chain (DBead γ 1)} (hCm : AEMeasurable C P)
    (hCr : ∀ᵐ x ∂P, ∀ r, IsHalf γ (h x) (quantumCurve γ (h x) (ξ x)) 0 .right r → C x = beads γ (Sk25.chorded r)),
    let A := fun x => halfPair γ κ (h x) (quantumCurve γ (h x) (ξ x)) (path ℓ x)
    let B := fun x => fillings γ κ (h x) (quantumCurve γ (h x) (ξ x)) (path ℓ x)
    AEMeasurable A P ∧ AEMeasurable B P ∧
      ∀ f : Measure (ℝ≥0 × TDisk) → ℝ≥0∞, Measurable f → ∃ k : Forest γ .left × Forest γ .right → ℝ≥0∞, Measurable k ∧
        ∀ S, MeasurableSet S → ∫⁻ x in C ⁻¹' S, f (B x) ∂P = ∫⁻ x in C ⁻¹' S, k (A x) ∂P := by
  intro γ hγ Ω _ P h ξ σ ℓ hS κ hκ C hCm hCr
  have hP := hS.coupled.prob
  obtain ⟨e, he, hC', hee⟩ := exists_canon (S27UD.range_pos hγ) hS.coupled
  obtain ⟨-, σ', ℓ', hS'⟩ := S27CB.exists_clock hγ hC'
  have i1 : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
  have i2 : PolishSpace C(ℝ, ℂ) := LQGMetric.polishSpace_continuousMap _ _
  have hP' := hC'.prob
  have i3 : Nonempty (PlaneField × C(ℝ, ℂ)) := nonempty_of_isProbabilityMeasure (P.map e)
  obtain ⟨D, G, hD, hG, h1, h2, h3⟩ := canon_case hγ hS' hκ
  -- the sample is the image
  have hpath : ∀ᵐ x ∂P, path ℓ x = path ℓ' (e x) := by
    filter_upwards [hS.count, ae_of_ae_map he hS'.count, hee] with x a1 a2 a3
    rw [a3.1, a3.2] at a2
    exact S31B1.gapClock_unique a1 a2
  have hCD : ∀ᵐ x ∂P, C x = D (e x) := by
    filter_upwards [hCr, ae_of_ae_map he h1, hee] with x a1 ⟨r, a2, a2'⟩ a3
    rw [a3.1, a3.2] at a2
    rw [a1 r a2, a2']
  have hAG : ∀ᵐ x ∂P, halfPair γ κ (h x) (quantumCurve γ (h x) (ξ x)) (path ℓ x) = G (C x) := by
    filter_upwards [ae_of_ae_map he h2, hee, hpath, hCD] with x a1 a2 a3 a4
    rw [a2.1, a2.2, ← a3, ← a4] at a1
    exact a1
  have hA : AEMeasurable (fun x => halfPair γ κ (h x) (quantumCurve γ (h x) (ξ x)) (path ℓ x)) P :=
    (hG.comp_aemeasurable hCm).congr (hAG.mono fun _ h => h.symm)
  refine ⟨hA, fillings_meas hγ hS hκ, fun f hf => ?_⟩
  obtain ⟨k, hk, H⟩ := h3 f hf
  refine ⟨fun A => k (twoOf A), hk.comp measurable_twoOf, fun S hS₁ => ?_⟩
  have hA' : AEMeasurable (fun y : PlaneField × C(ℝ, ℂ) => halfPair γ κ y.1 (quantumCurve γ y.1 (ct y.2)) (path ℓ' y)) (P.map e) :=
    (hG.comp_aemeasurable hD).congr (h2.mono fun _ h => h.symm)
  have hSn : NullMeasurableSet (C ⁻¹' S) P := hCm.nullMeasurableSet_preimage hS₁
  have hSn' : NullMeasurableSet (D ⁻¹' S) (P.map e) := hD.nullMeasurableSet_preimage hS₁
  have key : ∀ {u : PlaneField × C(ℝ, ℂ) → ℝ≥0∞} {v : Ω → ℝ≥0∞}, AEMeasurable u (P.map e) → (∀ᵐ x ∂P, v x = u (e x)) →
      ∫⁻ x in C ⁻¹' S, v x ∂P = ∫⁻ y in D ⁻¹' S, u y ∂P.map e := fun {u v} hu huv => by
    rw [← lintegral_indicator₀ hSn, ← lintegral_indicator₀ hSn', lintegral_map' (hu.indicator₀ hSn') he]
    refine lintegral_congr_ae ?_
    filter_upwards [huv, hCD] with x a1 a2
    by_cases hx : C x ∈ S
    · rw [indicator_of_mem (show x ∈ C ⁻¹' S from hx), indicator_of_mem (show e x ∈ D ⁻¹' S by show D (e x) ∈ S; rwa [← a2]), a1]
    · rw [indicator_of_notMem (show x ∉ C ⁻¹' S from hx), indicator_of_notMem (show e x ∉ D ⁻¹' S by show D (e x) ∉ S; rwa [← a2])]
  refine (key (hf.comp_aemeasurable (fillings_meas hγ hS' hκ)) ?_).trans ((H S hS₁).trans
    (key ((hk.comp measurable_twoOf).comp_aemeasurable hA') ?_).symm)
  · filter_upwards [hee, hpath] with x a1 a2
    show _ = f (fillings γ κ (e x).1 (quantumCurve γ (e x).1 (ct (e x).2)) (path ℓ' (e x)))
    rw [a2, a1.1, a1.2]
  · filter_upwards [hee, hpath] with x a1 a2
    show _ = k (twoOf (halfPair γ κ (e x).1 (quantumCurve γ (e x).1 (ct (e x).2)) (path ℓ' (e x))))
    rw [a2, a1.1, a1.2]

end MoT.S27UC
