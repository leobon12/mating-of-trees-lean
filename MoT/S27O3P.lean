import MoT.S27O3L
import MoT.S27O3J

/-!
# 27.O3, part P: the stable part of 27.5 on all probability spaces
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S27O3

open MoT.Lev MoT.S33M3 MoT.Sec27

/-- Marks which are renamed by a Borel isomorphism. -/
theorem marks_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} {𝓓 𝓔 : Type*} [MeasurableSpace 𝓓] [MeasurableSpace 𝓔]
    {K : Kernel ℝ 𝓓} {D : ℝ≥0 → Ω → 𝓓} (h : HasMarks K X D P) {e : 𝓓 → 𝓔} (he : Measurable e) :
    HasMarks (K.map e) X (fun r ω => e (D r ω)) P := by
  refine ⟨he.comp h.1, fun n V hV hVJ hVi G hG A hA => ?_⟩
  refine (h.2 n V hV hVJ hVi G hG (fun i => e ⁻¹' A i) fun i => he (hA i)).trans ?_
  refine lintegral_congr fun ω => Finset.prod_congr rfl fun i _ => ?_
  exact (Kernel.map_apply' K he _ (hA i)).symm

/-- **Lemma 27.5, stable part** (27.O3): the type of `Lev.lemma_27_5_stable`. -/
theorem lemma_27_5_stable : ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {X : ℝ≥0 → Ω → ℝ} {𝓓 : Type*} [MeasurableSpace 𝓓] [StandardBorelSpace 𝓓] (K : Kernel ℝ 𝓓) [IsMarkovKernel K]
    (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (D : ℝ≥0 → Ω → 𝓓)
    (hD : CondIndepMarks P (MeasurableSpace.comap (path X) MeasurableSpace.pi) (fun ω => jumps (path X ω)) D
      (fun r ω => K (jump (path X ω) r))),
    IdentDistrib
      (fun ω => ((fun i => (lineCoord (path X ω) (bandJump (path X ω) i), jump (path X ω) (bandJump (path X ω) i),
        D (bandJump (path X ω) i) ω)), fun i j => rootPos (path X ω) i j))
      (fun ω => ((fun i => (lineCoord (path X ω) (bandJump (path X ω) i), jump (path X ω) (bandJump (path X ω) i),
        D (bandJump (path X ω) i) ω)), fun i j => rootNeg (path X ω) i j)) P P := by
  intro Ω _ P _ p X 𝓓 _ _ K _ hp hX D hD
  obtain ⟨D', hD', hDD⟩ := exists_marks hp hX hD
  have hem := MeasureTheory.measurableEmbedding_embeddingReal 𝓓
  let 𝓔 : Type := range (embeddingReal 𝓓)
  have : StandardBorelSpace 𝓔 := hem.measurableSet_range.standardBorel
  let e : 𝓓 ≃ᵐ 𝓔 := hem.equivRange
  have : IsMarkovKernel (K.map e) := Kernel.IsMarkovKernel.map K e.measurable
  obtain ⟨Φ, hΦ, hY, hE, hae⟩ := model hX (marks_map hD' e.measurable)
  have : IsProbabilityMeasure (P.map Φ) := ⟨by rw [Measure.map_apply hΦ .univ, preimage_univ, measure_univ]⟩
  have hB := ae_of_ae_map hΦ.aemeasurable (smp_ae hp hY hE)
  have h0 := stable0 hp hY hE
  let g : Cod 𝓔 → (ℕ × ℕ → ℝ × ℝ × 𝓓) × (ℕ × ℕ → ℕ × ℕ → ℝ) := fun c => (fun i => (c.1 i, (c.2.1 i).1, e.symm (c.2.1 i).2), c.2.2)
  have hg : Measurable g := by
    refine (measurable_pi_iff.2 fun i => ?_).prodMk (measurable_snd.comp measurable_snd)
    have h1 : Measurable fun c : Cod 𝓔 => c.2.1 i := (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
    exact ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_fst.comp h1).prodMk (e.symm.measurable.comp (measurable_snd.comp h1)))
  have h1 := h0.comp hg
  have h2 := h1.aemeasurable_fst.comp_measurable hΦ
  have h3 := h1.aemeasurable_snd.comp_measurable hΦ
  have h4 : IdentDistrib _ _ P P := ⟨h2, h3, by
    have h5 := h1.map_eq
    rwa [AEMeasurable.map_map_of_aemeasurable h1.aemeasurable_fst hΦ.aemeasurable,
      AEMeasurable.map_map_of_aemeasurable h1.aemeasurable_snd hΦ.aemeasurable] at h5⟩
  have key : ∀ᵐ ω ∂P, ∀ M : (ℝ≥0 → ℝ) → ℕ × ℕ → ℕ × ℕ → ℝ, g (Dat (path mX (Φ ω)) (path mk (Φ ω)) (M (path mX (Φ ω)))) =
      ((fun i => (lineCoord (path X ω) (bandJump (path X ω) i), jump (path X ω) (bandJump (path X ω) i), D (bandJump (path X ω) i) ω)),
        fun i j => M (path X ω) i j) := by
    filter_upwards [hB, hae, hDD] with ω a1 a2 a3 M
    have hx : path mX (Φ ω) = path X ω := a2.1.symm
    have hb := a1.2
    rw [hx] at hb ⊢
    refine Prod.ext (funext fun i => Prod.ext rfl (Prod.ext rfl ?_)) rfl
    have hi : bandJump (path X ω) i ∈ jumps (path X ω) := (hb.spec i).1.1
    show e.symm (mk (bandJump (path X ω) i) (Φ ω)) = _
    rw [a2.2 _ hi, e.symm_apply_apply, a3 _ hi]
  exact ((IdentDistrib.of_ae_eq h2 (key.mono fun ω h => h rootPos)).symm.trans h4).trans (IdentDistrib.of_ae_eq h3 (key.mono fun ω h => h rootNeg))

/-- The enumeration of the jumps by bands. -/
theorem bandJump_bij : ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {X : ℝ≥0 → Ω → ℝ} (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P),
    ∀ᵐ ω ∂P, BijOn (bandJump (path X ω)) univ (jumps (path X ω)) := by
  intro Ω _ P _ p X hp hX
  have hD : HasMarks (Kernel.const ℝ (Measure.dirac ())) X (fun _ _ => ()) P := by
    refine ⟨measurable_const, fun n V hV hVJ hVi G hG A hA => ?_⟩
    simp only [Kernel.const_apply, Measure.dirac_apply]
    by_cases h : ∀ i, () ∈ A i
    · simp [h]
    · obtain ⟨i, hi⟩ := not_forall.1 h
      have h1 : ∏ i, (A i).indicator (1 : Unit → ℝ≥0∞) () = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)
      simp [h, h1]
  obtain ⟨Φ, hΦ, hY, hE, hae⟩ := model hX hD
  have : IsProbabilityMeasure (P.map Φ) := ⟨by rw [Measure.map_apply hΦ .univ, preimage_univ, measure_univ]⟩
  filter_upwards [ae_of_ae_map hΦ.aemeasurable (smp_ae hp hY hE), hae] with ω a1 a2
  have hx : path mX (Φ ω) = path X ω := a2.1.symm
  have hb := a1.2.bij
  rwa [hx] at hb

end MoT.S27O3
