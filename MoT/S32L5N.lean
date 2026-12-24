import MoT.S32L5D
import MoT.S32L5M

/-!
# 32.L5, part N: images of the point measure and of the intensity
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S32L5

open MoT.Lev MoT.Pf.S02_B3

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Marks which are images of the marks of a Poisson process of intensity `dv n` are Poisson with intensity `dv (φ n)`. -/
theorem image_poisson {S T : Type*} [MeasurableSpace S] [MeasurableSpace T] {J : Ω → Set ℝ≥0} {m : Ω → ℝ≥0 → S} {m' : Ω → ℝ≥0 → T}
    {n : Measure S} [SigmaFinite n] (hN : IsPoisson (fun ω => markMeasure (J ω) (m ω)) (leb.prod n) P) {φ : S → T} (hφ : Measurable φ)
    (h : ∀ᵐ ω ∂P, ∀ v ∈ J ω, φ (m ω v) = m' ω v) :
    IsPoisson (fun ω => markMeasure (J ω) (m' ω)) (leb.prod (n.map φ)) P := by
  have h1 := POIA.isPoisson_map hN (measurable_id.prodMap hφ)
  have h2 : (leb.prod n).map (Prod.map id φ) = leb.prod (n.map φ) := by
    rw [← Measure.map_prod_map leb n measurable_id hφ, Measure.map_id]
  rw [h2] at h1
  refine isPoisson_congr h1 ?_
  filter_upwards [h] with ω h
  exact (map_markMeasure _ _ hφ).trans (markMeasure_congr h)

variable [IsProbabilityMeasure P] {p : ℝ} {T : Type*} [MeasurableSpace T] {ν : Measure (ℝ × ℝ × T)} {V : ℝ → Ω → T}

/-- **The two marginals of the intensity.** -/
theorem marginals (hp : 1 < p ∧ p < 2) (hI : ∀ G : ℝ × ℝ × T → ℝ≥0∞, Measurable G →
      ∫⁻ r, G r ∂ν = ∫⁻ a in Ioi (0 : ℝ), ∫⁻ d in Ioi (0 : ℝ), dens p a d * ∫⁻ ω, G (a, d, V a ω) ∂P) :
    ν.map (fun r => r.1.toNNReal) = stableJumps (p - 1) ∧ ν.map (fun r => r.2.1.toNNReal) = stableJumps (p - 1) := by
  have hm1 : Measurable fun r : ℝ × ℝ × T => r.1.toNNReal := measurable_real_toNNReal.comp measurable_fst
  have hm2 : Measurable fun r : ℝ × ℝ × T => r.2.1.toNNReal := measurable_real_toNNReal.comp measurable_snd.fst
  constructor
  · refine Measure.ext_of_lintegral _ fun f hf => ?_
    have h : Measurable fun r : ℝ × ℝ × T => f r.1.toNNReal := hf.comp hm1
    rw [lintegral_map hf hm1, hI _ h, ← marg_fst hp hf]
    simp only [lintegral_const, measure_univ, mul_one]
  · refine Measure.ext_of_lintegral _ fun f hf => ?_
    have h : Measurable fun r : ℝ × ℝ × T => f r.2.1.toNNReal := hf.comp hm2
    rw [lintegral_map hf hm2, hI _ h, ← marg_snd hp hf]
    simp only [lintegral_const, measure_univ, mul_one]

end MoT.S32L5
