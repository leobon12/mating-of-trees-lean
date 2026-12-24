import MoT.LevCone
import MoT.Pf.S02_C2i
import InteractingSLE.Foundations.Brownian.Exit

/-!
# 2.C8b: the words of the gap measure

`B = AZ` is the whitened path, `G` the sector of aperture `θ = angle ρ`, `n` the measure of 2.B7 for the observed process `B`.
`ageMeas n u` is `n_u`, `exitRun θ y w` the path `y + w` run to its exit from `G`, `gapConst n p` the constant `H`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE MoT.Lev
open scoped NNReal ENNReal Real

namespace MoT.Sec2C8b

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- The whitened process `B = AZ`. -/
def white (σ ρ : ℝ) (Z : ℝ≥0 → Ω → ℝ × ℝ) : ℝ≥0 → Ω → ℂ := fun t ω => whiten σ ρ (Z t ω)

/-- `n` is the measure of 2.B7 for the gaps of the ancestor-free set of `Z`, observed with `B = AZ`, with local time `ℓ` of index
`β < 1`. The last five fields are the conclusions of `MoT.Lev.lemma_2_2`. -/
structure IsGapMeasure (𝓕 : Filtration ℝ≥0 mΩ) (σ ρ : ℝ) (Z : ℝ≥0 → Ω → ℝ × ℝ) (β : ℝ) (ℓ : ℝ≥0 → Ω → ℝ≥0)
    (n : Measure (C(ℝ≥0, ℂ) × ℝ≥0)) (P : Measure Ω) : Prop where
  sigma_pos : 0 < σ
  rho_mem : -1 < ρ ∧ ρ < 1
  bm : IsPlanarBM σ ρ Z P
  filt : IsIncrFilt 𝓕 Z P
  index : 0 < β ∧ β < 1
  localTime : IsLocalTime 𝓕 (fun ω => ancFree (path Z ω)) (white σ ρ Z) β ℓ P
  sfinite : SigmaFinite n
  life_ne : n {q | q.2 = 0} = 0
  tail : ∀ t : ℝ, 0 < t → n {q | t < q.2} = ENNReal.ofReal (t ^ (-β) / Real.Gamma (1 - β))
  sup_lt : ∀ r : ℝ, 0 < r → n {q | ∃ u, r < ‖q.1 u‖} < ⊤
  poisson : IsPoisson
    (fun ω => markMeasure (gapLabels (path ℓ ω)) (gapMark (path ℓ ω) (path (white σ ρ Z) ω))) (leb.prod n) P

/-- `n_u`: the law under `n` of the position at age `u`, on survival to age `u`. -/
def ageMeas (n : Measure (C(ℝ≥0, ℂ) × ℝ≥0)) (u : ℝ≥0) : Measure ℂ :=
  (n.restrict {q | u < q.2}).map fun q => q.1 u

/-- The lifetime of the path `y + w` in the sector. -/
def exitAge (θ : ℝ) (y : ℂ) (w : C(ℝ≥0, ℂ)) : ℝ≥0 := (exitTime (sector θ) fun s => y + w s).toNNReal

/-- `y + w` stopped at its exit from the sector, with its lifetime. -/
def exitRun (θ : ℝ) (y : ℂ) (w : C(ℝ≥0, ℂ)) : C(ℝ≥0, ℂ) × ℝ≥0 :=
  (toC fun s => y + w (min s (exitAge θ y w)), exitAge θ y w)

/-- `S_c(e)(t) = c e(t/c²)`, on a path with its lifetime. -/
def scaleGap (c : ℝ≥0) (q : C(ℝ≥0, ℂ) × ℝ≥0) : C(ℝ≥0, ℂ) × ℝ≥0 :=
  (toC fun t => (c : ℝ) • q.1 (t / c ^ 2), c ^ 2 * q.2)

/-- The constant `H = n_1(h)`. -/
def gapConst (n : Measure (C(ℝ≥0, ℂ) × ℝ≥0)) (p : ℝ) : ℝ := ∫ y, harm p y ∂ageMeas n 1

/-- The measure on the two rays of the sector with density `g ξ` per length at the point `ξ`. -/
def onSides (θ : ℝ) (g : ℂ → ℝ) : Measure ℂ :=
  ((volume.restrict (Ioi (0 : ℝ))).withDensity fun r => ENNReal.ofReal (g r)).map (fun r : ℝ => (r : ℂ)) +
    ((volume.restrict (Ioi (0 : ℝ))).withDensity fun r => ENNReal.ofReal (g (r * Complex.exp (θ * Complex.I)))).map
      (fun r : ℝ => r * Complex.exp (θ * Complex.I))

/-- `f_{t₀}(y₀) ∏ P_{t_i - t_{i-1}}(y_{i-1}, y_i)`. -/
def fddDens (θ : ℝ) {m : ℕ} (t : Fin (m + 1) → ℝ≥0) (y : Fin (m + 1) → ℂ) : ℝ :=
  entrance (π / θ) (t 0) (y 0) *
    ∏ i : Fin m, MoT.Pf.S02_C2i.coneKernel θ ((t i.succ : ℝ) - t i.castSucc) (y i.castSucc) (y i.succ)

end MoT.Sec2C8b
