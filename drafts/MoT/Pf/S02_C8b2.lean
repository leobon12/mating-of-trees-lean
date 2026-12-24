import MoT.Pf.S02_C8b2c
import MoT.Pf.S02_C8b

/-!
# 2.C8b, second half: (d) and (e)

The three theorems of the second half. The facts of the first half that they use are gathered in `FirstHalf`,
which `firstHalf` proves from `MoT.Pf.S02_C8b`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE MoT.Lev MoT.Sec2C8b
open scoped NNReal ENNReal Real

namespace MoT.Pf.S02_C8b2

/-- What (d) and (e) use of the first half: the statements `ae_gap_path`, `ageMeas_add`, `gapMeasure_markov` and
`integral_harm_ageMeas`. -/
structure FirstHalf (ρ : ℝ) (n : Measure (C(ℝ≥0, ℂ) × ℝ≥0)) : Prop where
  path : ∀ᵐ q ∂n, q.1 0 = 0 ∧ 0 < q.2 ∧ (∀ s ∈ Ioo 0 q.2, q.1 s ∈ sector (angle ρ)) ∧
    q.1 q.2 ∈ frontier (sector (angle ρ)) \ {0} ∧ ∀ s, q.2 ≤ s → q.1 s = q.1 q.2
  add : ∀ u t : ℝ≥0, 0 < u → 0 < t → ageMeas n (u + t) = (volume.restrict (sector (angle ρ))).withDensity fun z =>
    ∫⁻ y, ENNReal.ofReal (MoT.Pf.S02_C2i.coneKernel (angle ρ) t y z) ∂ageMeas n u
  markov : ∀ u : ℝ≥0, 0 < u → ∀ Φ : C(ℝ≥0, ℂ) × (C(ℝ≥0, ℂ) × ℝ≥0) → ℝ≥0∞, Measurable Φ →
    ∫⁻ q in {q | u < q.2}, Φ (window (fun s => q.1 s) 0 u, (toC fun s => q.1 (u + s), q.2 - u)) ∂n =
      ∫⁻ q in {q | u < q.2}, ∫⁻ w, Φ (window (fun s => q.1 s) 0 u, exitRun (angle ρ) (q.1 u) w) ∂wienerC ∂n
  harmInt : 0 < gapConst n (expo ρ) ∧ ∀ u : ℝ≥0, 0 < u →
    Integrable (harm (expo ρ)) (ageMeas n u) ∧ ∫ y, harm (expo ρ) y ∂ageMeas n u = gapConst n (expo ρ)

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
  {σ ρ β : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ} {ℓ : ℝ≥0 → Ω → ℝ≥0} {n : Measure (C(ℝ≥0, ℂ) × ℝ≥0)}

lemma tail_lt_top (h : IsGapMeasure 𝓕 σ ρ Z β ℓ n P) (t : ℝ≥0) (ht : 0 < t) : n {q | t < q.2} < ⊤ := by
  have e : {q : C(ℝ≥0, ℂ) × ℝ≥0 | t < q.2} = {q | (t : ℝ≥0) < q.2} := rfl
  have h1 := h.tail (t : ℝ) (by exact_mod_cast ht)
  have e2 : {q : C(ℝ≥0, ℂ) × ℝ≥0 | (t : ℝ) < q.2} = {q | t < q.2} := by
    ext q; exact NNReal.coe_lt_coe
  rw [e2] at h1
  rw [h1]
  exact ENNReal.ofReal_lt_top

lemma ageMeas_eq_first (h : IsGapMeasure 𝓕 σ ρ Z β ℓ n P) (F : FirstHalf ρ n) (t : ℝ≥0) (ht : 0 < t) :
    ageMeas n t = (volume.restrict (sector (angle ρ))).withDensity fun y =>
      ENNReal.ofReal (gapConst n (expo ρ) * entrance (expo ρ) t y) :=
  ageMeas_eq_of (angle_mem h.rho_mem) (tail_lt_top h) h.sup_lt
    (F.path.mono fun _ hq => ⟨hq.1, hq.2.2.1⟩) F.add F.harmInt.2 ht

lemma gapMeasure_fdd_first (h : IsGapMeasure 𝓕 σ ρ Z β ℓ n P) (F : FirstHalf ρ n) {m : ℕ} (t : Fin (m + 1) → ℝ≥0)
    (h0 : 0 < t 0) (ht : StrictMono t) (Φ : (Fin (m + 1) → ℂ) × ℂ → ℝ≥0∞) (hΦ : Measurable Φ) :
    ∫⁻ q in {q | t (Fin.last m) < q.2}, Φ (fun i => q.1 (t i), q.1 q.2) ∂n =
      ∫⁻ y in univ.pi fun _ => sector (angle ρ),
        ENNReal.ofReal (gapConst n (expo ρ) * fddDens (angle ρ) t y) *
          ∫⁻ ξ, Φ (y, ξ) ∂onSides (angle ρ) (fun ξ => exitDens (expo ρ) ξ (y (Fin.last m))) :=
  fdd_of (angle_mem h.rho_mem) (F.path.mono fun _ hq => ⟨hq.1, hq.2.2.1⟩) F.markov F.harmInt.1.le
    (ageMeas_eq_first h F) t h0 ht Φ hΦ

lemma map_exit_first (h : IsGapMeasure 𝓕 σ ρ Z β ℓ n P) (F : FirstHalf ρ n) :
    n.map (fun q => q.1 q.2) = onSides (angle ρ) fun ξ => gapConst n (expo ρ) * exitVertex (expo ρ) ‖ξ‖ :=
  map_exit_of (angle_mem h.rho_mem) h.life_ne (tail_lt_top h) (F.path.mono fun _ hq => ⟨hq.1, hq.2.2.1⟩) F.markov
    F.harmInt.1 (ageMeas_eq_first h F)

lemma firstHalf (h : IsGapMeasure 𝓕 σ ρ Z β ℓ n P) : FirstHalf ρ n where
  path := MoT.Pf.S02_C8b.ae_gap_path h
  add := MoT.Pf.S02_C8b.ageMeas_add h
  markov := MoT.Pf.S02_C8b.gapMeasure_markov h
  harmInt := MoT.Pf.S02_C8b.integral_harm_ageMeas h

/-- **(d)** `n_t(dy) = H f_t(y) dy` on the sector. -/
theorem ageMeas_eq (h : IsGapMeasure 𝓕 σ ρ Z β ℓ n P) (t : ℝ≥0) (ht : 0 < t) :
    ageMeas n t = (volume.restrict (sector (angle ρ))).withDensity fun y =>
      ENNReal.ofReal (gapConst n (expo ρ) * entrance (expo ρ) t y) :=
  ageMeas_eq_first h (firstHalf h) t ht

/-- **(e)** The finite dimensional densities with the exit point. -/
theorem gapMeasure_fdd (h : IsGapMeasure 𝓕 σ ρ Z β ℓ n P) {m : ℕ} (t : Fin (m + 1) → ℝ≥0) (h0 : 0 < t 0)
    (ht : StrictMono t) (Φ : (Fin (m + 1) → ℂ) × ℂ → ℝ≥0∞) (hΦ : Measurable Φ) :
    ∫⁻ q in {q | t (Fin.last m) < q.2}, Φ (fun i => q.1 (t i), q.1 q.2) ∂n =
      ∫⁻ y in univ.pi fun _ => sector (angle ρ),
        ENNReal.ofReal (gapConst n (expo ρ) * fddDens (angle ρ) t y) *
          ∫⁻ ξ, Φ (y, ξ) ∂onSides (angle ρ) (fun ξ => exitDens (expo ρ) ξ (y (Fin.last m))) :=
  gapMeasure_fdd_first h (firstHalf h) t h0 ht Φ hΦ

/-- **(e)** The exit measure is `H (p/π) r^{-p-1} dr` on each ray. -/
theorem map_exit_gapMeasure (h : IsGapMeasure 𝓕 σ ρ Z β ℓ n P) :
    n.map (fun q => q.1 q.2) = onSides (angle ρ) fun ξ => gapConst n (expo ρ) * exitVertex (expo ρ) ‖ξ‖ :=
  map_exit_first h (firstHalf h)

end MoT.Pf.S02_C8b2
