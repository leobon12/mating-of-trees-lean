import MoT.S32L5E
import MoT.S32L5F
import MoT.Pf.S02_B7
import MoT.S32L5N

/-!
# 32.L5: the intensity (32.1) and the two subordinators

Text `46-ladder.tex`, lines 148 to 158 and 215 to 221.

* Poisson: the points of 2.B7 (`lemma_2_2_cadlagPath`), whose image under the measurable map `recMap` are the records (part B).
* Intensity: the mean over the labels `≤ 1`, by Campbell's formula, 32.L3 and 32.L4 (part E).
* The sums of `a` and of `d`: both marginals of `c_p (a+d)^{-1-p} da dd` are `(c_p/p) x^{-p} dx` (part D), then 2.B3 (part F).
* `T_v` and `-I`: deterministic, from `LadderPath` (part A).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S32L5

open MoT.Lev MoT.Sk31 MoT.Pf.S02_B3

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {Y : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  {β : ℝ} {ℓ : ℝ≥0 → Ω → ℝ≥0}

/-- The records are Poisson with intensity `dv ν`, and `ν = c_p (a+d)^{-1-p} da dd P̂_a(dV)`. -/
theorem exists_nu (hp : 1 < p ∧ p < 2) (hY : IsPosStable p 1 (fun t ω => -Y t ω) P) (h𝓕 : IsIncrFilt 𝓕 Y P) (hβ : 0 < β ∧ β ≤ 1)
    (hℓ : IsLocalTime 𝓕 (fun ω => infSet (path Y ω)) Y β ℓ P) :
    ∃ ν : Measure (ℝ × ℝ × (ℝ≥0 → ℝ)), (∀ G : ℝ × ℝ × (ℝ≥0 → ℝ) → ℝ≥0∞, Measurable G →
        ∫⁻ r, G r ∂ν = ∫⁻ a in Ioi (0 : ℝ), ∫⁻ d in Ioi (0 : ℝ), dens p a d * ∫⁻ ω, G (a, d, untilZero fun t => a - Y t ω) ∂P) ∧
      IsPoisson (fun ω => markMeasure (gapLabels (path ℓ ω)) (plainRec (path ℓ ω) (path Y ω))) (leb.prod ν) P := by
  have hR := MoT.S32L1A.n32_L1a hp hY h𝓕
  have hβ1 : β < 1 := by
    have h : 0 < 1 / p := by have := hp.1; positivity
    linarith [(MoT.S32L1B.n32_L1b hp hY h𝓕).1 β ℓ hβ.1 hβ.2 hℓ]
  obtain ⟨n, hn, -, -, -, -, hN⟩ := MoT.Pf.S02_B7.lemma_2_2_cadlagPath hR hβ.1 hβ1 hℓ
  refine ⟨n.map recMap, fun G hG => intensity hp hY h𝓕 hβ hℓ hR.cadlag hN hG, image_poisson hN measurable_recMap ?_⟩
  filter_upwards [hR.cadlag] with ω h v hv using plainRec_eq h hv

/-- One of the two sums. -/
theorem one_sub (hp : 1 < p ∧ p < 2) {T : Type*} [MeasurableSpace T] {J : Ω → Set ℝ≥0} {m : Ω → ℝ≥0 → T} {ν : Measure T} [SigmaFinite ν]
    (hN : IsPoisson (fun ω => markMeasure (J ω) (m ω)) (leb.prod ν) P) {φ : T → ℝ} (hφ : Measurable φ)
    (e : ν.map (fun r => (φ r).toNNReal) = stableJumps (p - 1)) (h0 : ∀ᵐ ω ∂P, ∀ v ∈ J ω, 0 ≤ φ (m ω v)) :
    ∃ A : ℝ≥0 → Ω → ℝ, IsStableSub (p - 1) 1 A P ∧ ∀ᵐ ω ∂P, StrictMono (path A ω) ∧ Tendsto (path A ω) atTop atTop ∧
      ∀ v, HasSum (fun w : {w // w ∈ J ω ∧ w ≤ v} => φ (m ω w)) (A v ω) := by
  have hm : Measurable fun r => (φ r).toNNReal := measurable_real_toNNReal.comp hφ
  have h1 := image_poisson (m' := fun ω v => (φ (m ω v)).toNNReal) hN hm (.of_forall fun _ _ _ => rfl)
  rw [e] at h1
  exact sub_of_marks (h := fun ω v => φ (m ω v)) ⟨by linarith [hp.1], by linarith [hp.2]⟩ h1 h0

omit [IsProbabilityMeasure P] in
/-- `∫ f d(dv ν)` is `plainInt`. -/
theorem prod_eq_plainInt {ν : Measure (ℝ × ℝ × (ℝ≥0 → ℝ))} [SigmaFinite ν] (hI : ∀ G : ℝ × ℝ × (ℝ≥0 → ℝ) → ℝ≥0∞, Measurable G →
      ∫⁻ r, G r ∂ν = ∫⁻ a in Ioi (0 : ℝ), ∫⁻ d in Ioi (0 : ℝ), dens p a d * ∫⁻ ω, G (a, d, untilZero fun t => a - Y t ω) ∂P)
    (f : ℝ≥0 × ℝ × ℝ × (ℝ≥0 → ℝ) → ℝ≥0∞) (hf : Measurable f) : ∫⁻ q, f q ∂leb.prod ν = plainInt p Y P f := by
  rw [lintegral_prod _ hf.aemeasurable, plainInt]
  refine lintegral_congr fun v => ?_
  have h : Measurable fun r => f (v, r) := hf.comp measurable_prodMk_left
  exact hI _ h

/-- **32.L5. -/
theorem n32_L5 : ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {Y : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ} {β : ℝ} {ℓ : ℝ≥0 → Ω → ℝ≥0} (hp : 1 < p ∧ p < 2) (hY : IsPosStable p 1 (fun t ω => -Y t ω) P) (h𝓕 : IsIncrFilt 𝓕 Y P) (hβ : 0 < β ∧ β ≤ 1)
    (hℓ : IsLocalTime 𝓕 (fun ω => infSet (path Y ω)) Y β ℓ P),
    (∃ M : Measure (ℝ≥0 × ℝ × ℝ × (ℝ≥0 → ℝ)), SigmaFinite M ∧ (∀ f, Measurable f → ∫⁻ q, f q ∂M = plainInt p Y P f) ∧
      IsPoisson (fun ω => markMeasure (gapLabels (path ℓ ω)) (plainRec (path ℓ ω) (path Y ω))) M P) ∧
    (∃ A B : ℝ≥0 → Ω → ℝ, IsStableSub (p - 1) 1 A P ∧ IsStableSub (p - 1) 1 B P ∧
      ∀ᵐ ω ∂P, StrictMono (path A ω) ∧ StrictMono (path B ω) ∧ Tendsto (path A ω) atTop atTop ∧ Tendsto (path B ω) atTop atTop ∧
        ∀ v, HasSum (fun w : {w // w ∈ gapLabels (path ℓ ω) ∧ w ≤ v} => preHeight (path ℓ ω) (path Y ω) w) (A v ω) ∧
          HasSum (fun w : {w // w ∈ gapLabels (path ℓ ω) ∧ w ≤ v} => undershoot (path ℓ ω) (path Y ω) w) (B v ω)) ∧
    ∀ᵐ ω ∂P,
      (∀ v, HasSum (fun w : {w // w ∈ gapLabels (path ℓ ω) ∧ w ≤ v} =>
        ((invR (path ℓ ω) w - invL (path ℓ ω) w : ℝ≥0) : ℝ)) (invR (path ℓ ω) v)) ∧
      ∀ t, HasSum (fun w : {w // w ∈ gapLabels (path ℓ ω) ∧ invR (path ℓ ω) w ≤ t} => undershoot (path ℓ ω) (path Y ω) w)
        (-infOn (path Y ω) 0 t) := by
  intro Ω mΩ P _ p Y 𝓕 β ℓ hp hY h𝓕 hβ hℓ
  have h0 := (MoT.S32L1A.n32_L1a hp hY h𝓕).zero_mem
  have hL := (MoT.S32L1B.n32_L1b hp hY h𝓕).2
  obtain ⟨ν, hI, hN⟩ := exists_nu hp hY h𝓕 hβ hℓ
  obtain ⟨e1, e2⟩ := marginals hp hI
  have hν : SigmaFinite ν := by
    have h : SigmaFinite (ν.map fun r => r.1.toNNReal) := by rw [e1]; infer_instance
    exact SigmaFinite.of_map ν (measurable_real_toNNReal.comp measurable_fst).aemeasurable h
  have hpos : ∀ᵐ ω ∂P, ∀ v ∈ gapLabels (path ℓ ω), 0 ≤ preHeight (path ℓ ω) (path Y ω) v ∧ 0 ≤ undershoot (path ℓ ω) (path Y ω) v := by
    filter_upwards [hL, hℓ.clock, h0] with ω h1 h2 h3 v hv
    obtain ⟨-, g2, g3, -⟩ := h1.gap _ _ (gap_of_label h2 h3 hv)
    exact ⟨(sub_pos.2 g2).le, (sub_pos.2 g3).le⟩
  obtain ⟨A, hA, hA'⟩ := one_sub hp hN (φ := fun r => r.1) measurable_fst e1 (hpos.mono fun ω h v hv => (h v hv).1)
  obtain ⟨B, hB, hB'⟩ := one_sub hp hN (φ := fun r => r.2.1) measurable_snd.fst e2 (hpos.mono fun ω h v hv => (h v hv).2)
  refine ⟨⟨leb.prod ν, inferInstance, prod_eq_plainInt hI, hN⟩, ⟨A, B, hA, hB, ?_⟩, ?_⟩
  · filter_upwards [hA', hB'] with ω a b
    exact ⟨a.1, b.1, a.2.1, b.2.1, fun v => ⟨a.2.2 v, b.2.2 v⟩⟩
  · filter_upwards [hL, hℓ.clock, h0] with ω h1 h2 h3
    exact ⟨sum_life h2 h3 h1.null, sum_drop h2 h3 h1⟩

end MoT.S32L5
