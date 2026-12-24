import MoT.Sk22Join
import MoT.S32L6CG
import MoT.S02C9

/-!
# Item 1.13 with one speed for both processes; all claims of Theorem 22.2
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Full

open MoT.Sfc MoT.Lev

/-- **Item 1.13.** The two processes at the ancestor-free times are independent, spectrally positive `K/4`-stable, and of one law: the constant `c / a`
is the same for both, for every multiple `a ℓ` of the local time. -/
theorem item1_13 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {σ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ} {K : ℝ}
    (hK : 4 < K ∧ K < 8) (hσ : 0 < σ) (hZ : IsPlanarBM σ (-Real.cos (4 * π / K)) Z P) :
    ∃ ℓ : ℝ≥0 → Ω → ℝ≥0, (∀ t, AEMeasurable (ℓ t) P) ∧ (∀ᵐ ω ∂P, IsClock (ancFree (path Z ω)) (path ℓ ω)) ∧
      (∀ᵐ ω ∂P, GapClock (K / 8) (ancFree (path Z ω)) (path ℓ ω)) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ a : ℝ≥0, 0 < a → IsPosStablePair (K / 4) (c / a) (fun s ω => Z (invR (fun u => a * ℓ u ω) s) ω) P := by
  have hK0 : (0 : ℝ) < K := by linarith [hK.1]
  have hpi := Real.pi_pos
  have a1 : Real.pi / 2 < 4 * Real.pi / K := by rw [div_lt_div_iff₀ two_pos hK0]; nlinarith [hK.2]
  have a2 : 4 * Real.pi / K < Real.pi := by rw [div_lt_iff₀ hK0]; nlinarith [hK.1]
  have hρ : 0 < -Real.cos (4 * Real.pi / K) ∧ -Real.cos (4 * Real.pi / K) < 1 := by
    refine ⟨neg_pos.2 (Real.cos_neg_of_pi_div_two_lt_of_lt a1 (by linarith)), ?_⟩
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) le_rfl a2
    rw [Real.cos_pi] at this
    linarith
  have hp : expo (-Real.cos (4 * Real.pi / K)) = K / 4 := by
    have h := expo_eq (k := 16 / K) ⟨by positivity, by rw [div_le_iff₀ hK0]; linarith [hK.1]⟩
    rw [show Real.pi * (16 / K) / 4 = 4 * Real.pi / K by ring] at h
    rw [h]
    field_simp
    norm_num
  obtain ⟨Z', 𝓖, hZ', h𝓖, hae⟩ := Pf.S02_C0.exists_isIncrFilt hσ ⟨by linarith [hρ.1], hρ.2⟩ hZ
  obtain ⟨β, h0, h1, ℓ, hℓ⟩ := Pf.S02_B6.lemma_2_1 (Pf.S02_C5.lemma_2_3 hσ ⟨by linarith [hρ.1], hρ.2⟩ hZ' h𝓖)
  obtain ⟨-, hb, -⟩ := S02C9.sampled_index hσ hρ hZ' h𝓖 ⟨h0, h1⟩ hℓ
  obtain ⟨hβ, c, hc, hs⟩ := S02C9.theorem_2_4 hσ hρ hZ' h𝓖 ⟨h0, h1⟩ hℓ
  rw [hp] at hs hβ
  have hpath : ∀ᵐ ω ∂P, path Z' ω = path Z ω := hae.mono fun ω h => funext h
  refine ⟨ℓ, fun t => ((hℓ.adapted t).mono (𝓖.le t) le_rfl).aemeasurable, ?_, ?_, c, hc, fun a ha => ?_⟩
  · filter_upwards [hℓ.clock, hpath] with ω h e
    rwa [e] at h
  · filter_upwards [hℓ.gaps hb, hpath] with ω h e
    rwa [e, hβ, show K / 4 / 2 = K / 8 by ring] at h
  · have e : ∀ᵐ ω ∂P, ∀ s, Z' (invR (fun u => a * ℓ u ω) s) ω = Z (invR (fun u => a * ℓ u ω) s) ω := hae.mono fun ω h s => h _
    exact ⟨S32L6C.posStable_congr (hs a ha).fst (e.mono fun ω h s => congrArg Prod.fst (h s)),
      S32L6C.posStable_congr (hs a ha).snd (e.mono fun ω h s => congrArg Prod.snd (h s)),
      (hs a ha).indep.congr (e.mono fun ω h => funext fun s => congrArg Prod.fst (h s))
        (e.mono fun ω h => funext fun s => congrArg Prod.snd (h s))⟩

/-- **Theorem 22.2, all claims** (items 1.9, 1.10, 1.13), for the actual pair of boundary lengths: the covariance; the stationary decorated law; the
independent halves; for `√2 < γ < 2` the processes at the ancestor-free times are independent, of one law, spectrally positive `K/4`-stable. -/
theorem thm22_2 {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : ∃ σ : ℝ, 0 < σ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
      let η := fun x => quantumCurve γ (h x) (ξ x)
      let Z := fun x => lengthPair γ (h x) (η x)
      -- the covariance
      (BrownianPair σ (-Real.cos (4 * π / kappa' γ)) (fun t x => Z x t) P ∧ (∀ᵐ x ∂P, IsPair γ (h x) (η x) (Z x)) ∧
        ∀ t, ∀ᵐ x ∂P, ∀ i, coord i (Z x t) = increment γ (h x) (η x) i 0 t) ∧
      -- the stationary decorated law (17.1)
      (∀ t : ℝ, let X := fun x => onSphere₁ γ (h x) (η x)
        let Y := fun x => onSphere₁ γ (rerootField γ (h x) (η x) t) (reroot (η x) t)
        AEMeasurable X P ∧ AEMeasurable Y P ∧ P.map X = P.map Y) ∧
      -- the independent halves (19.1)
      (∀ t : ℝ, ∃ r : Side → Ω → RawChain (Dec hWin 1), (∀ e, AEMeasurable (r e) P) ∧ (∀ᵐ x ∂P, ∀ e, IsHalf γ (h x) (η x) t e (r e x)) ∧
        P.map (fun x => (beads γ (r .left x), beads γ (r .right x))) = (halfLaw γ).prod (halfLaw γ)) ∧
      -- the ancestor-free processes (1.13), `2 < k < 4`: independent, the same law, spectrally positive `K/4`-stable
      (√2 < γ → ∃ ℓ : ℝ≥0 → Ω → ℝ≥0, (∀ t, AEMeasurable (ℓ t) P) ∧
        (∀ᵐ x ∂P, IsClock (ancFree fun t : ℝ≥0 => Z x t) (path ℓ x)) ∧
        (∀ᵐ x ∂P, GapClock (kappa' γ / 8) (ancFree fun t : ℝ≥0 => Z x t) (path ℓ x)) ∧
        ∃ c : ℝ, 0 < c ∧ ∀ a : ℝ≥0, 0 < a →
          IsPosStablePair (kappa' γ / 4) (c / a) (fun s x => Z x (invR (fun u => a * ℓ u x) s)) P) := by
  obtain ⟨σ, hσ, H⟩ := Sk22.thm22_2 hγ
  refine ⟨σ, hσ, fun P h ξ hC => ⟨H P h ξ hC, fun t => (Sk22.join1_9 γ hγ).2 P h ξ hC |>.2.1 t, fun t => ?_, fun h2 => ?_⟩⟩
  · exact MoT.SkB.prop19_1 γ hγ P h ξ hC t
  · have := hC.prob
    have h3 : 2 < γ ^ 2 := by
      have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
      nlinarith [Real.sqrt_nonneg 2]
    have h4 : γ ^ 2 < 4 := by nlinarith [hγ.1, hγ.2]
    have hK : 4 < kappa' γ ∧ kappa' γ < 8 := by
      unfold kappa'
      constructor
      · rw [lt_div_iff₀ (by linarith)]; linarith
      · rw [div_lt_iff₀ (by linarith)]; linarith
    have hr := (correlation_mem hγ).2
    exact item1_13 hK hσ (S31B1.planar_of_pair (H P h ξ hC).1 (abs_le.2 ⟨hr.1.le, hr.2.le⟩))

end MoT.Full
