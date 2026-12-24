import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.Lib.N76_1FinRefl
import MoT.Pf.S22_G1h
import MoT.Sk22Def

/-!
# Truth tests for the statements of Section 22 (writer Sk22). Everything here is proved.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real ComplexConjugate
open IGBlueprint MoT.Sfc

namespace MoT.Sk22

/-- The drift of the half and the exponents: `d = (2-k)/γ`, `d² + 4q = ((6-k)/γ)²`, `E e^{-q T_y} ≍ δ^{4/k}` for `y = (2/γ) log (1/δ)`; and `4/k` is the
positive root of `γ u d/2 + (γ u/2)² = q`. -/
theorem test_exponents {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (hk : γ ^ 2 ≤ 2) :
    let d := wedgeDrift γ (2 - γ ^ 2 / 2)
    let q := kappa' γ / 2 - 2
    0 ≤ d ∧ 2 ≤ q ∧ √(d ^ 2 + 4 * q) = (6 - γ ^ 2) / γ ∧ (√(d ^ 2 + 4 * q) - d) / 2 * (2 / γ) = 4 / γ ^ 2 ∧
      γ * (4 / γ ^ 2) * d / 2 + (γ * (4 / γ ^ 2) / 2) ^ 2 = q := by
  have h0 := hγ.1
  have hd : wedgeDrift γ (2 - γ ^ 2 / 2) = (2 - γ ^ 2) / γ := by unfold wedgeDrift; ring
  have hq : kappa' γ / 2 - 2 = 8 / γ ^ 2 - 2 := by unfold kappa'; ring
  have hs : √(((2 - γ ^ 2) / γ) ^ 2 + 4 * (8 / γ ^ 2 - 2)) = (6 - γ ^ 2) / γ := by
    rw [show ((2 - γ ^ 2) / γ) ^ 2 + 4 * (8 / γ ^ 2 - 2) = ((6 - γ ^ 2) / γ) ^ 2 by field_simp; ring]
    exact Real.sqrt_sq (div_nonneg (by linarith) h0.le)
  simp only [hd, hq, hs]
  refine ⟨div_nonneg (by linarith) h0.le, ?_, trivial, by field_simp; ring, by field_simp; ring⟩
  have : 4 ≤ 8 / γ ^ 2 := by rw [le_div_iff₀ (by positivity)]; linarith
  linarith

/-- A mapping-out function of a hull with `0` on it has a support interval: the word is not empty. -/
theorem test_support_exists {A : Set ℂ} (hA : InteractingSLE.IsHPHull A) (hc : IsConnected (closure A)) (h0 : (0 : ℂ) ∈ closure A) {g : ℂ → ℂ}
    (hg : InteractingSLE.IsMapOut A g) : ∃ α β : ℝ, α ≤ 0 ∧ 0 ≤ β ∧ IsSupport A g α β ∧ Metric.diam A ≤ β - α ∧ β - α ≤ 8 * Metric.diam A := by
  obtain ⟨α, β, G, h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := Pf.S22_G1h.hull_exterior hA hc h0 hg
  exact ⟨α, β, h1, h2, ⟨h1.trans h2, G, h5, h6, h7, h8⟩, h3, h4⟩

/-- There is at most one support interval. -/
theorem IsSupport.unique {A : Set ℂ} {g : ℂ → ℂ} {α β α' β' : ℝ} (h : IsSupport A g α β)
    (h' : IsSupport A g α' β') : α = α' ∧ β = β' := by
  obtain ⟨h1, G, e, d, b, s⟩ := h
  obtain ⟨h1', G', e', d', b', s'⟩ := h'
  set D := (closure A ∪ conj '' closure A)ᶜ with hD
  have hDo : IsOpen D := by
    refine (isClosed_closure.union ?_).isOpen_compl
    exact Complex.conjCLE.toHomeomorph.isClosedMap _ isClosed_closure
  have hup : ∀ z ∈ D, 0 < z.im → G z = G' z := fun z hz hi => by
    have : z ∈ QuantumZipper.H \ A := ⟨hi, fun hzA => hz (Or.inl (subset_closure hzA))⟩
    rw [e this, e' this]
  have hDc : ∀ z ∈ D, conj z ∈ D := fun z hz hc => hz <| by
    rcases hc with hc | ⟨w, hw, hwz⟩
    · exact Or.inr ⟨_, hc, Complex.conj_conj z⟩
    · exact Or.inl ((star_injective (R := ℂ) hwz : w = z) ▸ hw)
  have hne : ∀ z ∈ D, z.im ≠ 0 → G z = G' z := fun z hz hi => by
    rcases lt_or_gt_of_ne hi with h | h
    · have h2 := hup _ (hDc z hz) (by simpa using h)
      rw [s z hz, s' z hz] at h2
      exact star_injective h2
    · exact hup z hz h
  have hall : EqOn G G' D := fun z hz => by
    have hz' : z ∈ closure {w : ℂ | w.im ≠ 0} := by
      have : Dense {w : ℂ | w.im ≠ 0} := by
        have h3 : Dense ({0}ᶜ : Set ℝ) := dense_compl_singleton 0
        exact h3.preimage Complex.isOpenMap_im
      exact this z
    have hf : (𝓝[{w : ℂ | w.im ≠ 0}] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hz'
    have t1 : Tendsto G (𝓝[{w : ℂ | w.im ≠ 0}] z) (𝓝 (G z)) := (d.continuousOn.continuousAt (hDo.mem_nhds hz)).mono_left nhdsWithin_le_nhds
    have t2 : Tendsto G' (𝓝[{w : ℂ | w.im ≠ 0}] z) (𝓝 (G' z)) := (d'.continuousOn.continuousAt (hDo.mem_nhds hz)).mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique t1 (t2.congr' ?_)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hDo.mem_nhds hz)] with w hw1 hw2
    exact (hne w hw2 hw1).symm
  have hI : (((↑) : ℝ → ℂ) '' Icc α β) = ((↑) : ℝ → ℂ) '' Icc α' β' := by
    rw [← compl_inj_iff, ← b.image_eq, ← b'.image_eq]
    exact image_congr hall
  have hI' : Icc α β = Icc α' β' := Complex.ofReal_injective.image_injective hI
  exact ⟨by simpa [csInf_Icc h1, csInf_Icc h1'] using congrArg sInf hI', by simpa [csSup_Icc h1, csSup_Icc h1'] using congrArg sSup hI'⟩

end MoT.Sk22
