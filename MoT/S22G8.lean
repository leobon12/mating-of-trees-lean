import MoT.S22G8D
import MoT.S22G8W
import MoT.S22G8N

/-!
# 22.G8: one vertical test for all exterior charts (`31-comparison.tex` lines 44 to 119)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S22G8
open Sec22 S03F3 S04L4

theorem drift_nonneg {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : γ ^ 2 / 2 ≤ W) : 0 ≤ wedgeDrift γ W :=
  div_nonneg (by linarith) hγ.1.le

/-- **22.G8**, text `eq:testpos`. -/
theorem g8 {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : γ ^ 2 / 2 ≤ W) {ϕ : ℝ → ℝ} (hϕ : IsBump ϕ) {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ T, T₀ ≤ T → ∃ E : Set HField, MeasurableSet E ∧ 1 / 4 ≤ thickField γ W E ∧
      ∀ h ∈ E, ∀ a ∈ Icc a₀ a₁, ∀ g, ExtChart a g →
        ∃ l, 0 < l ∧ SecPair ϕ T (chg γ farStrip (fun z => g (Complex.exp z)) h) l := by
  rcases lt_or_ge a₁ a₀ with h01 | h01
  · refine ⟨1, le_rfl, fun T _ => ⟨univ, .univ, ?_, fun h _ a ha => absurd (ha.1.trans ha.2) (not_le.2 h01)⟩⟩
    rw [measure_univ, one_div]; exact ENNReal.inv_le_one.2 (by norm_num)
  have hd := drift_nonneg hγ hW
  obtain ⟨ρ, t₀, C, hC, hback⟩ := ext_back ha₀ h01
  obtain ⟨M, hM, h0, h1⟩ := bump_bound hϕ
  obtain ⟨R, hR⟩ := exists_nat_ge (C + 1)
  have hR0 : (0 : ℝ) < R := by linarith
  obtain ⟨A, hA0, hs, hbad⟩ := modes_tight R (ε := 1 / 10) (by norm_num)
  set m : ℝ := (1 + 2 * C) * (60 * M) * (∑' n, A n / ((n : ℝ) + 1)) + |Q γ| + 1 with hm
  obtain ⟨T₁, hT₁⟩ := rad_big hd m hR0
  obtain ⟨Ψ, mΨ, hl, hcos⟩ := modes_half
  obtain ⟨G, hG, hGm, hG1⟩ := ae_iff_exists_measurableSet_conull hcos
  refine ⟨max (max t₀ T₁) 1, le_max_right _ _, fun T hT => ?_⟩
  have hTt : t₀ ≤ T := (le_max_left _ _).trans ((le_max_left _ _).trans hT)
  have hTT : T₁ ≤ T := (le_max_right _ _).trans ((le_max_left _ _).trans hT)
  -- the good radial paths and the good lateral fields
  set S₁ : Set C(ℝ, ℝ) := high m T R ∩ {X | Tme X} with hS₁
  set B : Set (ℕ → C(ℝ, ℝ)) := ⋃ n, {a | a n ∈ ovr (A n) T R} with hB
  have hBm : MeasurableSet B := MeasurableSet.iUnion fun n => measurable_pi_apply n (measurableSet_over _ _ _)
  set S₂ : Set HField := Ψ ⁻¹' Bᶜ ∩ G with hS₂
  have m₁ : MeasurableSet S₁ := (measurableSet_high m T R).inter measurableSet_tme
  have m₂ : MeasurableSet S₂ := (mΨ hBm.compl).inter hGm
  have p₁ : ENNReal.ofReal (1 - 6 / 10) ≤ radF 2 (wedgeDrift γ W) S₁ := by
    have h2 : radF 2 (wedgeDrift γ W) S₁ = radF 2 (wedgeDrift γ W) (high m T R) :=
      measure_inter_conull (ae_iff.1 (ae_tme_F zero_le_two _))
    rw [h2]
    exact prob_ge (measurableSet_high m T R) (by norm_num) (hT₁ T hTT)
  have p₂ : ENNReal.ofReal (1 - 1 / 10) ≤ gaussField hWin latH S₂ := by
    have h2 : gaussField hWin latH S₂ = gaussField hWin latH (Ψ ⁻¹' Bᶜ) := measure_inter_conull (ae_iff.1 hG1)
    rw [h2, ← Measure.map_apply mΨ hBm.compl, hl]
    exact prob_ge hBm.compl (by norm_num) (by rw [compl_compl]; exact hbad T)
  obtain ⟨E, hEm, hE, hle⟩ := borel_inner (μ := (radF 2 (wedgeDrift γ W)).prod (gaussField hWin latH)) (measurable_fieldOf γ) (m₁.prod m₂)
  refine ⟨E, hEm, ?_, fun h hh a ha g hg => ?_⟩
  · rw [thick_eq]
    refine le_trans ?_ hle
    rw [Measure.prod_prod]
    refine le_trans ?_ (mul_le_mul' p₁ p₂)
    rw [← ENNReal.ofReal_mul (by norm_num), show (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) by
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one]; norm_num]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  · obtain ⟨⟨X, Y⟩, ⟨⟨hX, hXt⟩, hY, hYG⟩, rfl⟩ := hE hh
    obtain ⟨F, hF⟩ := hback a ha g hg
    have hband : Icc (T - C) (T + 1 + C) ⊆ Icc (T - R) (T + R) := Icc_subset_Icc (by linarith) (by linarith)
    have hA : ∀ n, ∀ u ∈ Icc (T - C) (T + 1 + C), |Ψ Y n u| ≤ A n := fun n u hu =>
      notOver (fun h' => hY (mem_iUnion.2 ⟨n, h'⟩)) (hband hu)
    have e : fieldOf γ (X, Y) = radField γ X Y := ite_eq_left hXt
    refine ⟨_, ?_, e ▸ pairing hF hC hϕ hTt γ (hG Y hYG) hXt hA0 hs hA⟩
    have h2 := (abs_le.1 (lat_le hF hC hϕ hM h0 h1 hA0 hs hA)).1
    have h3 := rad_ge hF hϕ hTt γ fun u hu => hX u (hband hu)
    linarith

/-- **22.G8**, the other side: averages of the first-hit field to the left of zero are negative. -/
theorem g8_neg {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : γ ^ 2 / 2 ≤ W) :
    ∀ᵐ h ∂thickField γ W, ∀ ϕ, IsBump ϕ → ∀ T D : ℝ, 1 ≤ T → 0 < D → T + 1 + Real.log D ≤ 0 →
      ∃ l, l < 0 ∧ SecPair ϕ T (chg γ farStrip (fun z => (D : ℂ) * Complex.exp z) h) l := by
  rw [thick_eq]
  exact neg_aux γ (drift_nonneg hγ hW)

end MoT.S22G8
