import MoT.S24N9BD

/-!
# 24.N9b: the two marks of a disk are independent samples from normalized length (24.5; `35-tagfield.tex` 114-119, 164-202)

Parts: A normalized length and moving one mark, B the measure `n_{(d)}` (24.N9a twice),
C from the disk measure to one
perimeter, D both marks for every `l > 0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S24N9B

open MoT.S33P1

/-- **24.N9b**, the resampling identity for the two marks, for the measure `n_{(d)}` and for the disk of every perimeter `l > 0`. -/
theorem resample : ∀ {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (F : Bead γ → ℝ≥0∞) (hF : Measurable F),
    ∫⁻ h, F (Bead.of γ h) ∂diskField γ 2 =
      ∫⁻ h, (qLen γ h univ)⁻¹ ^ 2 * ∫⁻ q, ∫⁻ p, F (Bead.of γ (chg γ hWin (S33P1.markChart p q) h)) ∂qLen γ h ∂qLen γ h ∂diskField γ 2 ∧
    ∀ l : ℝ, 0 < l → ∫⁻ h, F (Bead.of γ h) ∂diskAt γ 2 l =
      ∫⁻ h, (ENNReal.ofReal l)⁻¹ ^ 2 * ∫⁻ q, ∫⁻ p, F (Bead.of γ (chg γ hWin (S33P1.markChart p q) h)) ∂qLen γ h ∂qLen γ h ∂diskAt γ 2 l := by
  intro γ hγ F hF
  have hG : Inv γ fun h => F (Bead.of γ h) := ⟨hF.comp (Bead.measurable_of γ), fun h a ha => by rw [bead_dil h ha]⟩
  refine ⟨(disk_id hγ hG).trans (lintegral_congr_ae ((ae_ok hγ).mono fun h hh => avg_eq _ hh.evt)), fun l hl => ?_⟩
  refine (size_id hγ hG hl).trans (lintegral_congr_ae ?_)
  filter_upwards [ae_evt hγ hl, (sizes hγ).1 l hl] with h h1 h2
  have h3 : qLen γ h univ = ENNReal.ofReal l := by rw [← h2, ← per_eq h1, ENNReal.ofReal_toReal h1.2.2.ne]
  refine (avg_eq _ h1).trans ?_
  rw [h3]
  rfl

end MoT.S24N9B
