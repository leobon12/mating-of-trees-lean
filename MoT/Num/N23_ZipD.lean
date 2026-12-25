import MoT.Num.N23_ZipBase
import MoT.S23ZK

/-! # `n23_zip`, the dictionary for the wedge of weight `4`

The field `thickField γ 4` (first-hit chart) and the wedge of the library (`α = γ - 2/γ`, unit area chart)
are one surface; the two charts differ by a random dilation, which `deco` does not see. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open MoT.Anc MoT.Sk11 MoT.Zip
open QuantumZipper (FieldSample pairRaw lawData IsQuantumWedge TestFun)
open scoped NNReal ENNReal Real

namespace MoT.N23.Zip

/-- The field and the scale. -/
theorem zip_dictionary (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    ∃ (Y : HField → FieldSample) (b : HField → ℝ), Dictionary γ Y b := by
  have h0 : 0 < γ := hγ.1
  have h2 : γ < 2 := hγ.2
  exact ⟨S23Z.YH γ, S23Z.bH γ, S23Z.prob_thick h0 h2, S23Z.measurable_YH γ, S23Z.measurable_bH γ, S23Z.bH_pos γ, S23Z.YH_zero γ,
    S23Z.wedge_YH h0 h2, S23Z.ae_scale_thick h0 h2, S23Z.ae_reg h0 h2, S23Z.ae_interior h0 h2⟩

/-- A sample of the wedge of the library, seen through its law data, gives back a distribution. -/
theorem zip_recon (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    ∃ R : (ℕ → ℝ) × (TestFun QuantumZipper.H → ℝ) → HField, Measurable R ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : Ω → FieldSample),
        IsQuantumWedge γ (γ - 2 / γ) Z P → ∀ φ : Test hWin, (∀ z, 0 ≤ φ z) →
          ∀ᵐ ω ∂P, R (lawData Z ω) φ = pairRaw (Z ω) φ := by
  exact S23Z.recon hγ.1 hγ.2

/-- Countably many nonnegative test functions separate the fields. -/
theorem zip_separating :
    ∃ φ : ℕ → Test hWin, (∀ n z, 0 ≤ φ n z) ∧ ∀ h h' : HField, (∀ n, h (φ n) = h' (φ n)) → h = h' := by
  exact S23Z.exists_nonneg_sep hWin

end MoT.N23.Zip
