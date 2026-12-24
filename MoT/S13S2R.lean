import MoT.S13MH
import MoT.S13S2
import MoT.Sk13JoinA

/-! `S13S2R.inner_ray` from `S13M.inner_law`. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter IGBlueprint
open scoped ENNReal Classical
namespace MoT.S13S2R
open MoT.Anc MoT.Sk13 MoT.S13F MoT.S13S2
open scoped Topology NNReal Real in
theorem inner_ray : ∀ {γ x y z : ℝ} (hγ : γ ∈ Ioo 0 2) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) {ρ : Measure (RawChain HField)} [IsProbabilityMeasure ρ]
    (hρ : ∀ᵐ r ∂ρ, RegChain γ r),
    (∀ (ρV : Measure (RawChain HField)) [IsProbabilityMeasure ρV], (∀ᵐ r ∂ρV, RegChain γ r) →
      HasLawOn (cutAux γ x (y + z) ρ) (sector γ 1) (ρV.map (plainBeads γ)) →
      ∃ ρ' : Measure (RawChain HField), IsProbabilityMeasure ρ' ∧ (∀ᵐ r ∂ρ', RegChain γ r) ∧ ρ'.map (plainBeads γ) = ρV.map (plainBeads γ) ∧
        (∀ Φ : RawChain (Dec hWin 1) → Prop, (∀ᵐ q ∂cutAux γ y z ρ', Φ q) →
          ∀ᵐ r ∂fan3 γ x y z ρ, ∃ e : CutData, e.Of γ half (walls 1) (keep 0 r) ∧ Φ (inner e r 1)) ∧
        ∀ Φ : RawChain (Dec hWin 1) → Prop, (∀ᵐ r ∂fan3 γ x y z ρ, ∀ e : CutData, e.Of γ half (walls 1) (keep 0 r) → Φ (inner e r 1)) →
          ∀ᵐ q ∂cutAux γ y z ρ', Φ q) ∧
    ∀ (ρU : Measure (RawChain HField)) [IsProbabilityMeasure ρU], (∀ᵐ r ∂ρU, RegChain γ r) →
      HasLawOn (cutAux γ (x + y) z ρ) (sector γ 0) (ρU.map (plainBeads γ)) →
      ∃ ρ' : Measure (RawChain HField), IsProbabilityMeasure ρ' ∧ (∀ᵐ r ∂ρ', RegChain γ r) ∧ ρ'.map (plainBeads γ) = ρU.map (plainBeads γ) ∧
        (∀ Φ : RawChain (Dec hWin 1) → Prop, (∀ᵐ q ∂cutAux γ x y ρ', Φ q) →
          ∀ᵐ r ∂fan3 γ x y z ρ, ∃ e : CutData, e.Of γ half (walls 0) (keep 1 r) ∧ Φ (inner e r 0)) ∧
        ∀ Φ : RawChain (Dec hWin 1) → Prop, (∀ᵐ r ∂fan3 γ x y z ρ, ∀ e : CutData, e.Of γ half (walls 0) (keep 1 r) → Φ (inner e r 0)) →
          ∀ᵐ q ∂cutAux γ x y ρ', Φ q := by
  intro γ x y z hγ hx hy hz ρ _ hρ
  have hl : ∀ᵐ r ∂ρ, S13C0.Labelled r := hρ.mono fun _ h => h.labels
  refine ⟨fun ρV _ hreg h => ?_, fun ρU _ hreg h => ?_⟩
  · refine S13M.inner_law (s := .right) (w := ![x, y, z]) (j := 0) (j' := 1) hγ (Sk13.pos3 hx hy hz) ?_ hy hz ?_ ?_ hl hreg ?_
    · show pos _ 0 < pos _ 1
      rw [pos_zero, pos_one]; linarith
    · show pos _ 1 - pos _ 0 = y
      rw [pos_zero, pos_one]; ring
    · show ∑ i, _ - pos _ 0 = y + z
      rw [pos_zero, sum3]; ring
    · rw [← Sk13.keep0 hγ hx hy hz] at h
      exact Sk13.law_map (Sk13.measurable_keep 0) h
  · refine S13M.inner_law (s := .left) (w := ![x, y, z]) (j := 1) (j' := 0) hγ (Sk13.pos3 hx hy hz) ?_ hx hy ?_ ?_ hl hreg ?_
    · show pos _ 0 < pos _ 1
      rw [pos_zero, pos_one]; linarith
    · exact pos_zero
    · exact pos_one
    · rw [← Sk13.keep1 hγ hx hy hz] at h
      exact Sk13.law_map (Sk13.measurable_keep 1) h
end MoT.S13S2R
