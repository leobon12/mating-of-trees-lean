import MoT.S34ZA

/-!
# Statements of Section 34: 34.Z1, 34.Z1' (in three parts), and the missing piece of 34.1 (34.J1)

Text `48-bank.tex`. **[all times]**: almost surely for all times at once; **[fixed time]**: for each fixed time.
`x = (h ω, c ω)`, `x' = cutNat γ x u`, `g = g_{t(u)}`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk35

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve}

/-! ## Proposition 34.2 -/

/-- **34.Z1' [all times]**, from its parts: Proposition 34.2. -/
theorem n34_Z1' (hγ : Zip.Range γ) (H : Zip.Setting γ P h c) :
    ∀ᵐ ω ∂P, let x := (h ω, c ω)
      ∀ e u y, Zip.outer (Zip.capOf x.2) e (Zip.qnt γ x u) < y → bankLen γ x.1 e (Ioc 0 y) < ⊤ ∧
        bankLen γ (Zip.cutNat γ x u).1 e (Ioc 0 (Zip.imgPos (Zip.capOf x.2) e (Zip.qnt γ x u) y)) < ⊤ ∧
        Zip.bankDiff γ x e (Zip.qnt γ x u) y = Zip.netPath γ x e u := by
  filter_upwards [MoT.S34ZA.upper hγ H, MoT.S34ZA.lower hγ H] with ω h1 h2
  intro x e u y hy
  obtain ⟨a1, a2, a3⟩ := h1 e u y hy
  have a4 := (ENNReal.ofReal_le_iff_le_toReal a2.ne).1 (h2 e u y hy)
  refine ⟨a1, a2, ?_⟩
  exact sub_eq_iff_eq_add'.2 (le_antisymm a3 a4)

end MoT.Sk35
