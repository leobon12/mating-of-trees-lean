import MoT.SrfChain

/-!
# DMS 1.1 (Definition: quantum surface, embedding, coordinate change, marked points)

DMS, Definition 1.1: "A quantum surface is an equivalence class of pairs `(D,h)` under the equivalence
relation `(D,h) → (ψ⁻¹(D), h∘ψ + Q log|ψ'|)`. … A quantum surface with `k` marked points is an
equivalence class of elements of the form `(D,h,x_1,…,x_k)`."

The definitions are `chg`, `Srf`, `SameSrf` in `SrfBase.lean`. Qualification of the text
(`paper/README.md`): "Coordinate changes compose. At a boundary point keep its access. The square map
on a half disk shows why an ordinary boundary inverse can be ambiguous."
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT

/-- The upper half of the unit disk, and the disk slit along `[0, 1)`. -/
def halfDisk : Window := win {z : ℂ | ‖z‖ < 1 ∧ 0 < z.im}
def slitDisk : Window := win {z : ℂ | ‖z‖ < 1 ∧ ¬ (0 ≤ z.re ∧ z.im = 0)}

/-- DMS 1.1. (1) Coordinate changes compose. (2) Equality of surfaces with admissible marks is an
equivalence relation, and a coordinate change keeps marks admissible. (3) The square map takes the half
disk onto the slit disk, and over the one physical boundary point `1/4` there are two different
accesses, which it carries back to the two boundary points `1/2` and `-1/2`. -/
theorem item1_1 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    (∀ (U V W : Window) (f g : ℂ → ℂ), Conf f V U → Conf g W V → ∀ h : Fld U,
      chg γ W g (chg γ V f h) = chg γ W (f ∘ g) h) ∧
    (∀ n : ℕ, Equivalence fun S T : {S : Srf n // S.Valid} => SameSrf γ S.1 T.1) ∧
    (∀ (n : ℕ) (S : Srf n) (V : Window) (ψ : ℂ → ℂ), S.Valid → ConfOnto ψ V S.dom →
      (S.pull γ V ψ).Valid) ∧
    ConfOnto (fun z => z ^ 2) halfDisk slitDisk ∧
    ∃ F G : Filter ℂ, F ≠ G ∧ IsMark slitDisk F ∧ IsMark slitDisk G ∧
      F ≤ 𝓝 (1 / 4) ∧ G ≤ 𝓝 (1 / 4) ∧
      F.comap (fun z => z ^ 2) ⊓ 𝓟 (points halfDisk) = bdryMark halfDisk (1 / 2) ∧
      G.comap (fun z => z ^ 2) ⊓ 𝓟 (points halfDisk) = bdryMark halfDisk (-1 / 2) := by
  sorry

end MoT
