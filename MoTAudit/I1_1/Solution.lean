import MoT.ItemsA

/-! Proof of the statement of `Challenge.lean` from the library. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical
open MoT

theorem MoTAudit.item_1_1 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    (∀ (U V W : Window) (f g : ℂ → ℂ), Conf f V U → Conf g W V → ∀ h : Fld U, chg γ W g (chg γ V f h) = chg γ W (f ∘ g) h) ∧
    (∀ n : ℕ, Equivalence fun S T : {S : Srf n // S.Valid} => SameSrf γ S.1 T.1) ∧
    (∀ (n : ℕ) (S : Srf n) (V : Window) (ψ : ℂ → ℂ), S.Valid → ConfOnto ψ V S.dom → (S.pull γ V ψ).Valid) ∧
    ConfOnto (fun z => z ^ 2) halfDisk slitDisk ∧
    ∃ F G : Filter ℂ, F ≠ G ∧ IsMark slitDisk F ∧ IsMark slitDisk G ∧ F ≤ 𝓝 (1 / 4) ∧ G ≤ 𝓝 (1 / 4) ∧
      F.comap (fun z => z ^ 2) ⊓ 𝓟 (points halfDisk) = bdryMark halfDisk (1 / 2) ∧
      G.comap (fun z => z ^ 2) ⊓ 𝓟 (points halfDisk) = bdryMark halfDisk (-1 / 2) :=
  MoT.Items.item_1_1 γ hγ
