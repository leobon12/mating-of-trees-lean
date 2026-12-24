import MoT.S24BRBD

/-!
# 24.N8 (c): lengths and area of the field seen with the insertion

`S24N8B.n8_rootedField`: for `v ≥ 0` and every `u`, the field `rooted γ a v u p` has almost surely finite banks and area, no atoms (also none at the
point `e^v` of the insertion), and full support.

The bead has these properties (`JnH2.n8_bead`), a dilation keeps them, and the formula `S24N8A.n8_rooted` carries the null set over to
almost every `u`; this is `S24BRB.ae_ok`. A constant multiplies lengths and area, so the claim holds for every `u`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S24N8B

open MoT.S24BRB

variable {γ a : ℝ}

/-- The two forms of "finite, without atoms, of full support" (the converse is `S24BRB.ok_of_good`). -/
theorem good_of_ok {h : HField} (H : Ok γ h) : Sec24N8.Good γ h := by
  obtain ⟨h1, -, h3, h4, h5⟩ := H
  refine ⟨fun s => (h1 s).2, h3, h4.1, h5.1, fun p q hpq => ?_, fun V hV hn hs => h5.2 V hs hV hn⟩
  have ho : IsOpen (Ioo p q ∩ {0}ᶜ) := isOpen_Ioo.inter isOpen_compl_singleton
  have hn : (Ioo p q ∩ {0}ᶜ).Nonempty := by
    obtain ⟨r, hr1, hr2⟩ := exists_between hpq
    by_cases h0 : r = 0
    · obtain ⟨t, ht1, ht2⟩ := exists_between hr2
      exact ⟨t, ⟨hr1.trans ht1, ht2⟩, by rw [h0] at ht1; exact ht1.ne'⟩
    · exact ⟨r, ⟨hr1, hr2⟩, h0⟩
  exact (h4.2 _ inter_subset_right ho hn).trans_le (measure_mono inter_subset_left)

/-- The same null set for all `u`. -/
theorem ae_all (hγ : γ ∈ Ioo 0 2) (ha : 0 < a) {v : ℝ} (hv : 0 ≤ v) :
    ∀ᵐ p ∂fieldSample hWin latH, ∀ u : ℝ, Sec24N8.Good γ (Sec24N8.rooted γ a v u p) := by
  have h1 : ∀ᵐ p ∂fieldSample hWin latH, Ok γ (Sk24t.tagFld γ a v (frS p) 0) := by
    refine ae_of_ae_map (p := fun G => Ok γ (Sk24t.tagFld γ a v G 0)) law_frS.1 ?_
    rw [law_frS.2]
    exact ae_ok hγ ha v
  filter_upwards [h1, ae_cont] with p hp hc u
  have h2 := ok_shift hp u
  rw [tag_shift, zero_add] at h2
  rw [rooted_eq γ a hv u hc]
  exact good_of_ok h2

/-- **24.N8 (c)**. -/
theorem n8_rootedField : ∀ (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (a : ℝ) (ha : 0 < a) (v : ℝ) (hv : 0 ≤ v),
    ∀ u : ℝ, ∀ᵐ p ∂fieldSample hWin latH, MoT.Sec24N8.Good γ (MoT.Sec24N8.rooted γ a v u p) :=
  fun _ hγ _ ha _ hv u => (ae_all hγ ha hv).mono fun _ h => h u

end MoT.S24N8B
