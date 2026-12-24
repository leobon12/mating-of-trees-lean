import MoT.Anc13Def

/-! # Anchor 13.2: NOT the text's Lemma 13.2 (`l:grid`, `paper/parts/18-cyclic.tex`), but its replacement -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Anc

/-- **Sectors of the fan of a half-plane wedge** (node 13-U of `docs/reading/sections-11-13.md`, confirmed in `docs/reading/sections-11-13-second.md`, §2).

**This statement replaces text 13.2; it is not a form of it.** The text's lemma is about finitely many rays in
a *cone* of weight `T = 2n > 6` (whole-plane rays, positions modulo `T`). The two readers found that Section 13 can
be done in one half-plane wedge, without cones, whole-plane rays or reversal; no statement outside Section 13
cites 13.2. What 13.2 gives to the proof of 13.3 is stated here for the half-plane.

Let `a, b > 0`, `m` an integer with `m ≥ b/2 + 2`, `T = a + 2m`. In a wedge of weight `T` take the rays at the
positions `a` and `a + b` of an independent fan. Then
1. the sectors `[0, a]` and `[a, a+b]` are independent with the laws `P_a`, `P_b`;
2. the sector `[0, a+b]` has law `P_{a+b}`;
3. each ray has a common length from its two sides, and the contacts of the two rays with each other and with
   the real rays are null for it (`FanMatches`); each single cut matches, areas and outer lengths included. -/
theorem anc_13_2 {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {m : ℕ}
    (hm : b / 2 + 2 ≤ m) :
    HasLawOn (rawDecorated γ (a + 2 * m) (fanLaw γ ![a, b, 2 * m - b]))
      (fun r => (sector γ 0 r, sector γ 1 r)) ((auxLaw γ a).prod (auxLaw γ b)) ∧
    HasLawOn (rawDecorated γ (a + 2 * m) (fanLaw γ ![a, b, 2 * m - b]))
      (fun r => sector γ 0 (keep 1 r)) (auxLaw γ (a + b)) ∧
    ∀ᵐ r ∂rawDecorated γ (a + 2 * m) (fanLaw γ ![a, b, 2 * m - b]),
      (∃ d : Fin 3 → CutData, ∀ i, (d i).Of γ half (walls i) r) ∧
      (∀ d : Fin 3 → CutData, (∀ i, (d i).Of γ half (walls i) r) → FanMatches γ d) ∧
      ∀ j : Fin 2, (∃ d, IsCut γ (keep j r) d) ∧
        ∀ d, IsCut γ (keep j r) d → Matches γ (keep j r) d := by
  sorry

/-- The three widths are positive and add up to the weight of the wedge. -/
theorem widths_13_2 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {m : ℕ} (hm : b / 2 + 2 ≤ m) :
    (∀ i, 0 < (![a, b, 2 * m - b] : Fin 3 → ℝ) i) ∧ ∑ i, (![a, b, 2 * m - b] : Fin 3 → ℝ) i = a + 2 * m := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i
    · exact ha
    · exact hb
    · show 0 < 2 * (m : ℝ) - b
      linarith
  · rw [Fin.sum_univ_three]
    show a + b + (2 * (m : ℝ) - b) = _
    ring

end MoT.Anc
