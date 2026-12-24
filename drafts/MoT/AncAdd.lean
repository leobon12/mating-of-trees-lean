import MoT.Anc_13_3
import MoT.Anc_16_text

/-!
# Two additions to the statements of Sections 13 and 16

Asked for by group A on 24 December; nothing that existed has changed. Both are proved by group L.

* `cut_total`: the total length of the cut is infinite for all weights `a, b > 0` (in `anc_13_3` only for `a + b < γ² / 2`); text of 13.3.
* `kernel_all`: `anc_16_text_kernel` with one more clause, that the pieces are all components, each once.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT.Anc
open scoped NNReal ENNReal Real Classical

namespace MoT.Anc

theorem cut_total {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {ρ : Measure (RawChain HField)} (hρ : Represents γ (a + b) ρ) :
    ∀ᵐ r ∂cutAux γ a b ρ, ∀ d, IsCut γ r d → (∑' i, if (r i).isSome then seamLen γ d i else 0) = ⊤ := by
  sorry

theorem kernel_all (γ W : ℝ) (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (h : Ω → PlaneField) (c : Ω → Fin 1 → Curve)
    (hh : HasLawOn P (fun ω => DSphere.mk γ (h ω, (Fin.elim0 : Fin 0 → Curve))) (cone γ W))
    (hc : HasLawOn P (fun ω => (h ω, c ω)) ((P.map h).prod (oneCurve (wpTrace (γ ^ 2) (W - 2) 0)))) :
    let F := fun q : Dec ⊤ 1 => (DSphere.mk γ q, coneCut γ q)
    HasLawOn P (fun ω => F (h ω, c ω)) ((coneSlit γ W).map F) ∧
    ∀ᵐ ω ∂P, (∃ d, IsSlitCut γ (h ω, c ω) d) ∧ ∀ d, IsSlitCut γ (h ω, c ω) d → SlitMatches γ (c ω 0) d ∧
      ∀ U, IsComp ((c ω 0).trace)ᶜ U → ∃! m, (d.out m).isSome ∧ (d.piece m).U = U := by
  sorry

end MoT.Anc
