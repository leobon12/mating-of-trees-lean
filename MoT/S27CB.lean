import MoT.S26TR13
import MoT.S27CBDef

/-!
# 27.C2: the curve in one gap fills one closed component

For the label `v` of a gap: `q v` its timed disk, `T v` the affine map from
the chosen embedding of the rooted disk to the centred one, `emb v` the closed chart of the component, and `α v u = (T v)⁻¹ (q v (u - T_{v-}))`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S27CB

open MoT.For MoT.Sfc MoT.Lev MoT.Sk25 MoT.Sk26 MoT.Sec25Comp
open MoT.Sec27G1 (Linked recPath)

variable {γ : ℝ}

/-! ## The theorem -/

/-- **27.C2, the disks in the gaps**. -/
theorem n27_C2 : ∀ {γ : ℝ} (hγ : γ ∈ Ioo (√2) 2) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ),
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      let z := futPath γ (h x) η
      ∀ r, IsHalf γ (h x) η 0 .right r → ∀ b, MoT.Sk27.Lift γ (h x) η r b → ∀ ℓ, IsClock (ancFree z) ℓ →
        ∃ α idx emb, MoT.Sk27.Disks γ (MoT.Sk27.halfChain r) (MoT.Sk27.halfForest γ (h x) η ℓ) z ℓ b α idx emb := by
  intro γ hγ Ω _ P h ξ hC
  have hγ' : γ ∈ Ioo (0 : ℝ) 2 := ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩
  have := hC.prob
  obtain ⟨hρ, σ, ℓ₀, hS⟩ := exists_clock hγ hC
  filter_upwards [ae_list hγ P h ξ hC, MoT.S25BRC.n25_Fl2_beads hγ P h ξ hC 0, S25FL4.n25_Fl4 hγ P h ξ hC 0, MoT.S26DA.n26_D γ hγ P h ξ hC,
    MoT.S26TR13.n26_Tr13a hγ hS, MoT.S26TR13.n26_Tr13b hγ hS, ae_nice_gap hγ hρ hS, hS.bm.cont, Pf.S17_N17_3.quantum_clock γ hγ' P h ξ hC]
    with x h1 h2 h3 h4 h5 h6 h7 h8 h9
  intro η z r hr b hb ℓ hℓ
  obtain ⟨D, F, o, e, β, L⟩ := h1 r hr b hb
  refine disks hγ' ⟨rfl, h8, h9.2.1.1, h9.1, fun D p F o e β H V hV => ?_, fun s t hst => ?_, fun s t hst q hq => (h5 s t hst q hq).2,
    fun j s t hst q hq => (h6 j s t hst q hq).2, h7⟩ hb L hℓ
  · obtain ⟨-, -, -, -, -, -, g⟩ := h2.2.2 D p F o e β H
    obtain ⟨g1, s, φ, u, g2, -⟩ := g V hV
    obtain ⟨-, k2, -, -, -, -, k7⟩ := h3 D p F o e β H V hV
    exact ⟨⟨φ, g2.chart⟩, g1.lt, k2, k7⟩
  · obtain ⟨q, k1, k2, -⟩ := h4 s t hst
    exact ⟨q, k1, k2⟩

end MoT.S27CB
