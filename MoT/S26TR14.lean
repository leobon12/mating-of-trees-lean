import MoT.S26TR14G
import MoT.S25FL10
import MoT.S25FL11
import MoT.S26TR13
import MoT.S26TR14Def

/-!
# 26.Tr14: the visits of a boundary point, and side = colour

Text `39-transfer` 520-532.

* `S26TR14.n26_Tr14b`: from Tr14a, `S26TR13.n26_Tr13b`, `S26DA.n26_D` (the timed disk exists), 25.Fl2 (`S25BRC.n25_Fl2_beads`), 25.Fl4, Fl10, Fl11.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S26TR14

open MoT.Sfc MoT.Lev MoT.Sk26 MoT.Sk26t MoT.Sec25Comp

/-- **26.Tr14, side = colour** (text 40-41, 522-532). -/
theorem n26_Tr14b : ∀ {γ σ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} {ℓ : ℝ≥0 → Ω → ℝ≥0} (hγ : γ ∈ Ioo (√2) 2) (hS : Sample γ σ P h ξ ℓ),
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      let z := futPath γ (h x) η
      ∀ D p F o e β, Sk25.BeadPath γ (h x) η 0 D p F o e β → ∀ V ∈ (Sk25.inChord p).faces,
        ∀ j a b, IsJumpGap z j a b → (a : ℝ) = fillStart β V → (b : ℝ) = fillEnd β V →
          ∀ s φ u, Sk25.IsSwallowed (Sk25.bigK γ) (Sk25.inChord p) (Sk25.readIn p) V s φ u →
            ∀ t, (Sk25.inChord p).born V t → Turns j ((Sk25.inChord p).part 0 t) φ := by
  intro γ σ Ω _ P h ξ ℓ hγ hS
  have hγ' : γ ∈ Ioo (0 : ℝ) 2 := ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩
  have hC := hS.coupled
  filter_upwards [n26_Tr14a hγ hS, MoT.S26TR13.n26_Tr13b hγ hS, MoT.S26DA.n26_D γ hγ P h ξ hC, MoT.S25BRC.n25_Fl2_beads hγ P h ξ hC 0,
    S25FL4.n25_Fl4 hγ P h ξ hC 0, S25FL10.n25_Fl10 hγ P h ξ hC 0, S25FL11.n25_Fl11_beads hγ P h ξ hC 0,
    MoT.Pf.S17_N17_3.quantum_clock γ hγ' P h ξ hC, hS.bm.cont] with x ha h13 hD h2 h4 h10 h11 hq hz
  intro η z D p F o e β H V hV j a b hG ea eb s φ u hsw t ht
  obtain ⟨q, hq1, -, -⟩ := hD a b hG.1
  obtain ⟨-, -, hb1, -, -, -, h2'⟩ := h2.2.2 D p F o e β H
  obtain ⟨-, s₀, φ₀, u₀, hs₀, hr₀⟩ := h2' V hV
  obtain ⟨s', φ', u', hs', t', ht', hgo⟩ := h11 D p F o e β H V hV
  obtain rfl : t = t' := (hb1.1 V hV).unique ht ht'
  have hVh : V ⊆ half := fun y hy => (Lib.N49_3Fin.face_sub hV hy).1
  obtain ⟨c, d, hc, hcd⟩ := same_root hVh hsw.chart hs'.chart hsw.inj Lib.N4_5.pole_mem_closure_half (hs'.start.symm.trans hsw.start)
  have hroot : β (fillStart β V) = φ pole := (show fillRoot β V = _ from hr₀).trans (hs₀.start.symm.trans hsw.start)
  have hlt : fillStart β V < fillEnd β V := by rw [← ea, ← eb]; exact NNReal.coe_lt_coe.2 hG.1.lt
  have h10' := h10 D p F o e β H
  rw [ancFree_incr] at h10'
  exact turns_of_bead hq.2.1.1 hq.2.2.1 hq.1 hz H hG ea eb hq1 (h13 j a b hG q hq1) (ha j a b hG) (h4 D p F o e β H V hV) h10'
    (S25FL10.fill_inside H hV hlt) hsw.chart hsw.inj hVh hroot ht (goes_same hc hcd hgo)

end MoT.S26TR14
