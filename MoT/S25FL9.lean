import MoT.S25FL9B
import MoT.S25FL4
import MoT.S22C1
import MoT.S31B1H

/-!
# Piece 25.Fl9: filling intervals do not meet `F`

`38-flats` 213-238. Against the plan: the single visit at the time `a` itself is
not needed (a time a little before `a` does the same), so neither 17.N17.7 nor 25.Fl6 is used.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S25FL9

open MoT.Sfc MoT.Lev MoT.Sec25Fl8 MoT.Sec25Comp

/-- **25.Fl9** (`38-flats` 213-238). Almost surely, for all beads of the future half at `a` and all components `V` of the inward chord of the bead,
no ancestor-free time lies in the open filling interval of `V`. -/
theorem n25_Fl9 : ∀ {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] (hγ : γ ∈ Ioo (√2) 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (a : ℝ),
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ D p F o e β, MoT.Sk25.BeadPath γ (h x) η a D p F o e β → ∀ V ∈ (MoT.Sk25.inChord p).faces,
        ∀ t ∈ ancFree (MoT.Sk25.incrZ (lengthPair γ (h x) η) a), (t : ℝ) ∉ Ioo (fillStart β V) (fillEnd β V) := by
  intro γ Ω _ hγ P h ξ hC a
  have h0 : 0 < γ := (Real.sqrt_nonneg 2).trans_lt hγ.1
  have hγ' : γ ∈ Ioo 0 2 := ⟨h0, hγ.2⟩
  have hthin : 2 < γ ^ 2 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith [hγ.1, Real.sqrt_nonneg 2]
  have := hC.prob
  obtain ⟨σ, r, hσ, hr, hall⟩ := MoT.Pf.S19_N7.thm19_3 γ hγ'
  have hZ := (hall P h ξ hC).1
  have hB := S31B1.planar_of_pair (pair_from hZ a) (abs_le.2 ⟨hr.1.le, hr.2.le⟩)
  filter_upwards [S25FL4.n25_Fl4 hγ P h ξ hC a, MoT.S22C1.c22_1 γ hγ' hthin P h ξ hC, ae_single_dense hγ' hC,
    MoT.Pf.S17_N17_3.n17_3_area γ hγ' P h ξ hC, MoT.Pf.S17_N17_3.quantum_clock γ hγ' P h ξ hC, hZ.cont,
    fl8_a hσ hr hB, fl8_c hσ hr hB] with x h4 h22 hs hf hq hcZ ha hc
  intro η D p F o e β hβ V hV t ht htV
  obtain ⟨-, -, -, -, hO, hin, hfr⟩ := h4 D p F o e β hβ V hV
  -- a good time in the filling interval
  have hopen : IsOpen {u : ℝ≥0 | (u : ℝ) ∈ Ioo (fillStart β V) (fillEnd β V)} := isOpen_Ioo.preimage NNReal.continuous_coe
  obtain ⟨t', ht', hgood⟩ := mem_closure_iff.1 (hc ht) _ hopen htV
  have ht' : (t' : ℝ) ∈ Ioo (fillStart β V) (fillEnd β V) := ht'
  -- the curve in the chart is in `V` only inside `(o, e)`
  have hVh : V ⊆ half := by
    obtain ⟨y, -, rfl⟩ := hV
    exact (connectedComponentIn_subset _ _).trans sdiff_subset
  have hoe : ∀ u, β u ∈ V → u ∈ Ioo (o : ℝ) e := fun u hu => by
    constructor
    · by_contra hc
      rw [hβ.before u (not_lt.1 hc)] at hu
      exact pole_notMem_of_face hV hu
    · by_contra hc
      rw [hβ.after u (not_lt.1 hc)] at hu
      obtain ⟨z, hz, he⟩ := hVh hu
      have : z = 0 := OnePoint.coe_injective he
      subst this
      exact lt_irrefl (0 : ℝ) (by simpa using (show 0 < (0 : ℂ).im from hz))
  have hne : (β ⁻¹' V).Nonempty := by
    by_contra hem
    rw [not_nonempty_iff_eq_empty] at hem
    have := ht'.1.trans ht'.2
    simp [fillStart, fillEnd, hem] at this
  have ho : (0 : ℝ) ≤ fillStart β V := o.2.trans (le_csInf hne fun u hu => (hoe u hu).1.le)
  obtain ⟨v, hv, hvt⟩ := exists_lt_of_csInf_lt hne ht'.1
  obtain ⟨s, hsw⟩ := exists_weakAnc hq.2.1.1 hf.2.1 hs hcZ
    (fun r => by
      obtain ⟨g1, g2, g3, -⟩ := h22 r .left
      exact ⟨g1, fun V hV => (g2 V hV).1, g3⟩)
    (a := a) (d := fillEnd β V) hO (fun s hs => by have := (hin s hs).1; linarith) hfr ht'.2 (v₀ := a + v) (by linarith)
    (by
      have := hβ.lift v ⟨(hoe v hv).1.le, (hoe v hv).2.le⟩
      show pt (η.η (a + v)) ∈ F '' V
      rw [← this]; exact mem_image_of_mem F hv)
  exact ha t' hgood s hsw

end MoT.S25FL9
