import MoT.S27UCG
import MoT.S26TR7H
import MoT.S26TR14
import MoT.S27UCHDef

/-!
# 27.U3a, part H: all gaps of one sample

`ae_gaps`: almost surely the gaps are matched with the components of the beads, and in the gap of the component `V` with chart `φ`, side `s` and filling
`rootFill K s u` the timed disk is the centred field of the component with this filling, timed by the area; the colour of the gap is `s`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S27UC

open MoT.For MoT.Sfc MoT.Lev MoT.Sk25 MoT.Sk26 MoT.Sk27 MoT.S26DA
open MoT.Sec25Comp hiding IsBlock

variable {γ : ℝ}

/-- What is said of the label `v` of one component. -/
theorem gap_of_cell (hγ : γ ∈ Ioo (√2) 2) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} {σ : ℝ}
    {ℓ : ℝ≥0 → Ω → ℝ≥0} (hS : Sample γ σ P h ξ ℓ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ D p F o e β, BeadPath γ (h x) η 0 D p F o e β → ∀ V ∈ (inChord p).faces, ∀ a b : ℝ≥0, IsGap (ancFree (futPath γ (h x) η)) a b →
        (a : ℝ) = fillStart β V → (b : ℝ) = fillEnd β V → ∀ s φ u, IsSwallowed (bigK γ) (inChord p) (readIn p) V s φ u →
          (rootFill (bigK γ) s u).trace ⊆ closure half → GoesAs s (inChord p) V φ → ∀ q, IsTimedDisk γ (h x) η a b q →
            IsFilled γ (nfm γ (RDisk.mk γ (cellF γ φ p.1))) ((rootFill (bigK γ) s u).map (med γ (cellF γ φ p.1)).symm) q ∧
            q.disk γ = RDisk.mk γ (cellF γ φ p.1) ∧ IsJumpGap (futPath γ (h x) η) s a b ∧
            coord s.opp (futPath γ (h x) η b) = coord s.opp (futPath γ (h x) η a) := by
  have hC := hS.coupled
  have := hC.prob
  have hγ' : γ ∈ Ioo (0 : ℝ) 2 := ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩
  obtain ⟨σ', ρ, hσ', hρ, hB⟩ := S26TR7.exists_bm hγ
  filter_upwards [S26DA.n26_D γ hγ P h ξ hC, MoT.S25BRC.n25_Fl2_beads hγ P h ξ hC 0, S25FL4.n25_Fl4 hγ P h ξ hC 0,
    S25FL3.flat_area hγ P h ξ hC 0, Pf.S17_N17_3.quantum_clock γ hγ' P h ξ hC, Pf.S17_N17_3.n17_3_area γ hγ' P h ξ hC,
    ae_of_ae_map hC.field.1 (hC.field.2.symm ▸ S25FL3.good_cone hγ' (4 - γ ^ 2)), S26TR14.n26_Tr14b hγ hS, S26TR5.n26_Tr5 hσ' hρ (hB P h ξ hC).2]
    with x hD hbeads hF4 hF3 hclock harea hgood h14 h5
  intro η D p F o e β hb V hV a b hab ha hbe s φ u hw hX hgo q hq
  have hη : Continuous η.η := hclock.2.1.1
  have h0 : η.η 0 = 0 := hclock.2.2.2.2.1
  obtain ⟨-, hfacts, -, -⟩ := harea
  obtain ⟨q', hq', hend, hdc⟩ := hD a b hab
  obtain rfl := S26DU.n26_D2 _ _ _ _ _ _ _ hq hq'
  obtain ⟨-, -, hs, -, -, -, hall⟩ := hbeads.2.2 D p F o e β hb
  obtain ⟨hBl, s', φ', u', hw', hr⟩ := hall V hV
  obtain ⟨-, -, -, -, -, hvis, hfr⟩ := hF4 D p F o e β hb V hV
  have hocc := ((hF3 D p F o e β hb).2 V hV).2.2
  have hR : RootChart (inChord p) V φ := ⟨hw.chart, hw.inj, hw.born⟩
  obtain ⟨hCl, hq1, hv⟩ := bead_chart hγ' hgood hfacts hη h0 hb hV hBl hR (root_eq hs hV hR hw' hr) hvis hfr hocc ha hbe hq
  have hg : cellF γ φ p.1 = chg γ hWin (localCoord (F ∘ φ)) (h x) := field_chart hb hV hR
  rw [hg, nfm_mk hγ' hCl]
  refine ⟨gap_filled hBl hb hw.chart hw.inj hq1 hv ha hbe hq hend hdc hX hw.filled, ?_, ?_⟩
  · show RDisk.mk γ q.1 = _
    rw [hq1]; exact mk_cen _
  · obtain ⟨j, hj, hopp, -⟩ := h5 a b hab
    obtain ⟨t, ht, hg1⟩ := hgo
    obtain ⟨hsee, hg2⟩ := h14 D p F o e β hb V hV j a b hj ha hbe s φ u hw t ht
    have hjs : j = s := by
      by_contra hne
      have hR1 : Turns s ((inChord p).part 0 t) φ := ⟨hsee, hg1⟩
      have hR2 : Turns j ((inChord p).part 0 t) φ := ⟨hsee, hg2⟩
      cases j <;> cases s
      · exact hne rfl
      · exact not_turns_both hw.inj hR2 hR1
      · exact not_turns_both hw.inj hR1 hR2
      · exact hne rfl
    subst hjs
    exact ⟨hj, hopp⟩

end MoT.S27UC
