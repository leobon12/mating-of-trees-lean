import MoT.S26TR7F
import MoT.S26DU

/-!
# 26.Tr12, part RA: the field of a component is a function of its area

`rec_gap`: a map `Rec` which gives back almost every local free field, in its median chart, from the area (24.N11; `S26TR7.exists_rcv`) gives back the field
of the timed disk of every gap. This is `S26TR7.exists_rec` for a given `Rec`: the same `Rec` is used for the disk field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S26TR12

open MoT.Sfc MoT.Lev MoT.Sec25Comp MoT.Sk25 MoT.Sk26 MoT.S26DA MoT.S26TR7 IGBlueprint.Lib
open MoT.Pf.S24_N10 (chart medIm medRe IsHalfArea IsBalanced)

variable {γ : ℝ}

theorem rec_gap (hγ : γ ∈ Ioo (√2) 2) {Rec : Measure ℂ → HField} (hA : Full (Rcv γ Rec ∩ Fine γ)) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → PlaneField} {ξ : Ω → Contour} (hC : Coupled γ P h ξ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ a b : ℝ≥0, IsGap (ancFree (futPath γ (h x) η)) a b → ∀ q, IsTimedDisk γ (h x) η a b q → Rec (qArea γ q.1) = q.1 := by
  have hγ' : γ ∈ Ioo (0 : ℝ) 2 := ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩
  filter_upwards [gap_fill hγ P h ξ hC 0, charts_in hγ hA P h ξ hC 0, MoT.S25BRC.n25_Fl2_beads hγ P h ξ hC 0, S25FL4.n25_Fl4 hγ P h ξ hC 0,
    S25FL3.flat_area hγ P h ξ hC 0, Pf.S17_N17_3.quantum_clock γ hγ' P h ξ hC, Pf.S17_N17_3.n17_3_area γ hγ' P h ξ hC,
    ae_of_ae_map hC.field.1 (hC.field.2.symm ▸ S25FL3.good_cone hγ' (4 - γ ^ 2))]
    with x hgap hfine hbeads hF4 hF3 hclock harea hgood
  intro η a b hab q₀ hq₀
  have hη : Continuous η.η := hclock.2.1.1
  have h0 : η.η 0 = 0 := hclock.2.2.2.2.1
  obtain ⟨hμ, hfacts, hmul, -⟩ := harea
  have hab' : IsGap (ancFree (incrZ (lengthPair γ (h x) η) 0)) a b := by rw [ancFree_incr]; exact hab
  obtain ⟨D, p₀, F₀, o, e, β₀, hb₀, V₀, hV₀, ha₀, hb₀'⟩ := hgap a b hab'
  obtain ⟨p, F, β, V, χ, hb, hV, e1, e2, hχ, hf⟩ := hfine D p₀ F₀ o e β₀ hb₀ V₀ hV₀
  rw [← e1] at ha₀
  rw [← e2] at hb₀'
  obtain ⟨-, -, hs, -, -, -, hall⟩ := hbeads.2.2 D p F o e β hb
  obtain ⟨hB, s, φ, u, hw, hr⟩ := hall V hV
  obtain ⟨-, -, -, -, -, hvis, hfr⟩ := hF4 D p F o e β hb V hV
  have hocc := ((hF3 D p F o e β hb).2 V hV).2.2
  have R := raw_of hfacts h0 hb hV hB hχ (root_eq hs hV hχ hw hr) hvis hfr hocc (ha₀ ▸ a.2)
  rw [← ha₀, ← hb₀'] at R
  obtain ⟨ψ, κ, R', hm, hbal, he⟩ := centre_of R hγ' hgood hη (fine_area hf.2 (R.finite hγ' hgood hη))
  obtain ⟨q, hq, hend, hval, hq1⟩ := timed_of R' hγ' hgood hη hm hbal
  obtain rfl := S26DU.n26_D2 γ (h x) η a b q₀ q hq₀ hq
  rw [hq1, he]; exact hf.1

end MoT.S26TR12
