import MoT.S26TR11N
import MoT.S26TR11O
import MoT.S26TR12DB
import MoT.S26TR7F
import MoT.S33P1K

/-!
# 26.Tr11, part R: almost sure properties of the tagged bead and of the disk

`ae_tame_tag`, `ae_tame_disk`: the area and the length exist (parts M, N; `S33P1K.ae_nice_disk`). `rec_both`: as `S26TR7.exists_rec`, with the same Borel
function for the disk of the limit.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S26TR11

open MoT.Sfc MoT.Lev MoT.Sec25Comp MoT.Sk25 MoT.Sk26 MoT.S26DA MoT.S26TR7
open MoT.Pf.S24_N10 (chart medIm medRe IsHalfArea IsBalanced)

variable {γ : ℝ}

theorem ae_tame_tag (hγ : Zip.Range γ) : ∀ᵐ p ∂Sk24.tagBead γ, Tame γ p.1 ∧ 0 < p.2 := by
  have hγ' := Lim.range_two hγ
  obtain ⟨-, -, -, -, h3⟩ := S24N12.n12 hγ
  filter_upwards [S26TR12.ae_tag hγ, S24N15B.ae_tagBead (ae_bead_univ hγ' (S24N12.cDr_pos hγ)), h3] with p h1 h2 h4
  exact ⟨⟨h1.1.good, h1.2, h2.1, h2.2.1, h2.2.2⟩, h4.1⟩

theorem ae_tame_disk (hγ : Zip.Range γ) : ∀ᵐ k ∂diskField γ 2, Tame γ k := by
  filter_upwards [S26TR12.ae_disk (Lim.range_two hγ), S33P1.ae_nice_disk hγ] with k h1 h2
  exact ⟨h1.1.good, h1.2, h2.ev, h2.whole, h2.whole ▸ h2.fin⟩

/-- `S26TR7.exists_rec`, with the disk of the limit. -/
theorem rec_both (hγ : γ ∈ Ioo (√2) 2) : ∃ Rec : Measure ℂ → HField, Measurable Rec ∧ (∀ᵐ k ∂diskField γ 2, Rec (qArea γ (cen γ k)) = cen γ k) ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
      ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
        ∀ a b : ℝ≥0, IsGap (ancFree (futPath γ (h x) η)) a b →
          ∃ q, IsTimedDisk γ (h x) η a b q ∧ q.2 (b - a) = pole ∧ DiskCurve (b - a) 0 (b - a) q.curve ∧ Rec (qArea γ q.1) = q.1 := by
  obtain ⟨Rec, hRec, hA⟩ := exists_rcv (γ := γ) ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩
  refine ⟨Rec, hRec, ?_, fun {Ω} _ P h ξ hC => ?_⟩
  · rw [Anc.disk_eq_bead]
    exact (hA.2 _ (S03S2.bead γ _).1).mono fun k hk => hk.1
  · have hγ' : γ ∈ Ioo (0 : ℝ) 2 := ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩
    filter_upwards [gap_fill hγ P h ξ hC 0, charts_in hγ hA P h ξ hC 0, MoT.S25BRC.n25_Fl2_beads hγ P h ξ hC 0, S25FL4.n25_Fl4 hγ P h ξ hC 0,
      S25FL3.flat_area hγ P h ξ hC 0, Pf.S17_N17_3.quantum_clock γ hγ' P h ξ hC, Pf.S17_N17_3.n17_3_area γ hγ' P h ξ hC,
      ae_of_ae_map hC.field.1 (hC.field.2.symm ▸ S25FL3.good_cone hγ' (4 - γ ^ 2))]
      with x hgap hfine hbeads hF4 hF3 hclock harea hgood
    intro η a b hab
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
    refine ⟨q, hq, hend, R'.disk hη hμ hmul hval, ?_⟩
    rw [hq1, he]; exact hf.1

end MoT.S26TR11
