import MoT.S28C2
import MoT.S15O1
import MoT.S15O3
import MoT.ZipItemsDef

/-!
# Piece 31.B5a, part C: what is almost surely true of one sample

* `GEN.ae_thin`: both walls are thin: each one alone is an `SLE_k` in `ℍ` (28.C2), so 15.O1 applies to it directly.
* `ae_sob`: the field is in `H^{-1/8}_loc`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S31B5A

open MoT.For MoT.Zip

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve}

theorem ae_thin (hγ : Range γ) (H : Setting γ P h c) :
    ∀ᵐ ω ∂P, ∀ s, S15O1.IsThin hWin (wall (c ω) s).finiteTrace := by
  obtain ⟨h0, h1, h2⟩ := sq_range hγ
  have hk : ordinary (γ ^ 2) := ⟨by linarith, h2.le⟩
  have hW : 0 < sideW γ 0 := by unfold sideW; linarith
  have hw : 0 < midW γ := by unfold midW; linarith
  have hcr : crit (dual (γ ^ 2)) ≤ 0 := by
    have h3 : dual (γ ^ 2) < 8 := (ctr_range hγ).2
    unfold crit; linarith
  obtain ⟨hL, hR, -⟩ := S28C2.walls_outward γ 0 0 ⟨h0, hγ.2⟩ hcr hcr
  have thin : ∀ {a b : ℝ} {s : Side}, -2 < a → -2 < b →
      HasLawOn (adjLaw (dual (γ ^ 2)) 0 0) (fun c => wall c s) (adjLaw (γ ^ 2) a b) →
      ∀ᵐ c ∂adjLaw (dual (γ ^ 2)) 0 0, S15O1.IsThin hWin (wall c s).finiteTrace := fun ha hb hl =>
    HasLawOn.ae hl (S15O1.ae_thin_chord hk ha hb)
  have h3 : ∀ᵐ c ∂adjLaw (ctr γ) 0 0, ∀ s, S15O1.IsThin hWin (wall c s).finiteTrace := by
    filter_upwards [thin (by linarith) (by linarith) (hL hW), thin (by linarith) (by linarith) (hR hW)] with c g2 g3 s
    cases s; exacts [g2, g3]
  have := isProb_chord (show 0 < ctr γ by linarith [(ctr_range hγ).1])
  have h4 : ∀ᵐ x ∂((thickField γ (topW γ)).prod (adjLaw (ctr γ) 0 0)), ∀ s, S15O1.IsThin hWin (wall x.2 s).finiteTrace :=
    Measure.quasiMeasurePreserving_snd.ae h3
  exact HasLawOn.ae H.law h4

theorem ae_sob (hγ : Range γ) (H : Setting γ P h c) : ∀ᵐ ω ∂P, NegSobolev (1 / 8) (h ω) := by
  obtain ⟨h0, h1, h2⟩ := sq_range hγ
  have e2 : rawWedge γ (topW γ) = (thickField γ (topW γ)).map RawChain.single :=
    ite_eq_left (show γ ^ 2 / 2 ≤ topW γ by unfold topW; linarith)
  have h3 := (S15O3.fields ⟨h0, hγ.2⟩).1 (topW γ) (by unfold topW; linarith)
  rw [e2] at h3
  have h4 : ∀ᵐ g ∂thickField γ (topW γ), NegSobolev (1 / 8) g :=
    (ae_of_ae_map RawChain.measurable_single.aemeasurable h3).mono fun g hg => hg 0 0 g rfl
  have := isProb_chord (show 0 < ctr γ by linarith [(ctr_range hγ).1])
  have h5 : ∀ᵐ x ∂((thickField γ (topW γ)).prod (adjLaw (ctr γ) 0 0)), NegSobolev (1 / 8) x.1 :=
    Measure.quasiMeasurePreserving_fst.ae h4
  exact HasLawOn.ae H.law h5

end MoT.S31B5A
