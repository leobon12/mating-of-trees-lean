import MoT.S27GDA
import MoT.S27GDB
import MoT.S16RBE
import MoT.S27CD

/-!
# Piece 27.G4b: the pair of forests is a Borel function of the wedge with its chord

Text `40-forest` 649-686, 793-821.

**Way, shorter than the plan.** The components are not read one by one in the order of the chord. In a sample on a standard Borel space the pair of
forests of the half is a measurable function of the sample (27.C4), and it is the only pair welded to the chain (27.G4), hence `forestsOf` of the chain.
`forestsOf` does not see the presentation (28.J2). A function of the chain which is measurable on the sample is Borel (`read_borel`: conditional law
of the sample given the chain). So 27.F8 and 3.A4 are not used here directly.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S27GD

open MoT.For MoT.Lev MoT.Sfc MoT.Sk26 MoT.Sk27 MoT.Sk28

variable {γ : ℝ}

/-- `forestsOf` depends only on which pairs are welded. -/
theorem forestsOf_congr {m m' : RawChain (Dec hWin 1)} (h : ∀ F, IsWelded γ m F ↔ IsWelded γ m' F) : forestsOf γ m = forestsOf γ m' := by
  have e : IsWelded γ m = IsWelded γ m' := funext fun F => propext (h F)
  unfold forestsOf
  rw [e]

/-- For almost every collection of the wedge the pair `forestsOf` is the same in all presentations (28.J2, for inward chords). -/
theorem forests_any (hγ : γ ∈ Ioo (√2) 2) : ∀ᵐ r ∂critWedge γ, ∀ r', beads γ r' = beads γ r →
    forestsOf γ (outwards r') = forestsOf γ (outwards r) := by
  have hm := S31B1.measurable_outwards
  have e : (critWedge γ).map outwards = critOut γ := by
    rw [← (S31B1.critOut_eq hγ).2, Measure.map_map hm hm, show outwards ∘ outwards = id from funext S31B1.outwards_outwards, Measure.map_id]
  have h := S16RB.weld_presentation γ hγ
  rw [← e] at h
  filter_upwards [ae_of_ae_map hm.aemeasurable h] with r hr r' h'
  exact forestsOf_congr (hr _ (by rw [← S31B1.chainMap_turn, ← S31B1.chainMap_turn, h']))

theorem measurable_pairOf : Measurable (pairOf : Forest γ .left × Forest γ .right → (s : Side) → Forest γ s) :=
  measurable_pi_iff.2 fun s => by
    cases s
    · exact measurable_fst
    · exact measurable_snd

/-- **27.G4b.** The two forests are a Borel function of the wedge with its chord. -/
theorem g4_borel : ∀ (γ : ℝ) (hγ : γ ∈ Ioo (√2) 2),
    ∃ A : RawChain (Dec hWin 1) → (s : Side) → Forest γ s,
      Measurable A ∧ ∀ᵐ r ∂critWedge γ, A r = forestsOf γ (outwards r) := by
  intro γ hγ
  obtain ⟨Ω, _, _, P, h, ξ, σ, ℓ, hS⟩ := exists_std_sample hγ
  have := hS.coupled.prob
  obtain ⟨κ, hκ, hlaw⟩ := MoT.S27CD.n27_C4 hγ
  have hl := hlaw P h ξ σ ℓ hS
  obtain ⟨r₀, h1, h2⟩ := exists_half hγ hS.coupled
  have h0 := range_pos hγ
  refine read_borel h0 (For.midW_pos h0) (oneCurve (inwardCrit γ)) h2 (measurable_pairOf.comp_aemeasurable hl.1)
    (V := fun r => forestsOf γ (outwards r)) ?_ (forests_any hγ)
  filter_upwards [h1, sample_welded hγ hS hκ hl] with x h3 h4
  obtain ⟨h5, h6⟩ := h4 _ h3
  exact (forestsOf_eq h5 h6).trans (pairOf_half κ _ _ _).symm

end MoT.S27GD
