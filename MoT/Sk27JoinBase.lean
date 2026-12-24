import MoT.Sk27JoinA
import MoT.Sk27JoinB
import MoT.S27UD
import MoT.Sk27JoinDef

/-! # Definitions and lemmas for `Sk27Join` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk27

open MoT.For MoT.Lev MoT.Sfc MoT.Sk26 MoT.Sk28

variable {γ : ℝ}

/-! ## One sample -/

section Sample

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} {σ : ℝ} {ℓ : ℝ≥0 → Ω → ℝ≥0}

/-- **The half is cut along its chord** (`HalfCut`), almost surely, for every list of the half; from C1, C2, C4, 26.Tr5, 27.F4, 27.F6. -/
theorem half_cut (hγ : γ ∈ Ioo (√2) 2) (hS : Sample γ σ P h ξ ℓ) {κ : ℝ≥0} (hκ : 0 < κ)
    (hl : HasLawOn P (fun x => halfPair γ κ (h x) (quantumCurve γ (h x) (ξ x)) (path ℓ x)) (twoForests γ)) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      let F := halfForest γ (h x) η (slow κ (path ℓ x))
      (∀ s, (F s).Good) ∧ ∀ r, IsHalf γ (h x) η 0 .right r →
        ∃ b α idx emb, HalfCut γ (halfChain r) F (futPath γ (h x) η) (slow κ (path ℓ x)) b α idx emb := by
  have hC := hS.coupled
  have := hC.prob
  obtain ⟨σ', hσ', hρ, H⟩ := exists_bm hγ
  obtain ⟨hc, hb⟩ := H P h ξ hC
  filter_upwards [MoT.S27CA.n27_C1 hγ P h ξ hC, MoT.S27CB.n27_C2 hγ P h ξ hC, hc, MoT.S26TR5.n26_Tr5 hσ' hρ hb, hS.clock,
    Zip.HasLawOn.ae hl (ae_both fun s => (ae_good (s := s) hγ).and (S27F6.ae_reg hγ))] with x h1 h2 h3 h4 h5 h6
  intro η F
  have hz : Continuous (futPath γ (h x) η) := h3.comp NNReal.continuous_coe
  have hcl := slow_isClock hκ h5
  have hG : ∀ s, (F s).Good ∧ S27F6.Reg (F s) := fun s => by
    cases s
    · exact h6.1
    · exact h6.2
  refine ⟨fun s => (hG s).1, fun r hr => ?_⟩
  obtain ⟨⟨b, hb⟩, hT⟩ := h1 r hr
  obtain ⟨α, idx, emb, hD⟩ := h2 r hr b hb _ hcl
  obtain ⟨k1, k2⟩ := scalar_cut hz h4 hcl fun j => (hG j).1.1
  exact ⟨b, α, idx, emb, k1, k2, fun _ => rfl, fun s => (hG s).2, hT b hb _ hcl, hD⟩

/-- **27.3, clause 1, for a sample**: the two forests of the half are welded into its chain with chords, and no other pair is. -/
theorem sample_welded (hγ : γ ∈ Ioo (√2) 2) (hS : Sample γ σ P h ξ ℓ) {κ : ℝ≥0} (hκ : 0 < κ)
    (hl : HasLawOn P (fun x => halfPair γ κ (h x) (quantumCurve γ (h x) (ξ x)) (path ℓ x)) (twoForests γ)) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      let F := halfForest γ (h x) η (slow κ (path ℓ x))
      ∀ r, IsHalf γ (h x) η 0 .right r → IsWelded γ (halfChain r) F ∧ ∀ F', IsWelded γ (halfChain r) F' → F' = F := by
  filter_upwards [half_cut hγ hS hκ hl, Zip.HasLawOn.ae hl (MoT.S27GC.n27_G4 hγ)] with x h1 h2
  intro η F r hr
  obtain ⟨hg, h3⟩ := h1
  obtain ⟨b, α, idx, emb, H⟩ := h3 r hr
  obtain ⟨φ, hφ, hW⟩ := MoT.S27GA.n27_G2 H
  have W := hW (MoT.S27GB.n27_G3 H hφ)
  refine ⟨⟨hg, φ, W⟩, fun F' hF' => ?_⟩
  have h4 := h2 (halfChain r) φ
  rw [pairOf_half] at h4
  exact h4 W F' hF'

end Sample

/-! ## The wedge with inward chords -/

/-- Everything about the wedge comes from one sample: there are a sample, a list `r₀` of its half and the two forests `A₀` such that the chain of `r₀`
with its chords has the law of the wedge, `A₀` that of two independent forested lines, and almost every collection has the chain and the forests of a
point of any set of full measure. `R` is the map of 27.U3. -/
theorem from_sample (hγ : γ ∈ Ioo (√2) 2) : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (m : Ω → RawChain (Dec hWin 1))
    (A₀ : Ω → Forest γ .left × Forest γ .right) (R : Forest γ .left × Forest γ .right → Chain (DBead γ 1)), IsProbabilityMeasure P ∧
      HasLawOn P (fun x => beads γ (m x)) ((critWedge γ).map (beads γ)) ∧ HasLawOn P A₀ (twoForests γ) ∧ Measurable R ∧
      (∀ᵐ x ∂P, Unique27 γ (m x) (A₀ x)) ∧
      ∀ᵐ r ∂critWedge γ, ∃ x, beads γ (m x) = beads γ r ∧ Unique27 γ r (A₀ x) ∧ R (A₀ x) = beads γ r := by
  obtain ⟨Ω, _, _, P, h, ξ, σ, ℓ, hS⟩ := exists_std_sample hγ
  have := hS.coupled.prob
  obtain ⟨κ, hκ, hlaw⟩ := MoT.S27CD.n27_C4 hγ
  have hl := hlaw P h ξ σ ℓ hS
  obtain ⟨r₀, h1, h2⟩ := exists_half hγ hS.coupled
  obtain ⟨R, hR, h3⟩ := MoT.S27UD.n27_U3 hγ hS hκ
  have h4 : ∀ᵐ x ∂P, Unique27 γ (Sk25.chorded (r₀ x)) (halfPair γ κ (h x) (quantumCurve γ (h x) (ξ x)) (path ℓ x)) := by
    filter_upwards [h1, sample_welded hγ hS hκ hl] with x h5 h6
    unfold Unique27
    rw [pairOf_half]
    exact h6 _ h5
  refine ⟨Ω, _, P, fun x => Sk25.chorded (r₀ x), _, R, inferInstance, h2, hl, hR, h4, ?_⟩
  have hp : ∀ᵐ x ∂P, _ := h4.and (h1.and h3)
  filter_upwards [raw_of_sample (range_pos hγ) (For.midW_pos (range_pos hγ)) _ h2 hp, weld_any hγ] with r ⟨x, ⟨h5, h6, h7⟩, h8⟩ h9
  refine ⟨x, h8, ⟨(h9 _ h8 _).1 h5.1, fun F' hF' => h5.2 F' ((h9 _ h8 _).2 hF')⟩, ?_⟩
  rw [h7 _ h6, h8]

/-- The two forests are a Borel function of the chain, and they have the law of two independent forested lines. -/
theorem cutPair_law (hγ : γ ∈ Ioo (√2) 2) : HasLawOn (critWedge γ) (cutPair γ) (twoForests γ) ∧
    ∃ G : Chain (DBead γ 1) → Forest γ .left × Forest γ .right, Measurable G ∧ ∀ᵐ r ∂critWedge γ, G (beads γ r) = cutPair γ r := by
  have h0 := range_pos hγ
  have hW := For.midW_pos h0
  obtain ⟨Ω, _, P, m, A₀, R, hP, h1, h2, -, h3, h4⟩ := from_sample hγ
  obtain ⟨A, hA, h5⟩ := MoT.S27GD.g4_borel γ hγ
  have hA' : Measurable fun r => (A r .left, A r .right) := (measurable_pi_iff.1 hA .left).prodMk (measurable_pi_iff.1 hA .right)
  have hV : ∀ᵐ r ∂critWedge γ, ∀ r', beads γ r' = beads γ r → cutPair γ r' = cutPair γ r := by
    filter_upwards [h4, weld_any hγ] with r ⟨x, _, h6, _⟩ h7 r' h8
    have : Unique27 γ r' (A₀ x) := ⟨(h7 _ h8 _).2 h6.1, fun F' hF' => h6.2 F' ((h7 _ h8 _).1 hF')⟩
    rw [this.cutPair_eq, h6.cutPair_eq]
  have hAV : ∀ᵐ r ∂critWedge γ, (A r .left, A r .right) = cutPair γ r := h5.mono fun r hr => by rw [hr]; rfl
  obtain ⟨G, hG, h6⟩ := borel_on_chains h0 hW _ hA' hAV hV
  refine ⟨?_, G, hG, h6⟩
  have hB := measurable_beads γ 1
  have e1 : (fun r => G (beads γ r)) =ᵐ[critWedge γ] cutPair γ := h6
  have h7 : ∀ᵐ x ∂P, G (beads γ (m x)) = cutPair γ (m x) := by
    refine S16RA.every_presentation h0 hW _ P m h1 (fun r => G (beads γ r) = cutPair γ r) ?_
    filter_upwards [h6, hV] with r h8 h9 r' h'
    rw [h', h8, h9 r' h']
  have e2 : (fun x => G (beads γ (m x))) =ᵐ[P] A₀ := by
    filter_upwards [h7, h3] with x h8 h9
    rw [h8, h9.cutPair_eq]
  refine ⟨(hG.comp hB).aemeasurable.congr e1, ?_⟩
  rw [← Measure.map_congr e1, ← h2.2, ← Measure.map_congr e2]
  have k1 := Measure.map_map (μ := critWedge γ) hG hB
  have k2 := AEMeasurable.map_map_of_aemeasurable (μ := P) hG.aemeasurable h1.1
  exact k1.symm.trans ((congrArg (Measure.map G) h1.2.symm).trans k2)

/-! ## The numbered results -/

/-- **Proposition 27.3.** -/
theorem join27_3 : ∀ (γ : ℝ) (hγ : γ ∈ Ioo (√2) 2),
    (∀ᵐ r ∂critWedge γ, ∃! F, IsWelded γ (outwards r) F) ∧
    HasLawOn (critWedge γ) (fun r => (forestsOf γ (outwards r) .left, forestsOf γ (outwards r) .right))
      ((forestLaw γ .left).prod (forestLaw γ .right)) ∧
    Recovers (critWedge γ) (beads γ) (fun r => (forestsOf γ (outwards r) .left, forestsOf γ (outwards r) .right)) := by
  intro γ hγ
  obtain ⟨h1, G, hG, h2⟩ := cutPair_law hγ
  refine ⟨?_, h1, (measurable_beads γ 1).aemeasurable, G, hG, h2⟩
  obtain ⟨Ω, _, P, m, A₀, R, -, -, -, -, -, h4⟩ := from_sample hγ
  filter_upwards [h4] with r ⟨x, _, h5, _⟩
  exact ⟨_, h5.1, h5.2⟩

/-- **Theorem 27.6** on records: the two forests determine wedge and chord. -/
theorem records27_6 (hγ : γ ∈ Ioo (√2) 2) :
    ∃ R : Forest γ .left × Forest γ .right → Chain (DBead γ 1), Measurable R ∧ ∀ᵐ r ∂critWedge γ, R (cutPair γ r) = beads γ r := by
  obtain ⟨Ω, _, P, m, A₀, R, -, -, -, hR, -, h4⟩ := from_sample hγ
  refine ⟨R, hR, ?_⟩
  filter_upwards [h4] with r ⟨x, _, h5, h6⟩
  rw [h5.cutPair_eq, h6]

end MoT.Sk27
