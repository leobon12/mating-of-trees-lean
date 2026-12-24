import MoT.S31CHA
import MoT.S31CHF
import MoT.S16RBE
import MoT.S27GA
import MoT.S27GB
import MoT.S27GC
import MoT.S27UBE

/-!
# 31.B1c, part G: almost every sample at a fixed time

`clock_eq`: the clock of the ancestor-free set in the normalization of gaps does not depend on the exponent. `half_lens`: a list of the half at zero whose
chain with chords follows all dilations. `ae_crit`: the clauses of 31.B1c at a fixed time `a`; the sample seen from `a` (17.N17.6) is a new coupling,
to which 27.3 at the time zero is applied.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S31CH

open MoT.For MoT.Sfc MoT.Lev MoT.Sk26 MoT.Sk27 MoT.Sk28 MoT.S16RB

variable {γ : ℝ}

/-- One set has one clock in the normalization of gaps, whatever the exponent. -/
theorem clock_eq {G : Set ℝ≥0} {ℓ ℓ' : ℝ≥0 → ℝ≥0} {β β' : ℝ} (hβ : β < 1) (hβ' : β' < 1) (h : IsClock G ℓ) (h' : IsClock G ℓ')
    (g : GapClock β G ℓ) (g' : GapClock β' G ℓ') : ℓ = ℓ' := by
  have key : ∀ {ℓ : ℝ≥0 → ℝ≥0}, IsClock G ℓ → (∀ t, ℓ t = 0) → False := fun {ℓ} h h0 => by
    obtain ⟨t, ht⟩ := (h.top.eventually (eventually_ge_atTop 1)).exists
    rw [h0 t] at ht
    exact absurd ht (not_le.2 one_pos)
  rcases lt_trichotomy β β' with h1 | h1 | h1
  · exact (key h' fun t => Pf.S02_B6b.gapClock_zero_of_lt g g' hβ hβ' h1 t).elim
  · subst h1
    exact funext fun t => NNReal.coe_injective (tendsto_nhds_unique (Pf.S02_B6b.GapClock.at g t) (Pf.S02_B6b.GapClock.at g' t))
  · exact (key h fun t => Pf.S02_B6b.gapClock_zero_of_lt g' g hβ' hβ h1 t).elim

theorem thin_of (hγ : γ ∈ Ioo (√2) 2) : 2 < γ ^ 2 := by
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  nlinarith [hγ.1, Real.sqrt_nonneg 2]

section

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour}

/-- A list of the half at the time zero; the lengths of its beads follow all dilations. -/
theorem half_lens (hγ : γ ∈ Ioo (√2) 2) (hC : Coupled γ P h ξ) :
    ∀ᵐ x ∂P, ∃ r, IsHalf γ (h x) (quantumCurve γ (h x) (ξ x)) 0 .right r ∧ Lens γ (halfChain r) := by
  have := hC.prob
  obtain ⟨r, h1, h2⟩ := exists_half hγ hC
  have h3 := ae_lens hγ
  rw [← critWedge_turn hγ] at h3
  have h4 : ∀ᵐ x ∂P, Lens γ (outwards (Sk25.chorded (r x))) := by
    refine S16RA.every_presentation (range_pos hγ) (midW_pos (range_pos hγ)) _ P _ h2 (fun q => Lens γ (outwards q)) ?_
    filter_upwards [ae_of_ae_map measurable_outwards.aemeasurable h3] with q hq q' hq'
    obtain ⟨K⟩ := exists_link (γ := γ) (r := outwards q) (r' := outwards q') (by rw [← chainMap_turn, ← chainMap_turn, hq'])
    exact K.lens hq
  filter_upwards [h1, h4] with x h5 h6 using ⟨r x, h5, h6⟩

/-- **31.B1c at a fixed time**, for every presentation `m` of the chain with chords. -/
theorem ae_crit (hγ : γ ∈ Ioo (√2) 2) {κ : ℝ≥0} (hκ : 0 < κ)
    (hlaw : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (σ : ℝ) (ℓ : ℝ≥0 → Ω → ℝ≥0),
      Sample γ σ P h ξ ℓ → HasLawOn P (fun x => halfPair γ κ (h x) (quantumCurve γ (h x) (ξ x)) (path ℓ x)) (twoForests γ))
    (hC : Coupled γ P h ξ) (a : ℝ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      let z := S31B1.incr (lengthPair γ (h x) η) a
      ∀ (β : ℝ) (ℓ : ℝ≥0 → ℝ≥0), 0 < β → β < 1 → IsClock (ancFree z) ℓ → GapClock β (ancFree z) ℓ →
        ∀ r, IsHalf γ (h x) η a .right r → ∀ m, beads γ m = beads γ (halfChain r) →
          S31B1.CritHalf γ κ (h x) η.η a z ℓ (block γ (h x) η) (emb γ (h x) η) (fun _ => mark γ (h x) η) m := by
  have h0 := range_pos hγ
  have hk := thin_of hγ
  obtain ⟨h', ξ', s, hC', hseen⟩ := S27UB.ae_seen h0 hC a
  obtain ⟨σ, ℓ₀, hS⟩ := exists_clock hγ hC'
  have hl := hlaw P h' ξ' σ ℓ₀ hS
  filter_upwards [hseen, half_lens hγ hC', half_cut hγ hS hκ hl, Zip.HasLawOn.ae hl (MoT.S27GC.n27_G4 hγ), hS.clock, hS.count,
    MoT.S25BRC.n25_Fl2_beads hγ P h' ξ' hC' 0, S22C1.ae_half h0 hC' 0 .right, MoT.S25BRC.n25_Fl2_beads hγ P h ξ hC a, S22C1.ae_half h0 hC a .right,
    Pf.S17_N17_3.quantum_clock γ h0 P h ξ hC, Pf.S17_N17_3.n17_3_area γ h0 P h ξ hC] with
    x ⟨H, hz⟩ ⟨r', hr', hlens⟩ ⟨hgood, hcut⟩ hG4 hcl hgc hB' hH' hB hH hq hq2
  intro η z β ℓ hβ0 hβ1 hℓ hgap r hr m hm
  set η' := quantumCurve γ (h' x) (ξ' x) with hη'
  -- the clock
  have hfut : futPath γ (h' x) η' = z := funext fun u => hz u
  rw [hfut] at hcl hgc
  have hℓe : ℓ = path ℓ₀ x := clock_eq hβ1 (by rw [div_lt_one (by positivity)]; exact hk) hℓ hcl hgap hgc
  subst hℓe
  -- the half at `a`
  obtain ⟨V₁, F₁, o₁, e₁, β₁, hL₁, hP₁⟩ := S25FL7.exists_list hr hB.2.1
  have S₁ : HalfAt γ (h x) η (lengthPair γ (h x) η) a r V₁ F₁ o₁ e₁ β₁ :=
    ⟨hH.2.2 _ _ _ _ hL₁, hP₁, fun n l p hn => (hB.2.2 _ _ _ _ _ _ (hP₁ n l p hn)).2.2.2.2.1⟩
  -- the half at zero, seen from `a`
  obtain ⟨b, α, idx, em, hb, HC⟩ := hcut r' hr'
  obtain ⟨V, F, o, e, β', hL, hP⟩ := S27CA.exists_beads hk hr' hB'.2.1 (fun r V F b hL => (hH'.2.2 r V F b hL).read) hb
  have S : HalfAt γ (h' x) η' (lengthPair γ (h' x) η') 0 r' V F o e β' :=
    ⟨hH'.2.2 _ _ _ _ hL, fun n l p hn => (hP n l p hn).1, fun n l p hn => (hB'.2.2 _ _ _ _ _ _ (hP n l p hn).1).2.2.2.2.1⟩
  obtain ⟨φ, hφ, hW⟩ := MoT.S27GA.n27_G2 HC
  have W := hW (MoT.S27GB.n27_G3 HC hφ)
  obtain ⟨K⟩ := exists_link (γ := γ) (r := halfChain r') (r' := m) (hm.trans (chain_eq hk H S₁ S).symm)
  have W' := welding_move K hlens W
  have huniq : forestsOf γ m = halfForest γ (h' x) η' (slow κ (path ℓ₀ x)) := by
    have h4 := hG4 m _ (by rw [pairOf_half]; exact W')
    rw [pairOf_half] at h4
    exact forestsOf_eq ⟨hgood, _, W'⟩ h4
  have G : Good γ κ (h x) (h' x) η η' (lengthPair γ (h x) η) (lengthPair γ (h' x) η') a (s x) (path ℓ₀ x) r' V F o e β' b α φ m K :=
    { thin := hk
      pos := hκ
      facts := hq2.2.1
      cont := hq.2.1.1
      zero := hq.2.2.2.2.1
      seen := H
      half := S
      path := hz
      fut := fun u => rfl
      curve := fun n hn u => by
        obtain ⟨⟨l, p⟩, hp⟩ := Option.isSome_iff_exists.1 hn
        exact (hP n l p hp).2 u
      good := hgood
      glue := hφ
      weld := W
      lens := hlens
      uniq := huniq }
  exact G.crit

end

end MoT.S31CH
