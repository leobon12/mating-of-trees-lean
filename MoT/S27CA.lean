import MoT.S27CAB
import MoT.S27CAC
import MoT.S25FL10

/-!
# Piece 27.C1: the curve of the half in the closed chain

Text `40-forest` 655-686, 740-757.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S27CA

open MoT.For MoT.Lev MoT.Sfc MoT.Sk26 MoT.Sk27 MoT.S22C1

/-- Every lift of the curve to the closed chain is made of timed curves of the beads: the components named in `Lift` are those of the list. -/
theorem exists_beads {γ : ℝ} {h : PlaneField} {η : Contour} {r : RawChain (Dec hWin 1)} {b : ℝ≥0 → Pos} (hk : 2 < γ ^ 2)
    (hr : IsHalf γ h η 0 .right r)
    (hB : ∀ D p, IsComp (Sk25.openHalf η 0) D → Sfc.IsBlock γ h (outward η 0 .right) D p → ∃ F o e β, Sk25.BeadPath γ h η 0 D p F o e β)
    (hread : ∀ r V F b, SkB.HalfLift γ h η 0 .right r V F b → SkB.HalfRead γ h η 0 .right r V b) (hb : Lift γ h η r b) :
    ∃ (V : ℕ → Region) (F : ℕ → SphereMap) (o e : ℕ → ℝ≥0) (β : ℕ → ℝ → Sph),
      SkB.HalfLift γ h η 0 .right r V (fun n => F n ∘ exchange) (fun n => exchange ∘ β n) ∧
        ∀ n l p, r n = some (l, p) → Sk25.BeadPath γ h η 0 (V n) p (F n) (o n) (e n) (β n) ∧
          ∀ u : ℝ≥0, (b u).2.1 n = exchange (β n u) := by
  obtain ⟨V, F', o', e', β', hL, -⟩ := S25FL7.exists_list hr hB
  have hR := hread _ _ _ _ hL
  have HI := read_ivl hR hk
  have key : ∀ n, ∃ (F : SphereMap) (o e : ℝ≥0) (β : ℝ → Sph), ∀ l p, r n = some (l, p) →
      Sk25.BeadPath γ h η 0 (V n) p F o e β ∧ ∀ u : ℝ≥0, (b u).2.1 n = exchange (β u) := by
    intro n
    rcases hn : r n with _ | ⟨l, p⟩
    · exact ⟨id, 0, 0, fun _ => pole, fun l p h => by simp at h⟩
    obtain ⟨D, F, o, e, β, hl, hD, hu⟩ := hb.bead n l p hn
    have hno : n ∈ occ r := by simp [occ, hn]
    obtain ⟨m, ⟨hm, hmD⟩, -⟩ := hL.all D hD.bead.comp
    obtain ⟨⟨l', p'⟩, hm'⟩ := Option.isSome_iff_exists.1 hm
    have h1 : lab r n = l := by simp [lab, hn]
    have h2 : lab r m = l' := by simp [lab, hm']
    have h3 : lab r m = lab r n := by rw [h1, h2, (hL.entry m l' p' hm').1, hmD, ← hl]
    obtain rfl : m = n := by
      by_contra hmn
      rcases HI.disj m hm n hno hmn with h4 | h4
      · exact absurd ((read_order hR hk hm hno).2 h4) (by rw [h3]; exact lt_irrefl _)
      · exact absurd ((read_order hR hk hno hm).2 h4) (by rw [h3]; exact lt_irrefl _)
    refine ⟨F, o, e, β, fun l₁ p₁ h₁ => ?_⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (Option.some.inj h₁)
    exact ⟨hmD ▸ hD, hu⟩
  choose F o e β H using key
  exact ⟨V, F, o, e, β, ⟨fun n l p hn => ⟨(hL.entry n l p hn).1, (H n l p hn).1.bead⟩, hL.all⟩, H⟩

/-- **27.C1**: almost surely the curve of the future half lifts to the closed chain, and for every clock of the ancestor-free set every lift is a
`Trace`: continuous, proper, onto, with the fibres, the banks and the chords. -/
theorem n27_C1 : ∀ {γ : ℝ} (hγ : γ ∈ Ioo (√2) 2) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ),
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      let z := futPath γ (h x) η
      ∀ r, IsHalf γ (h x) η 0 .right r → (∃ b, Lift γ (h x) η r b) ∧
        ∀ b, Lift γ (h x) η r b → ∀ ℓ, IsClock (ancFree z) ℓ → Trace γ (halfChain r) z ℓ b := by
  intro γ hγ Ω _ P h ξ hC
  have hγ' : γ ∈ Ioo (0 : ℝ) 2 := ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩
  have hk : 2 < γ ^ 2 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith [hγ.1, Real.sqrt_nonneg 2]
  obtain ⟨σ, ρ, -, -, h19⟩ := MoT.SkB.thm19_3 γ hγ'
  obtain ⟨M, hH3⟩ := MoT.S21BT.n21_H3 γ hγ'
  obtain ⟨hZ, hpair, -⟩ := h19 P h ξ hC
  filter_upwards [MoT.S25BRC.n25_Fl2_beads hγ P h ξ hC 0, S25FL10.n25_Fl10 hγ P h ξ hC 0, MoT.S19BRA.n19_3_read γ hγ' P h ξ hC 0 .right,
    MoT.S21BR.n21_H1 γ hγ' P h ξ hC 0 .right, MoT.S21BR.n21_H2 γ hγ' P h ξ hC 0 .right, MoT.S21BR.n21_H2_onto γ hγ' P h ξ hC 0 .right,
    hH3 P h ξ hC 0 .right, hpair, hZ.zero] with x hF2 hF10 hread hH1 hH2 hH2o hH3 hcont hZ0
  intro η z r hr
  set Z := lengthPair γ (h x) η with hZdef
  have hz : ∀ t : ℝ≥0, z t = Z t := fun t => rfl
  have hincr : Sk25.incrZ Z 0 = z := funext fun t => by
    show Z (0 + t) - Z 0 = Z t
    rw [show Z 0 = 0 from hZ0, zero_add, sub_zero]
  refine ⟨?_, fun b hb ℓ hℓ => ?_⟩
  · -- a lift, bead by bead
    obtain ⟨V, F, o, e, β, hL, hP⟩ := S25FL7.exists_list hr hF2.2.1
    refine ⟨fun u => (0, fun n => if (r n).isSome then exchange (β n u) else pt 0, fun _ _ => pole), fun u => ⟨rfl, rfl⟩, fun n hn u => ?_,
      fun n l p hn => ⟨V n, F n, o n, e n, β n, (hL.entry n l p hn).1, hP n l p hn, fun u => ?_⟩⟩
    · exact ite_eq_right (by simp [hn])
    · exact ite_eq_left (by simp [hn])
  obtain ⟨V, F, o, e, β, hL, hP⟩ := exists_beads hk hr hF2.2.1 hread hb
  have S : Sit γ (h x) η Z r V F o e β b :=
    { thin := hk
      half := ⟨hL, hread _ _ _ _ hL, hH2 _ _ _ _ hL, hH2o _ _ _ _ hL, hH1 _ _ _ _ hL⟩
      path := fun n l p hn => (hP n l p hn).1
      base := hb.base
      none := fun n hn => hb.none n (Option.not_isSome_iff_eq_none.1 hn)
      coord := fun n hn => by
        obtain ⟨⟨l, p⟩, hp⟩ := Option.isSome_iff_exists.1 hn
        exact (hP n l p hp).2 }
  have h0 : (0 : ℝ≥0) ∈ ancFree z := Pf.S02_C4.zero_mem_ancFree
  refine ⟨?_, S.cont, ?_, ?_, ?_, ?_, ?_⟩
  · rw [forget_halfChain]; exact S.maps
  · rw [forget_halfChain]; exact fun K hK hc => S.proper hK hc
  · rw [forget_halfChain]; exact fun w hw => S.onto hw
  · exact S.links hz ⟨Z, hcont.1⟩ rfl fun u hu v hv hs => (hH3 ⟨Z, hcont.1⟩ rfl _ _ _ _ hL u hu v hv).1.1 hs
  · rw [forget_halfChain]; exact fun j u y _ h1 h2 => S.bank hz hZ0 j u y h1 h2
  · intro n l g c hn
    obtain ⟨⟨l', p⟩, hp⟩ : ∃ q, r n = some q := by
      rcases hrn : r n with _ | q
      · simp [halfChain, outwards, Sk25.chorded, RawChain.map, hrn] at hn
      · exact ⟨q, rfl⟩
    have hc : c 0 = ((Sk25.inChord p).map exchange).rev := by
      simp only [halfChain, outwards, Sk25.chorded, RawChain.map, hp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hn
      rw [← hn.2.2]
    have H := (hP n l' p hp).1
    obtain ⟨hoA, heA, θ, k1, k2, k3, k4, k5, k6⟩ := hF10 _ _ _ _ _ _ H
    rw [hincr] at hoA heA k5 k6
    obtain ⟨g1, g2, -⟩ := hF2.2.2 _ _ _ _ _ _ H
    rw [hc]
    exact S.chord hℓ h0 (by simp [occ, hp]) (by rw [Curve.start] at g1 ⊢; rw [g1, g2]; exact pt_zero_ne_pole) hoA heA k1 k2 k3 k4 k5 k6

end MoT.S27CA
