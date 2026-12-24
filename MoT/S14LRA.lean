import MoT.S27WFDef
import MoT.S27OCK
import MoT.S27ODJ
import MoT.S27ODKDef

/-!
# DMS 1.14, "left and right decorations are distinguishable", part A: the side is read from the surface

`other_side`: almost every forested wedge with the forest on one side is, as a space, different from every well-formed forested wedge with the forest on
the other side. `exists_set`: one Borel set of surfaces contains almost every wedge with a forest of side `left` and no surface with a forest of side
`right` only. Both follow from `S27OD.transfer`: an isomorphism of glued surfaces keeps the side of every disk (`S27OC.Mt.side`), because the conformal maps of
the beads are dilations, so they keep the two banks apart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S14LR

open MoT.For MoT.Lev MoT.S27OC MoT.S27OD MoT.S29N3B

variable {γ W : ℝ} {s : Side}

theorem opp_ne (s : Side) : s.opp ≠ s := by cases s <;> simp [Side.opp]

theorem only_ne {s t : Side} (h : t ≠ s) (G : Forest γ s) : only s G t = none := by simp [only, noForest, Function.update_of_ne h]

/-- Almost every forested wedge is a typical record. -/
theorem ae_typ (hγ : γ ∈ Ioo (√2) 2) (hW : 0 < W) (s : Side) :
    ∀ᵐ q ∂(wedge γ W).prod (forestLaw γ s), Wf (q.1, only s q.2) ∧ Typ (q.1, only s q.2) := by
  filter_upwards [ae_rooted hγ hW s] with q ⟨r, b1, b2, b3⟩
  exact ⟨wf_only ⟨b3.reg, b3.dense⟩ (.inr ⟨r, b1, b2⟩), r, b1, b2,
    of_only (p := fun t G => ∀ v ∈ jumps G.path, ∃ i, Inside γ r t.opp i (lineCoord G.path v)) b3.root⟩

/-- **The space tells the side.** -/
theorem other_side (hγ : γ ∈ Ioo (√2) 2) (hW : 0 < W) (s : Side) :
    ∀ᵐ q ∂(wedge γ W).prod (forestLaw γ s), ∀ (c : Chain (Bead γ)) (G : Forest γ s.opp), WellFormed (c, only s.opp G) →
      ¬ SameRec γ (q.1, only s q.2) (c, only s.opp G) := by
  filter_upwards [ae_typ hγ hW s] with q ⟨h1, h2⟩ c G h3 h4
  have h5 := (transfer h4 h1 (S27WF.wf_iff.1 h3) h2).2.2.1 s
  have h6 : (only s.opp G s).isSome := h5.1 (by show (only s q.2 s).isSome; rw [only_self]; rfl)
  rw [only_ne (opp_ne s).symm] at h6
  exact absurd h6 (by simp)

/-- A Borel set of surfaces with a forest of side `left` only. -/
theorem exists_set (hγ : γ ∈ Ioo (√2) 2) (hW : 0 < W) : ∃ A : Set (FSurf γ), MeasurableSet A ∧
    (∀ᵐ q ∂(wedge γ W).prod (forestLaw γ .left), forested q ∈ A) ∧ ∀ q : Chain (Bead γ) × Forest γ .right, forested q ∉ A := by
  have hγ' : γ ∈ Ioo (0 : ℝ) 2 := ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩
  obtain ⟨Φ, hΦ, hΦ'⟩ := exists_section hγ' hW
  -- the good chains, up to a null set a Borel set (as in `S27OD.n27_O2b`)
  have hgood : ∀ᵐ x ∂wedge γ W, plainBeads γ (Φ x) = x ∧ Good γ (Φ x) := by
    filter_upwards [Measure.ae_ae_of_ae_prod (ae_rooted hγ hW .left), hΦ'] with x a b
    obtain ⟨G, r, c, d, -⟩ := a.exists
    exact ⟨b, d.same (c.trans b.symm)⟩
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hgood)
  have hA1 : ∀ x ∈ Nᶜ, plainBeads γ (Φ x) = x ∧ Good γ (Φ x) := fun x hx => by_contra fun h => hx (hN h)
  have hA2 : ∀ᵐ x ∂wedge γ W, x ∈ Nᶜ := measure_eq_zero_iff_ae_notMem.1 hN0
  let S : Set (Rec γ) := (Mark Nᶜ Φ ∩ {R | (R.2 .left).isSome}) \ {R | (R.2 .right).isSome}
  have hS : MeasurableSet S := ((measurable_mark hNm.compl hΦ).inter (measurable_here _)).diff (measurable_here _)
  have one : ∀ {R R' : Rec γ}, Wf R → Wf R' → SameRec γ R R' → R ∈ S → R' ∈ S := by
    rintro R R' h h' hs ⟨⟨h1, h2⟩, h3⟩
    obtain ⟨a, b⟩ := (mark_iff hA1 h).1 h1
    obtain ⟨c1, c2, c3, -⟩ := transfer hs h h' b
    exact ⟨⟨(mark_iff hA1 h').2 ⟨c2 ▸ a, c1⟩, (c3 _).1 h2⟩, fun h4 => h3 ((c3 _).2 h4)⟩
  have inv : ∀ R R', SameSurf γ R R' → (R ∈ S) = (R' ∈ S) := fun R R' h =>
    propext ⟨one (S27WF.wf_iff.1 h.1) (S27WF.wf_iff.1 h.2.1) h.2.2, one (S27WF.wf_iff.1 h.2.1) (S27WF.wf_iff.1 h.1) h.2.2.symm⟩
  refine ⟨{x | Quot.lift (· ∈ S) inv x}, hS, ?_, fun q hq => ?_⟩
  · filter_upwards [ae_typ hγ hW .left, Measure.quasiMeasurePreserving_fst.ae hA2] with q h1 h2
    refine ⟨⟨(mark_iff hA1 h1.1).2 ⟨h2, h1.2⟩, ?_⟩, fun h3 => ?_⟩
    · show (only .left q.2 .left).isSome; rw [only_self]; rfl
    · have h3 : (only .left q.2 .right).isSome := h3
      rw [only_ne (by simp)] at h3; exact absurd h3 (by simp)
  · have h3 : (only .right q.2 .left).isSome := hq.1.2
    rw [only_ne (by simp)] at h3; exact absurd h3 (by simp)

end MoT.S14LR
