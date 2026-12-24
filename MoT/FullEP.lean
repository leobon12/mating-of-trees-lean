import MoT.FullEO
import MoT.FullE

/-!
# Every embedding, part P: `item1_16_chain`

Almost every sample is `Fine`; by 28.J1 every random list with the chain law is.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Full

open MoT.For MoT.Sk28 MoT.S28C4

variable {γ ρ₁ ρ₂ : ℝ}

/-- The geometry of the samples. -/
theorem ae_geometry (hγ : γ ∈ Ioo 0 2) (h₁ : crit (dual (γ ^ 2)) ≤ ρ₁) (h₂ : crit (dual (γ ^ 2)) ≤ ρ₂) :
    ∀ᵐ r ∂counterWedge γ ρ₁ ρ₂, (∀ i l h c, r i = some (l, h, c) → WallsAll (c 0)) ∧
      (∃ d : CutData, d.Of γ half midWalls r) ∧ ∀ d : CutData, d.Of γ half midWalls r → between γ r = plainBeads γ d.out := by
  obtain ⟨n, v, f, i, j, Fr⟩ := exists_frame hγ h₁ h₂
  obtain ⟨c1, c2, -⟩ := item1_16 γ ρ₁ ρ₂ hγ h₁ h₂
  have h0 : ∀ᵐ c ∂adjLaw (dual (γ ^ 2)) ρ₁ ρ₂, WallsAll c := by
    filter_upwards [c1, c2] with c a b using ⟨a, b⟩
  filter_upwards [ae_curves hγ h₁ h₂ h0, ae_chain hγ h₁ h₂ Fr] with r a H
  have h := S13C0.pieces_chain (γ := γ) (A := midWalls) S13C0.isOpen_half (V := hWin) Subset.rfl H.labelled fun k l g c e => (H.shapes k l g c e).2
  exact ⟨a, h.1, h.2.2⟩

/-- **Almost every sample is fine.** -/
theorem ae_fine (hγ : γ ∈ Ioo 0 2) (h₁ : crit (dual (γ ^ 2)) ≤ ρ₁) (h₂ : crit (dual (γ ^ 2)) ≤ ρ₂) :
    ∃ g G₁ G₂, Measurable g ∧ Measurable G₁ ∧ Measurable G₂ ∧ ∀ᵐ r ∂counterWedge γ ρ₁ ρ₂, Fine γ g G₁ G₂ r := by
  have hW := midW_sum hγ h₁ h₂
  obtain ⟨-, -, c3, c4, -, c6⟩ := item1_16 γ ρ₁ ρ₂ hγ h₁ h₂
  have hgeo := ae_geometry hγ h₁ h₂
  have hinv : ∀ᵐ r ∂counterWedge γ ρ₁ ρ₂, ∀ r', beads γ r' = beads γ r → parts γ r' = parts γ r ∧ sidesRec γ r' = sidesRec γ r := by
    filter_upwards [hgeo, c3] with r a b r' h
    have := same_parts h a.1 a.2 b.2
    exact ⟨this.1, (same_sides this).2.2⟩
  obtain ⟨G₁, hG₁, g1⟩ := S27UD.borel_on_chains hγ hW (oneCurve (adjLaw (dual (γ ^ 2)) ρ₁ ρ₂)) (V := parts γ) c4.1.measurable_mk c4.1.ae_eq_mk.symm
    (hinv.mono fun r h r' e => (h r' e).1)
  have h7 : ∃ G₂, Measurable G₂ ∧ (√2 < γ → ∀ᵐ r ∂counterWedge γ ρ₁ ρ₂, G₂ (beads γ r) = sidesRec γ r) := by
    by_cases h : √2 < γ
    · obtain ⟨-, -, c7, -⟩ := c6 h
      obtain ⟨G₂, hG₂, g2⟩ := S27UD.borel_on_chains hγ hW (oneCurve (adjLaw (dual (γ ^ 2)) ρ₁ ρ₂)) (V := sidesRec γ) c7.1.measurable_mk
        c7.1.ae_eq_mk.symm (hinv.mono fun r h r' e => (h r' e).2)
      exact ⟨G₂, hG₂, fun _ => g2⟩
    · exact ⟨fun _ => default, measurable_const, fun h' => absurd h' h⟩
  have h8 : ∃ g, Measurable g ∧ (√2 < γ → ∀ᵐ r ∂counterWedge γ ρ₁ ρ₂, g (fullSide γ r .left, fullSide γ r .right) = beads γ r) := by
    by_cases h : √2 < γ
    · obtain ⟨-, -, -, -, g, hg, h9⟩ := c6 h
      exact ⟨g, hg, fun _ => h9⟩
    · exact ⟨fun _ => default, measurable_const, fun h' => absurd h' h⟩
  obtain ⟨G₂, hG₂, g2⟩ := h7
  obtain ⟨g, hg, g3⟩ := h8
  refine ⟨g, G₁, G₂, hg, hG₁, hG₂, ?_⟩
  by_cases h : √2 < γ
  · obtain ⟨d1, d2, -, -⟩ := c6 h
    filter_upwards [hgeo, c3, g1, g2 h, g3 h, d1, d2] with r a b e1 e2 e3 e4 e5
    refine ⟨a.1, b.1, a.2, b.2, e1, fun _ => e2, fun _ => e4, fun _ s d e hd he => ?_, fun _ => e3⟩
    have hx := fun t => (b.2 t).1
    let D : Side → CutData := fun t => if t = s then d else (hx t).choose
    have hD : ∀ t, (D t).Of γ half (extWalls t) r := fun t => by
      by_cases ht : t = s
      · subst ht; simp only [D, ite_eq_left rfl]; exact hd
      · simp only [D, ite_eq_right ht]; exact (hx t).choose_spec
    have := e5 D e hD he s
    simpa only [D, ite_eq_left rfl] using this
  · filter_upwards [hgeo, c3, g1] with r a b e1
    exact ⟨a.1, b.1, a.2, b.2, e1, fun h' => absurd h' h, fun h' => absurd h' h, fun h' => absurd h' h, fun h' => absurd h' h⟩

/-- **Item 1.16 for every random list whose chain of decorated surfaces has the right law**, on any probability space. -/
theorem item1_16_chain (γ ρ₁ ρ₂ : ℝ) (hγ : γ ∈ Ioo 0 2) (h₁ : crit (dual (γ ^ 2)) ≤ ρ₁) (h₂ : crit (dual (γ ^ 2)) ≤ ρ₂) :
    CounterWedgeChain γ ρ₁ ρ₂ := by
  obtain ⟨g, G₁, G₂, hg, hG₁, hG₂, hF⟩ := ae_fine hγ h₁ h₂
  obtain ⟨-, -, -, c4, -, c6⟩ := item1_16 γ ρ₁ ρ₂ hγ h₁ h₂
  refine ⟨g, hg, fun P _ m hm => ?_⟩
  have h := S16RA.every_presentation hγ (midW_sum hγ h₁ h₂) (oneCurve (adjLaw (dual (γ ^ 2)) ρ₁ ρ₂)) P m hm (Fine γ g G₁ G₂)
    (hF.mono fun r F r' e => F.any e)
  exact ⟨h.mono fun _ F => F.walls, h.mono fun _ F => ⟨F.mid, F.ext⟩,
    law_of_chain hm hG₁ (hF.mono fun _ F => F.read₁) (h.mono fun _ F => F.read₁) c4,
    fun hr => h.mono fun _ F => F.welded hr, fun hr => h.mono fun _ F d e hd he s => F.matched hr s (d s) e (hd s) he,
    fun hr => law_of_chain hm hG₂ (hF.mono fun _ F => F.read₂ hr) (h.mono fun _ F => F.read₂ hr) (c6 hr).2.2.1,
    fun hr => h.mono fun _ F => F.back hr⟩

end MoT.Full
