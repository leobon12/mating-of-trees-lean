import MoT.Pf.S23_3

/-!
# Items 1.9 and 1.11

`item1_9` from `Pf.S17_N17_3.quantum_clock` (the clock), `thm17_1` (the shift), `prop19_1` (the halves) and `item1_10` (the Brownian lengths); the two
wedges are the halves of `prop19_1` with their curves forgotten. `item1_11` is the first clause of `thm23_3`. All five statements used are
unproved in their own files.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.Pf.SfcItem9

open MoT MoT.Sfc

/-! ### Forgetting the curve of a bead -/

/-- The bead without its curve. -/
def bare (γ : ℝ) : DBead γ 1 → Bead γ :=
  Quot.lift (fun p => Bead.of γ p.1) fun p q h => by
    obtain ⟨a, ha, rfl⟩ := h
    exact Quot.sound ⟨a, ha, Prod.ext rfl (funext fun i => i.elim0)⟩

theorem measurable_bare (γ : ℝ) : Measurable (bare γ) := by
  intro s hs
  exact (Bead.measurable_of γ).comp measurable_fst hs

theorem same_map {X Y : Type} (f : X → Y) {r s : RawChain X} (h : SameChain r s) : SameChain (r.map f) (s.map f) := by
  obtain ⟨e, h1, h2⟩ := h
  have hs : ∀ (t : RawChain X) n, (t.map f n).isSome = (t n).isSome := fun t n => by simp [RawChain.map]
  have get : ∀ (t : RawChain X) n (h : (t.map f n).isSome),
      (t.map f n).get h = (((t n).get ((hs t n) ▸ h)).1, f ((t n).get ((hs t n) ▸ h)).2) := by
    intro t n h
    simp [RawChain.map]
  refine ⟨(Equiv.subtypeEquivRight fun n => by rw [hs]).trans (e.trans (Equiv.subtypeEquivRight fun n => by rw [hs])),
    fun n => ?_, fun n m => ?_⟩
  · rw [get, get]
    exact congrArg f (h1 ⟨n.1, (hs r n.1) ▸ n.2⟩)
  · rw [get, get, get, get]
    exact h2 ⟨n.1, (hs r n.1) ▸ n.2⟩ ⟨m.1, (hs r m.1) ▸ m.2⟩

/-- The chain of beads without their curves. -/
def bareChain (γ : ℝ) : Chain (DBead γ 1) → Chain (Bead γ) :=
  Quot.lift (fun r => Chain.mk (RawChain.map (bare γ) r)) fun _ _ h => Quotient.sound (same_map (bare γ) h)

theorem measurable_bareChain (γ : ℝ) : Measurable (bareChain γ) := by
  intro s hs
  refine measurableSet_quotient.2 ?_
  exact (Chain.measurable_mk.comp (RawChain.measurable_map (measurable_bare γ))) hs

theorem bareChain_beads (γ : ℝ) (r : RawChain (Dec hWin 1)) : bareChain γ (beads γ r) = plainBeads γ (forget r) := by
  show Chain.mk (RawChain.map (bare γ) (r.map (DBead.mk γ))) = Chain.mk ((forget r).map (Bead.of γ))
  congr 1
  funext n
  simp only [RawChain.map, forget, Option.map_map]
  rfl

/-! ### The two items -/

/-- **Item 1.11.** -/
theorem item1_11 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    ∃ G : (ℝ → ℝ × ℝ) → PlaneField × Contour, Measurable G ∧
      ∀ᵐ x ∂P, ∃ θ : ℝ, (h x, η x) = similar γ (cis θ) (G (lengthPair γ (h x) (η x))) :=
  (MoT.Pf.S23_3.thm23_3 γ hγ P h ξ hC).1

end MoT.Pf.SfcItem9
