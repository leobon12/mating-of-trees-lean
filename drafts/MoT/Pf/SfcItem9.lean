import MoT.SfcItems
import MoT.ZipItems
import MoT.Pf.S17_N17_3
import MoT.Pf.S19_mainA
import MoT.Pf.S17_main

/-!
# Items 1.9 and 1.11

`item1_9` from `quantum_clock` (the clock), `thm17_1` (the shift), `prop19_1` (the halves) and `item1_10` (the Brownian lengths); the two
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

/-- The half without its curves has the law of the wedge. -/
theorem map_halfLaw (γ : ℝ) : (halfLaw γ).map (bareChain γ) = wedge γ (2 - γ ^ 2 / 2) := by
  have hbeads : Measurable (beads γ : RawChain (Dec hWin 1) → Chain (DBead γ 1)) :=
    Chain.measurable_mk.comp (RawChain.measurable_map (DBead.measurable_mk γ 1))
  have hattach : Measurable (attach : RawChain HField × (ℕ → Fin 1 → Curve) → RawChain (Dec hWin 1)) := MoT.Zip.measurable_attach
  unfold halfLaw rawDecorated wedge
  rw [Measure.map_map (measurable_bareChain γ) hbeads, Measure.map_map ((measurable_bareChain γ).comp hbeads) hattach]
  have e : (bareChain γ ∘ beads γ) ∘ (attach : RawChain HField × (ℕ → Fin 1 → Curve) → RawChain (Dec hWin 1)) =
      plainBeads γ ∘ Prod.fst := by
    funext p
    show bareChain γ (beads γ (attach p)) = plainBeads γ p.1
    rw [bareChain_beads]
    congr 1
    funext i
    simp only [forget, RawChain.map, attach, Option.map_map]
    cases p.1 i <;> rfl
  rw [e, ← Measure.map_map (measurable_plainBeads γ) measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]

/-! ### The two items -/

/-- **Item 1.9.** -/
theorem item1_9 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    (kappa' γ ∈ Ioc 4 8 → BrownianLengths γ) ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
      let η := fun x => quantumCurve γ (h x) (ξ x)
      (∀ᵐ x ∂P, MeasureTime (planeArea γ (h x)) (η x) ∧ (η x).η 0 = 0) ∧
      (∀ t : ℝ, let X := fun x => onSphere₁ γ (h x) (η x)
        let Y := fun x => onSphere₁ γ (rerootField γ (h x) (η x) t) (reroot (η x) t)
        AEMeasurable X P ∧ AEMeasurable Y P ∧ P.map X = P.map Y) ∧
      ∃ r : Side → Ω → RawChain (Dec hWin 1), (∀ e, AEMeasurable (r e) P) ∧
        (∀ᵐ x ∂P, ∀ e, IsHalf γ (h x) (η x) 0 e (r e x)) ∧
        P.map (fun x => (plainBeads γ (forget (r .left x)), plainBeads γ (forget (r .right x)))) =
          (wedge γ (2 - γ ^ 2 / 2)).prod (wedge γ (2 - γ ^ 2 / 2)) ∧
        P.map (fun x => (beads γ (r .left x), beads γ (r .right x))) = (halfLaw γ).prod (halfLaw γ) := by
  refine ⟨fun _ => item1_10 γ hγ, ?_⟩
  intro Ω _ P h ξ hC η
  refine ⟨?_, fun t => MoT.Pf.S17_main.thm17_1 γ hγ P h ξ hC t, ?_⟩
  · filter_upwards [MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC] with x hx
    exact ⟨hx.1, hx.2.2.2.2.1⟩
  obtain ⟨r, hr, hhalf, hlaw⟩ := MoT.Pf.S19_mainA.prop19_1 γ hγ P h ξ hC 0
  refine ⟨r, hr, hhalf, ?_, hlaw⟩
  have hbeads : Measurable (beads γ : RawChain (Dec hWin 1) → Chain (DBead γ 1)) :=
    Chain.measurable_mk.comp (RawChain.measurable_map (DBead.measurable_mk γ 1))
  have hpair : AEMeasurable (fun x => (beads γ (r .left x), beads γ (r .right x))) P :=
    (hbeads.comp_aemeasurable (hr .left)).prodMk (hbeads.comp_aemeasurable (hr .right))
  have hB := measurable_bareChain γ
  have e : (fun x => (plainBeads γ (forget (r .left x)), plainBeads γ (forget (r .right x)))) =
      Prod.map (bareChain γ) (bareChain γ) ∘ fun x => (beads γ (r .left x), beads γ (r .right x)) := by
    funext x
    simp only [Function.comp_apply, Prod.map_apply, bareChain_beads]
  have : IsProbabilityMeasure (halfLaw γ) := by
    unfold halfLaw
    exact (Measure.isProbabilityMeasure_map_iff hbeads.aemeasurable).2 inferInstance
  rw [e, ← AEMeasurable.map_map_of_aemeasurable (hB.prodMap hB).aemeasurable hpair, hlaw,
    ← Measure.map_prod_map _ _ hB hB, map_halfLaw]

/-- **Item 1.11.** -/
theorem item1_11 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    ∃ G : (ℝ → ℝ × ℝ) → PlaneField × Contour, Measurable G ∧
      ∀ᵐ x ∂P, ∃ θ : ℝ, (h x, η x) = similar γ (cis θ) (G (lengthPair γ (h x) (η x))) :=
  (thm23_3 γ hγ P h ξ hC).1

end MoT.Pf.SfcItem9
