import IGBlueprint.Lib.N9_4Redraw
import IGBlueprint.S48Reverse
import IGBlueprint.S51Boundary
import IGBlueprint.S60Lap
import MoT.FullEN
import MoT.FullEM
import MoT.ZipItemsDef

/-!
# Every embedding, part O: item 1.16 in every presentation

`Fine γ g G₁ G₂ r`: all clauses of 1.16 for one list `r`, and the three surfaces and the two full sides are read from its chain by `G₁`, `G₂`.
`Fine.any`: `Fine` does not depend on the presentation. `item1_16_chain`: 1.16 for every random list whose chain has the law of the decorated wedge.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Full

open MoT.For MoT.S16RB MoT.S13R1

variable {γ ρ₁ ρ₂ : ℝ}

/-- The three surfaces. -/
def parts (γ : ℝ) (r : RawChain (Dec hWin 1)) : Chain (Bead γ) × Chain (Bead γ) × Chain (Bead γ) :=
  (exterior γ .left r, between γ r, exterior γ .right r)

/-- The records of the two full sides. -/
def sidesRec (γ : ℝ) (r : RawChain (Dec hWin 1)) : (Chain (Bead γ) × Forest γ .left) × (Chain (Bead γ) × Forest γ .right) :=
  ((exterior γ .left r, sideForests γ r .left), (exterior γ .right r, sideForests γ r .right))

/-- All clauses of 1.16 for one list. -/
structure Fine (γ : ℝ) (g : FSurf γ × FSurf γ → Chain (DBead γ 1)) (G₁ : Chain (DBead γ 1) → Chain (Bead γ) × Chain (Bead γ) × Chain (Bead γ))
    (G₂ : Chain (DBead γ 1) → (Chain (Bead γ) × Forest γ .left) × (Chain (Bead γ) × Forest γ .right)) (r : RawChain (Dec hWin 1)) : Prop where
  walls : ∀ i l h c, r i = some (l, h, c) → WallsAll (c 0)
  mid : ∃ m, IsMiddle γ half midWalls r m
  betw : (∃ d : CutData, d.Of γ half midWalls r) ∧ ∀ d : CutData, d.Of γ half midWalls r → between γ r = plainBeads γ d.out
  ext : ∀ s, (∃ d : CutData, d.Of γ half (extWalls s) r) ∧ ∀ d : CutData, d.Of γ half (extWalls s) r → exterior γ s r = plainBeads γ d.out
  read₁ : G₁ (beads γ r) = parts γ r
  read₂ : √2 < γ → G₂ (beads γ r) = sidesRec γ r
  welded : √2 < γ → IsWelded γ (middle γ half midWalls r) (sideForests γ r)
  matched : √2 < γ → ∀ s, ∀ d e : CutData, d.Of γ half (extWalls s) r → e.Of γ half midWalls r → Matched γ d s.opp e s
  back : √2 < γ → g (fullSide γ r .left, fullSide γ r .right) = beads γ r

/-- What does not depend on the presentation. -/
theorem same_parts {r r' : RawChain (Dec hWin 1)} (h : beads γ r' = beads γ r) (hw : ∀ i l h c, r i = some (l, h, c) → WallsAll (c 0))
    (hb : (∃ d : CutData, d.Of γ half midWalls r) ∧ ∀ d : CutData, d.Of γ half midWalls r → between γ r = plainBeads γ d.out)
    (he : ∀ s, (∃ d : CutData, d.Of γ half (extWalls s) r) ∧ ∀ d : CutData, d.Of γ half (extWalls s) r → exterior γ s r = plainBeads γ d.out) :
    parts γ r' = parts γ r ∧ middle γ half midWalls r' = middle γ half midWalls r := by
  obtain ⟨T, tL, tR⟩ := two_of_beads h
  have hw' := curves_back (fun c b hb hc => wallsAll_dl hb hc) T.L tL hw
  have wd : Walled r := fun i l h c e s => ((hw i l h c e).1 s).exists
  have wd' : Walled r' := fun i l h c e s => ((hw' i l h c e).1 s).exists
  have k1 := (T.cut (cv_mid T.L tL wd) (cv_mid T.R tR wd') hb).1
  have k2 := fun s => (T.cut (cv_ext T.L tL wd s) (cv_ext T.R tR wd' s) (he s)).1
  refine ⟨?_, T.middle (cv_mid T.L tL wd) (cv_mid T.R tR wd')⟩
  show (cut γ half (extWalls .left) r', cut γ half midWalls r', cut γ half (extWalls .right) r') = _
  rw [k1, k2, k2]; rfl

theorem same_sides {r r' : RawChain (Dec hWin 1)} (h : parts γ r' = parts γ r ∧ middle γ half midWalls r' = middle γ half midWalls r) :
    sideForests γ r' = sideForests γ r ∧ (∀ s, exterior γ s r' = exterior γ s r) ∧ sidesRec γ r' = sidesRec γ r := by
  have e1 : sideForests γ r' = sideForests γ r := by unfold sideForests; rw [h.2]
  have e2 : ∀ s, exterior γ s r' = exterior γ s r := fun s => by
    cases s
    · exact congrArg Prod.fst h.1
    · exact congrArg (fun x => x.2.2) h.1
  exact ⟨e1, e2, by unfold sidesRec; rw [e1, e2, e2]⟩

variable {g : FSurf γ × FSurf γ → Chain (DBead γ 1)} {G₁ : Chain (DBead γ 1) → Chain (Bead γ) × Chain (Bead γ) × Chain (Bead γ)}
  {G₂ : Chain (DBead γ 1) → (Chain (Bead γ) × Forest γ .left) × (Chain (Bead γ) × Forest γ .right)}

/-- **All clauses hold in every presentation.** -/
theorem Fine.any {r r' : RawChain (Dec hWin 1)} (F : Fine γ g G₁ G₂ r) (h : beads γ r' = beads γ r) : Fine γ g G₁ G₂ r' := by
  have hp := same_parts h F.walls F.betw F.ext
  obtain ⟨e1, e2, e3⟩ := same_sides hp
  obtain ⟨T, tL, tR⟩ := two_of_beads h
  have hw' := curves_back (fun c b hb hc => wallsAll_dl hb hc) T.L tL F.walls
  have wd : Walled r := fun i l h c e s => ((F.walls i l h c e).1 s).exists
  have wd' : Walled r' := fun i l h c e s => ((hw' i l h c e).1 s).exists
  have m1 := cv_mid T.L tL wd
  have m2 := cv_mid T.R tR wd'
  refine ⟨hw', ?_, (T.cut m1 m2 F.betw).2, fun s => (T.cut (cv_ext T.L tL wd s) (cv_ext T.R tR wd' s) (F.ext s)).2, ?_, fun hγ => ?_, fun hγ => ?_,
    fun hγ s d e hd he => ?_, fun hγ => ?_⟩
  · rw [T.isMiddle m1 m2]; exact F.mid
  · rw [h, hp.1]; exact F.read₁
  · rw [h, e3]; exact F.read₂ hγ
  · rw [hp.2, e1]; exact F.welded hγ
  · refine T.matched T rfl (cv_ext T.R tR wd' s) m2 (fun j _ => ?_) (F.matched hγ s) d e hd he
    show (if s.opp = s then _ else wall _ s) = wall _ s
    rw [ite_eq_right (by cases s <;> simp [Side.opp])]
  · have : ∀ s, fullSide γ r' s = fullSide γ r s := fun s => by unfold fullSide; rw [e1, e2]
    rw [this, this, h]; exact F.back hγ

/-- A record which is read from the chain has the same law in every presentation. -/
theorem law_of_chain {n : ℕ} {Ω T : Type} [MeasurableSpace Ω] [MeasurableSpace T] {P : Measure Ω} {μ : Measure (RawChain (Dec hWin n))} {ν : Measure T}
    {m : Ω → RawChain (Dec hWin n)} (hm : HasLawOn P (fun ω => beads γ (m ω)) (μ.map (beads γ))) {G : Chain (DBead γ n) → T} (hG : Measurable G)
    {F : RawChain (Dec hWin n) → T} (h1 : ∀ᵐ r ∂μ, G (beads γ r) = F r) (h2 : ∀ᵐ ω ∂P, G (beads γ (m ω)) = F (m ω)) (hl : HasLawOn μ F ν) :
    HasLawOn P (fun ω => F (m ω)) ν := by
  have h3 := Zip.HasLawOn.trans' hm (g := G) (ν := ν) ⟨hG.aemeasurable, by
    rw [Measure.map_map hG (measurable_beads γ n), ← hl.2]; exact Measure.map_congr h1⟩
  exact ⟨h3.1.congr h2, by rw [← Measure.map_congr h2]; exact h3.2⟩

end MoT.Full
