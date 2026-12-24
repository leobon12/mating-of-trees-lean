import IGBlueprint.Lib.N9_4Redraw
import MoT.Sk28JoinADef
import MoT.S16RBE
import MoT.Sk27Def

/-! # Definitions and lemmas for `Sk27Join` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk27

open MoT.For MoT.Lev MoT.Sfc MoT.Sk26 MoT.Sk28

variable {γ : ℝ}

/-! ## One sample -/

/-- The product law of the two forests. -/
abbrev twoForests (γ : ℝ) : Measure (Forest γ .left × Forest γ .right) := (forestLaw γ .left).prod (forestLaw γ .right)

theorem ae_both {p : ∀ s, Forest γ s → Prop} (hp : ∀ s, ∀ᵐ F ∂forestLaw γ s, p s F) : ∀ᵐ q ∂twoForests γ, p .left q.1 ∧ p .right q.2 :=
  (Measure.quasiMeasurePreserving_fst.ae (hp .left)).and (Measure.quasiMeasurePreserving_snd.ae (hp .right))

theorem pairOf_half (κ : ℝ≥0) (h : PlaneField) (η : Contour) (ℓ : ℝ≥0 → ℝ≥0) :
    pairOf (halfPair γ κ h η ℓ) = halfForest γ h η (slow κ ℓ) := by
  funext s; cases s <;> rfl

/-! ## The wedge with inward chords -/

theorem critWedge_turn (hγ : γ ∈ Ioo (√2) 2) : (critWedge γ).map outwards = critOut γ := by
  rw [← (critOut_eq hγ).2, Measure.map_map measurable_outwards measurable_outwards]
  have : outwards ∘ outwards = id := funext outwards_outwards
  rw [this, Measure.map_id]

theorem beads_outwards {r r' : RawChain (Dec hWin 1)} (h : beads γ r' = beads γ r) : beads γ (outwards r') = beads γ (outwards r) := by
  rw [← chainMap_turn, ← chainMap_turn, h]

/-- 28.J2 for the wedge with inward chords. -/
theorem weld_any (hγ : γ ∈ Ioo (√2) 2) : ∀ᵐ r ∂critWedge γ, ∀ r', beads γ r' = beads γ r →
    ∀ F, IsWelded γ (outwards r') F ↔ IsWelded γ (outwards r) F := by
  have h := S16RB.weld_presentation γ hγ
  rw [← critWedge_turn hγ] at h
  filter_upwards [ae_of_ae_map measurable_outwards.aemeasurable h] with r hr r' h' F
  exact hr _ (beads_outwards h') F

/-- The two forests of a collection with inward chords. -/
def cutPair (γ : ℝ) (r : RawChain (Dec hWin 1)) : Forest γ .left × Forest γ .right :=
  (forestsOf γ (outwards r) .left, forestsOf γ (outwards r) .right)

/-- `r` has exactly one pair of forests, `q`. -/
def Unique27 (γ : ℝ) (r : RawChain (Dec hWin 1)) (q : Forest γ .left × Forest γ .right) : Prop :=
  IsWelded γ (outwards r) (pairOf q) ∧ ∀ F', IsWelded γ (outwards r) F' → F' = pairOf q

theorem Unique27.cutPair_eq {r : RawChain (Dec hWin 1)} {q : Forest γ .left × Forest γ .right} (H : Unique27 γ r q) : cutPair γ r = q := by
  have h := forestsOf_eq H.1 H.2
  exact Prod.ext (congrFun h .left) (congrFun h .right)

/-! ## The numbered results -/

/-- A function of records which is constant on the classes is a function of surfaces. -/
theorem lift_reading {T : Type} [MeasurableSpace T] {f : Rec γ → T} (hf : Measurable f) (h : ∀ R R', SameSurf γ R R' → f R = f R') :
    ∃ g : FSurf γ → T, Measurable g ∧ ∀ R, g (FSurf.mk R) = f R :=
  ⟨Quot.lift f h, fun _ hA => hf hA, fun _ => rfl⟩

end MoT.Sk27
