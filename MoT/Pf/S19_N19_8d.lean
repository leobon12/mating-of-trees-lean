import MoT.Pf.S19_N19_8b
import MoT.SkBJoinDef

/-!
# Node 19.N19.8, the clause (N)

`n19_8_banks_of`: every interval of each ray of a chord chart of a block of a half at time `0` has a point with one
preimage which is not a limit of the rest of the half. Premises from 19.N19.1: `BlocksArePieces` and `PiecesApart`. The
facts on the two root walks are those of 18.1 at the time `0`, and the two halves are the closures of their interiors by
17.N17.3.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S19_N19_8

open MoT MoT.Sfc MoT.Pf.S19_N1

variable {Ω : Type} [MeasurableSpace Ω]

/-- 19.N19.1: every component of a half is the set of a piece of the plane cut along the two root walks. -/
def PiecesOfBlocks (γ : ℝ) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) : Prop :=
  ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
    ∀ (e : Side) (V : Region), IsComp (onSphere (win (halfImage η 0 e))) V →
      ∃ p : Piece, IsPiece planeRegion (fun s => walk (γ ^ 2) η 0 (e.select s.opp s)) p ∧ p.U = V

/-- 19.N19.1: the pieces of different components of a half run along disjoint intervals of each root walk. -/
def PiecesApart (γ : ℝ) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) : Prop :=
  ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
    ∀ e : Side, Apart (fun s => walk (γ ^ 2) η 0 (e.select s.opp s)) (onSphere (win (halfImage η 0 e)))

/-- The walks at the time `0` are good. -/
lemma ae_good_zero (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) :
    ∀ᵐ x ∂P, ∃ S : Set ℝ, (0 : ℝ) ∈ S ∧ GoodWalks γ (h x) (quantumCurve γ (h x) (ξ x)) S := by
  have h1 := (MoT.SkB.lemma18_1 γ hγ P h ξ hC (fun _ => 0) (fun _ => 0) 0).1
  filter_upwards [h1] with x hx
  obtain ⟨s, hs⟩ := hx.exists
  exact ⟨_, Or.inl (Or.inr ⟨0, rfl⟩), hs⟩

lemma realPt_mem_closure_half (x : ℝ) : realPt x ∈ closure half :=
  IGBlueprint.Lib.N4_5.pt_mem_closure_half (z := (x : ℂ)) (by simp)

end MoT.Pf.S19_N19_8
