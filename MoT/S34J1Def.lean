import MoT.Sk03Def
import MoT.ForBase

/-!
# Pieces 34.J1 and 35.S3b, words: fields whose boundary length can be read in every chart of the half-plane

A disk of the chord is read in a chart `(ℍ; ∞)` which is chosen by the word (`Zip.compChart`, `Zip.bubbleField`). Two charts of one disk differ by
a real Möbius map, which in general does not keep `∞`. `Nice γ f`: the length of the field `f` exists on the whole real line, is finite, has no
atoms and no gaps, and is carried along by EVERY real Möbius map. `Full2` is the event which gives it: the length is good on the whole line, in the
chart `f` and in the chart `-1/z`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Classical

namespace MoT.S34J1

/-- A real Möbius map on the line. -/
def lineMob (p q r s x : ℝ) : ℝ := (p * x + q) / (r * x + s)

/-- The length is good on the whole line. -/
def Full1 (γ : ℝ) (f : HField) : Prop := Sk03.EdgeGood γ univ f ∧ diffuseSupport univ (Anc.edgeLen γ univ f)

/-- The field in the chart `-1/z`, in which the root `∞` is at `0`. -/
def turned (γ : ℝ) (f : HField) : HField := chg γ hWin (QuantumZipper.CA.realMobius 0 (-1) 1 0) f

/-- The length is good on the whole line and at the root. -/
def Full2 (γ : ℝ) (f : HField) : Prop := Full1 γ f ∧ Full1 γ (turned γ f)

/-- The length of `f` can be read in every chart of the half-plane. -/
structure Nice (γ : ℝ) (f : HField) : Prop where
  fin : For.rootLen γ f univ < ⊤
  diffuse : diffuseSupport univ (For.rootLen γ f)
  rule : ∀ p q r s : ℝ, 0 < p * s - q * r →
    For.rootLen γ (chg γ hWin (QuantumZipper.CA.realMobius p q r s) f) = (For.rootLen γ f).map (lineMob s (-q) (-r) p)

end MoT.S34J1
