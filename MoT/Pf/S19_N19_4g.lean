import IGBlueprint.Lib.N13_1FinPull
import IGBlueprint.Lib.N50_2FinYSim
import IGBlueprint.Lib.N60_1FinNst
import IGBlueprint.Lib.N60_4FinSuf
import IGBlueprint.Lib.N72_2FinFrh
import IGBlueprint.Lib.N77_4Narrow
import IGBlueprint.Lib.N9_4Redraw
import IGBlueprint.S36Jordan
import IGBlueprint.S76WeldingData
import MoT.SfcSides

/-!
# The rays about the root and the lens charts of the blocks

The data from which the walk up to the merger is carried by an arc in the chart: a world of rays about the root whose
seeds contain `0` and the marked points, the walks at those points, and for every block of a half a lens chart on the
two root walls.
-/

set_option autoImplicit false

noncomputable section

open Set IGBlueprint
open IGBlueprint.Lib.N32_1Fin (World cv)
open IGBlueprint.Lib.N29_11Fin (Alt)

namespace MoT.Pf.S19_N19_4g

open MoT MoT.Sfc IGBlueprint.Lib

/-- The rays about the root, the walks at `0` and at the points `w n`, and the lens charts of the blocks. -/
def Rooted (γ : ℝ) (η : Contour) (w : ℕ → ℂ) : Prop :=
  ∃ (e e' : ℂ → PlaneRay) (S : Set ℂ) (δ : ℤ),
    World (γ ^ 2) e e' S ∧ (0 : ℂ) ∈ S ∧ range w ⊆ S ∧ Alt (e 0) (e' 0) δ ∧ η.through 0 = 0 ∧
    (∀ u ∈ insert (0 : ℂ) (range w), η.η (η.through u) = u ∧
      walk (γ ^ 2) η (η.through u) .left = cv e u ∧ walk (γ ^ 2) η (η.through u) .right = cv e' u) ∧
    ∀ (s : Side) (V : Region), IsComp (onSphere (win (halfImage η 0 s))) V →
      ∃ l : Lens, l.atWalls (γ ^ 2) ((e 0).sequence, ((e' 0).addIndex (-δ)).sequence) s ∧
        (2 < γ ^ 2 → IsCompact (closure (points l.dom))) ∧ (γ ^ 2 ≤ 2 → StripChart (l.chartAt 0) V (pt 0) pole) ∧
        onSphere (l.window 0) = V ∧
        ChordChart (l.chartAt 0) V (translate 0 (expPacked l.entry)) (translate 0 (expPacked l.exit)) ∧
        l.orderedBlock 0 (η.outward 0 s)

end MoT.Pf.S19_N19_4g
