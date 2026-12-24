import MoT.S33P1H
import MoT.S33P1N

/-!
# 33.P1 and 33.P1b (, text of Section 33)

`disk_open` (33.P1): an exterior bead is a rooted disk whose opening mark has a uniform coordinate. It uses 24.5 (`S33P1N245.prop24_5`, open here).
`good_ext` (33.P1b): the chain of the wedge of weight `γ² - 2` is a good exterior chain for every choice of embeddings and labels.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S33P1

open scoped Classical in
/-- **33.P1, an exterior bead as a rooted disk with its opening mark. -/
theorem disk_open : ∀ {γ : ℝ} (hγ : MoT.Zip.Range γ),
    ∃ C : ℝ, 0 < C ∧ ∀ (e : Side) (f : ℝ × ℝ × Bead γ × For.RDisk γ → ℝ≥0∞), Measurable f →
      ∫⁻ g, f (MoT.Sk33.bankA γ e g, MoT.Sk33.bankD γ e g, Bead.of γ g, For.RDisk.mk γ g) ∂diskField γ 2 =
        ∫⁻ a in Ioi (0 : ℝ), ∫⁻ d in Ioi (0 : ℝ), ENNReal.ofReal (C * (a + d) ^ (-1 - MoT.Zip.pIdx γ)) *
          ∫⁻ g, f (a, d, Bead.of γ (MoT.Sk33.openAt γ e g d), For.RDisk.mk γ g) ∂diskAt γ 2 (a + d) := fun hγ => disk_open_aux hγ

open scoped Classical in
/-- **33.P1b, the chain of the exterior wedge is good. -/
theorem good_ext : ∀ {γ : ℝ} (hγ : MoT.Zip.Range γ) (e : Side), MoT.Sk33.GoodLaw γ e (wedge γ (γ ^ 2 - 2)) := fun hγ e => good_ext_aux hγ e

end MoT.S33P1
