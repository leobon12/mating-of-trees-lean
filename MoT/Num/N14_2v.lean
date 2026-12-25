import MoT.Num.N14Def
import MoT.S15A1D
import MoT.S15A22F

/-!
# The boundary one point bound: the marked point survives to a contact

At a contact of the chord at `y`, every point of the real line to the right of `y` is not yet swallowed. No first visit
is needed: any contact in the window will do.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.N14

open MoT MoT.Anc MoT.Sk15 MoT.S15A22

/-- **First visit.** If the chord touches `[x - s, x + s]` then there is a contact there at which `u = x + 2 s` is not
swallowed. -/
theorem first_visit_alive_proof {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) :
    ∀ᵐ a ∂fwdLaw γ w, ∀ x s : ℝ, 0 < s → s < x / 4 → (∃ y ∈ contacts a, |y - x| ≤ s) →
      ∃ t : ℝ≥0, ∃ y : ℝ, a.η t = (y : ℂ) ∧ |y - x| ≤ s ∧ gap0 (drv a) t = 0 ∧
        ∀ r ≤ t, 0 < gp (x + 2 * s) (drv a) r := by
  filter_upwards [MoT.S15A1.ae_chord' hγ hw] with a hch
  rintro x s hs hsx ⟨y, ⟨hy0, t, hη⟩, hyx⟩
  have ht : t ∈ contactTimes a := (im_zero_iff hch).2 (by rw [hη]; simp)
  have h1 := abs_le.1 hyx
  have hu : 0 < x + 2 * s := by linarith
  have hne : gp (x + 2 * s) (drv a) t ≠ 0 :=
    gp_live hch ht (by rw [hη, Complex.ofReal_re]; linarith)
  exact ⟨t, y, hη, hyx, (Set.ext_iff.1 (zeros_gap0 hch) t).2 ht,
    fun r hr => (gp_nonneg hu.le _ r).lt_of_ne fun e => hne (gp_absorb hu.le hr e.symm)⟩

end MoT.N14
