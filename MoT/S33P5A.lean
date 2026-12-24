import MoT.S33P5AF
import MoT.S33P5AG
import MoT.S33P3C

/-!
# 33.P5a: the exterior chain and the forest are read back from the list by disconnection

`Θ N = (chain of the jumps above the old supremum, forest of the other jumps at their first encounter)`, for the list `N` with normal forms of the
disks. The good event is that of 33.P3c (`SideShape`), the beads are good, the path of the forest is good and its disks are good.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S33P5A

open MoT.For MoT.Zip MoT.Sk33

/-- **33.P5a.** -/
theorem read_back : ∀ {γ : ℝ} (hγ : Range γ) (e : Side),
    ∃ Θ : Measure (ℝ≥0 × ℝ × For.RDisk γ) → Chain (Bead γ) × For.Forest γ e, Measurable Θ ∧
      ∀ μ : Measure (Chain (Bead γ)), GoodLaw γ e μ →
        ∀ᵐ q ∂μ.prod (For.forestLaw γ e), ∀ r, plainBeads γ r = q.1 → Θ (sideList γ e r q.2) = q := by
  intro γ hγ e
  obtain ⟨nf, hn1, hn2, hn3⟩ := exists_nf γ
  obtain ⟨R, hR1, hR2⟩ := exists_reader hγ e
  refine ⟨fun N => (Chain.mk (chR γ e (toL nf N)), R (flR γ (toL nf N))), ?_, fun μ hμ => ?_⟩
  · have h1 : Measurable (toL nf) := Measure.measurable_map _ (measurable_three hn1)
    have h2 : Measurable (Chain.mk : RawChain (Bead γ) → Chain (Bead γ)) := measurable_quotient_mk''
    exact (h2.comp ((measurable_chR γ e).comp h1)).prodMk (hR1.comp ((measurable_flR γ).comp h1))
  · have := hμ.1
    filter_upwards [MoT.S33P3C.side_shape hγ e μ hμ, Measure.quasiMeasurePreserving_fst.ae hμ.2, Measure.quasiMeasurePreserving_snd.ae (For.ae_good hγ),
      Measure.quasiMeasurePreserving_snd.ae hR2, Measure.quasiMeasurePreserving_snd.ae (ae_disks hγ e)] with q h1 h2 h3 h4 h5 r hr
    have S := h1 r hr
    have H := h2 r hr
    have hx : xL γ (lst (upSide γ e r q.2) (mrk nf r q.2)) = upSide γ e r q.2 := by rw [← list_eq S hn1, xL_side hn1]
    refine Prod.ext ?_ ?_
    · dsimp only
      rw [list_eq S hn1, chR_eq S H h3.1 hn2 hx, hr]
    · dsimp only
      rw [list_eq S hn1, flR_eq S H h3.1 hx]
      exact h4.2 _ fun v _ => hn3 _ (h5 v)

end MoT.S33P5A
