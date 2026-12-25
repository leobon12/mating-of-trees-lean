import MoT.Num.N23_cover_asm
import MoT.Num.N23_cover_windows
import MoT.Num.N23_cover_low
import MoT.Num.N23_4Stat

/-! # 23.6 (the rays): the covering of the two frontier walks

The four statements of `N23_cover_asm` are proved: the pieces at fresh times from `cover_core`, the frontier walk as a change
of clock of the passage of its ray, the pieces for `κ ≤ 8/3`, and the invariance of the law under a shift of the time. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin MoT MoT.Sfc
open IGBlueprint.Lib.N32_1Fin hiding CodeStep
open IGBlueprint.Lib.N25_1Fin (mem_around)
open IGBlueprint.Lib.N32_3Fin (ctr measurable_ctr)

namespace MoT.N23.Cover

open MoT.N23.Rays

theorem cover_closed (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    ∀ S : Set Curve, (∀ᵐ C ∂adjLaw (γ ^ 2) 0 0, C ∈ S) →
      ∀ t : ℝ, ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, Covered S (Sfc.walk (γ ^ 2) c t i) := by
  have hk := flowing_sq hγ
  exact cover_of_pieces γ hγ
    (freshPieces_of_core hk fun S hS z θ L hL => MoT.N23.Piece.cover_core _ hk S hS (plaw (sd (γ ^ 2))) id L z θ hL)
    (MoT.N23.Piece.cover_traversal _ hk) (MoT.N23.Piece.cover_low _ hk) (fun t => MoT.N23.curveLaw_reroot γ hγ t)

end MoT.N23.Cover
