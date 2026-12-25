import MoT.Num.N23_ray_piecelen
import MoT.Num.N23_ray_unique
import MoT.Num.N23_wall_chart
import MoT.Num.N23_ray_dens
import MoT.Num.N23_6_rays
import MoT.Num.N23_ray_marks
import MoT.Num.N23_seen_isolated
import MoT.Num.N23_ray_len
import MoT.Num.N23_chaos_chart
import MoT.Num.N23_chaos_loc
import MoT.Num.N23_piece_final
import MoT.Pf.S18_N4base
import MoT.S09FC
import MoT.S03S2D

/-! # 23.6, the local comparison on a ray: the pieces of `ray_ident`

`ray_field`: the cone field read in any conformal chart off its mark is locally a zero boundary field plus a continuous
function. `chaos_good_loc`: the chaos over a fixed base exists for such a field. `piece_of_common`, `pieceLen_unique`,
`wall_chart`: the length of a piece. `piece_ident`: on a chord, chaos equals a constant times length, for every such field.
`ray_marks`, `ray_len`: what is needed of the rays at the marked times. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT MoT.Sfc MoT.Anc

namespace MoT.N23.Piece

open MoT.N23

/-- The cone field in a conformal chart which avoids the mark `0` is locally a field plus a continuous function. -/
theorem ray_field (γ w : ℝ) {V : Window} {ψ : ℂ → ℂ} (hψ : Conf ψ V deletedPlane) :
    LocGFF V ((coneField γ w).map (fun h => chg γ V ψ (restrictField deletedPlane h))) := by
  have h := MoT.S03S2.locGFF_chg γ hψ (MoT.S09F.loc_cone γ w)
  rwa [Measure.map_map (measurable_chg γ hψ) (IGBlueprint.Lib.N25_2.measurable_restrictField le_top)] at h

/-- The chaos over a fixed base of finite energy, for every field which is locally a field plus a continuous function: it
exists, and it gives no mass to a set of base mass zero. -/
theorem chaos_good_loc (γ : ℝ) (hγ : γ ∈ Ioo 0 2) {U : Window} (ρ : Measure ℂ) [IsFiniteMeasure ρ]
    (hρ : ∃ K : Set ℂ, IsCompact K ∧ K ⊆ points U ∧ ρ Kᶜ = 0)
    (he : ∃ p : ℝ, γ ^ 2 / 4 < p ∧ ∫⁻ z, ∫⁻ v, edist z v ^ (-p) ∂ρ ∂ρ < ⊤)
    (μ : Measure (Fld U)) (hμ : LocGFF U μ) :
    (∀ᵐ k ∂μ, ∃ M : Measure ℂ, ChaosGood γ k ρ M) ∧
      ∀ E : Set ℂ, MeasurableSet E → ρ E = 0 → ∀ᵐ k ∂μ, ∀ M : Measure ℂ, ChaosGood γ k ρ M → M E = 0 :=
  ChaosLoc.chaos_good_loc γ hγ ρ hρ he μ hμ

end MoT.N23.Piece
