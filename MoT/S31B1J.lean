import MoT.Sk27Join

/-!
# Piece 31.B1, part J: what almost every critical chain has, in every presentation

`chain_ae`: for almost every chain `c` of the middle and every labelled collection `m` with this chain: the two forests are welded to `m`, they are
fair, one Borel map `B` gives `c` back from the forests (27.6), and the curves run from `0` to `∞`.
(The passage from inward to outward chords is the one of the join file of Section 28, repeated since that file is not to be imported.)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S31B1

open MoT.For MoT.Sk28 MoT.S33J1

variable {γ : ℝ}

/-! ## The chain -/

theorem chain_ae (hγ : Zip.Range γ) : ∃ B : FSurf γ × FSurf γ → Chain (DBead γ 1), Measurable B ∧
    ∀ᵐ c ∂(critOut γ).map (beads γ), c ∈ S05M5.Neat γ 1 ∧ ∀ m, beads γ m = c → Mid γ B m := by
  have hO := critOut_eq hγ
  obtain ⟨g1, g2, -⟩ := MoT.Sk27.join27_3 γ hγ
  obtain ⟨-, B₀, hB₀, g4⟩ := MoT.Sk27.join27_6 γ hγ
  have ht : Measurable (chainMap (turn γ)) := by
    have h : Measurable (turn γ) := fun A hA => ((DBead.measurable_mk γ 1).comp (measurable_fst.prodMk (measurable_pi_iff.2 fun j =>
      N15_8Fin.measurable_rev.comp ((measurable_pi_apply j).comp measurable_snd)))) hA
    exact fun A hA => (Chain.measurable_mk.comp (RawChain.measurable_map h)) hA
  have g5 : ∀ᵐ r ∂critWedge γ, Fair (forestsOf γ (outwards r)) := by
    filter_upwards [Zip.HasLawOn.ae g2 (ae_fair hγ)] with r hr
    rwa [show pairOf (forestsOf γ (outwards r) .left, forestsOf γ (outwards r) .right) = forestsOf γ (outwards r) from
      funext fun s => by cases s <;> rfl] at hr
  refine ⟨chainMap (turn γ) ∘ B₀, ht.comp hB₀, N22_1Fin.ae_map_of_ae' (measurable_beads γ 1) (stdAe_raw _) (stdAe_chain hγ) ?_⟩
  filter_upwards [Zip.HasLawOn.ae hO (g1.and (g4.and g5)), S16RB.weld_presentation γ hγ, ae_neat hγ, ae_ends hγ, S16RB.ae_lens hγ] with r ⟨h1, h2, h3⟩ hJ hN hE hL
  rw [outwards_outwards] at h1 h2 h3
  refine ⟨hN, fun m hm => ?_⟩
  obtain ⟨F, hF, hu⟩ := h1
  have e : forestsOf γ r = F := forestsOf_eq hF hu
  have hm' := (hJ m hm F).2 hF
  have e' : forestsOf γ m = F := forestsOf_eq hm' fun F' h' => hu F' ((hJ m hm F').1 h')
  refine ⟨by rwa [e', ← e], by rw [e']; exact hm'.2, ?_, hE.move hm, (S16RB.exists_link hm).some.lens hL⟩
  rw [e', ← e, hm]
  show chainMap (turn γ) (B₀ _) = _
  rw [h2, chainMap_turn, outwards_outwards]

end MoT.S31B1
