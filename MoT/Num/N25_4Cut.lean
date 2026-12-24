import MoT.Num.N25_4Plain
import IGBlueprint.Lib.N51_3Fin
import IGBlueprint.S49Root
import IGBlueprint.Lib.N49_5FinPth
import MoT.S27UCC

/-!
# 25.4: the small cuts of the rooted filling

`cuts_ae`: almost surely the rooted filling, seen from `0` by `z ↦ -1/z`, is one block in the domain of each small cut, and this block is the image of a
plain filling which is `Ordered` (`N25_4Plain`). The law after the cut is absolutely continuous, so each almost sure property of the plain filling is transferred.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.Num.N25_4

open IGBlueprint.Lib.N36_2Fin (Shape Uni)
open IGBlueprint.Lib.N49_2Fin (FineR JR RR cr tl lvl ix gq mov_back mov_map)
open IGBlueprint.Lib.N51_3Fin (cut_eq exchange_eq uni_nested sparse_ae)

local notation "I" => unitInterval

/-- The small cuts of the curve `A` along the radial path `r`. -/
structure Cuts (s : Side) (r : Radial) (A : Curve) : Prop where
  fine : FineR s Complex.I r
  gen : N23_1Fin.AllGen r.W
  start : A.start = pt 0
  trace : A.trace = closure half
  sparse : N36_2Fin.Sparse A
  small : ∀ O ∈ 𝓝 (0 : ℝ≥0), ∃ t ∈ O, ∃ B : Curve, Shape B ∧ N36_2Fin.Sparse B ∧ Ordered B ∧ (⟨Complex.I, r, ix s, t⟩ : OneCut).separated ∧
    A.singleBlock (⟨Complex.I, r, ix s, t⟩ : OneCut).U ∧ A.inBlock (⟨Complex.I, r, ix s, t⟩ : OneCut).U = B.map (⟨Complex.I, r, ix s, t⟩ : OneCut).f
  blocks : A.blocks half

theorem cuts_ae {K : ℝ} (hK : narrow K) (s : Side) :
    ∀ᵐ h ∂s.rootLaw K, Cuts s (RR K s Complex.I (rootSigned K 0 h)) ((rootFill K s h).map exchange) := by
  have h36 : N36_2Fin.Repaired36_2 := N36_2Fin.n36_2_end n34_2 n34_3 n34_4 n35_3
  have hF := (h36 K hK.1).1.1
  have hq : Complex.I ∈ H := N49_2Fin.I_mem
  have hFine := N49_2Fin.fineRStep n35_3
  have hr := (n49_2 K s hK).2.1
  have hn := N49_2Fin.nested_of_rooted hr
  obtain ⟨hm, -, hbr, -, h1, h2, h3, -⟩ := hr
  have hlaw := (h3 0).1
  have pull : ∀ {p : HField → Prop}, (∀ᵐ g ∂JR K s, p g) → ∀ᵐ h ∂s.rootLaw K, p (rootSigned K 0 h) := fun {p} hp => by
    rw [show JR K s = _ from hlaw.2.symm] at hp; exact ae_of_ae_map hlaw.1 hp
  obtain ⟨t1, t2⟩ := N49_2Fin.timeStep hFine K s hK _ hq
  have : SFinite (s.rootLaw K) := inferInstance
  have h4 : ∀ᵐ g ∂JR K s, ∀ n, (cr K s Complex.I g (tl K s Complex.I n g)).separated →
      (Shape (plainFill K (OneCut.field (cr K s Complex.I g (tl K s Complex.I n g)) K g)) ∧
        N36_2Fin.Sparse (plainFill K (OneCut.field (cr K s Complex.I g (tl K s Complex.I n g)) K g))) ∧
        Ordered (plainFill K (OneCut.field (cr K s Complex.I g (tl K s Complex.I n g)) K g)) :=
    ae_all_iff.2 fun n => ae_imp_of_ae_restrict
      (N49_1Fin.given_ac (N49_2Fin.markovR n35_3 K s hK _ hq _ (t1 n)).1 ((hF.2.2.1.and (sparse_ae hF.1 hF.2.2.2.2)).and (plain_order hK)))
  have h5 : ∀ᵐ h ∂s.rootLaw K, ∀ n : ℕ,
      N49_1Fin.resolves (IGBlueprint.Side.rootCut s K Complex.I ((n:ℝ)+1)⁻¹ (rootSigned K 0 h)) K (rootSigned K 0 h) ((rootFill K s h).map exchange) :=
    ae_all_iff.2 fun n => hn _ hq _ (N49_2Fin.lvl_mem .right n)
  filter_upwards [h1, sparse_ae hm h2, h5, pull h4, pull t2, pull (hFine K s hK _ hq),
    pull (N49_5Fin.whole_ae n35_3 hK hbr hq)] with h ⟨a0, a1⟩ a2 a3 a4 ⟨_, _, a5⟩ a6 a7
  have b0 : N36_2Fin.Sparse ((rootFill K s h).map exchange) := exchange_eq ▸ (mov_back 0).sparse a2
  have c1 : ((rootFill K s h).map exchange).trace = closure half := by rw [← exchange_eq]; exact (mov_back 0).trace a1
  have key : ∀ᶠ n in atTop, ∃ B : Curve, (Shape B ∧ N36_2Fin.Sparse B ∧ Ordered B) ∧
      (⟨Complex.I, RR K s Complex.I (rootSigned K 0 h), ix s, tl K s Complex.I n (rootSigned K 0 h)⟩ : OneCut).separated ∧
      ((rootFill K s h).map exchange).singleBlock (⟨Complex.I, RR K s Complex.I (rootSigned K 0 h), ix s, tl K s Complex.I n (rootSigned K 0 h)⟩ : OneCut).U ∧
      ((rootFill K s h).map exchange).inBlock (⟨Complex.I, RR K s Complex.I (rootSigned K 0 h), ix s, tl K s Complex.I n (rootSigned K 0 h)⟩ : OneCut).U =
        B.map (⟨Complex.I, RR K s Complex.I (rootSigned K 0 h), ix s, tl K s Complex.I n (rootSigned K 0 h)⟩ : OneCut).f := by
    filter_upwards [a5.eventually (gt_mem_nhds one_pos)] with n hn1
    obtain ⟨b1, -, -, -, -, -, b2, b3⟩ := a3 n
    rw [cut_eq hn1] at b1 b2 b3
    obtain ⟨⟨d1, d2⟩, d3⟩ := a4 n b1
    exact ⟨_, ⟨d1, d2, d3⟩, b1, b2, b3⟩
  refine ⟨a6, a7.2.1, ?_, c1, b0, fun O hO => ?_, ?_⟩
  · rw [← exchange_eq, (mov_back 0).start a1, show (rootFill K s h).start = pole from a0.1]; exact N49_2Fin.rootBack_pole 0
  · obtain ⟨n, h6, B, ⟨d1, d2, d3⟩, d4⟩ := ((a5.eventually hO).and key).exists
    exact ⟨_, h6, B, d1, d2, d3, d4⟩
  · exact N36_2Fin.blocks_of_cvx c1 (uni_nested hq a6 a5 (N49_2Fin.nc_of_sparse b0)
      (key.mono fun n ⟨B, ⟨d1, d2, _⟩, d4⟩ => ⟨B, d1, d2, d4⟩))

end MoT.Num.N25_4
