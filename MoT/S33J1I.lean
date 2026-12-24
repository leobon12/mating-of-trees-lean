import MoT.S33J1G
import MoT.S33P4E

/-!
# Piece 33.J1, part I: the exterior disks of one side and the list (deterministic)

`ExtS`: what is known of the exterior of one side on one sample. `ExtS.facts`: every sweep of the disk of the entry `i` has the rooted disk, the perimeter
and the real bank of the entry. `ExtS.order`: the disks are disconnected in the order of the labels. `ExtS.time`: the disk of the entry `i` is
disconnected at the time `τ_A`, where `A` is the end of its glued interval.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S33J1

open MoT.For MoT.S29N0 MoT.Zip MoT.Sk28 MoT.Sk33 MoT.S28C1 MoT.S33P4

variable {γ : ℝ} {x : HField × Curve} {N : ℝ≥0 → ℝ≥0} {e : Side} {d : CutData} {U U' : Set ℂ} {b b' : Sweep} {i j : ℕ}

/-! ## Sums of banks -/

theorem good_perim {g : HField} (hg : GoodBead γ g) : perim γ g = bankA γ e g + bankD γ e g := by
  have hm : MeasurableSet (Side.ray .left) := by unfold Side.ray; exact measurableSet_lt measurable_const (by fun_prop)
  have h1 : (univ : Set ℝ) = (Side.ray .left ∪ Side.ray .right) ∪ {0} := by
    ext y
    simp only [Side.ray, Side.sign, mem_univ, mem_union, mem_ofPred_eq, mem_singleton_iff, true_iff]
    rcases lt_trichotomy y 0 with h | h | h
    · left; left; linarith
    · right; exact h
    · left; right; linarith
  have h2 : Disjoint (Side.ray .left) (Side.ray .right) := disjoint_left.2 fun y hy hy' => by
    simp only [Side.ray, Side.sign, mem_ofPred_eq] at hy hy'; linarith
  have h3 : rootLen γ g univ = bankTotal γ g .left + bankTotal γ g .right := by
    rw [bankTotal_eq, bankTotal_eq, ← hg.whole, ← measure_union' h2 hm]
    refine le_antisymm ?_ (measure_mono (subset_univ _))
    rw [h1]; exact (measure_union_le _ _).trans (by rw [hg.diffuse.1, add_zero])
  unfold perim bankA bankD
  rw [h3, ENNReal.toReal_add (hg.banks .left).2.ne (hg.banks .right).2.ne]
  cases e
  · exact add_comm _ _
  · rfl

theorem iSup_bank (g : HField) (s : Side) : ⨆ y : ℝ, bankLen γ g s (Ioc 0 y) = bankTotal γ g s := by
  have hm : Monotone fun y : ℝ => Ioc (0 : ℝ) y := fun y z h => Ioc_subset_Ioc_right h
  rw [← hm.measure_iUnion]
  have : ⋃ y : ℝ, Ioc (0 : ℝ) y = Ioi 0 := by
    ext y
    simp only [mem_iUnion, mem_Ioc, mem_Ioi]
    exact ⟨fun ⟨_, h1, _⟩ => h1, fun h1 => ⟨y, h1, le_rfl⟩⟩
  rw [this, bankTotal, bankLen, Measure.restrict_apply measurableSet_Ioi, inter_self, Measure.restrict_apply_univ]

/-- The end of a glued interval is the sum of the glued banks up to it. -/
theorem glued_end {r : RawChain HField} (hg : ∀ i, (r i).isSome → GoodBead γ (fieldAt r i)) (hi : (r i).isSome) {A : ℝ}
    (hA : HasSum (fun j : {j // (r j).isSome ∧ lab r j < lab r i} => bankA γ e (fieldAt r j)) A) :
    gluedEnd γ e r i = A + bankA γ e (fieldAt r i) := by
  have h0 : ∀ g, 0 ≤ bankA γ e g := fun g => ENNReal.toReal_nonneg
  have h1 : (∑' j, if (r j).isSome ∧ lab r j < lab r i then bankTotal γ (fieldAt r j) e.opp else 0) = ENNReal.ofReal A := by
    rw [← hA.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun j => h0 _) hA.summable]
    refine (tsum_subtype_eq_of_support_subset (s := {j | (r j).isSome ∧ lab r j < lab r i}) (fun j hj => by
      by_contra h2; exact hj (ite_eq_right h2))).symm.trans (tsum_congr fun j => ?_)
    rw [ite_eq_left (show (r j).isSome ∧ lab r j < lab r i from j.2)]
    exact (ENNReal.ofReal_toReal ((hg j j.2.1).banks e.opp).2.ne).symm
  have hA0 : 0 ≤ A := hA.nonneg fun j => h0 _
  have h2 : bankTotal γ (fieldAt r i) e.opp = ENNReal.ofReal (bankA γ e (fieldAt r i)) := (ENNReal.ofReal_toReal ((hg i hi).banks e.opp).2.ne).symm
  unfold gluedEnd bankPos
  rw [← ENNReal.add_iSup, iSup_bank, h1, h2, ← ENNReal.ofReal_add hA0 (h0 _), ENNReal.toReal_ofReal (add_nonneg hA0 (h0 _))]

/-! ## One side on one sample -/

/-- What is known of the exterior of side `e` on one sample. -/
structure ExtS (γ : ℝ) (x : HField × Curve) (N : ℝ≥0 → ℝ≥0) (e : Side) (d : CutData) : Prop where
  drives : Drives (capOf x.2) x.2
  shape : WallShape x.2
  list : IsExtList γ x e d
  good : GoodExt γ e d.out
  full : ∀ i, (d.out i).isSome → S34J1.Full2 γ (fieldAt d.out i)
  sweep : ExteriorSweepBy γ N x e
  bubble : ∀ U, IsComp (IGBlueprint.H \ range (capOf x.2).η) U → Outer x.2 e (pt '' U) → ∃ b, IsBubble (capOf x.2) e U b ∧ b.op ≠ ⊥
  mono : StrictMono N

theorem ExtS.entry (S : ExtS γ x N e d) (hi : (d.out i).isSome) :
    Ext x.2 e (d.piece i) ∧ d.idx i = 0 ∧ fieldAt d.out i = chg γ hWin (localCoord (d.piece i).F) x.1 := by
  obtain ⟨⟨l, g⟩, hq⟩ := Option.isSome_iff_exists.1 hi
  obtain ⟨l', h', c', h1, h2, h3⟩ := S.list.1 i l g hq
  obtain ⟨h4, rfl, rfl⟩ := S33P4.one_some (h := x.1) (c := x.2) h1
  exact ⟨⟨S.shape, h2⟩, h4, by unfold fieldAt; rw [hq]; exact h3⟩

theorem ExtS.dom_eq (S : ExtS γ x N e d) (hi : (d.out i).isSome) : pt '' dom d i = (d.piece i).U := (comp_plane S.drives (S.entry hi).1.outer.1).1

theorem ExtS.dom_inj (S : ExtS γ x N e d) (hi : (d.out i).isSome) (hj : (d.out j).isSome) (h : dom d i = dom d j) : i = j :=
  S.list.2.1 i j hi hj ((S.entry hi).2.1.trans (S.entry hj).2.1.symm) (by rw [← S.dom_eq hi, ← S.dom_eq hj, h])

/-- Every entry has a disk. -/
theorem ExtS.disk (S : ExtS γ x N e d) (hi : (d.out i).isSome) : ∃ b, IsBubble (capOf x.2) e (dom d i) b ∧ b.op ≠ ⊥ :=
  S.bubble _ (comp_plane S.drives (S.entry hi).1.outer.1).2 (by rw [S.dom_eq hi]; exact (S.entry hi).1.outer)

/-- Every exterior disk has an entry. -/
theorem ExtS.index (S : ExtS γ x N e d) (hb : IsBubble (capOf x.2) e U b) (ho : b.op ≠ ⊥) : ∃ i, (d.out i).isSome ∧ dom d i = U := by
  obtain ⟨p, hp, hU⟩ := (S28C3.outer_piece S.shape e _).1 (open_outer S.drives hb ho)
  obtain ⟨m, h1, -, h2⟩ := S.list.2.2.1 0 _ _ _ (S33P4.one_zero x.1 x.2) p hp
  exact ⟨m, h1, by unfold dom; rw [h2, hU]; exact preimage_image_eq _ fun _ _ => S33P4.pt_inj⟩

/-- **Every sweep of the disk of an entry has the rooted disk, the perimeter and the real bank of the entry.** -/
theorem ExtS.facts (S : ExtS γ x N e d) (hγ : γ ∈ Ioo 0 2) (hi : (d.out i).isSome) (hb : IsBubble (capOf x.2) e (dom d i) b) (ho : b.op ≠ ⊥) :
    (∃ α x₀ : ℝ, EqOn (d.piece i).F (b.F ∘ atInfinity (affChart α x₀)) (closure half)) ∧ (∀ v ∈ seen (d.piece i) e, (v : ℂ) ∉ range (capOf x.2).η) ∧
      RDisk.mk γ (bubbleField γ x.1 b) = RDisk.mk γ (fieldAt d.out i) ∧ perim γ (bubbleField γ x.1 b) = perim γ (fieldAt d.out i) ∧
      openLen γ e x.1 b = bankD γ e (fieldAt d.out i) := by
  obtain ⟨hE, -, hg⟩ := S.entry hi
  have hd := S.drives
  have hU : pt '' dom d i = (d.piece i).U := S.dom_eq hi
  have hc1 := (hE.piece.2 e).1
  have hc2 : ChordChart b.F (d.piece i).U (b.F (pt 0)) (b.F pole) := ⟨hU ▸ hb.chart, rfl, rfl⟩
  -- the length of the disk in the chart of the sweep has full support
  have hfull : S34J1.Full2 γ (bubbleField γ x.1 b) := by
    obtain ⟨m, n, k, l, hdet, key, -⟩ := S13C0.exists_mobius hc2 hc1 hE.no_pole
    obtain ⟨-, f2, f3⟩ := S13C0.chart_fin hc1 hE.no_pole
    have hconf : Conf (localCoord (d.piece i).F) hWin hWin := ⟨f2, f3.injOn, fun z hz => S13C0.pt_mem.1 (hE.sub (f3.mapsTo hz))⟩
    have h1 : bubbleField γ x.1 b = chg γ hWin (QuantumZipper.CA.realMobius m n k l) (fieldAt d.out i) := by
      unfold bubbleField
      rw [hg, chg_comp γ hconf (S34J1.conf_mob hdet)]
      exact S13C0.chg_congr _ fun z hz => congrArg value (key z hz)
    rw [h1]; exact (S.full i hi).chart hγ hdet
  have hN := hfull.nice hγ
  obtain ⟨-, -, A, -, -, hA⟩ := S.sweep _ b hb ho
  have hin : ∀ B : Set ℝ, IsOpen B → B.Nonempty → ∃ y ∈ B, b.op < (along e y : ℝ) → (capOf x.2).η (b.T y) ∈ IGBlueprint.H := fun B hB hn => by
    by_contra hcon
    push Not at hcon
    refine (hN.diffuse.2 B (subset_univ _) hB hn).ne' (measure_mono_null (fun y hy => ?_) hA)
    exact fun h2 => (hcon y hy).2 (h2 (hcon y hy).1).1.1
  lift b.op to ℝ using ⟨hb.op_lt.ne, ho⟩ with o hop
  obtain ⟨α, hα, hF⟩ := charts hd hE hb hop.symm (by rw [← hop]; exact hin)
  have hG := S.good.bead i hi
  have h1 : fieldAt d.out i = chg γ hWin (affChart α (-e.sign * o)) (bubbleField γ x.1 b) := by
    obtain ⟨-, f2, f3⟩ := S13C0.chart_fin hc2 hE.no_pole
    have hconf : Conf (localCoord b.F) hWin hWin := ⟨f2, f3.injOn, fun z hz => S13C0.pt_mem.1 (hE.sub (f3.mapsTo hz))⟩
    unfold bubbleField
    rw [hg, chg_comp γ hconf (S35S4B.confOnto_aff _ hα).conf]
    exact S13C0.chg_congr _ fun z hz => congrArg value (hF (subset_closure ⟨z, hz, rfl⟩))
  refine ⟨⟨α, _, hF⟩, fun v hv => bank_free hb hop.symm hα hF hv, Quot.sound ⟨α, _, hα, h1⟩, by rw [h1]; exact (nice_perim hN _ hα).symm, ?_⟩
  rw [hg]
  exact openLen_eq hd hE hb hop.symm hα hF (hg ▸ hG)

end MoT.S33J1
