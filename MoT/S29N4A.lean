import MoT.S33J1J

/-!
# Piece 29.N4, part A: the count of the disks of one side on one sample (deterministic)

* `comp_perim`: the perimeter by the chosen chart (`compPerim`) is the perimeter in the chart of any sweep of the disk.
* `bub_jump`, `bub_inj`, `bub_onto`: `U ↦ N (closeCap U)` is a bijection from the disks of side `e` to the downward jumps of the process `Y` of the
  records, and the size of the jump is the perimeter.
* `side_count`: the number of disks of side `e` of perimeter above `ε` up to the capacity time `t` is the number of jumps of `-Y` above `ε` up to `N t`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S29N4

open MoT.For MoT.Zip MoT.Sk28 MoT.Sk33 MoT.S33J1 MoT.S33P4

variable {γ : ℝ} {x : HField × Curve} {t N : ℝ≥0 → ℝ≥0} {e : Side} {d d₀ : CutData} {φ : Side → Pos → Pos} {U U' : Set ℂ} {b b' : Sweep}

theorem jump_neg {y : ℝ≥0 → ℝ} (hy : IsCadlag y) (t : ℝ≥0) : Lev.jump (fun s => -y s) t = -Lev.jump y t := by
  rcases eq_or_ne (𝓝[<] t) ⊥ with h | h
  · rw [Lev.jump, Lev.jump, leftLim_eq_of_eq_bot _ h, leftLim_eq_of_eq_bot _ h]; ring
  · have : (𝓝[<] t).NeBot := ⟨h⟩
    rw [Lev.jump, Lev.jump, leftLim_eq_of_tendsto (Pf.S27_F1.tendsto_left hy t).neg]; ring

/-- **The perimeter by the chosen chart.** -/
theorem comp_perim (hb : IsBubble (capOf x.2) e U b) (hg : S34J1.Nice γ (bubbleField γ x.1 b)) :
    compPerim γ x.1 U = perim γ (bubbleField γ x.1 b) := by
  have h0 : Extended (compChart U) half (pt '' U) := Classical.epsilon_spec (p := fun F => Extended F half (pt '' U)) ⟨_, hb.chart⟩
  have hc : ChordChart (compChart U) (pt '' U) (compChart U (pt 0)) (compChart U pole) := ⟨h0, rfl, rfl⟩
  obtain ⟨m, n, k, l, hdet, key, -⟩ := S13C0.exists_mobius hc (bub_chart hb) no_pole
  obtain ⟨-, f2, f3⟩ := S13C0.chart_fin (bub_chart hb) no_pole
  have hU : U ⊆ IGBlueprint.H := by
    obtain ⟨z, -, e⟩ := hb.comp; rw [e]; exact (connectedComponentIn_subset _ _).trans sdiff_subset
  have hconf : Conf (localCoord b.F) hWin hWin := ⟨f2, f3.injOn, fun z hz => by
    obtain ⟨w, hw, e⟩ := f3.mapsTo hz
    exact (S33P4.pt_inj e) ▸ hU hw⟩
  have h1 : chg γ hWin (localCoord (compChart U)) x.1 = chg γ hWin (QuantumZipper.CA.realMobius m n k l) (bubbleField γ x.1 b) := by
    unfold bubbleField
    rw [chg_comp γ hconf (S34J1.conf_mob hdet)]
    exact S13C0.chg_congr _ fun z hz => congrArg value (key z hz)
  unfold compPerim perim
  rw [h1, hg.rule m n k l hdet, Measure.map_apply (S34J1.lineMob_meas _ _ _ _) MeasurableSet.univ, preimage_univ]

section Side
variable (hγ : γ ∈ Ioo 0 2) (S : Smp γ x t N d₀ φ) (D : NiceDisks γ x) (X : ExtS γ x N e d) (Y : SideShape γ e d.out (forestOf γ x e))
include hγ S D X Y

/-- The size of the jump at the disconnection is the perimeter. -/
theorem bub_jump (hb : IsBubble (capOf x.2) e U b) :
    Lev.jump (fun u => -sideProc γ e d.out (forestOf γ x e) u) (N (closeCap (capOf x.2) U)) = compPerim γ x.1 U := by
  have hd := S.glue.drives
  rw [jump_neg Y.cadlag]
  by_cases ho : b.op = ⊥
  · obtain ⟨e₀, v, b₀, h0, -⟩ := exists_nice S hb.comp (circle_inner hd hb ho)
    obtain rfl := h0.side S.mono.injective hb ho
    rw [h0.close, Y.circle_jump v h0.jump, neg_neg, comp_perim h0.bub (D _ v _ h0.disk (h0.per ▸ h0.jump)), h0.per]
  · obtain ⟨i, hi, rfl⟩ := X.index hb ho
    obtain ⟨-, -, -, h2, -⟩ := X.facts hγ hi hb ho
    have hn : S34J1.Nice γ (bubbleField γ x.1 b) := by
      obtain ⟨hE, -, hg⟩ := X.entry hi
      have hc1 := (hE.piece.2 e).1
      have hU : pt '' dom d i = (d.piece i).U := X.dom_eq hi
      have hc2 : ChordChart b.F (d.piece i).U (b.F (pt 0)) (b.F pole) := ⟨hU ▸ hb.chart, rfl, rfl⟩
      obtain ⟨m, n, k, l, hdet, key, -⟩ := S13C0.exists_mobius hc2 hc1 hE.no_pole
      obtain ⟨-, f2, f3⟩ := S13C0.chart_fin hc1 hE.no_pole
      have hconf : Conf (localCoord (d.piece i).F) hWin hWin := ⟨f2, f3.injOn, fun z hz => S13C0.pt_mem.1 (hE.sub (f3.mapsTo hz))⟩
      have h1 : bubbleField γ x.1 b = chg γ hWin (QuantumZipper.CA.realMobius m n k l) (fieldAt d.out i) := by
        unfold bubbleField
        rw [hg, chg_comp γ hconf (S34J1.conf_mob hdet)]
        exact S13C0.chg_congr _ fun z hz => congrArg value (key z hz)
      rw [h1]; exact ((X.full i hi).chart hγ hdet).nice hγ
    rw [X.time hγ hi, (Y.bead_jump i hi).1, neg_neg, comp_perim hb hn, h2]

omit D Y in
/-- The time of a disk of side `e` in the records. -/
theorem bub_time (hb : IsBubble (capOf x.2) e U b) :
    (b.op = ⊥ ∧ ∃ v ∈ Lev.jumps (forestOf γ x e).path, N (closeCap (capOf x.2) U) = Lev.circleTime (forestOf γ x e).path v 0) ∨
      ∃ i, (d.out i).isSome ∧ dom d i = U ∧ N (closeCap (capOf x.2) U) = Lev.lineTime (forestOf γ x e).path (gluedEnd γ e d.out i) := by
  by_cases ho : b.op = ⊥
  · obtain ⟨v, hv, -⟩ := (S.circ e).2 U b hb ho
    exact .inl ⟨ho, v, hv.1, hv.2⟩
  · obtain ⟨i, hi, rfl⟩ := X.index hb ho
    exact .inr ⟨i, hi, rfl, X.time hγ hi⟩

omit D in
/-- Two disks of one side are not disconnected at the same time. -/
theorem bub_inj (hb : IsBubble (capOf x.2) e U b) (hb' : IsBubble (capOf x.2) e U' b')
    (h : N (closeCap (capOf x.2) U) = N (closeCap (capOf x.2) U')) : U = U' := by
  rcases bub_time hγ S X hb with ⟨ho, v, hv, h1⟩ | ⟨i, hi, e1, h1⟩ <;>
    rcases bub_time hγ S X hb' with ⟨ho', w, hw, h2⟩ | ⟨j, hj, e2, h2⟩
  · exact circle_inj S hb hb' ho ho' h
  · exact absurd (h1.symm.trans (h.trans h2)) (Y.disjoint v hv j hj)
  · exact absurd (h2.symm.trans (h.symm.trans h1)) (Y.disjoint w hw i hi)
  · rw [← e1, ← e2, Y.bead_inj i j hi hj (h1.symm.trans (h.trans h2))]

omit D in
/-- Every jump of the process comes from a disk. -/
theorem bub_onto {u : ℝ≥0} (hu : Lev.jump (fun u => -sideProc γ e d.out (forestOf γ x e) u) u ≠ 0) :
    ∃ U b, IsBubble (capOf x.2) e U b ∧ N (closeCap (capOf x.2) U) = u := by
  rw [jump_neg Y.cadlag] at hu
  rcases Y.only u (neg_ne_zero.1 hu) with ⟨v, hv, rfl⟩ | ⟨i, hi, rfl⟩
  · obtain ⟨U, b, h⟩ := S.nice hv
    exact ⟨U, b, h.bub, h.close⟩
  · obtain ⟨b, hb, -⟩ := X.disk hi
    exact ⟨_, b, hb, X.time hγ hi⟩

/-- **The count of one side.** -/
theorem side_count (q : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    {U | (∃ b, IsBubble (capOf x.2) e U b) ∧ closeCap (capOf x.2) U ≤ q ∧ ε < compPerim γ x.1 U}.Finite ∧
    {U | (∃ b, IsBubble (capOf x.2) e U b) ∧ closeCap (capOf x.2) U ≤ q ∧ ε < compPerim γ x.1 U}.ncard =
      {r | r ≤ N q ∧ ε < Lev.jump (fun u => -sideProc γ e d.out (forestOf γ x e) u) r}.ncard := by
  set A := {U | (∃ b, IsBubble (capOf x.2) e U b) ∧ closeCap (capOf x.2) U ≤ q ∧ ε < compPerim γ x.1 U} with hA
  have hi : InjOn (fun U => N (closeCap (capOf x.2) U)) A := fun U ⟨⟨b, hb⟩, _⟩ U' ⟨⟨b', hb'⟩, _⟩ h => bub_inj hγ S X Y hb hb' h
  have him : (fun U => N (closeCap (capOf x.2) U)) '' A = {r | r ≤ N q ∧ ε < Lev.jump (fun u => -sideProc γ e d.out (forestOf γ x e) u) r} := by
    ext r
    constructor
    · rintro ⟨U, ⟨⟨b, hb⟩, h1, h2⟩, rfl⟩
      exact ⟨S.mono.monotone h1, by rw [bub_jump hγ S D X Y hb]; exact h2⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨U, b, hb, rfl⟩ := bub_onto hγ S X Y (hε.trans h2).ne'
      exact ⟨U, ⟨⟨b, hb⟩, S.mono.le_iff_le.1 h1, by rw [← bub_jump hγ S D X Y hb]; exact h2⟩, rfl⟩
  have hf : {r | r ≤ N q ∧ ε < Lev.jump (fun u => -sideProc γ e d.out (forestOf γ x e) u) r}.Finite := by
    refine (Pf.S27_F1.finite_jumps Y.cadlag hε (N q)).subset fun r hr => ⟨hr.1, ?_⟩
    have := hr.2
    rw [jump_neg Y.cadlag] at this
    exact this.trans_le (neg_le_abs _)
  exact ⟨Set.Finite.of_finite_image (him ▸ hf) hi, by rw [← him, hi.ncard_image]⟩

end Side

end MoT.S29N4
