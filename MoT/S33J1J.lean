import MoT.S33J1I
import MoT.S33J1H

/-!
# Piece 33.J1, part J: order and times of the exterior disks; the disks of one side and the records (deterministic)

`ExtS.close_iff`: the disks of the exterior are disconnected in the order of the labels. `ExtS.time`: the disk of the entry `i` is disconnected at the
time `τ_A`, `A = gluedEnd`. `one_side_match`: 33.J1 for one side of one sample.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S33J1

open MoT.For MoT.Zip MoT.Sk28 MoT.Sk33 MoT.S28C1 MoT.S33P4

variable {γ : ℝ} {x : HField × Curve} {t N : ℝ≥0 → ℝ≥0} {e : Side} {d d₀ : CutData} {φ : Side → Pos → Pos} {U U' : Set ℂ} {b b' : Sweep} {i j : ℕ}

theorem ExtS.close_lt (S : ExtS γ x N e d) (hγ : γ ∈ Ioo 0 2) (hi : (d.out i).isSome) (hj : (d.out j).isSome) (h : lab d.out i < lab d.out j) :
    closeCap (capOf x.2) (dom d i) < closeCap (capOf x.2) (dom d j) := by
  obtain ⟨hE, h0, -⟩ := S.entry hi
  obtain ⟨hE', h0', -⟩ := S.entry hj
  have h1 : (d.piece i).a .left < (d.piece j).a .left := by
    rcases (S.list.2.2.2 i j hi hj).1 h with h1 | h1
    · rw [h0, h0'] at h1; exact absurd h1 (lt_irrefl _)
    · exact h1.2
  obtain ⟨v, hv, v', hv', hlt⟩ := seen_lt hE hE' (first_lt hE hE' h1)
  obtain ⟨b, hb, ho⟩ := S.disk hi
  obtain ⟨b', hb', ho'⟩ := S.disk hj
  obtain ⟨⟨α, x₀, hF⟩, hn, -⟩ := S.facts hγ hi hb ho
  obtain ⟨⟨α', x₀', hF'⟩, hn', -⟩ := S.facts hγ hj hb' ho'
  refine S33J1.close_lt S.drives hE hE' hb hb' hF hF' (fun hU => h.ne ?_) hv hv' hlt (hn v hv) (hn' v' hv')
  rw [S.dom_inj hi hj (congrArg (pt ⁻¹' ·) hU)]

/-- **The exterior disks are disconnected in the order of the list.** -/
theorem ExtS.close_iff (S : ExtS γ x N e d) (hγ : γ ∈ Ioo 0 2) (hi : (d.out i).isSome) (hj : (d.out j).isSome) :
    closeCap (capOf x.2) (dom d i) < closeCap (capOf x.2) (dom d j) ↔ lab d.out i < lab d.out j := by
  refine ⟨fun h => ?_, S.close_lt hγ hi hj⟩
  rcases lt_trichotomy (lab d.out i) (lab d.out j) with h1 | h1 | h1
  · exact h1
  · rw [S.good.labels i j hi hj h1] at h; exact absurd h (lt_irrefl _)
  · exact absurd h (S.close_lt hγ hj hi h1).not_gt

theorem ExtS.glued (S : ExtS γ x N e d) (hγ : γ ∈ Ioo 0 2) (hi : (d.out i).isSome) (hb : IsBubble (capOf x.2) e (dom d i) b) (ho : b.op ≠ ⊥) :
    gluedLen γ e x.1 b = bankA γ e (fieldAt d.out i) := by
  obtain ⟨-, -, -, h1, h2⟩ := S.facts hγ hi hb ho
  unfold gluedLen
  rw [h1, h2, good_perim (e := e) (S.good.bead i hi), add_sub_cancel_right]

/-- **The disk of the entry `i` is disconnected at `τ_A`, where `A` is the end of the glued interval of `i`.** -/
theorem ExtS.time (S : ExtS γ x N e d) (hγ : γ ∈ Ioo 0 2) (hi : (d.out i).isSome) :
    N (closeCap (capOf x.2) (dom d i)) = Lev.lineTime (forestOf γ x e).path (gluedEnd γ e d.out i) := by
  obtain ⟨b, hb, ho⟩ := S.disk hi
  obtain ⟨-, -, A, hA, hT, -⟩ := S.sweep _ b hb ho
  let ψ : {j // (d.out j).isSome ∧ lab d.out j < lab d.out i} → {V : Set ℂ // (∃ b', IsBubble (capOf x.2) e V b' ∧ b'.op ≠ ⊥) ∧
      N (closeCap (capOf x.2) V) < N (closeCap (capOf x.2) (dom d i))} := fun j => ⟨dom d j, S.disk j.2.1, S.mono (S.close_lt hγ j.2.1 hi j.2.2)⟩
  have hψ : Function.Bijective ψ := by
    refine ⟨fun j j' h => Subtype.ext (S.dom_inj j.2.1 j'.2.1 (congrArg Subtype.val h)), fun ⟨V, ⟨b', hb', ho'⟩, hV⟩ => ?_⟩
    obtain ⟨j, hj, rfl⟩ := S.index hb' ho'
    exact ⟨⟨j, hj, (S.close_iff hγ hj hi).1 (S.mono.lt_iff_lt.1 hV)⟩, rfl⟩
  have h1 := (Equiv.ofBijective ψ hψ).hasSum_iff.2 hA
  have h2 : HasSum (fun j : {j // (d.out j).isSome ∧ lab d.out j < lab d.out i} => bankA γ e (fieldAt d.out j)) A := by
    refine h1.congr_fun fun j => ?_
    have h3 := (ψ j).2.1.choose_spec
    exact (S.glued hγ j.2.1 h3.1 h3.2).symm
  rw [hT, S.glued hγ hi hb ho, glued_end S.good.bead hi h2]

/-- **33.J1 on one side of one sample.** -/
theorem one_side_match (hγ : γ ∈ Ioo 0 2) (S : Smp γ x t N d₀ φ) (D : NiceDisks γ x) (hN : natClock γ x = N) (hd : ∃ d, IsExtList γ x e d)
    (hE : ∀ d, IsExtList γ x e d → ExtS γ x N e d ∧ SideShape γ e d.out (forestOf γ x e)) :
    (∀ U b b', IsBubble (capOf x.2) e U b → IsBubble (capOf x.2) e U b' →
      RDisk.mk γ (bubbleField γ x.1 b) = RDisk.mk γ (bubbleField γ x.1 b') ∧ perim γ (bubbleField γ x.1 b) = perim γ (bubbleField γ x.1 b') ∧
        (b.op = ⊥ ↔ b'.op = ⊥) ∧ openLen γ e x.1 b = openLen γ e x.1 b') ∧
    (∀ U U' b b', IsBubble (capOf x.2) e U b → IsBubble (capOf x.2) e U' b' → closeNat γ x U = closeNat γ x U' → U = U') ∧
    ∀ d, IsExtList γ x e d → Matches γ x e d.out (forestOf γ x e) := by
  have hdr := S.glue.drives
  have hc : ∀ U, closeNat γ x U = N (closeCap (capOf x.2) U) := fun U => by unfold closeNat; rw [hN]
  have hcirc : ∀ U b, IsBubble (capOf x.2) e U b → b.op = ⊥ → ∃ v ∈ Lev.jumps (forestOf γ x e).path,
      closeNat γ x U = Lev.circleTime (forestOf γ x e).path v 0 := fun U b hb ho => by
    obtain ⟨v, hv, -⟩ := (S.circ e).2 U b hb ho
    exact ⟨v, hv.1, (hc U).trans hv.2⟩
  have hbead : ∀ d, IsExtList γ x e d → ∀ U b, IsBubble (capOf x.2) e U b → b.op ≠ ⊥ → ∃ i, (d.out i).isSome ∧ dom d i = U ∧
      closeNat γ x U = Lev.lineTime (forestOf γ x e).path (gluedEnd γ e d.out i) := fun d hd U b hb ho => by
    obtain ⟨i, hi, rfl⟩ := (hE d hd).1.index hb ho
    exact ⟨i, hi, rfl, (hc _).trans ((hE d hd).1.time hγ hi)⟩
  obtain ⟨d, hd⟩ := hd
  obtain ⟨X, Y⟩ := hE d hd
  refine ⟨fun U b b' hb hb' => ?_, fun U U' b b' hb hb' h => ?_, fun d hd => ⟨fun v hv => ?_, fun i hi => ?_, fun U b hb => ⟨hcirc U b hb, fun ho => ?_⟩⟩⟩
  · by_cases ho : b.op = ⊥
    · obtain ⟨h1, h2, h3⟩ := circle_same S D hb hb' ho
      exact ⟨h2, h3, ⟨fun _ => h1, fun _ => ho⟩, by rw [openLen_circle γ e _ ho, openLen_circle γ e _ h1]⟩
    · have ho' : b'.op ≠ ⊥ := fun h => circle_inner hdr hb' h e (open_outer hdr hb ho)
      obtain ⟨i, hi, rfl⟩ := X.index hb ho
      obtain ⟨-, -, h1, h2, h3⟩ := X.facts hγ hi hb ho
      obtain ⟨-, -, h1', h2', h3'⟩ := X.facts hγ hi hb' ho'
      exact ⟨h1.trans h1'.symm, h2.trans h2'.symm, ⟨fun h => absurd h ho, fun h => absurd h ho'⟩, h3.trans h3'.symm⟩
  · by_cases ho : b.op = ⊥ <;> by_cases ho' : b'.op = ⊥
    · exact circle_inj S hb hb' ho ho' (by rw [← hc, ← hc]; exact h)
    · obtain ⟨v, hv, h1⟩ := hcirc U b hb ho
      obtain ⟨i, hi, -, h2⟩ := hbead d hd U' b' hb' ho'
      exact absurd (h1.symm.trans (h.trans h2)) (Y.disjoint v hv i hi)
    · obtain ⟨v, hv, h1⟩ := hcirc U' b' hb' ho'
      obtain ⟨i, hi, -, h2⟩ := hbead d hd U b hb ho
      exact absurd (h1.symm.trans (h.symm.trans h2)) (Y.disjoint v hv i hi)
    · obtain ⟨i, hi, e1, h1⟩ := hbead d hd U b hb ho
      obtain ⟨j, hj, e2, h2⟩ := hbead d hd U' b' hb' ho'
      rw [← e1, ← e2, Y.bead_inj i j hi hj (h1.symm.trans (h.trans h2))]
  · obtain ⟨U, b, h⟩ := S.nice hv
    exact ⟨U, b, h.bub, h.op, (hc U).trans h.close, h.disk, h.per⟩
  · obtain ⟨X, -⟩ := hE d hd
    obtain ⟨b, hb, ho⟩ := X.disk hi
    obtain ⟨-, -, h1, h2, h3⟩ := X.facts hγ hi hb ho
    exact ⟨dom d i, b, hb, ho, (hc _).trans (X.time hγ hi), h1, h2, h3⟩
  · obtain ⟨i, hi, -, h⟩ := hbead d hd U b hb ho
    exact ⟨i, hi, h⟩

end MoT.S33J1
