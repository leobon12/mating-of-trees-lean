import MoT.S31B5BA
import MoT.S34J1
import MoT.S35J3E

/-!
# Piece 31.B5b: the lists, the processes and the disks of the actual cut

`one_sample` is the whole proof for one sample: the cut `x'`
is a dilation of the second sample `x₀ = (h', c')`, so it has the lists, marks and disks of `x₀` (`S35J3.Fine`), which are those of `x` after `u`
(`Shifted`, `Triple`); that the disks correspond through the chart `g` of the cut follows from the times of disconnection (34.J1), because
no two disks of `x` are disconnected at the same time (`Fine.one` for one side, `Sides.apart` for two).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S31B5B

open MoT.Zip MoT.Sk31 MoT.S35J3

variable {γ : ℝ} {x x₀ : HField × Curve} {u : ℝ≥0}

/-- The mark at the time of a disk is this disk. -/
theorem mark_eq (F : Fine γ x) {e : Side} {U : Set ℂ} {b : Sweep} (hb : IsBubble (capOf x.2) e U b) {t : ℝ≥0} (ht : closeNat γ x U = t) :
    markAt γ x e t = For.RDisk.mk γ (bubbleField γ x.1 b) := by
  have h : ∃ q : Set ℂ × Sweep, IsBubble (capOf x.2) e q.1 q.2 ∧ closeNat γ x q.1 = t := ⟨(U, b), hb, ht⟩
  unfold markAt
  rw [dite_eq_left h]
  obtain ⟨h1, h2⟩ := h.choose_spec
  rw [F.one e _ _ _ _ h1 hb (h2.trans ht.symm)] at h1
  exact (F.two e _ _ _ h1 hb).1

/-- The marks of the second sample are those of the first one after `u`. -/
theorem mark_shift (F : Fine γ x) (F₀ : Fine γ x₀) (S : Sides γ x u) (T : Triple γ x x₀ u) (e : Side) (t : ℝ≥0) :
    markAt γ x₀ e t = markAt γ x e (u + t) := by
  by_cases h : ∃ q : Set ℂ × Sweep, IsBubble (capOf x₀.2) e q.1 q.2 ∧ closeNat γ x₀ q.1 = t
  · obtain ⟨⟨U', b'⟩, hb', ht⟩ := h
    obtain ⟨U, b, hb, h1, h2, -⟩ := T.disk e U' b' hb'
    rw [mark_eq F₀ hb' ht, mark_eq F hb (h1.trans (congrArg (u + ·) ht)), h2]
  · have h' : ¬ ∃ q : Set ℂ × Sweep, IsBubble (capOf x.2) e q.1 q.2 ∧ closeNat γ x q.1 = u + t := by
      rintro ⟨⟨U, b⟩, hb, ht⟩
      have hlt : u < closeNat γ x U := lt_of_le_of_ne (le_self_add.trans_eq ht.symm) (S.fixed e U b hb).symm
      obtain ⟨U', b', hb', h1⟩ := T.back e U b hb hlt
      exact h ⟨(U', b'), hb', add_left_cancel (h1.symm.trans ht)⟩
    unfold markAt
    rw [dite_eq_right h, dite_eq_right h']

/-- **31.B5b on one sample.** -/
theorem one_sample (F : Fine γ x) (F₀ : Fine γ x₀) (S : Sides γ x u)
    (L : lists γ x₀ = Prod.map (shiftList u) (shiftList u) (lists γ x)) (T : Triple γ x x₀ u)
    (E : deco γ (cutNat γ x u) = deco γ x₀)
    (J : ∀ U', IsComp (IGBlueprint.H \ range (capOf (cutNat γ x u).2).η) U' →
      IsComp (IGBlueprint.H \ range (capOf x.2).η) ((capOf x.2).unzip (qnt γ x u) '' U') ∧
        closeNat γ x ((capOf x.2).unzip (qnt γ x u) '' U') = u + closeNat γ (cutNat γ x u) U') :
    let x' := cutNat γ x u
    let g := (capOf x.2).unzip (qnt γ x u)
    lists γ x' = Prod.map (shiftList u) (shiftList u) (lists γ x) ∧
    ∀ e, (∀ t, netPath γ x' e t = netPath γ x e (u + t) - netPath γ x e u ∧ markAt γ x' e t = markAt γ x e (u + t)) ∧
      (∀ U' b', IsBubble (capOf x'.2) e U' b' → closeNat γ x (g '' U') = u + closeNat γ x' U' ∧
        openLen γ e x'.1 b' = realLen (netReal γ x e) (closeNat γ x (g '' U')) u ∧
        ∃ b, IsBubble (capOf x.2) e (g '' U') b ∧
          For.RDisk.mk γ (bubbleField γ x'.1 b') = For.RDisk.mk γ (bubbleField γ x.1 b)) ∧
      ∀ U b, IsBubble (capOf x.2) e U b → u < closeNat γ x U →
        ∃ U' b', IsBubble (capOf x'.2) e U' b' ∧ g '' U' = U := by
  intro x' g
  obtain ⟨s, hs, hx⟩ := exists_dl E
  have hx' : x' = dl γ s x₀ := hx
  clear_value x'
  subst hx'
  have hL : ∀ e, cutList γ (dl γ s x₀) e = shiftList u (cutList γ x e) := fun e => by
    rw [F₀.list_dl hs]
    cases e
    · exact congrArg Prod.fst L
    · exact congrArg Prod.snd L
  -- a disk of the cut, its image, its time, its field
  have key : ∀ e U' b', IsBubble (capOf (dl γ s x₀).2) e U' b' → closeNat γ x (g '' U') = u + closeNat γ (dl γ s x₀) U' ∧
      openLen γ e (dl γ s x₀).1 b' = realLen (netReal γ x e) (closeNat γ x (g '' U')) u ∧
      ∃ b, IsBubble (capOf x.2) e (g '' U') b ∧
        For.RDisk.mk γ (bubbleField γ (dl γ s x₀).1 b') = For.RDisk.mk γ (bubbleField γ x.1 b) := by
    intro e U' b' hb'
    obtain ⟨j1, j2⟩ := J U' (hx ▸ hb'.comp)
    rw [hx] at j2
    obtain ⟨h1, h2⟩ := F₀.back hs hb'
    have h3 : closeNat γ x₀ (sc s⁻¹ U') = closeNat γ (dl γ s x₀) U' := by rw [← F₀.close_dl hs, sc_sc' hs]
    obtain ⟨U, b, hb, k1, k2, k3⟩ := T.disk e _ _ h1
    obtain ⟨e₂, b₂, hb₂⟩ := F.side _ j1
    have ht : closeNat γ x (g '' U') = closeNat γ x U := by rw [k1, h3]; exact j2
    obtain rfl := S.apart _ _ _ _ _ _ hb₂ hb ht
    have hU : g '' U' = U := F.one _ _ _ _ _ hb₂ hb ht
    refine ⟨j2, ?_, b, hU ▸ hb, by rw [← h2]; exact k2⟩
    rw [hU, ← k3]
    unfold openLen
    rw [h2]
    rfl
  refine ⟨Prod.ext (hL .left) (hL .right), fun e => ⟨fun t => ⟨?_, ?_⟩, key e, fun U b hb hu => ?_⟩⟩
  · unfold netPath
    rw [hL, comp_shift (S.conv e)]
    ring
  · rw [F₀.mark_dl hs, mark_shift F F₀ S T]
  · obtain ⟨U₀, b₀, hb₀, h1⟩ := T.back e U b hb hu
    have h2 := S35J3.IsBubble.dl hs (F₀.scal hs) hb₀
    obtain ⟨k1, -, b₁, hb₁, -⟩ := key e _ _ h2
    refine ⟨_, _, h2, F.one e _ _ _ _ hb₁ hb ?_⟩
    rw [k1, F₀.close_dl hs, h1]

/-- **31.B5b.** The lists, the processes, the marks and the disks of the actual cut at the fixed quantum natural time `u` are those of the surface after
`u`; the real bank of the disk of time `r` has the length `d_r(u)`. -/
theorem actual_lists : ∀ {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h h' : Ω → HField} {c c' : Ω → Curve} (hγ : Zip.Range γ) (H : Zip.Setting γ P h c) (u : ℝ≥0) (H' : Shifted γ P h c h' c' u)
    (hT : ∀ᵐ ω ∂P, Triple γ (h ω, c ω) (h' ω, c' ω) u)
    (hE : ∀ᵐ ω ∂P, Zip.deco γ (Zip.cutNat γ (h ω, c ω) u) = Zip.deco γ (h' ω, c' ω)),
    ∀ᵐ ω ∂P, let x := (h ω, c ω)
      let x' := Zip.cutNat γ x u
      let g := (Zip.capOf x.2).unzip (Zip.qnt γ x u)
      lists γ x' = Prod.map (shiftList u) (shiftList u) (lists γ x) ∧
      ∀ e, (∀ t, Zip.netPath γ x' e t = Zip.netPath γ x e (u + t) - Zip.netPath γ x e u ∧
          Zip.markAt γ x' e t = Zip.markAt γ x e (u + t)) ∧
        (∀ U' b', Zip.IsBubble (Zip.capOf x'.2) e U' b' → Zip.closeNat γ x (g '' U') = u + Zip.closeNat γ x' U' ∧
          Zip.openLen γ e x'.1 b' = Zip.realLen (Zip.netReal γ x e) (Zip.closeNat γ x (g '' U')) u ∧
          ∃ b, Zip.IsBubble (Zip.capOf x.2) e (g '' U') b ∧
            For.RDisk.mk γ (Zip.bubbleField γ x'.1 b') = For.RDisk.mk γ (Zip.bubbleField γ x.1 b)) ∧
        ∀ U b, Zip.IsBubble (Zip.capOf x.2) e U b → u < Zip.closeNat γ x U →
          ∃ U' b', Zip.IsBubble (Zip.capOf x'.2) e U' b' ∧ g '' U' = U := by
  intro γ Ω _ P h h' c c' hγ H u H' hT hE
  filter_upwards [ae_fine hγ H (S34J1.chord_nice hγ H), ae_fine hγ H'.setting (S34J1.chord_nice hγ H'.setting), ae_sides hγ H u,
    H'.lists, hT, hE, S34J1.cut_clock hγ H] with ω F F₀ S L T E J
  exact one_sample F F₀ S L T E (J u).2.1

end MoT.S31B5B
