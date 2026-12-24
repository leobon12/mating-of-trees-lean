import MoT.S27ISB
import MoT.S16C6A

/-!
# S27IS, part C: the background of a forested wedge under a realization (deterministic)

`Mt.beads`: closed beads go to closed beads by dilations. `Mt.bank`: both banks keep their length coordinate. `back_iff`: the points of the closed
chain in the glued space.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S27IS

open MoT.For MoT.Lev MoT.S27F6 MoT.S27OC MoT.S29N3B

variable {γ : ℝ} {s : Side} {r r' : RawChain HField} {F F' : Forests γ}

theorem scales_of {h : HField} (H : Nic γ h) : S16C6.Scales γ h := fun _ ha s => ⟨H.len.total ha s, fun x => H.len.initial ha s x⟩

/-- The points of the closed chain are the points without projections to disks of the forests. -/
theorem back_iff (H : Good γ r) {x : Pos} (hx : x ∈ pts γ r F) : x ∈ pts γ r (noForest γ) ↔ x.2.2 = flat := by
  constructor
  · intro h
    rcases (mem_pts H).1 h with ⟨c, -, rfl⟩ | ⟨s, G, hG, -⟩
    · rfl
    · exact absurd hG (by simp [noForest])
  · intro h
    exact (mem_pts H).2 (.inl ⟨_, pts_vec H hx, pts_flat H hx h⟩)

section Match

variable {Φ : Gl γ r F ≃ₜ Gl γ r' F'} {e : Ix γ r F ≃ Ix γ r' F'}

theorem Mt.beads (h : Mt Φ e) (H : Good γ r) (H' : Good γ r') (hF : Regs F) (hF' : Regs F') (i : {i // (r i).isSome}) :
    ∃ i', e (.inl i) = .inl i' ∧ ∃ a : ℝ, 0 < a ∧ fieldAt r i = chg γ hWin (mulChart a) (fieldAt r' i') ∧
      ∀ z : ℂ, 0 ≤ z.im → Goes Φ (beadPt r i (pt z)) (beadPt r' i' (pt (a * z))) := by
  obtain ⟨i', he⟩ := h.bead_ix H H' hF hF' i
  obtain ⟨ψ, S, h1, h2, h3, h4⟩ := h.bead he
  obtain ⟨a, ha, h5, h6⟩ := conf_dil h1 h2 (h.zero H H' hF he h4) (h.top H H' hF hF' he h1 h2 h4)
  refine ⟨i', he, a, ha, ?_, fun z hz => ?_⟩
  · have hE : EqOn ψ (mulChart a) (points hWin) := h5
    rw [h3]
    refine Lib.N21_2Fin.pullAdd_congr_window _ (fun z hz => hE hz) fun z hz => ?_
    simp only [corr, hE.deriv hWin.isOpen hz]
  · have hm : beadPt r i (pt z) ∈ pts γ r F := .inr (.inl (.inl (.inl ⟨i, z, i.2, hz, rfl⟩)))
    refine ⟨hm, (h4 _ (mem_clos hz) ⟨_, hm⟩ rfl).trans (congrArg (beadPt r' i') ?_)⟩
    rcases hz.eq_or_lt with h0 | h0
    · have e1 : z = (z.re : ℂ) := Complex.ext rfl (by simpa using h0.symm)
      have h7 := h6 z.re
      unfold realPt at h7
      rw [← e1] at h7
      rw [h7, e1]
      push_cast
      rfl
    · rw [h2 z h0, h5 z h0]

/-- **Both banks keep their length coordinate.** -/
theorem Mt.bank (h : Mt Φ e) (H : Good γ r) (H' : Good γ r') (hF : Regs F) (hF' : Regs F') (t : Side) {y : ℝ} (hy : 0 ≤ y) :
    Goes Φ (bankPt γ r t y) (bankPt γ r' t y) := by
  choose f hf a ha hfld hpt using Mt.beads h H H' hF hF'
  choose g hg using fun i => h.symm.bead_ix H' H hF' hF i
  let E : {i // (r i).isSome} ≃ {i // (r' i).isSome} := ⟨f, g, fun i => Sum.inl.inj ((hg _).symm.trans (by rw [← hf, e.symm_apply_apply])),
    fun i => Sum.inl.inj ((hf _).symm.trans (by rw [← hg, e.apply_symm_apply]))⟩
  have hl : ∀ m m' : {i // (r' i).isSome}, lab r' m < lab r' m' ↔ lab r (E.symm m) < lab r (E.symm m') := fun m m' => by
    have k1 : e.symm (.inl m) = .inl (E.symm m) := hg m
    have k2 : e.symm (.inl m') = .inl (E.symm m') := hg m'
    exact ⟨h.symm.order_le H' H hF' hF k1 k2, h.order_le H H' hF hF' (e.symm_apply_eq.1 k1).symm (e.symm_apply_eq.1 k2).symm⟩
  have hpos : ∀ (m : {i // (r i).isSome}) (q : ℝ), bankPos γ r' t (f m) (a m * q) = bankPos γ r t m q := fun m q => by
    have k := S16C6.bankPos_same (γ := γ) E.symm (a := fun m' => a (E.symm m')) (fun m' => ha _) (fun m' => by
        have := hfld (E.symm m')
        rwa [show f (E.symm m') = m' from E.apply_symm_apply m'] at this) hl (fun m' => scales_of (H'.bead m' m'.2)) t (E m) (a m * q)
    have e1 : E.symm (E m) = m := E.symm_apply_apply m
    simp only [e1] at k
    rw [inv_mul_cancel_left₀ (ha m).ne'] at k
    exact k.symm
  have key : ∀ y i, Inside γ r t i y → (Φ (bk H F t y)).1 = (bk H' F' t y).1 := fun y i hin => by
    have hi := hin.1
    obtain ⟨q, q0, h1, h2⟩ := vec_mid H hi hin
    have e1 : (bk H F t y).1 = beadPt r i (realPt (t.sign * q)) := by
      show back (bankVec γ r t y) = _
      rw [bv_mid H (vec_mem H _ _) hi (by rw [h1]; exact real_ne_zero q0 _) (by rw [h1]; exact real_ne_pole _), h1, bead_back]
    set i' := f ⟨i, hi⟩ with hi'
    have h3 : bankVec γ r' t y i' = realPt (t.sign * (a ⟨i, hi⟩ * q)) :=
      vec_at H' i'.2 (mul_pos (ha _) q0) ((hpos ⟨i, hi⟩ q).trans h2)
    have e2 : (bk H' F' t y).1 = beadPt r' i' (realPt (t.sign * (a ⟨i, hi⟩ * q))) := by
      show back (bankVec γ r' t y) = _
      rw [bv_mid H' (vec_mem H' _ _) i'.2 (by rw [h3]; exact real_ne_zero (mul_pos (ha _) q0) _) (by rw [h3]; exact real_ne_pole _), h3, bead_back]
    obtain ⟨hm, h4⟩ := hpt ⟨i, hi⟩ ((t.sign * q : ℝ) : ℂ) (by simp)
    rw [e2]
    refine (congrArg (fun x => (Φ x).1) (Subtype.ext e1 : bk H F t y = ⟨_, hm⟩)).trans (h4.trans ?_)
    refine congrArg (beadPt r' i') ?_
    unfold realPt
    congr 1
    push_cast
    ring
  refine ⟨(bk H F t y).2, ?_⟩
  show (Φ (bk H F t y)).1 = (bk H' F' t y).1
  by_contra hne
  have hO : IsOpen {y | (Φ (bk H F t y)).1 ≠ (bk H' F' t y).1} := by
    have c1 : Continuous fun y => (Φ (bk H F t y)).1 := continuous_subtype_val.comp (Φ.continuous.comp (bk_continuous H t))
    have c2 : Continuous fun y => (bk H' F' t y).1 := continuous_subtype_val.comp (bk_continuous H' t)
    exact isOpen_ne_fun c1 c2
  obtain ⟨u, hu, hu'⟩ := exists_Ico_subset_of_mem_nhds (hO.mem_nhds hne) ⟨y + 1, lt_add_one y⟩
  obtain ⟨z, hz, i, hin⟩ := exists_inside H t hy hu
  exact hu' ⟨hz.1.le, hz.2⟩ (key z i hin)

end Match

end MoT.S27IS
