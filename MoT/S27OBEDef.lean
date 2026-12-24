import MoT.S27OBC

/-! # Definitions and lemmas for `S27OBE` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Classical

namespace MoT.S27OB

open MoT.Lev MoT.For MoT.S27F6 MoT.Sec27

variable {γ : ℝ} {A B : Forests γ} {q : Dsk}

theorem no_jumps (s : Side) (v : ℝ≥0) : v ∉ jumps (default : Forest γ s).path := fun h => by
  have hc : Continuous fun t : ℝ≥0 => -(t : ℝ) := by fun_prop
  have h1 : 0 < jump (fun t : ℝ≥0 => -(t : ℝ)) v := h
  rw [Lev.jump, hc.continuousWithinAt.leftLim_eq, sub_self] at h1
  exact lt_irrefl _ h1

theorem reg_fo (H : ∀ s G, A s = some G → Reg G) (s : Side) : Reg (fo A s) := by
  unfold fo
  cases h : A s with
  | none => exact ⟨isGoodPath_neg, fun v hv => absurd hv (no_jumps s v)⟩
  | some G => exact H s G h

theorem mem_ix : q ∈ Jm (pa (fo A)) ↔ q.2 ∈ (A q.1).elim ∅ fun G => jumps G.path := by
  show q.2 ∈ jumps ((A q.1).getD default).path ↔ _
  cases h : A q.1 with
  | none => exact iff_of_false (no_jumps _ _) (notMem_empty _)
  | some G => exact Iff.rfl

theorem pts_eq (H : ∀ s G, A s = some G → Reg G) (h : ∃ s, (A s).isSome) : pts γ bare A = X (fo A) := by
  have hf : ∀ {s G}, A s = some G → fo A s = G := fun h => by unfold fo; rw [h]; rfl
  apply Subset.antisymm
  · rintro p (rfl | (h1 | ⟨s, G, t, hG, rfl⟩) | ⟨s, G, v, z, hG, hv, hz, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (Or.inl h1))
    · exact Or.inr (Or.inl (Or.inr ⟨s, G, t, congrArg some (hf hG), rfl⟩))
    · exact Or.inr (Or.inr ⟨s, G, v, z, congrArg some (hf hG), hv, hz, rfl⟩)
  · intro p hp
    obtain ⟨s, ⟨t, rfl⟩ | ⟨v, hv, z, hz, rfl⟩⟩ := X_cases (reg_fo H) hp
    · cases hs : A s with
      | some G => exact Or.inr (Or.inl (Or.inr ⟨s, _, t, by rw [hf hs]; exact hs, rfl⟩))
      | none =>
        obtain ⟨s0, h0⟩ := h
        obtain ⟨G0, h0⟩ := Option.isSome_iff_exists.1 h0
        have h1 : contourPt γ bare (fo A s) t = lam (lineCoord (fo A s).path t) := by
          have h2 : (fo A s).vec t = fun _ => pole := funext fun v => vec_off (by unfold fo; rw [hs]; exact no_jumps s v) t
          rw [contourPt_eq, h2]
          unfold lam
          congr 2
          funext e
          by_cases h : e = s
          · subst h; rw [Function.update_self]
          · rw [Function.update_of_ne h]
        rw [h1, lam_eq (reg_fo H) s0 (lineCoord_nonneg (reg_fo H s).path t)]
        exact Or.inr (Or.inl (Or.inr ⟨s0, _, _, by rw [hf h0]; exact h0, rfl⟩))
    · have h1 := (mem_ix (A := A) (q := (s, v))).1 hv
      cases hs : A s with
      | none => rw [hs] at h1; exact absurd h1 (notMem_empty _)
      | some G => exact Or.inr (Or.inr ⟨s, _, v, z, by rw [hf hs]; exact hs, hv, hz, rfl⟩)

/-- The disks as indices of the beaded surface. -/
def ixE (A : Forests γ) : Jm (pa (fo A)) ≃ (glued γ bare A).ι :=
  have : IsEmpty {i // (bare i).isSome} := ⟨fun i => by simpa [bare] using i.2⟩
  (Equiv.subtypeEquivRight fun _ => mem_ix).trans (Equiv.emptySum _ _).symm

theorem ixE_field (q : Jm (pa (fo A))) : (glued γ bare A).field (ixE A q) = ((fo A q.1.1).disk q.1.2).rep := by
  have h1 := mem_ix.1 q.2
  show (A q.1.1).elim 0 (fun G => (G.disk q.1.2).rep) = (((A q.1.1).getD default).disk q.1.2).rep
  cases hs : A q.1.1 with
  | none => rw [hs] at h1; exact absurd h1 (notMem_empty _)
  | some G => rfl

theorem ixE_chart (q : Jm (pa (fo A))) {z : ℂ} (hz : z ∈ points hWin) :
    ((glued γ bare A).chart (ixE A q) z : pts γ bare A).1 = diskPt γ bare (fo A q.1.1) q.1.2 (pt z) := by
  have h1 := mem_ix.1 q.2
  have h2 : (A q.1.1).elim origin (fun G => diskPt γ bare G q.1.2 (pt z)) = diskPt γ bare (fo A q.1.1) q.1.2 (pt z) := by
    show _ = diskPt γ bare ((A q.1.1).getD default) q.1.2 (pt z)
    cases hs : A q.1.1 with
    | none => rw [hs] at h1; exact absurd h1 (notMem_empty _)
    | some G => rfl
  have h3 : (A q.1.1).elim origin (fun G => diskPt γ bare G q.1.2 (pt z)) ∈ pts γ bare A := by
    cases hs : A q.1.1 with
    | none => rw [hs] at h1; exact absurd h1 (notMem_empty _)
    | some G => rw [hs] at h1; exact Or.inr (Or.inr ⟨_, G, _, z, hs, h1, hz, rfl⟩)
  show (if h : (A q.1.1).elim origin (fun G => diskPt γ bare G q.1.2 (pt z)) ∈ pts γ bare A then
      (⟨_, h⟩ : pts γ bare A) else ⟨origin, mem_insert _ _⟩).1 = _
  rw [dite_eq_left h3]
  exact h2

theorem iso_of (HA : ∀ s G, A s = some G → Reg G) (HB : ∀ s G, B s = some G → Reg G) (hA : ∃ s, (A s).isSome) (hB : ∃ s, (B s).isSome)
    (h : SameBeaded γ (glued γ bare A) (glued γ bare B)) : ∃ Φ T, Iso2 (fo A) (fo B) Φ T := by
  obtain ⟨Φ0, e, hm, hc⟩ := h
  let Ψ : pts γ bare A ≃ₜ pts γ bare B := Φ0
  let Φ : X (fo A) ≃ₜ X (fo B) := (Homeomorph.setCongr (pts_eq HA hA)).symm.trans (Ψ.trans (Homeomorph.setCongr (pts_eq HB hB)))
  let E : Jm (pa (fo A)) ≃ Jm (pa (fo B)) := (ixE A).trans (e.trans (ixE B).symm)
  have hΦ : ∀ p (h : p ∈ X (fo A)) (h' : p ∈ pts γ bare A), (Φ ⟨p, h⟩ : Pos) = Ψ ⟨p, h'⟩ := fun _ _ _ => rfl
  have hE : ∀ q, ixE B (E q) = e (ixE A q) := fun q => (ixE B).apply_symm_apply _
  refine ⟨Φ, fun q => if h : q ∈ Jm (pa (fo A)) then (E ⟨q, h⟩).1 else q, ?_⟩
  have e1 : ∀ q (h : q ∈ Jm (pa (fo A))), (if h : q ∈ Jm (pa (fo A)) then (E ⟨q, h⟩).1 else q) = (E ⟨q, h⟩).1 := fun q h => dite_eq_left h
  constructor
  · have h9 : (Ψ ⟨origin, mem_insert _ _⟩).1 = origin := congrArg Subtype.val hm
    exact Subtype.ext h9
  · refine ⟨fun q hq => ?_, fun q hq q' hq' he => ?_, fun q' hq' => ?_⟩
    · dsimp only; rw [e1 q hq]; exact (E _).2
    · dsimp only at he
      rw [e1 q hq, e1 q' hq'] at he
      exact congrArg Subtype.val (E.injective (Subtype.ext he))
    · refine ⟨(E.symm ⟨q', hq'⟩).1, (E.symm ⟨q', hq'⟩).2, ?_⟩
      dsimp only
      rw [e1 _ (E.symm ⟨q', hq'⟩).2]
      exact congrArg Subtype.val (E.apply_symm_apply ⟨q', hq'⟩)
  · intro q hq
    rw [e1 q hq]
    obtain ⟨ψ, h1, h2, h3⟩ := hc (ixE A ⟨q, hq⟩)
    rw [← hE, ixE_field, ixE_field] at h2
    refine ⟨ψ, h1, h2, fun z hz h => ?_⟩
    have h' : diskPt γ bare (fo A q.1) q.2 (pt z) ∈ pts γ bare A := by rw [pts_eq HA hA]; exact h
    have h4 := h3 z hz
    rw [← hE] at h4
    have h5 : (glued γ bare A).chart (ixE A ⟨q, hq⟩) z = (⟨_, h'⟩ : pts γ bare A) := Subtype.ext (ixE_chart ⟨q, hq⟩ hz)
    rw [h5] at h4
    exact (congrArg Subtype.val h4).trans (ixE_chart _ (h1.2.mapsTo hz))

theorem Jm_none (h : ¬ ∃ s, (A s).isSome) : Jm (pa (fo A)) = ∅ := eq_empty_of_forall_notMem fun q hq => by
  have h1 := mem_ix.1 hq
  cases hs : A q.1 with
  | none => rw [hs] at h1; exact absurd h1 (notMem_empty _)
  | some G => exact h ⟨q.1, by rw [hs]; rfl⟩

end MoT.S27OB
