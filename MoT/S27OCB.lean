import MoT.S27OCA

/-!
# Piece 27.O2, part B: the closed chain as a set of coordinate vectors (deterministic)

`Ch r`: the vectors of the points of the closed chain `r`. The coordinate of a bead is locally constant off the closed bead (`chain_local`); the part
of the closed chain up to a bead is compact (`chain_before`); the banks lie in it (`vec_mem`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S27OC

open MoT.For MoT.S29N3B

variable {γ : ℝ} {r : RawChain HField} {t : Side} {i j : ℕ} {y y' : ℝ} {c : ℕ → Sph} {w : Sph}

/-- The closed half-plane with `∞`. -/
def Hc : Set Sph := closure (pt '' {z : ℂ | 0 < z.im})

theorem mem_Hc {w : Sph} : w ∈ Hc ↔ w = pole ∨ ∃ z : ℂ, 0 ≤ z.im ∧ w = pt z := by
  constructor
  · intro h
    rcases S27F6.closure_cases h with (h | ⟨x, h⟩) | ⟨z, hz, h⟩
    · exact .inl h
    · exact .inr ⟨x, by simp, h.symm⟩
    · exact .inr ⟨z, hz.le, h⟩
  · rintro (rfl | ⟨z, hz, rfl⟩)
    · exact S27F6.line_mem_closure (Or.inl rfl)
    · rcases hz.lt_or_eq with h | h
      · exact subset_closure ⟨z, h, rfl⟩
      · refine S27F6.line_mem_closure (Or.inr ⟨z.re, ?_⟩)
        show pt _ = pt z
        congr 1
        exact Complex.ext rfl (by simpa using h)

/-- The coordinates of the point `w` of the closed bead `i`. -/
def bv (r : RawChain HField) (i : ℕ) (w : Sph) : ℕ → Sph := (beadPt r i w).2.1

theorem bv_self : bv r i w i = w := ite_eq_left rfl

theorem bv_other (h : j ≠ i) : bv r i w j = if (r j).isSome ∧ lab r j < lab r i then pole else pt 0 := ite_eq_right h

def Ch (r : RawChain HField) : Set (ℕ → Sph) := {c | (∀ j, ¬ (r j).isSome → c j = pt 0) ∧ (∀ j, c j ∈ Hc) ∧
  (∀ i j, (r i).isSome → (r j).isSome → lab r i < lab r j → c i = pole ∨ c j = pt 0) ∧ ∃ i, (r i).isSome ∧ c i ≠ pole}

/-- A vector with the closing marks before `i` and the opening marks behind is a point of the bead. -/
theorem bv_of (H : Good γ r) (hc : c ∈ Ch r) (hi : (r i).isSome) (h1 : ∀ j, (r j).isSome → lab r j < lab r i → c j = pole)
    (h2 : ∀ j, (r j).isSome → lab r i < lab r j → c j = pt 0) : c = bv r i (c i) := by
  funext j
  by_cases hj : j = i
  · subst hj; rw [bv_self]
  rw [bv_other hj]
  by_cases hs : (r j).isSome
  · rcases lt_trichotomy (lab r j) (lab r i) with h | h | h
    · rw [ite_eq_left ⟨hs, h⟩, h1 j hs h]
    · exact absurd (H.labels j i hs hi h) hj
    · rw [ite_eq_right fun h' => absurd h'.2 h.not_gt, h2 j hs h]
  · rw [ite_eq_right fun h => hs h.1, hc.1 j hs]

theorem bv_mid (H : Good γ r) (hc : c ∈ Ch r) (hi : (r i).isSome) (h0 : c i ≠ pt 0) (h1 : c i ≠ pole) : c = bv r i (c i) :=
  bv_of H hc hi (fun j hj h => (hc.2.2.1 j i hj hi h).resolve_right h0) fun j hj h => (hc.2.2.1 i j hi hj h).resolve_left h1

/-- **The coordinate of a bead is locally constant off the closed bead.** -/
theorem chain_local (H : Good γ r) (hc : c ∈ Ch r) (hi : (r i).isSome) (h : c ≠ bv r i (c i)) : ∀ᶠ c' in 𝓝[Ch r] c, c' i = c i := by
  have h1 : ∃ j, (r j).isSome ∧ ((lab r j < lab r i ∧ c j ≠ pole) ∨ (lab r i < lab r j ∧ c j ≠ pt 0)) := by
    by_contra hne
    push Not at hne
    exact h (bv_of H hc hi (fun j hj h' => (hne j hj).1 h') fun j hj h' => (hne j hj).2 h')
  obtain ⟨j, hj, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩ := h1
  · have h4 : ∀ᶠ c' in 𝓝[Ch r] c, c' j ≠ pole := mem_nhdsWithin_of_mem_nhds ((isOpen_ne.preimage (continuous_apply j)).mem_nhds h3)
    filter_upwards [h4, self_mem_nhdsWithin] with c' h5 h6
    rw [(hc.2.2.1 j i hj hi h2).resolve_left h3, (h6.2.2.1 j i hj hi h2).resolve_left h5]
  · have h4 : ∀ᶠ c' in 𝓝[Ch r] c, c' j ≠ pt 0 := mem_nhdsWithin_of_mem_nhds ((isOpen_ne.preimage (continuous_apply j)).mem_nhds h3)
    filter_upwards [h4, self_mem_nhdsWithin] with c' h5 h6
    rw [(hc.2.2.1 i j hi hj h2).resolve_right h3, (h6.2.2.1 i j hi hj h2).resolve_right h5]

theorem chain_before (hi : (r i).isSome) : IsCompact {c | c ∈ Ch r ∧ c i = pt 0} := by
  have e : {c | c ∈ Ch r ∧ c i = pt 0} = (⋂ j, {c : ℕ → Sph | ¬ (r j).isSome → c j = pt 0}) ∩ (⋂ j, {c : ℕ → Sph | c j ∈ Hc}) ∩
      (⋂ k, ⋂ j, {c : ℕ → Sph | (r k).isSome → (r j).isSome → lab r k < lab r j → c k = pole ∨ c j = pt 0}) ∩ {c | c i = pt 0} := by
    ext c
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, Ch]
    exact ⟨fun h => ⟨⟨⟨h.1.1, h.1.2.1⟩, h.1.2.2.1⟩, h.2⟩, fun h => ⟨⟨h.1.1.1, h.1.1.2, h.1.2, i, hi, by rw [h.2]; exact zero_ne_pole⟩, h.2⟩⟩
  have cl : ∀ (j : ℕ) (w : Sph), IsClosed {c : ℕ → Sph | c j = w} := fun j w => isClosed_singleton.preimage (continuous_apply j)
  rw [e]
  refine IsClosed.isCompact (((IsClosed.inter (isClosed_iInter fun j => ?_) (isClosed_iInter fun j => isClosed_closure.preimage (continuous_apply j))).inter
    (isClosed_iInter fun k => isClosed_iInter fun j => ?_)).inter (cl i _))
  · by_cases hj : (r j).isSome
    · simp [hj]
    · simpa [hj] using cl j (pt 0)
  · by_cases hj : (r k).isSome ∧ (r j).isSome ∧ lab r k < lab r j
    · simp only [hj.1, hj.2.1, hj.2.2, forall_const]
      exact (cl k pole).union (cl j (pt 0))
    · have : {c : ℕ → Sph | (r k).isSome → (r j).isSome → lab r k < lab r j → c k = pole ∨ c j = pt 0} = univ :=
        eq_univ_of_forall fun c h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hj
      rw [this]; exact isClosed_univ

/-- **The banks lie in the closed chain.** -/
theorem vec_mem (H : Good γ r) (t : Side) (y : ℝ) : bankVec γ r t y ∈ Ch r := by
  refine ⟨fun j hj => vec_off hj y, fun j => ?_, fun i j hi hj h => ?_, ?_⟩
  · rw [mem_Hc]
    rcases S31B4.bankVec_cases (γ := γ) r t j y with h | h | ⟨x, -, h⟩
    · exact .inr ⟨0, by simp, h⟩
    · exact .inl h
    · exact .inr ⟨(t.sign * x : ℝ), by simp, h⟩
  · rcases le_or_gt (ENNReal.ofReal y) (before γ r t j) with h1 | h1
    · exact .inr (vec_low hj h1)
    · exact .inl (vec_high H hi ((end_le hi h t).trans h1.le))
  · obtain ⟨i, hi, h⟩ := H.top t y
    refine ⟨i, hi, ?_⟩
    rcases vec_cases H hi t y with ⟨-, h1⟩ | ⟨h1, -⟩ | ⟨-, q, -, h1, -⟩
    · rw [h1]; exact zero_ne_pole
    · exact absurd h (not_lt.2 h1)
    · rw [h1]; exact real_ne_pole _

/-- The beginning of a bead on a bank is its opening mark. -/
theorem vec_open (H : Good γ r) (hi : (r i).isSome) (t : Side) : bankVec γ r t (before γ r t i).toReal = bv r i (pt 0) := by
  have h0 : ENNReal.ofReal (before γ r t i).toReal = before γ r t i := ENNReal.ofReal_toReal (H.start t i hi).ne
  have h1 : bankVec γ r t (before γ r t i).toReal i = pt 0 := vec_low hi h0.le
  rw [bv_of H (vec_mem H t _) hi (fun j hj h => vec_high H hj (by rw [h0]; exact end_le hj h t))
    fun j hj h => vec_low hj (by rw [h0]; exact le_self_add.trans (end_le hi h t)), h1]

theorem bv_mem (hi : (r i).isSome) (hw : w ∈ Hc) (h : w ≠ pole) : bv r i w ∈ Ch r := by
  refine ⟨fun j hj => ?_, fun j => ?_, fun k j hk hj hkj => ?_, i, hi, by rwa [bv_self]⟩
  · have hne : j ≠ i := fun e => hj (by rw [e]; exact hi)
    rw [bv_other hne, ite_eq_right fun h' => hj h'.1]
  · by_cases hj : j = i
    · subst hj; rwa [bv_self]
    · rw [bv_other hj, mem_Hc]
      split_ifs
      · exact .inl rfl
      · exact .inr ⟨0, by simp, rfl⟩
  · by_cases hk' : k = i
    · subst hk'
      right; rw [bv_other fun e => by rw [e] at hkj; exact lt_irrefl _ hkj, ite_eq_right fun h' => h'.2.not_gt hkj]
    · rcases lt_or_ge (lab r k) (lab r i) with h1 | h1
      · left; rw [bv_other hk', ite_eq_left ⟨hk, h1⟩]
      · right; rw [bv_other fun e => by rw [e] at hkj; exact absurd hkj (not_lt.2 h1), ite_eq_right fun h' => absurd (hkj.trans h'.2) (not_lt.2 h1)]

/-- The points of the closed chain in the words of `ForSurf`. -/
theorem chain_iff (H : Good γ r) : c ∈ Ch r ↔ (∃ i, ∃ z : ℂ, (r i).isSome ∧ 0 ≤ z.im ∧ c = bv r i (pt z)) ∨ ∃ S, IsPrefix r S ∧ c = (cutPt r S).2.1 := by
  constructor
  · intro hc
    by_cases h : ∃ i, (r i).isSome ∧ c i ≠ pt 0 ∧ c i ≠ pole
    · obtain ⟨i, hi, h0, h1⟩ := h
      obtain ⟨z, hz, hz'⟩ := (mem_Hc.1 (hc.2.1 i)).resolve_left h1
      exact .inl ⟨i, z, hi, hz, by rw [← hz']; exact bv_mid H hc hi h0 h1⟩
    · push Not at h
      refine .inr ⟨{j | c j = pole}, ⟨fun i j hi hj h1 h2 => (hc.2.2.1 j i hj hi h2).resolve_right fun h3 => ?_, hc.2.2.2⟩, funext fun j => ?_⟩
      · exact zero_ne_pole (h3.symm.trans h1)
      · show c j = if (r j).isSome ∧ c j = pole then pole else pt 0
        by_cases hj : (r j).isSome
        · by_cases h1 : c j = pole
          · rw [ite_eq_left ⟨hj, h1⟩, h1]
          · rw [ite_eq_right fun h' => h1 h'.2]
            by_contra h2; exact h1 (h j hj h2)
        · rw [ite_eq_right fun h' => hj h'.1, hc.1 j hj]
  · rintro (⟨i, z, hi, hz, rfl⟩ | ⟨S, ⟨h1, i, hi, hS⟩, rfl⟩)
    · exact bv_mem hi (mem_Hc.2 (.inr ⟨z, hz, rfl⟩)) (OnePoint.coe_ne_infty _)
    · have e : ∀ j, (cutPt r S).2.1 j = if (r j).isSome ∧ j ∈ S then pole else pt 0 := fun j => rfl
      refine ⟨fun j hj => by rw [e, ite_eq_right fun h => hj h.1], fun j => ?_, fun k j hk hj h => ?_, i, hi, ?_⟩
      · rw [e, mem_Hc]
        split_ifs
        · exact .inl rfl
        · exact .inr ⟨0, by simp, rfl⟩
      · rw [e, e]
        by_cases hjS : j ∈ S
        · left; rw [ite_eq_left ⟨hk, h1 j k hj hk hjS h⟩]
        · right; rw [ite_eq_right fun h' => hjS h'.2]
      · rw [e, ite_eq_right fun h => hS h.2]; exact zero_ne_pole

end MoT.S27OC
