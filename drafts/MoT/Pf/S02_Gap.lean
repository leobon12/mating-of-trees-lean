import MoT.LevRegen

/-! # The gaps of a regenerative set are the jumps of the inverse of its clock

`isGap_iff` of `MoT.LevRegen`, deterministic. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MoT.Lev
open scoped NNReal

namespace MoT.Pf.S02_Gap

variable {F : Set ℝ≥0} {ℓ : ℝ≥0 → ℝ≥0}

lemma exists_le_clock (h : IsClock F ℓ) (v : ℝ≥0) : ∃ t, v < ℓ t :=
  (h.top.eventually_gt_atTop v).exists

lemma clock_lt_of_lt_invL {v t : ℝ≥0} (ht : t < invL ℓ v) : ℓ t < v :=
  lt_of_not_ge fun hle => (csInf_le (OrderBot.bddBelow _) (show t ∈ {t | v ≤ ℓ t} from hle)).not_gt ht

lemma lt_clock_of_invR_lt (h : IsClock F ℓ) {v t : ℝ≥0} (ht : invR ℓ v < t) : v < ℓ t := by
  obtain ⟨s, hs, hst⟩ := exists_lt_of_csInf_lt (exists_le_clock h v) ht
  exact lt_of_lt_of_le hs (h.mono hst.le)

/-- The clock takes the value `v` at `invL ℓ v`. -/
lemma clock_invL (h : IsClock F ℓ) (v : ℝ≥0) : ℓ (invL ℓ v) = v := by
  have hne : {t | v ≤ ℓ t}.Nonempty := (exists_le_clock h v).imp fun _ ht => le_of_lt ht
  have hcl : IsClosed {t | v ≤ ℓ t} := isClosed_le continuous_const h.cont
  have hge : v ≤ ℓ (invL ℓ v) := hcl.csInf_mem hne (OrderBot.bddBelow _)
  obtain ⟨s, hs, hsv⟩ : v ∈ ℓ '' Icc 0 (invL ℓ v) :=
    intermediate_value_Icc zero_le h.cont.continuousOn ⟨h.zero.le.trans zero_le, hge⟩
  have : invL ℓ v ≤ s := csInf_le (OrderBot.bddBelow _) (show v ≤ ℓ s from hsv.ge)
  rwa [le_antisymm hs.2 this] at hsv

theorem isGap_iff {F : Set ℝ≥0} {ℓ : ℝ≥0 → ℝ≥0} (h : IsClock F ℓ) (h0 : (0 : ℝ≥0) ∈ F) (a b : ℝ≥0) :
    IsGap F a b ↔ ℓ b ∈ gapLabels ℓ ∧ a = invL ℓ (ℓ b) ∧ b = invR ℓ (ℓ b) := by
  constructor
  · intro hg
    have hab := hg.lt
    -- the clock is constant on `[a, b]`
    have hloc : ∀ t ∈ Ioo a b, ∀ᶠ s in 𝓝 t, ℓ s = ℓ t := by
      intro t ht
      have htF := hg.empty t ht
      rw [h.supp] at htF
      push Not at htF
      obtain ⟨ε, hε, hle⟩ := htF
      have hconst : ∀ s ∈ Icc (t - ε) (t + ε), ℓ s = ℓ t := fun s hs => by
        have h1 := h.mono hs.1
        have h2 := h.mono hs.2
        have h3 := h.mono (show t - ε ≤ t from tsub_le_self)
        have h4 := h.mono (show t ≤ t + ε from le_self_add)
        exact le_antisymm (h2.trans (hle.trans h3)) (h4.trans (hle.trans h1))
      have ht0 : 0 < t := lt_of_le_of_lt zero_le ht.1
      exact mem_of_superset (Icc_mem_nhds (tsub_lt_self ht0 hε) (lt_add_of_pos_right t hε)) hconst
    obtain ⟨m, hm⟩ := exists_between hab
    have hIoo : EqOn ℓ (fun _ => ℓ m) (Ioo a b) := by
      intro t ht
      have hopen : IsOpen {s | s ∈ Ioo a b ∧ ℓ s = ℓ m} := by
        rw [isOpen_iff_mem_nhds]
        rintro s ⟨hs, hsm⟩
        filter_upwards [isOpen_Ioo.mem_nhds hs, hloc s hs] with u hu hus
        exact ⟨hu, hus.trans hsm⟩
      have hsub : Ioo a b ⊆ {s | s ∈ Ioo a b ∧ ℓ s = ℓ m} := by
        refine isPreconnected_Ioo.subset_of_closure_inter_subset hopen ⟨m, hm, hm, rfl⟩ ?_
        rintro s ⟨hs, hsI⟩
        refine ⟨hsI, ?_⟩
        have hcl : IsClosed {u | ℓ u = ℓ m} := isClosed_eq h.cont continuous_const
        exact closure_minimal (fun u hu => hu.2) hcl hs
      exact (hsub ht).2
    have hIcc : EqOn ℓ (fun _ => ℓ m) (Icc a b) := by
      have := hIoo.closure h.cont continuous_const
      rwa [closure_Ioo hab.ne] at this
    have ha : ℓ a = ℓ m := hIcc (left_mem_Icc.2 hab.le)
    have hb : ℓ b = ℓ m := hIcc (right_mem_Icc.2 hab.le)
    have hleft : invL ℓ (ℓ b) = a := by
      refine le_antisymm (csInf_le (OrderBot.bddBelow _) (show ℓ b ≤ ℓ a by rw [ha, hb])) ?_
      refine le_csInf ⟨a, show ℓ b ≤ ℓ a by rw [ha, hb]⟩ fun t ht => le_of_not_gt fun hta => ?_
      set ε := min (a - t) ((b - a) / 2) with hε
      have hε0 : 0 < ε := lt_min (tsub_pos_of_lt hta) (half_pos (tsub_pos_of_lt hab))
      have h1 := (h.supp a).1 hg.left ε hε0
      have h2 : a + ε ≤ b := by
        refine (add_le_add_right ((min_le_right _ _).trans (half_le_self zero_le)) a).trans_eq ?_
        exact add_tsub_cancel_of_le hab.le
      have h3 : ℓ (a + ε) = ℓ b := by rw [hb]; exact hIcc ⟨le_self_add, h2⟩
      have h4 : t ≤ a - ε := le_tsub_of_add_le_right
        ((add_le_add_right (min_le_left _ _) t).trans_eq (add_tsub_cancel_of_le hta.le))
      exact (lt_irrefl (ℓ b)) (((show ℓ b ≤ ℓ t from ht).trans (h.mono h4)).trans_lt (h3 ▸ h1))
    have hright : invR ℓ (ℓ b) = b := by
      refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun t hbt => ?_)
        (le_csInf (exists_le_clock h _) fun t ht => le_of_not_gt fun htb => ?_)
      · refine csInf_le (OrderBot.bddBelow _) (show ℓ b < ℓ t from ?_)
        set ε := min (t - b) (b - a) with hε
        have hε0 : 0 < ε := lt_min (tsub_pos_of_lt hbt) (tsub_pos_of_lt hab)
        have h1 := (h.supp b).1 hg.right ε hε0
        have h2 : a ≤ b - ε := le_tsub_of_add_le_right
          ((add_le_add_right (min_le_right _ _) a).trans_eq (add_tsub_cancel_of_le hab.le))
        have h3 : ℓ (b - ε) = ℓ b := by rw [hb]; exact hIcc ⟨h2, tsub_le_self⟩
        have h4 : b + ε ≤ t := (add_le_add_right (min_le_left _ _) b).trans_eq (add_tsub_cancel_of_le hbt.le)
        exact (h3 ▸ h1).trans_le (h.mono h4)
      · exact (lt_irrefl (ℓ b)) (lt_of_lt_of_le ht (h.mono htb.le))
    refine ⟨?_, hleft.symm, hright.symm⟩
    show invL ℓ (ℓ b) < invR ℓ (ℓ b)
    rwa [hleft, hright]
  · rintro ⟨hv, ha, hb⟩
    set v := ℓ b with hvdef
    have hab : a < b := by rw [ha, hb]; exact hv
    have hla : ℓ a = v := by rw [ha]; exact clock_invL h v
    have hconst : ∀ s ∈ Icc a b, ℓ s = v := fun s hs =>
      le_antisymm (h.mono hs.2) (hla ▸ h.mono hs.1)
    refine ⟨hab, ?_, ?_, fun t ht htF => ?_⟩
    · rcases eq_zero_or_pos (a := a) with h00 | hpos
      · rwa [h00]
      refine (h.supp a).2 fun ε hε => ?_
      have h1 : ℓ (a - ε) < v := clock_lt_of_lt_invL (ha ▸ tsub_lt_self hpos hε)
      exact h1.trans_le (hla ▸ h.mono le_self_add)
    · refine (h.supp b).2 fun ε hε => ?_
      have h1 : v < ℓ (b + ε) := lt_clock_of_invR_lt h (hb ▸ lt_add_of_pos_right b hε)
      exact lt_of_le_of_lt (h.mono tsub_le_self) h1
    · set ε := min (t - a) (b - t) with hε
      have hε0 : 0 < ε := lt_min (tsub_pos_of_lt ht.1) (tsub_pos_of_lt ht.2)
      have h1 := (h.supp t).1 htF ε hε0
      have h2 : a ≤ t - ε := le_tsub_of_add_le_right
        ((add_le_add_right (min_le_left _ _) a).trans_eq (add_tsub_cancel_of_le ht.1.le))
      have h3 : t + ε ≤ b := (add_le_add_right (min_le_right _ _) t).trans_eq (add_tsub_cancel_of_le ht.2.le)
      rw [hconst _ ⟨h2, tsub_le_self.trans ht.2.le⟩, hconst _ ⟨ht.1.le.trans le_self_add, h3⟩] at h1
      exact lt_irrefl _ h1

end MoT.Pf.S02_Gap

#print axioms MoT.Pf.S02_Gap.isGap_iff
