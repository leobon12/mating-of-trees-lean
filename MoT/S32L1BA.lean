import MoT.LevBasic
import MoT.Pf.S02_B3bL

/-!
# 32.L1b, part A: reversal of time at a fixed time

`Refl t C`: `C` is a countable dense set of times of `[0,t]` which `r ↦ t - r` maps to itself. `reversal`: for a Lévy process `X` the
process `r ↦ X_t - X_{t-r}` has on `[0,t]` the law of `X`. Events which are read along `C` can so be reversed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S32L1B

open MoT.Lev

/-- Countably many times of `[0,t]`, dense, with both ends, symmetric under `r ↦ t - r`. -/
structure Refl (t : ℝ≥0) (C : Set ℝ≥0) : Prop where
  count : C.Countable
  le : ∀ c ∈ C, c ≤ t
  symm : ∀ c ∈ C, t - c ∈ C
  zero : 0 ∈ C
  dense : ∀ a b, a < b → b ≤ t → ∃ c ∈ C, a < c ∧ c < b

theorem Refl.top {t : ℝ≥0} {C : Set ℝ≥0} (h : Refl t C) : t ∈ C := by simpa using h.symm 0 h.zero

theorem exists_refl {s t : ℝ≥0} (hst : s ≤ t) : ∃ C, Refl t C ∧ s ∈ C := by
  set D : Set ℝ≥0 := {0, s} ∪ range (TopologicalSpace.denseSeq ℝ≥0) with hD
  have hDc : D.Countable := ((countable_singleton s).insert 0).union (countable_range _)
  refine ⟨{c | c ≤ t ∧ (c ∈ D ∨ t - c ∈ D)}, ⟨?_, fun c hc => hc.1, fun c hc => ⟨tsub_le_self, ?_⟩, ⟨zero_le, .inl (.inl (.inl rfl))⟩, ?_⟩,
    ⟨hst, .inl (.inl (.inr rfl))⟩⟩
  · refine (hDc.union (hDc.image fun c => t - c)).mono fun c hc => ?_
    rcases hc.2 with h | h
    · exact .inl h
    · exact .inr ⟨_, h, tsub_tsub_cancel_of_le hc.1⟩
  · rw [tsub_tsub_cancel_of_le hc.1]
    exact hc.2.symm
  · intro a b hab hb
    obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open (isOpen_Ioo (a := a) (b := b)) (nonempty_Ioo.2 hab)
    exact ⟨_, ⟨hn.2.le.trans hb, .inl (.inr ⟨n, rfl⟩)⟩, hn.1, hn.2⟩

/-- What holds just after `u` holds at a time of `C`. -/
theorem Refl.right {t : ℝ≥0} {C : Set ℝ≥0} (h : Refl t C) {u e : ℝ≥0} (he : e ∈ C) (hue : u ≤ e) {q : ℝ≥0 → Prop}
    (hq : ∀ᶠ r in 𝓝[≥] u, q r) : ∃ r ∈ C, u ≤ r ∧ r ≤ e ∧ q r := by
  rcases hue.eq_or_lt with rfl | hlt
  · exact ⟨u, he, le_rfl, le_rfl, hq.self_of_nhdsWithin (mem_Ici.2 le_rfl)⟩
  · have h1 : ∀ᶠ r in 𝓝[>] u, q r := hq.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)
    obtain ⟨v, hv, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hlt).1 h1
    obtain ⟨r, hr, h2, h3⟩ := h.dense u (min v e) (lt_min hv hlt) ((min_le_right _ _).trans (h.le e he))
    exact ⟨r, hr, h2.le, (h3.trans_le (min_le_right _ _)).le, hsub ⟨h2, h3.trans_le (min_le_left _ _)⟩⟩

/-- What holds just before `u` holds at a time of `C`. -/
theorem Refl.left {t : ℝ≥0} {C : Set ℝ≥0} (h : Refl t C) {a u : ℝ≥0} (hau : a < u) (hut : u ≤ t) {q : ℝ≥0 → Prop}
    (hq : ∀ᶠ r in 𝓝[<] u, q r) : ∃ r ∈ C, a < r ∧ r < u ∧ q r := by
  obtain ⟨v, hv, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hau).1 hq
  obtain ⟨r, hr, h2, h3⟩ := h.dense (max v a) u (max_lt hv hau) hut
  exact ⟨r, hr, (le_max_right _ _).trans_lt h2, h3, hsub ⟨(le_max_left _ _).trans_lt h2, h3⟩⟩

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure P] in
/-- The increments of the reversed process are independent. -/
theorem indep_reversed (h : HasIndepIncrements X P) (t : ℝ≥0) : HasIndepIncrements (fun r ω => X t ω - X (t - r) ω) P := by
  intro n r hr
  have h1 := h n (fun i => t - r i.rev) fun i j hij => tsub_le_tsub_left (hr (Fin.rev_le_rev.2 hij)) t
  refine (h1.precomp (g := Fin.rev) Fin.rev_injective).congr fun i => .of_forall fun ω => ?_
  simp only [Fin.rev_succ, Fin.rev_castSucc, Fin.rev_rev]
  ring

/-- **Reversal of time.** -/
theorem reversal (hm : ∀ t, Measurable (X t)) (h : IsLevy X P) (t : ℝ≥0) :
    IdentDistrib (fun ω r => X t ω - X (t - r) ω) (fun ω r => X (min r t) ω) P P := by
  refine Pf.S02_B3bL.identDistrib_of_increments (X := fun r ω => X t ω - X (t - r) ω) (Y := fun r ω => X (min r t) ω)
    (fun r => (hm _).sub (hm _)) (fun r => hm _) (indep_reversed h.indep t) ?_ ?_ ?_ fun a b hab => ?_
  · intro n r hr
    exact h.indep n (fun i => min (r i) t) fun i j hij => min_le_min_right t (hr hij)
  · exact .of_forall fun ω => by simp
  · filter_upwards [h.zero] with ω h0
    simpa using h0
  · have h1 := h.stat (t - b) (t - a) (tsub_le_tsub_left hab t)
    have h2 := h.stat (min a t) (min b t) (min_le_min_right t hab)
    have he : t - a - (t - b) = min b t - min a t := by
      rcases le_total a t with ha | ha
      · rcases le_total b t with hb | hb
        · rw [min_eq_left ha, min_eq_left hb, tsub_tsub_tsub_cancel_left hb]
        · rw [min_eq_left ha, min_eq_right hb, tsub_eq_zero_of_le hb, tsub_zero]
      · rw [min_eq_right ha, min_eq_right (ha.trans hab), tsub_eq_zero_of_le ha]; simp
    rw [he] at h1
    have h3 := h1.trans h2.symm
    have he2 : (fun ω => (X t ω - X (t - b) ω) - (X t ω - X (t - a) ω)) = fun ω => X (t - a) ω - X (t - b) ω := by
      funext ω; ring
    rw [he2]
    exact h3

/-- Reversal of an event which is read along `C`. -/
theorem reversal_event (hm : ∀ t, Measurable (X t)) (h : IsLevy X P) {t : ℝ≥0} {A : Set (ℝ≥0 → ℝ)} (hA : MeasurableSet A) :
    P {ω | (fun r => X t ω - X (t - r) ω) ∈ A} = P {ω | (fun r => X (min r t) ω) ∈ A} :=
  (reversal hm h t).measure_mem_eq hA

end MoT.S32L1B
