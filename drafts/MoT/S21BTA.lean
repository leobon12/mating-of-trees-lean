import MoT.S21BRA
import MoT.Pf.S21_H4Def

/-!
# Bridge for 21.H3: the words of the two forms (task S21BT)

* `landing_of_mem`: the graph of the timed curve `b n` of a `HalfLift` is contained in `Sec21H.landing` (the converse is `S21BR.landing_read`).
* `eqvGen_halfSame_iff`: `Relation.EqvGen halfSame` is `SameHat`. The closed traversal intervals are disjoint (`HalfRead.disjoint`: a pinch is
  visited at one time of the half, and no time is on two beads), so `SameHat` is transitive.
* `chain_of_card`: if at most `M` times are linked to `s`, then `M` links are enough.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT.Sfc MoT.SkB MoT.Sec21H MoT.Pf.S19_N19_U MoT.Pf.S21_H4

namespace MoT.S21BT

/-! ## `SameHat` and `halfSame` -/

section Words

variable {γ : ℝ} {h : PlaneField} {c : Contour} {a : ℝ} {e : Side} {r : RawChain (Dec hWin 1)} {V : ℕ → Region}
  {F : ℕ → SphereMap} {b : ℕ → ℝ → Sph}

/-- The timed curve of a bead lands at its value, at every time of the closed traversal interval. -/
theorem landing_of_mem {U : Region} {p : Dec hWin 1} {G : SphereMap} {β : ℝ → Sph} (H : BeadLift γ h c a e U p G β)
    (h0 : beadTimes c a e U ⊆ Ici 0) {u : ℝ} (hu : u ∈ beadTimes c a e U) : (β u, u) ∈ landing c a e G := by
  obtain ⟨x, y, hG⟩ := H.chart
  have hcont : ContinuousWithinAt (fun s => (β s, s)) (outPath c a e ⁻¹' U) u :=
    ((H.cont u hu).mono subset_closure).prodMk continuousWithinAt_id
  refine hcont.mem_closure hu fun s hs => ?_
  have hsB : s ∈ beadTimes c a e U := subset_closure hs
  obtain ⟨h1, h2⟩ := H.maps s hsB
  refine ⟨h0 hsB, ?_, h2⟩
  by_contra hc
  exact chart_outside hG.1 (S21BR.pole_notMem H.comp) h1 hc (h2 ▸ hs)

theorem halfSame_of_sameHat (H : HalfLift γ h c a e r V F b) (R : HalfRead γ h c a e r V b) {u v : ℝ}
    (hS : SameHat c a e r V b u v) : halfSame c a e u v := by
  rcases hS with h1 | ⟨n, hn, hu, hv, huv⟩
  · exact Or.inl h1
  obtain ⟨⟨l, p⟩, hlp⟩ := Option.isSome_iff_exists.1 hn
  have hL := (H.entry n l p hlp).2
  have h0 := S21BR.beadTimes_nonneg R hn
  exact Or.inr ⟨V n, F n, p.2 0, hL.comp, ⟨hL.chart, hL.start, hL.finish, hL.trace, hL.block⟩, b n u,
    landing_of_mem hL h0 hu, huv ▸ landing_of_mem hL h0 hv⟩

theorem sameHat_trans (R : HalfRead γ h c a e r V b) {u v w : ℝ} (h1 : SameHat c a e r V b u v) (h2 : SameHat c a e r V b v w) :
    SameHat c a e r V b u w := by
  rcases h1 with rfl | ⟨n, hn, hu, hv, huv⟩
  · exact h2
  rcases h2 with rfl | ⟨m, hm, hv', hw, hvw⟩
  · exact Or.inr ⟨n, hn, hu, hv, huv⟩
  obtain rfl : n = m := by
    by_contra hnm
    exact disjoint_left.1 (R.disjoint n m hn hm hnm) hv hv'
  exact Or.inr ⟨n, hn, hu, hw, huv.trans hvw⟩

/-- **Equality in the half, their form and ours.** -/
theorem eqvGen_halfSame_iff (H : HalfLift γ h c a e r V F b) (R : HalfRead γ h c a e r V b) (hc : c.proper)
    (hs : Function.Surjective c.η) (hb : ∀ s t, s < t → ∃ z, ∃ ρ > 0, c.η ⁻¹' Metric.ball z ρ ⊆ Ioo s t) {u v : ℝ} :
    Relation.EqvGen (halfSame c a e) u v ↔ SameHat c a e r V b u v := by
  refine ⟨fun hS => ?_, fun hS => .rel _ _ (halfSame_of_sameHat H R hS)⟩
  induction hS with
  | rel u v hr => exact S21BR.sameHat_of_halfSame H hc hs hb hr
  | refl u => exact Or.inl rfl
  | symm u v _ ih => exact ih.symm
  | trans u v w _ _ ih1 ih2 => exact sameHat_trans R ih1 ih2

theorem image_eq_sideTimes (a : ℝ) (e : Side) : (fun w : ℝ => a + e.sign * w) '' Ici 0 = sideTimes a e := by
  ext t
  rw [mem_sideTimes]
  exact ⟨fun ⟨u, hu, h⟩ => ⟨u, hu, h.symm⟩, fun ⟨u, hu, h⟩ => ⟨u, hu, h.symm⟩⟩

end Words

/-! ## The number of links -/

section Chains

variable {z : C(ℝ, ℝ × ℝ)} {I J : Set ℝ}

theorem chain_mono (hIJ : I ⊆ J) (n : ℕ) : chain z I n ⊆ chain z J n := by
  induction n with
  | zero => exact fun p hp => ⟨hIJ hp.1, hp.2⟩
  | succ n ih =>
    rintro p (hp | ⟨t, h1, h2, h3, h4⟩)
    · exact Or.inl (ih hp)
    · exact Or.inr ⟨t, ih h1, hIJ h2, hIJ h3, h4⟩

theorem linkRel_mono (hIJ : I ⊆ J) : linkRel z I ⊆ linkRel z J := iUnion_mono fun n => chain_mono hIJ n

/-- If at most `M` times are linked to `s`, every one of them is joined to `s` by at most `M` links. -/
theorem chain_of_card {s : ℝ} {M : ℕ} (hM : {t | (s, t) ∈ linkRel z I}.encard ≤ M) {t : ℝ} (ht : (s, t) ∈ linkRel z I) :
    (s, t) ∈ chain z I M := by
  set S : Set ℝ := {t | (s, t) ∈ linkRel z I} with hS
  let C : ℕ → Set ℝ := fun n => {t | (s, t) ∈ chain z I n}
  have hfin : S.Finite := finite_of_encard_le_coe hM
  have hsI : s ∈ I := by
    obtain ⟨n, hn⟩ := mem_iUnion.1 ht
    clear hM hS hfin ht
    induction n generalizing t with
    | zero => exact hn.1
    | succ n ih =>
      rcases hn with hn | ⟨u, h1, -⟩
      · exact ih hn
      · exact ih h1
  have hCS : ∀ n, C n ⊆ S := fun n u hu => mem_iUnion.2 ⟨n, hu⟩
  have hstep : ∀ n, C n ⊆ C (n + 1) := fun n u hu => Or.inl hu
  -- a step without a new time is the end
  have stable : ∀ n, C (n + 1) = C n → C n = S := by
    intro n hn
    have h1 : ∀ m, C m ⊆ C n := by
      intro m
      induction m with
      | zero =>
        intro u hu
        have h0 : ∀ j, C 0 ⊆ C j := fun j => by
          induction j with
          | zero => exact Subset.rfl
          | succ j ih => exact ih.trans (hstep j)
        exact h0 n hu
      | succ m ih =>
        rintro u (hu | ⟨w, h1, h2⟩)
        · exact ih hu
        · exact hn ▸ (Or.inr ⟨w, ih h1, h2⟩ : u ∈ C (n + 1))
    refine (hCS n).antisymm fun u hu => ?_
    obtain ⟨m, hm⟩ := mem_iUnion.1 hu
    exact h1 m hm
  have grow : ∀ n, C n = S ∨ n + 1 ≤ (C n).ncard := by
    intro n
    induction n with
    | zero =>
      refine Or.inr ?_
      have : s ∈ C 0 := ⟨hsI, rfl⟩
      exact (ncard_pos (hfin.subset (hCS 0))).2 ⟨s, this⟩
    | succ n ih =>
      by_cases hn : C (n + 1) = C n
      · exact Or.inl (hn.trans (stable n hn))
      rcases ih with ih | ih
      · exact absurd ((hCS (n + 1)).antisymm (ih ▸ hstep n) |>.trans ih.symm) hn
      · have h1 : C n ⊂ C (n + 1) := (hstep n).ssubset_of_ne (Ne.symm hn)
        have := ncard_lt_ncard h1 (hfin.subset (hCS (n + 1)))
        exact Or.inr (by omega)
  rcases grow M with h1 | h1
  · exact (h1 ▸ (show t ∈ S from ht) : t ∈ C M)
  · have h2 : (C M).ncard ≤ S.ncard := ncard_le_ncard (hCS M) hfin
    rw [← hfin.cast_ncard_eq] at hM
    have h3 : S.ncard ≤ M := by exact_mod_cast hM
    omega

end Chains

end MoT.S21BT
