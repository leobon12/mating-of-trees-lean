import MoT.S08AB
import MoT.Num.N14Def

/-! # The gaps of the contacts are the excursions of the chord, and the clock as a function of the position -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal

namespace MoT.N14

open MoT MoT.Anc MoT.Anc8 MoT.S08A

variable {a : Stage} {T : ℝ≥0}

/-- The position of the chord at the time `t`. -/
def pos (a : Stage) (t : ℝ≥0) : ℝ := (a.η t).re

theorem pos_zero (h : Chord a) : pos a 0 = 0 := by simp [pos, h.start]

theorem zero_mem_zeros (h : Chord a) : (0 : ℝ≥0) ∈ zeros a := (mem_zeros h).2 (by simp [h.start])

theorem isClosed_zeros (h : Chord a) : IsClosed (zeros a) := by
  rw [h.zeros_eq]
  exact isClosed_eq (Complex.continuous_im.comp h.cont) continuous_const

theorem pos_lt (h : Chord a) {s t : ℝ≥0} (hst : s < t) (hs : s ∈ zeros a) (ht : t ∈ zeros a) : pos a s < pos a t :=
  h.re_lt hst ((mem_zeros h).1 hs) ((mem_zeros h).1 ht)

theorem pos_le (h : Chord a) {s t : ℝ≥0} (hst : s ≤ t) (hs : s ∈ zeros a) (ht : t ∈ zeros a) : pos a s ≤ pos a t := by
  rcases hst.lt_or_eq with h' | h'
  · exact (pos_lt h h' hs ht).le
  · rw [h']

theorem le_of_pos_le (h : Chord a) {s t : ℝ≥0} (hs : s ∈ zeros a) (ht : t ∈ zeros a) (hp : pos a s ≤ pos a t) : s ≤ t :=
  not_lt.1 fun h' => absurd (pos_lt h h' ht hs) (not_lt.2 hp)

theorem eta_eq_pos (h : Chord a) {t : ℝ≥0} (ht : t ∈ zeros a) : a.η t = (pos a t : ℂ) := real_eq ((mem_zeros h).1 ht)

theorem pos_mem_contacts (h : Chord a) {t : ℝ≥0} (h0 : 0 < t) (ht : t ∈ zeros a) : pos a t ∈ contacts a :=
  ⟨h.re_pos h0 ((mem_zeros h).1 ht), t, eta_eq_pos h ht⟩

theorem exists_of_mem_contacts (h : Chord a) {x : ℝ} (hx : x ∈ contacts a) : ∃ t ∈ zeros a, 0 < t ∧ pos a t = x := by
  obtain ⟨h0, t, e⟩ := hx
  have hz : t ∈ zeros a := (mem_zeros h).2 (by rw [e]; simp)
  have hp : pos a t = x := by rw [pos, e]; simp
  refine ⟨t, hz, pos_iff_ne_zero.2 fun ht => ?_, hp⟩
  rw [ht, pos_zero h] at hp
  exact h0.ne hp

theorem realGap_of_arcGap (h : Chord a) (g : ArcGap a T) : RealGap (contacts a) g.p g.q := by
  have h1 : g.1.1 ∈ zeros a := g.2.1.left
  have h2 : g.1.2 ∈ zeros a := g.2.1.right
  refine ⟨h.re_nonneg (gap_im₀ g h), gap_lt g h, ?_, pos_mem_contacts h (lt_of_le_of_lt zero_le g.2.1.lt) h2, ?_⟩
  · rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ g.1.1) with h0 | h0
    · exact Or.inl (show pos a g.1.1 = 0 by rw [← h0, pos_zero h])
    · exact Or.inr (pos_mem_contacts h h0 h1)
  · refine disjoint_left.2 fun x hx hc => ?_
    obtain ⟨-, t, e⟩ := hc
    exact gap_free g h hx t e

/-- Every gap of the contacts below a contact is an excursion completed before it. -/
theorem exists_arcGap (h : Chord a) (hT : T ∈ zeros a) {l r : ℝ} (hg : RealGap (contacts a) l r) (hr : r ≤ pos a T) :
    ∃ g : ArcGap a T, g.p = l ∧ g.q = r := by
  obtain ⟨hl0, hlr, hl, hrc, hd⟩ := hg
  obtain ⟨t1, ht1, -, e1⟩ := exists_of_mem_contacts h hrc
  obtain ⟨t0, ht0, e0⟩ : ∃ t ∈ zeros a, pos a t = l := by
    rcases hl with hl | hl
    · exact ⟨0, zero_mem_zeros h, by rw [pos_zero h, hl]⟩
    · obtain ⟨t, ht, -, e⟩ := exists_of_mem_contacts h hl
      exact ⟨t, ht, e⟩
  have h01 : t0 < t1 := by
    by_contra hc
    have := pos_le h (not_lt.1 hc) ht1 ht0
    rw [e0, e1] at this
    exact absurd hlr (not_lt.2 this)
  have h1T : t1 ≤ T := le_of_pos_le h ht1 hT (e1 ▸ hr)
  have hempty : ∀ t ∈ Ioo t0 t1, t ∉ zeros a := by
    intro s hs hz
    have hc := pos_mem_contacts h (lt_of_le_of_lt zero_le hs.1) hz
    refine disjoint_left.1 hd ⟨?_, ?_⟩ hc
    · rw [← e0]; exact pos_lt h hs.1 ht0 hz
    · rw [← e1]; exact pos_lt h hs.2 hz ht1
  exact ⟨⟨(t0, t1), ⟨h01, ht0, ht1, hempty⟩, h1T⟩, e0, e1⟩

theorem arcGap_p_injective (h : Chord a) : Function.Injective fun g : ArcGap a T => g.p := by
  intro g g' e
  have h1 : g.1.1 = g'.1.1 :=
    le_antisymm (le_of_pos_le h g.2.1.left g'.2.1.left (le_of_eq e))
      (le_of_pos_le h g'.2.1.left g.2.1.left (le_of_eq e.symm))
  have key : ∀ k k' : ArcGap a T, k.1.1 = k'.1.1 → k.1.2 ≤ k'.1.2 := by
    intro k k' e'
    by_contra hc
    refine k.2.1.empty k'.1.2 ⟨?_, not_le.1 hc⟩ k'.2.1.right
    rw [e']; exact k'.2.1.lt
  exact Subtype.ext (Prod.ext h1 (le_antisymm (key g g' h1) (key g' g h1.symm)))

/-- The first contact time at which the position is at least `y`. -/
def firstAt (a : Stage) (y : ℝ) : ℝ≥0 := sInf {t | t ∈ zeros a ∧ y ≤ pos a t}

theorem firstAt_mem (h : Chord a) {y : ℝ} (hT : T ∈ zeros a) (hy : y ≤ pos a T) :
    firstAt a y ∈ zeros a ∧ y ≤ pos a (firstAt a y) ∧ firstAt a y ≤ T := by
  have hc : IsClosed {t | t ∈ zeros a ∧ y ≤ pos a t} :=
    (isClosed_zeros h).inter (isClosed_le continuous_const (Complex.continuous_re.comp h.cont))
  have hm := hc.csInf_mem ⟨T, hT, hy⟩ (OrderBot.bddBelow _)
  exact ⟨hm.1, hm.2, csInf_le (OrderBot.bddBelow _) ⟨hT, hy⟩⟩

theorem firstAt_le_iff (h : Chord a) {y : ℝ} (hT : T ∈ zeros a) (hy : y ≤ pos a T) {t : ℝ≥0} (ht : t ∈ zeros a) :
    firstAt a y ≤ t ↔ y ≤ pos a t := by
  have hm := firstAt_mem h hT hy
  exact ⟨fun hle => hm.2.1.trans (pos_le h hle hm.1 ht), fun hle => csInf_le (OrderBot.bddBelow _) ⟨ht, hle⟩⟩

theorem firstAt_pos (h : Chord a) {t : ℝ≥0} (ht : t ∈ zeros a) : firstAt a (pos a t) = t := by
  refine le_antisymm (csInf_le (OrderBot.bddBelow _) ⟨ht, le_rfl⟩) ?_
  have hm := firstAt_mem h ht le_rfl
  exact le_of_pos_le h ht hm.1 hm.2.1

/-- A time off the contacts lies in an excursion. -/
theorem exists_gap_of_not_mem (h : Chord a) (hT : T ∈ zeros a) {t : ℝ≥0} (htT : t ≤ T) (ht : t ∉ zeros a) :
    ∃ g : ArcGap a T, t ∈ Ioo g.1.1 g.1.2 := by
  have hc0 : IsClosed (zeros a ∩ Iic t) := (isClosed_zeros h).inter isClosed_Iic
  have hc1 : IsClosed (zeros a ∩ Ici t) := (isClosed_zeros h).inter isClosed_Ici
  have ht' : t < T := htT.lt_of_ne fun e => ht (e ▸ hT)
  have h0 := hc0.csSup_mem ⟨0, zero_mem_zeros h, show (0 : ℝ≥0) ≤ t from zero_le⟩ ⟨t, fun _ hx => hx.2⟩
  have h1 := hc1.csInf_mem ⟨T, hT, ht'.le⟩ (OrderBot.bddBelow _)
  set t0 := sSup (zeros a ∩ Iic t) with e0
  set t1 := sInf (zeros a ∩ Ici t) with e1
  have h0t : t0 < t := lt_of_le_of_ne h0.2 fun e => ht (e ▸ h0.1)
  have ht1 : t < t1 := lt_of_le_of_ne h1.2 fun e => ht (e ▸ h1.1)
  refine ⟨⟨(t0, t1), ⟨h0t.trans ht1, h0.1, h1.1, fun s hs hz => ?_⟩, ?_⟩, h0t, ht1⟩
  · rcases le_or_gt s t with hst | hst
    · have : s ≤ t0 := le_csSup ⟨t, fun _ hx => hx.2⟩ ⟨hz, hst⟩
      exact absurd hs.1 (not_lt.2 this)
    · have : t1 ≤ s := csInf_le (OrderBot.bddBelow _) ⟨hz, hst.le⟩
      exact absurd hs.2 (not_lt.2 this)
  · exact csInf_le (OrderBot.bddBelow _) ⟨hT, ht'.le⟩

/-- A clock in reverse order, seen as a function of the position. -/
def posClock (a : Stage) (T : ℝ≥0) (lam : ℝ≥0 → ℝ≥0) (y : ℝ) : ℝ := lam (firstAt a (min y (pos a T)))

theorem posClock_antitone (h : Chord a) (hT : T ∈ zeros a) {lam : ℝ≥0 → ℝ≥0} (hl : Antitone lam) :
    Antitone (posClock a T lam) := by
  intro x y hxy
  have hm := firstAt_mem h hT (min_le_right y (pos a T))
  have : firstAt a (min x (pos a T)) ≤ firstAt a (min y (pos a T)) :=
    (firstAt_le_iff h hT (min_le_right _ _) hm.1).2 ((min_le_min_right _ hxy).trans hm.2.1)
  exact NNReal.coe_le_coe.2 (hl this)

theorem posClock_pos (h : Chord a) {lam : ℝ≥0 → ℝ≥0} {t : ℝ≥0} (ht : t ∈ zeros a) (htT : t ≤ T) (hT : T ∈ zeros a) :
    posClock a T lam (pos a t) = lam t := by
  rw [posClock, min_eq_left (pos_le h htT ht hT), firstAt_pos h ht]

theorem posClock_of_ge (h : Chord a) (hT : T ∈ zeros a) {lam : ℝ≥0 → ℝ≥0} (h0 : lam T = 0) {y : ℝ} (hy : pos a T ≤ y) :
    posClock a T lam y = 0 := by
  rw [posClock, min_eq_right hy, firstAt_pos h hT, h0, NNReal.coe_zero]

/-- The clock is continuous in the position, since it does not move during an excursion. -/
theorem posClock_continuous (h : Chord a) (hT : T ∈ zeros a) {lam : ℝ≥0 → ℝ≥0} (hc : Continuous lam) (hl : Antitone lam)
    (h0 : lam T = 0) (hflat : ∀ g : ArcGap a T, ∀ v ∈ Icc g.1.1 g.1.2, lam v = lam g.1.1) :
    Continuous (posClock a T lam) := by
  have hmaps : ∀ y, posClock a T lam y ∈ Icc (0 : ℝ) (lam 0) := fun y =>
    ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.2 (hl zero_le)⟩
  set F : ℝ → Icc (0 : ℝ) (lam 0) := fun y => ⟨posClock a T lam y, hmaps y⟩ with hF
  have hsurj : Function.Surjective F := by
    rintro ⟨c, hc0, hc1⟩
    have hivt : c ∈ (fun t : ℝ≥0 => (lam t : ℝ)) '' Icc 0 T := by
      refine intermediate_value_Icc' zero_le (NNReal.continuous_coe.comp hc).continuousOn ⟨?_, hc1⟩
      show (lam T : ℝ) ≤ c
      rw [h0]; exact hc0
    obtain ⟨t, ht, e⟩ := hivt
    by_cases hz : t ∈ zeros a
    · exact ⟨pos a t, Subtype.ext ((posClock_pos h hz ht.2 hT).trans e)⟩
    · obtain ⟨g, hg⟩ := exists_gap_of_not_mem h hT ht.2 hz
      refine ⟨pos a g.1.1, Subtype.ext ?_⟩
      show posClock a T lam (pos a g.1.1) = c
      rw [posClock_pos h g.2.1.left (g.2.1.lt.le.trans g.2.2) hT, ← hflat g t (Ioo_subset_Icc_self hg)]
      exact e
  have hanti : Antitone F := fun x y hxy => posClock_antitone h hT hl hxy
  have : Continuous F := by
    have hm : Monotone fun y => F (-y) := fun x y hxy => hanti (neg_le_neg hxy)
    have hs : Function.Surjective fun y => F (-y) := hsurj.comp neg_surjective
    have := (hm.continuous_of_surjective hs).comp continuous_neg
    simpa [Function.comp_def] using this
  have h2 : Continuous fun y => (F y : ℝ) := continuous_subtype_val.comp this
  exact h2

end MoT.N14
