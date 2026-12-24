import MoT.Anc11Def

/-!
# The zoom at a point of the plane, part A: the first radius at which an area is attained

The area of the open ball of radius `a` is continuous from the left in `a`. So whether the size `m` is attained can be read off the rational radii
(`lev_iff`), and `scaleOf` is a Borel function of the parameters (`measurable_scale`); it is always positive (`scale_pos`).
(`S11ZAA`, `S11ZA2B` do the same for lengths, which are continuous from the right.)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S11ZC

open Anc

/-- What is needed of the size `A` of the balls of radius less than `R`. -/
structure Lft (A : ℝ → ℝ≥0∞) (R : ℝ≥0∞) : Prop where
  mono : Monotone A
  left : ∀ a, 0 < a → A a ≤ ⨆ q : ℚ, if (0 : ℝ) < q ∧ (q : ℝ) < a then A q else 0
  small : ∀ a, 0 < a → ENNReal.ofReal a < R → A a < ⊤ → ∀ m, 0 < m → ∃ a₀ > 0, A a₀ < m

/-- The radii at which the size `m` is attained. -/
def lev (A : ℝ → ℝ≥0∞) (R m : ℝ≥0∞) : Set ℝ := {a : ℝ | 0 < a ∧ ENNReal.ofReal a < R ∧ A a = m}

variable {A : ℝ → ℝ≥0∞} {R m : ℝ≥0∞}

theorem scale_pos (h : Lft A R) (hm : 0 < m) (hm' : m < ⊤) : 0 < scaleOf A R m := by
  unfold scaleOf
  split_ifs with hn
  · obtain ⟨a, h0, h1, h2⟩ := hn
    obtain ⟨a₀, ha, hs⟩ := h.small a h0 h1 (h2 ▸ hm') m hm
    refine lt_of_lt_of_le ha (le_csInf ⟨a, h0, h1, h2⟩ fun x hx => ?_)
    by_contra hc
    exact absurd (hx.2.2.ge.trans (h.mono (not_le.1 hc).le)) (not_le.2 hs)
  · exact one_pos

/-- That the size `m` is attained is seen at the rational radii. -/
theorem lev_iff (h : Lft A R) (hm : 0 < m) : (lev A R m).Nonempty ↔
    (∃ q : ℚ, (0 : ℝ) < q ∧ ENNReal.ofReal q < R ∧ A q = m) ∨
      ((m ≤ ⨆ q : ℚ, if (0 : ℝ) < q ∧ A q < m then A q else 0) ∧ ∃ p : ℚ, (0 : ℝ) < p ∧ ENNReal.ofReal p < R ∧ m < A p) := by
  constructor
  · rintro ⟨a, h0, h1, h2⟩
    by_cases hq : ∃ q : ℚ, (0 : ℝ) < q ∧ ENNReal.ofReal q < R ∧ A q = m
    · exact Or.inl hq
    refine Or.inr ⟨?_, ?_⟩
    · refine h2.ge.trans ((h.left a h0).trans (iSup_mono fun q => ?_))
      split_ifs with hq1 hq2 hq2
      · exact le_rfl
      · refine absurd ⟨hq1.1, lt_of_le_of_ne ((h.mono hq1.2.le).trans h2.le) fun e => hq ⟨q, hq1.1, ?_, e⟩⟩ hq2
        exact (ENNReal.ofReal_le_ofReal hq1.2.le).trans_lt h1
      · exact zero_le
      · exact le_rfl
    · have hc : Tendsto (fun x : ℝ => ENNReal.ofReal x) (𝓝[>] a) (𝓝 (ENNReal.ofReal a)) :=
        (ENNReal.continuous_ofReal.tendsto a).mono_left nhdsWithin_le_nhds
      obtain ⟨x, hx, hx'⟩ := ((hc.eventually (gt_mem_nhds h1)).and self_mem_nhdsWithin).exists
      obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show a < x from hx')
      have hpR : ENNReal.ofReal p < R := (ENNReal.ofReal_le_ofReal hp2.le).trans_lt hx
      exact ⟨p, h0.trans hp1, hpR, lt_of_le_of_ne (h2.ge.trans (h.mono hp1.le)) fun e => hq ⟨p, h0.trans hp1, hpR, e.symm⟩⟩
  · rintro (⟨q, h0, h1, h2⟩ | ⟨hs, p, p0, p1, p2⟩)
    · exact ⟨q, h0, h1, h2⟩
    set S : Set ℝ := {x | ∃ q : ℚ, x = q ∧ (0 : ℝ) < q ∧ A q < m} with hS
    have hle : ∀ x ∈ S, x ≤ p := by
      rintro _ ⟨q, rfl, -, hq⟩
      by_contra hc
      exact absurd (hq.trans p2) (not_lt.2 (h.mono (not_le.1 hc).le))
    have hb : BddAbove S := ⟨p, hle⟩
    have hne : S.Nonempty := by
      by_contra hn
      refine absurd hm (not_lt.2 (hs.trans (iSup_le fun q => ?_)))
      split_ifs with hq
      · exact absurd ⟨_, q, rfl, hq⟩ hn
      · exact le_rfl
    have h0 : 0 < sSup S := by
      obtain ⟨x, hx⟩ := hne
      obtain ⟨q, rfl, hq, hq'⟩ := hx
      exact hq.trans_le (le_csSup hb ⟨q, rfl, hq, hq'⟩)
    refine ⟨sSup S, h0, (ENNReal.ofReal_le_ofReal (csSup_le hne hle)).trans_lt p1, le_antisymm ?_ ?_⟩
    · refine (h.left _ h0).trans (iSup_le fun q => ?_)
      split_ifs with hq
      · obtain ⟨_, ⟨q', rfl, -, h2⟩, h3⟩ := exists_lt_of_lt_csSup hne hq.2
        exact (h.mono h3.le).trans h2.le
      · exact zero_le
    · refine hs.trans (iSup_le fun q => ?_)
      split_ifs with hq
      · exact h.mono (le_csSup hb ⟨q, rfl, hq⟩)
      · exact zero_le

variable {Θ : Type} [MeasurableSpace Θ] {B : Θ → ℝ → ℝ≥0∞} {l : Θ → ℝ≥0∞}

theorem meas_ex {p : ℚ → Θ → Prop} (h : ∀ q, MeasurableSet {t | p q t}) : MeasurableSet {t | ∃ q, p q t} := by
  have e : {t | ∃ q, p q t} = ⋃ q, {t | p q t} := by ext t; simp
  rw [e]; exact MeasurableSet.iUnion h

theorem measurable_lev (hB : ∀ a, Measurable fun t => B t a) (hl : Measurable l) (h : ∀ t, Lft (B t) R) (h0 : ∀ t, 0 < l t) :
    MeasurableSet {t | (lev (B t) R (l t)).Nonempty} := by
  simp only [fun t => lev_iff (h t) (h0 t)]
  refine MeasurableSet.union ?_ (MeasurableSet.inter ?_ ?_)
  · exact meas_ex fun q => (MeasurableSet.const _).inter ((MeasurableSet.const _).inter (measurableSet_eq_fun (hB q) hl))
  · refine measurableSet_le hl (Measurable.iSup fun q => ?_)
    exact Measurable.ite ((MeasurableSet.const _).inter (measurableSet_lt (hB q) hl)) (hB q) measurable_const
  · exact meas_ex fun q => (MeasurableSet.const _).inter ((MeasurableSet.const _).inter (measurableSet_lt hl (hB q)))

theorem Lft.le {R' : ℝ≥0∞} (h : Lft A R) (hR : R' ≤ R) : Lft A R' :=
  ⟨h.mono, h.left, fun a h0 h1 => h.small a h0 (h1.trans_le hR)⟩

/-- **The scale is a Borel function of the parameters.** -/
theorem measurable_scale (hB : ∀ a, Measurable fun t => B t a) (hl : Measurable l) (h : ∀ t, Lft (B t) R) (h0 : ∀ t, 0 < l t) :
    Measurable fun t => scaleOf (B t) R (l t) := by
  refine measurable_of_Iio fun x => ?_
  have e : (fun t => scaleOf (B t) R (l t)) ⁻¹' Iio x = {t | (lev (B t) (min R (ENNReal.ofReal x)) (l t)).Nonempty} ∪
      ({t | (lev (B t) R (l t)).Nonempty}ᶜ ∩ {_t | 1 < x}) := by
    ext t
    show scaleOf (B t) R (l t) < x ↔ _
    unfold scaleOf
    have hsub : (lev (B t) (min R (ENNReal.ofReal x)) (l t)).Nonempty → (lev (B t) R (l t)).Nonempty :=
      fun ⟨a, ha⟩ => ⟨a, ha.1, ha.2.1.trans_le (min_le_left _ _), ha.2.2⟩
    have hbd : BddBelow (lev (B t) R (l t)) := ⟨0, fun a ha => ha.1.le⟩
    split_ifs with hn
    · have hn : (lev (B t) R (l t)).Nonempty := hn
      constructor
      · intro hlt
        obtain ⟨a, ha, hat⟩ := exists_lt_of_csInf_lt hn hlt
        exact Or.inl ⟨a, ha.1, lt_min ha.2.1 ((ENNReal.ofReal_lt_ofReal_iff (ha.1.trans hat)).2 hat), ha.2.2⟩
      · rintro (⟨a, ha⟩ | hc)
        · have hat := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha.1.le).1 (ha.2.1.trans_le (min_le_right _ _))
          exact (csInf_le hbd ⟨ha.1, ha.2.1.trans_le (min_le_left _ _), ha.2.2⟩).trans_lt hat
        · exact absurd hn hc.1
    · have hn : ¬(lev (B t) R (l t)).Nonempty := hn
      exact ⟨fun ht => Or.inr ⟨hn, ht⟩, fun ht => ht.elim (fun hc => absurd (hsub hc) hn) fun hc => hc.2⟩
  rw [e]
  exact (measurable_lev hB hl (fun t => (h t).le (min_le_left _ _)) h0).union ((measurable_lev hB hl h h0).compl.inter (MeasurableSet.const _))

end MoT.S11ZC
