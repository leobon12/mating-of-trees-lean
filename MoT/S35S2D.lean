import MoT.S33J1I

/-!
# Piece 35.S2, part D: the bank vector separates the places of a bank (deterministic)

`lowEnd`, `highEnd`: the ends of the bank `s` of the bead `i` on the whole bank. The bank vector shows the opening mark of the bead `i` before
`lowEnd`, the closing mark after `highEnd`, and between them a point of the open bank which determines the place.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S35S2

open MoT.For MoT.Zip MoT.Sk33

variable {γ : ℝ} {ch : RawChain HField} {s e : Side} {i j : ℕ} {y y' : ℝ}

/-- The length of the bank `s` of the beads before the bead `i`. -/
def pre (γ : ℝ) (ch : RawChain HField) (s : Side) (i : ℕ) : ℝ≥0∞ := ∑' j, if (ch j).isSome ∧ lab ch j < lab ch i then bankTotal γ (fieldAt ch j) s else 0

/-- The beginning and the end of the bank `s` of the bead `i`. -/
def lowEnd (γ : ℝ) (ch : RawChain HField) (s : Side) (i : ℕ) : ℝ := (pre γ ch s i).toReal
def highEnd (γ : ℝ) (ch : RawChain HField) (s : Side) (i : ℕ) : ℝ := (pre γ ch s i).toReal + (bankTotal γ (fieldAt ch i) s).toReal

theorem bankPos_pre (x : ℝ) : bankPos γ ch s i x = pre γ ch s i + bankLen γ (fieldAt ch i) s (Ioc 0 x) := rfl

variable {g : HField}

/-- The length of `(0, x]` on a bank: strictly increasing, and strictly less than the whole. -/
theorem bank_strict (hg : GoodBead γ g) (s : Side) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : bankLen γ g s (Ioc 0 a) < bankLen γ g s (Ioc 0 b) := by
  have h1 : bankLen γ g s (Ioc 0 b) = bankLen γ g s (Ioc 0 a) + bankLen γ g s (Ioc a b) := by
    rw [← measure_union (disjoint_left.2 fun z hz hz' => not_lt.2 hz.2 hz'.1) measurableSet_Ioc, Ioc_union_Ioc_eq_Ioc ha hab.le]
  have h2 : 0 < bankLen γ g s (Ioc a b) := by
    refine lt_of_lt_of_le ?_ (measure_mono Ioo_subset_Ioc_self)
    unfold bankLen
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.2 (show Ioo a b ⊆ Ioi 0 from fun z hz => ha.trans_lt hz.1), Measure.map_apply (measurable_const_mul _) measurableSet_Ioo,
      ← hg.whole]
    refine hg.diffuse.2 _ (subset_univ _) (isOpen_Ioo.preimage (continuous_const_mul _)) ⟨s.sign * ((a + b) / 2), ?_⟩
    show s.sign * (s.sign * ((a + b) / 2)) ∈ Ioo a b
    have : s.sign * (s.sign * ((a + b) / 2)) = (a + b) / 2 := by cases s <;> simp [Side.sign]
    rw [this]; constructor <;> linarith
  rw [h1]
  refine ENNReal.lt_add_right (ne_top_of_le_ne_top (hg.banks s).2.ne (measure_mono (subset_univ _))) h2.ne'

theorem bank_lt (hg : GoodBead γ g) (s : Side) {a : ℝ} (ha : 0 ≤ a) : bankLen γ g s (Ioc 0 a) < bankTotal γ g s :=
  (bank_strict hg s ha (lt_add_one a)).trans_le (measure_mono (subset_univ _))

/-- Every length below the whole one is reached, exactly. -/
theorem bank_reach (hg : GoodBead γ g) (s : Side) {l : ℝ≥0∞} (h0 : 0 < l) (hl : l < bankTotal γ g s) :
    ∃ q : ℝ, 0 < q ∧ bankLen γ g s (Ioc 0 q) = l ∧ {x | 0 < x ∧ l ≤ bankLen γ g s (Ioc 0 x)} = Ici q := by
  set ν := bankLen γ g s with hν
  have hfin : IsFiniteMeasure ν := ⟨(hg.banks s).2⟩
  have hat : ∀ x, ν {x} = 0 := fun x => by
    refine le_antisymm ((Measure.restrict_apply_le _ _).trans ?_) zero_le
    rw [Measure.map_apply (measurable_const_mul _) (measurableSet_singleton x), ← hg.whole]
    refine (measure_mono (t := {s.sign * x}) fun z hz => ?_).trans (hg.diffuse.1 _).le
    have hz : s.sign * z = x := hz
    show z = s.sign * x
    rw [← hz]; cases s <;> simp [Side.sign]
  have hneg : ν (Iic 0) = 0 := by
    rw [hν, bankLen, Measure.restrict_apply measurableSet_Iic]
    have : Iic (0 : ℝ) ∩ Ioi 0 = ∅ := by ext z; simp
    rw [this, measure_empty]
  have hI : ∀ x, 0 ≤ x → ν (Iic x) = ν (Ioc 0 x) := fun x hx => by
    rw [← Iic_union_Ioc_eq_Iic hx, measure_union (disjoint_left.2 fun z hz hz' => not_lt.2 (mem_Iic.1 hz) hz'.1) measurableSet_Ioc, hneg, zero_add]
  set q := S34J1.quant ν l with hq
  have h1 : ν (Iic q) = l := S34J1.mass_quant hat h0 hl
  have h2 : 0 < q := by
    by_contra h
    exact h0.ne' (h1 ▸ le_antisymm ((measure_mono (Iic_subset_Iic.2 (not_lt.1 h))).trans hneg.le) zero_le)
  have h3 : ν (Ioc 0 q) = l := by rw [← hI q h2.le, h1]
  refine ⟨q, h2, h3, ?_⟩
  ext x
  constructor
  · rintro ⟨h4, h5⟩
    by_contra h6
    exact absurd (bank_strict hg s h4.le (not_le.1 h6)) (not_lt.2 (h3.trans_le h5))
  · intro h4
    exact ⟨h2.trans_le h4, h3 ▸ measure_mono (Ioc_subset_Ioc_right h4)⟩

section Chain
variable (hG : GoodExt γ e ch) (hi : (ch i).isSome)
include hG hi

theorem pre_fin (s : Side) : pre γ ch s i < ⊤ := by
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun k => ?_) (hG.summable i hi)
  by_cases h1 : (ch k).isSome ∧ lab ch k < lab ch i
  · have hg := hG.bead k h1.1
    rw [ite_eq_left h1, ite_eq_left ⟨h1.1, h1.2.le⟩]
    have h2 : bankTotal γ (fieldAt ch k) s ≤ rootLen γ (fieldAt ch k) univ := by
      rw [hg.whole]
      refine (Measure.restrict_apply_le _ _).trans ?_
      rw [Measure.map_apply (measurable_const_mul _) MeasurableSet.univ, preimage_univ]
    refine h2.trans (ENNReal.ofReal_toReal fun h3 => ?_).ge
    have h4 := (hg.banks .left).2
    have h5 := (hg.banks .right).2
    have h6 := S33J1.good_perim (e := .left) hg
    have h7 : perim γ (fieldAt ch k) = 0 := by unfold perim; rw [h3, ENNReal.toReal_top]
    unfold bankA bankD at h6
    linarith [ENNReal.toReal_pos (hg.banks Side.left.opp).1.ne' (hg.banks Side.left.opp).2.ne,
      ENNReal.toReal_pos (hg.banks Side.left).1.ne' (hg.banks Side.left).2.ne]
  · rw [ite_eq_right h1]; exact zero_le

theorem low_lt_high (s : Side) : lowEnd γ ch s i < highEnd γ ch s i :=
  lt_add_of_pos_right _ (ENNReal.toReal_pos ((hG.bead i hi).banks s).1.ne' ((hG.bead i hi).banks s).2.ne)

theorem ofReal_low (s : Side) : ENNReal.ofReal (lowEnd γ ch s i) = pre γ ch s i := ENNReal.ofReal_toReal (pre_fin hG hi s).ne

theorem ofReal_high (s : Side) : ENNReal.ofReal (highEnd γ ch s i) = pre γ ch s i + bankTotal γ (fieldAt ch i) s := by
  unfold highEnd
  rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (pre_fin hG hi s).ne,
    ENNReal.ofReal_toReal ((hG.bead i hi).banks s).2.ne]

/-- Before the bead. -/
theorem vec_low (h : y ≤ lowEnd γ ch s i) : bankVec γ ch s y i = pt 0 := by
  unfold bankVec
  rw [ite_eq_left hi, ite_eq_left]
  rw [bankPos_pre, ← ofReal_low hG hi s]
  exact (ENNReal.ofReal_le_ofReal h).trans le_self_add

/-- After the bead. -/
theorem vec_high (h : highEnd γ ch s i ≤ y) : bankVec γ ch s y i = pole := by
  have h1 : pre γ ch s i + bankTotal γ (fieldAt ch i) s ≤ ENNReal.ofReal y := by rw [← ofReal_high hG hi s]; exact ENNReal.ofReal_le_ofReal h
  have h2 : ∀ x, 0 ≤ x → bankPos γ ch s i x < ENNReal.ofReal y := fun x hx => by
    rw [bankPos_pre]
    exact (ENNReal.add_lt_add_left (pre_fin hG hi s).ne (bank_lt (hG.bead i hi) s hx)).trans_le h1
  unfold bankVec
  rw [ite_eq_left hi, ite_eq_right (not_le.2 (h2 0 le_rfl)), ite_eq_right]
  rintro ⟨x, hx, h3⟩
  exact not_le.2 (h2 x (le_of_lt hx)) h3

/-- On the open bank of the bead: a point at a positive distance, which determines the place. -/
theorem vec_mid (h : y ∈ Ioo (lowEnd γ ch s i) (highEnd γ ch s i)) :
    ∃ q : ℝ, 0 < q ∧ bankVec γ ch s y i = realPt (s.sign * q) ∧ bankPos γ ch s i q = ENNReal.ofReal y := by
  have hg := hG.bead i hi
  have hP := (pre_fin hG hi s).ne
  have h0 : 0 ≤ lowEnd γ ch s i := ENNReal.toReal_nonneg
  have e1 : ENNReal.ofReal y = pre γ ch s i + ENNReal.ofReal (y - lowEnd γ ch s i) := by
    rw [← ofReal_low hG hi s, ← ENNReal.ofReal_add h0 (by linarith [h.1])]; congr 1; ring
  have h1 : 0 < ENNReal.ofReal (y - lowEnd γ ch s i) := ENNReal.ofReal_pos.2 (by linarith [h.1])
  have h2 : ENNReal.ofReal (y - lowEnd γ ch s i) < bankTotal γ (fieldAt ch i) s := by
    rw [← ENNReal.ofReal_toReal (hg.banks s).2.ne]
    refine (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos (hg.banks s).1.ne' (hg.banks s).2.ne)).2 ?_
    have := h.2; unfold highEnd at this; unfold lowEnd; linarith
  obtain ⟨q, q0, q1, q2⟩ := bank_reach hg s h1 h2
  have hiff : ∀ x, ENNReal.ofReal y ≤ bankPos γ ch s i x ↔ ENNReal.ofReal (y - lowEnd γ ch s i) ≤ bankLen γ (fieldAt ch i) s (Ioc 0 x) := fun x => by
    rw [bankPos_pre, e1]; exact ENNReal.add_le_add_iff_left hP
  refine ⟨q, q0, ?_, by rw [bankPos_pre, q1, e1]⟩
  unfold bankVec
  have hset : {x | 0 < x ∧ ENNReal.ofReal y ≤ bankPos γ ch s i x} = Ici q := by rw [← q2]; ext x; simp only [mem_ofPred_eq, hiff]
  rw [ite_eq_left hi, ite_eq_right, ite_eq_left ⟨q, q0, (hiff q).2 q1.ge⟩, hset, csInf_Ici]
  rw [hiff]
  simpa using h1

end Chain

theorem real_ne_pole (x : ℝ) : realPt x ≠ pole := OnePoint.coe_ne_infty _
theorem zero_ne_pole : pt 0 ≠ pole := OnePoint.coe_ne_infty _

theorem real_ne_zero {q : ℝ} (hq : 0 < q) (s : Side) : realPt (s.sign * q) ≠ pt 0 := fun h => by
  have h1 : ((s.sign * q : ℝ) : ℂ) = 0 := OnePoint.coe_injective h
  have h2 : s.sign * q = 0 := by exact_mod_cast h1
  cases s <;> simp [Side.sign] at h2 <;> linarith

theorem real_inj {a b : ℝ} (h : realPt a = realPt b) : a = b := by exact_mod_cast (OnePoint.coe_injective h : ((a : ℝ) : ℂ) = b)

/-- **The bank vector separates two places of one bank between which there is a point of a bead.** -/
theorem vec_inj (hG : GoodExt γ e ch) (hi : (ch i).isSome) (h1 : y < y') (h2 : y < highEnd γ ch s i) (h3 : lowEnd γ ch s i < y') :
    bankVec γ ch s y ≠ bankVec γ ch s y' := fun h => by
  have h := congrFun h i
  rcases le_or_gt y (lowEnd γ ch s i) with a | a
  · rw [vec_low hG hi a] at h
    rcases le_or_gt (highEnd γ ch s i) y' with b | b
    · rw [vec_high hG hi b] at h; exact zero_ne_pole h
    · obtain ⟨q, q0, q1, -⟩ := vec_mid hG hi ⟨h3, b⟩
      rw [q1] at h; exact real_ne_zero q0 s h.symm
  · obtain ⟨q, q0, q1, q2⟩ := vec_mid hG hi ⟨a, h2⟩
    rw [q1] at h
    rcases le_or_gt (highEnd γ ch s i) y' with b | b
    · rw [vec_high hG hi b] at h; exact real_ne_pole _ h
    · obtain ⟨q', q0', q1', q2'⟩ := vec_mid hG hi ⟨h3, b⟩
      rw [q1'] at h
      have h4 := real_inj h
      have h5 : q = q' := by cases s <;> simp [Side.sign] at h4 <;> linarith
      rw [← h5, q2] at q2'
      have := (ENNReal.ofReal_le_ofReal_iff (ENNReal.toReal_nonneg.trans a.le : (0 : ℝ) ≤ y)).1 q2'.ge
      linarith

/-- **The two banks meet in the marks only.** -/
theorem vec_opp (hG : GoodExt γ e ch) (hi : (ch i).isSome) (h : bankVec γ ch s y i = bankVec γ ch s.opp y' i) :
    (y ≤ lowEnd γ ch s i ∧ y' ≤ lowEnd γ ch s.opp i) ∨ (highEnd γ ch s i ≤ y ∧ highEnd γ ch s.opp i ≤ y') := by
  have hsgn : ∀ q q' : ℝ, 0 < q → 0 < q' → realPt (s.sign * q) ≠ realPt (s.opp.sign * q') := fun q q' h1 h2 h3 => by
    have := real_inj h3
    cases s <;> simp [Side.sign, Side.opp] at this <;> linarith
  rcases le_or_gt y (lowEnd γ ch s i) with a | a
  · rw [vec_low hG hi a] at h
    rcases le_or_gt y' (lowEnd γ ch s.opp i) with b | b
    · exact .inl ⟨a, b⟩
    · rcases le_or_gt (highEnd γ ch s.opp i) y' with c | c
      · rw [vec_high hG hi c] at h; exact absurd h zero_ne_pole
      · obtain ⟨q, q0, q1, -⟩ := vec_mid hG hi ⟨b, c⟩
        rw [q1] at h; exact absurd h.symm (real_ne_zero q0 _)
  · rcases le_or_gt (highEnd γ ch s i) y with a' | a'
    · rw [vec_high hG hi a'] at h
      rcases le_or_gt y' (lowEnd γ ch s.opp i) with b | b
      · rw [vec_low hG hi b] at h; exact absurd h.symm zero_ne_pole
      · rcases le_or_gt (highEnd γ ch s.opp i) y' with c | c
        · exact .inr ⟨a', c⟩
        · obtain ⟨q, q0, q1, -⟩ := vec_mid hG hi ⟨b, c⟩
          rw [q1] at h; exact absurd h.symm (real_ne_pole _)
    · obtain ⟨q, q0, q1, -⟩ := vec_mid hG hi ⟨a, a'⟩
      rw [q1] at h
      rcases le_or_gt y' (lowEnd γ ch s.opp i) with b | b
      · rw [vec_low hG hi b] at h; exact absurd h (real_ne_zero q0 _)
      · rcases le_or_gt (highEnd γ ch s.opp i) y' with c | c
        · rw [vec_high hG hi c] at h; exact absurd h (real_ne_pole _)
        · obtain ⟨q', q0', q1', -⟩ := vec_mid hG hi ⟨b, c⟩
          rw [q1'] at h; exact absurd h (hsgn q q' q0 q0')

end MoT.S35S2
