import MoT.S34J1J

/-!
# Piece 35.S3a, part B: a place of a bank of the chain is a boundary point of one bead (deterministic)

* `bank_point`: on one bead, the point at the length `t` from the opening mark on the bank `s` is the point at the length `b_left - t` (left) or
  `b_left + t` (right) from the root, counterclockwise.
* `before`: the length of the bank `s` of the beads before the bead `i`. `bank_at`: the place `before + t` of the bank is this point of the bead `i`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S35S3A

open MoT.For MoT.Zip MoT.Sk33 MoT.S34J1

variable {γ : ℝ} {g : HField} {s : Side} {t : ℝ}

/-- The length of the bank `s` as a number. -/
def tot (γ : ℝ) (g : HField) (s : Side) : ℝ := (bankTotal γ g s).toReal

theorem ofReal_tot (hg : GoodBead γ g) (s : Side) : ENNReal.ofReal (tot γ g s) = bankTotal γ g s := ENNReal.ofReal_toReal (hg.banks s).2.ne

theorem tot_pos (hg : GoodBead γ g) (s : Side) : 0 < tot γ g s := ENNReal.toReal_pos (hg.banks s).1.ne' (hg.banks s).2.ne

/-- The length to the left of `0`, and the whole length. -/
theorem lengths (hg : GoodBead γ g) : rootLen γ g (Iic 0) = bankTotal γ g .left ∧ rootLen γ g univ = bankTotal γ g .left + bankTotal γ g .right := by
  have e1 : Side.ray .left = Iio 0 := by ext y; simp [Side.ray, Side.sign]
  have e2 : Side.ray .right = Ioi 0 := by ext y; simp [Side.ray, Side.sign]
  have h1 : rootLen γ g (Iic 0) = bankTotal γ g .left := by
    rw [MoT.bankTotal_eq, ← hg.whole, e1, ← Iio_union_right]
    exact le_antisymm ((measure_union_le _ _).trans (by rw [hg.diffuse.1, add_zero])) (measure_mono subset_union_left)
  refine ⟨h1, ?_⟩
  rw [← h1, MoT.bankTotal_eq γ g .right, ← hg.whole, e2, ← measure_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi,
    Iic_union_Ioi]

theorem finite_len (hg : GoodBead γ g) : IsFiniteMeasure (rootLen γ g) :=
  ⟨by rw [(lengths hg).2]; exact ENNReal.add_lt_top.2 ⟨(hg.banks _).2, (hg.banks _).2⟩⟩

theorem perim_tot (hg : GoodBead γ g) : perim γ g = tot γ g .left + tot γ g .right := by
  unfold perim; rw [(lengths hg).2, ENNReal.toReal_add (hg.banks _).2.ne (hg.banks _).2.ne]; rfl

/-- The length of `(0, y]` on a bank, by the distribution function. -/
theorem bank_right (hg : GoodBead γ g) {y : ℝ} (hy : 0 < y) :
    bankLen γ g .right (Ioc 0 y) = ENNReal.ofReal ((rootLen γ g (Iic y)).toReal - tot γ g .left) := by
  have := finite_len hg
  have h1 : bankLen γ g .right (Ioc 0 y) = rootLen γ g (Ioc 0 y) := by
    unfold bankLen
    rw [Measure.restrict_apply measurableSet_Ioc, inter_eq_left.2 Ioc_subset_Ioi_self, Measure.map_apply (measurable_const_mul _) measurableSet_Ioc,
      ← hg.whole]
    congr 1; ext z; simp [Side.sign]
  have h2 : rootLen γ g (Iic y) = rootLen γ g (Iic 0) + rootLen γ g (Ioc 0 y) := by
    rw [← measure_union (disjoint_left.2 fun z hz hz' => not_lt.2 (mem_Iic.1 hz) hz'.1) measurableSet_Ioc, Iic_union_Ioc_eq_Iic hy.le]
  rw [h1, h2, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), (lengths hg).1]
  unfold tot
  rw [add_sub_cancel_left, ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem bank_left (hg : GoodBead γ g) {y : ℝ} (hy : 0 < y) :
    bankLen γ g .left (Ioc 0 y) = ENNReal.ofReal (tot γ g .left - (rootLen γ g (Iic (-y))).toReal) := by
  have := finite_len hg
  have h1 : bankLen γ g .left (Ioc 0 y) = rootLen γ g (Ico (-y) 0) := by
    unfold bankLen
    rw [Measure.restrict_apply measurableSet_Ioc, inter_eq_left.2 Ioc_subset_Ioi_self, Measure.map_apply (measurable_const_mul _) measurableSet_Ioc,
      ← hg.whole]
    congr 1; ext z
    simp only [Side.sign, mem_preimage, mem_Ioc, mem_Ico]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have : NullSingletonClass (rootLen γ g) := ⟨hg.diffuse.1⟩
  have h3 : rootLen γ g (Ico (-y) 0) = rootLen γ g (Ioc (-y) 0) := measure_congr Ico_ae_eq_Ioc
  have h2 : bankTotal γ g .left = rootLen γ g (Iic (-y)) + rootLen γ g (Ico (-y) 0) := by
    rw [h3, ← measure_union (disjoint_left.2 fun z hz hz' => not_lt.2 (mem_Iic.1 hz) hz'.1) measurableSet_Ioc,
      Iic_union_Ioc_eq_Iic (neg_nonpos.2 hy.le), (lengths hg).1]
  unfold tot
  rw [h1, h2, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), add_sub_cancel_left, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- The coordinate from the root, counterclockwise, of the point at the length `t` from the opening mark on the bank `s`. -/
def ccw (γ : ℝ) (g : HField) (s : Side) (t : ℝ) : ℝ := s.select (tot γ g .left - t) (tot γ g .left + t)

/-- **The point of a bank of one bead.** -/
theorem bank_point (hg : GoodBead γ g) (ht : t ∈ Ioo 0 (tot γ g s)) :
    (∃ y > 0, ENNReal.ofReal t ≤ bankLen γ g s (Ioc 0 y)) ∧
    realPt (s.sign * sInf {y | 0 < y ∧ ENNReal.ofReal t ≤ bankLen γ g s (Ioc 0 y)}) = bdryPt γ g (ccw γ g s t) := by
  have := finite_len hg
  set M := fun y : ℝ => (rootLen γ g (Iic y)).toReal with hM
  have hs : StrictMono M := dist_strict hg.diffuse
  have h0 : M 0 = tot γ g .left := by simp only [hM, (lengths hg).1]; rfl
  have hl := tot_pos hg .left
  have hr := tot_pos hg .right
  have hv : 0 < ccw γ g s t ∧ ENNReal.ofReal (ccw γ g s t) < rootLen γ g univ := by
    have e : rootLen γ g univ = ENNReal.ofReal (tot γ g .left + tot γ g .right) := by
      rw [ENNReal.ofReal_add hl.le hr.le, ofReal_tot hg, ofReal_tot hg, (lengths hg).2]
    rw [e, ENNReal.ofReal_lt_ofReal_iff (by linarith)]
    cases s <;> simp only [ccw, Side.select, ite_true, reduceCtorEq, ite_false] <;> constructor <;> linarith [ht.1, ht.2]
  set q := quant (rootLen γ g) (ENNReal.ofReal (ccw γ g s t)) with hq
  have hMq : M q = ccw γ g s t := by
    simp only [hM]
    rw [hq, mass_quant hg.diffuse.1 (ENNReal.ofReal_pos.2 hv.1) hv.2, ENNReal.toReal_ofReal hv.1.le]
  have hb : bdryPt γ g (ccw γ g s t) = realPt q := ite_eq_left hv
  have hS : {y | 0 < y ∧ ENNReal.ofReal t ≤ bankLen γ g s (Ioc 0 y)} = Ici (s.sign * q) ∧ 0 < s.sign * q := by
    cases s
    · have hq0 : q < 0 := hs.lt_iff_lt.1 (by rw [hMq, h0]; simp only [ccw, Side.select, ite_true]; linarith [ht.1])
      refine ⟨?_, by simp only [Side.sign]; linarith⟩
      ext y
      simp only [mem_ofPred_eq, mem_Ici, Side.sign]
      have key : 0 < y → (ENNReal.ofReal t ≤ bankLen γ g .left (Ioc 0 y) ↔ -y ≤ q) := fun hy => by
        rw [bank_left hg hy, ← hs.le_iff_le, hMq]
        have h1 : M (-y) < tot γ g .left := h0 ▸ hs (neg_lt_zero.2 hy)
        rw [ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 h1.le)]
        simp only [ccw, Side.select, ite_true, hM]
        constructor <;> intro h <;> linarith
      constructor
      · rintro ⟨h1, h2⟩; linarith [(key h1).1 h2]
      · intro h; exact ⟨by linarith, (key (by linarith)).2 (by linarith)⟩
    · have hq0 : 0 < q := hs.lt_iff_lt.1 (by rw [hMq, h0]; simp only [ccw, Side.select, reduceCtorEq, ite_false]; linarith [ht.1])
      refine ⟨?_, by simp only [Side.sign]; linarith⟩
      ext y
      simp only [mem_ofPred_eq, mem_Ici, Side.sign]
      have key : 0 < y → (ENNReal.ofReal t ≤ bankLen γ g .right (Ioc 0 y) ↔ q ≤ y) := fun hy => by
        rw [bank_right hg hy, ← hs.le_iff_le, hMq]
        have h1 : tot γ g .left < M y := h0 ▸ hs hy
        rw [ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 h1.le)]
        simp only [ccw, Side.select, reduceCtorEq, ite_false, hM]
        constructor <;> intro h <;> linarith
      constructor
      · rintro ⟨h1, h2⟩; linarith [(key h1).1 h2]
      · intro h; exact ⟨by linarith, (key (by linarith)).2 (by linarith)⟩
  refine ⟨⟨s.sign * q, hS.2, ?_⟩, ?_⟩
  · have : s.sign * q ∈ {y | 0 < y ∧ ENNReal.ofReal t ≤ bankLen γ g s (Ioc 0 y)} := by rw [hS.1]; exact mem_Ici.2 le_rfl
    exact this.2
  · rw [hS.1, csInf_Ici, hb]
    congr 1
    cases s <;> simp [Side.sign]

/-! ## The chain -/

variable {ch : RawChain HField} {i j : ℕ} {e : Side}

/-- The length of the bank `s` of the beads before the bead `i`. -/
def before (γ : ℝ) (ch : RawChain HField) (s : Side) (i : ℕ) : ℝ≥0∞ := ∑' j, if (ch j).isSome ∧ lab ch j < lab ch i then bankTotal γ (fieldAt ch j) s else 0

theorem bankPos_eq (y : ℝ) : bankPos γ ch s i y = before γ ch s i + bankLen γ (fieldAt ch i) s (Ioc 0 y) := rfl

theorem before_step (hj : (ch j).isSome) (h : lab ch j < lab ch i) : before γ ch s j + bankTotal γ (fieldAt ch j) s ≤ before γ ch s i := by
  unfold before
  rw [← tsum_ite_eq j fun k => bankTotal γ (fieldAt ch k) s, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun k => ?_
  by_cases hk : k = j
  · subst hk; simp [hj, h]
  · by_cases h1 : (ch k).isSome ∧ lab ch k < lab ch j
    · simp [hk, h1, h1.2.trans h]
    · simp only [hk, h1, ite_false, add_zero]; exact zero_le

theorem before_fin (hG : GoodExt γ e ch) (hi : (ch i).isSome) (s : Side) : before γ ch s i < ⊤ := by
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun k => ?_) (hG.summable i hi)
  by_cases h1 : (ch k).isSome ∧ lab ch k < lab ch i
  · have hg := hG.bead k h1.1
    rw [ite_eq_left h1, ite_eq_left ⟨h1.1, h1.2.le⟩, ← ofReal_tot hg, perim_tot hg]
    refine ENNReal.ofReal_le_ofReal ?_
    cases s
    · linarith [tot_pos hg .right]
    · linarith [tot_pos hg .left]
  · rw [ite_eq_right h1]; exact zero_le

/-- The bank up to a bead, with the bead, ends at `gluedEnd`. -/
theorem glued_eq (hG : GoodExt γ e ch) (hi : (ch i).isSome) :
    gluedEnd γ e ch i = (before γ ch e.opp i).toReal + tot γ (fieldAt ch i) e.opp := by
  have h1 : ⨆ y : ℝ, bankPos γ ch e.opp i y = before γ ch e.opp i + bankTotal γ (fieldAt ch i) e.opp := by
    have hm : Monotone fun y : ℝ => Ioc (0 : ℝ) y := fun y z h => Ioc_subset_Ioc_right h
    have hU : ⋃ y : ℝ, Ioc (0 : ℝ) y = Ioi 0 := by
      ext y; simp only [mem_iUnion, mem_Ioc, mem_Ioi]
      exact ⟨fun ⟨_, h1, _⟩ => h1, fun h1 => ⟨y, h1, le_rfl⟩⟩
    simp only [bankPos_eq]
    rw [← ENNReal.add_iSup, ← hm.measure_iUnion, hU]
    congr 1
    rw [bankTotal, bankLen, Measure.restrict_apply measurableSet_Ioi, inter_self, Measure.restrict_apply_univ]
  unfold gluedEnd
  rw [h1, ENNReal.toReal_add (before_fin hG hi _).ne ((hG.bead i hi).banks _).2.ne]; rfl

/-- **A place of a bank of the chain is a point of one bead.** -/
theorem bank_at (hG : GoodExt γ e ch) (hi : (ch i).isSome) (ht : t ∈ Ioo 0 (tot γ (fieldAt ch i) s)) :
    ((0 : ℝ), bankVec γ ch s ((before γ ch s i).toReal + t), fun _ _ => pole) = beadPt ch i (bdryPt γ (fieldAt ch i) (ccw γ (fieldAt ch i) s t)) := by
  have hg := hG.bead i hi
  have hB := (before_fin hG hi s).ne
  obtain ⟨hex, hpt⟩ := bank_point hg ht
  have hy : ENNReal.ofReal ((before γ ch s i).toReal + t) = before γ ch s i + ENNReal.ofReal t := by
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ht.1.le, ENNReal.ofReal_toReal hB]
  have ht0 : 0 < ENNReal.ofReal t := ENNReal.ofReal_pos.2 ht.1
  have hlt : before γ ch s i < before γ ch s i + ENNReal.ofReal t := ENNReal.lt_add_right hB ht0.ne'
  have hle : ENNReal.ofReal t ≤ bankTotal γ (fieldAt ch i) s := by rw [← ofReal_tot hg]; exact ENNReal.ofReal_le_ofReal ht.2.le
  have hz : ∀ k, bankPos γ ch s k 0 = before γ ch s k := fun k => by rw [bankPos_eq]; simp
  have hmax : ∀ k y, bankPos γ ch s k y ≤ before γ ch s k + bankTotal γ (fieldAt ch k) s := fun k y => by
    rw [bankPos_eq]; exact add_le_add le_rfl (measure_mono (subset_univ _))
  have hiff : ∀ y, before γ ch s i + ENNReal.ofReal t ≤ bankPos γ ch s i y ↔ ENNReal.ofReal t ≤ bankLen γ (fieldAt ch i) s (Ioc 0 y) := fun y => by
    rw [bankPos_eq]; exact ENNReal.add_le_add_iff_left hB
  unfold beadPt
  refine congrArg (Prod.mk (0 : ℝ)) (congrArg (fun a => (a, fun _ _ => pole)) (funext fun k => ?_))
  unfold bankVec
  rw [hy]
  by_cases hk : (ch k).isSome
  · rw [ite_eq_left hk]
    rcases lt_trichotomy (lab ch k) (lab ch i) with h | h | h
    · have h1 := before_step (γ := γ) (s := s) hk h
      have hki : k ≠ i := fun h2 => by rw [h2] at h; exact lt_irrefl _ h
      rw [ite_eq_right hki, ite_eq_left (show (ch k).isSome ∧ lab ch k < lab ch i from ⟨hk, h⟩), ite_eq_right (not_le.2 (((hz k).trans_le (le_self_add.trans h1)).trans_lt hlt)),
        ite_eq_right fun ⟨y, _, h2⟩ => not_le.2 (((hmax k y).trans h1).trans_lt hlt) h2]
    · obtain rfl := hG.labels k i hk hi h
      rw [ite_eq_left rfl, ite_eq_right (not_le.2 ((hz k).trans_lt hlt))]
      simp only [hiff]
      rw [ite_eq_left hex, hpt]
    · have h1 := before_step (γ := γ) (s := s) hi h
      have hki : k ≠ i := fun h2 => by rw [h2] at h; exact lt_irrefl _ h
      rw [ite_eq_right hki, ite_eq_right (show ¬ ((ch k).isSome ∧ lab ch k < lab ch i) from fun h2 => lt_asymm h h2.2), ite_eq_left ((add_le_add le_rfl hle).trans (h1.trans (hz k).ge))]
  · have hki : k ≠ i := fun h2 => hk (h2 ▸ hi)
    rw [ite_eq_right hk, ite_eq_right hki, ite_eq_right fun h => hk h.1]

end MoT.S35S3A
