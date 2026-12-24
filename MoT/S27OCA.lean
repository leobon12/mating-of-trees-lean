import MoT.S29N3BE
import MoT.S16RBC

/-!
# Piece 27.O2, part A: the banks of a good chain of beads (deterministic)

`Good γ r`: the length of every bead is diffuse, positive on open sets, finite on initial pieces, and follows the dilations; different labels; finite
beginnings; no last position. Then the bank vector is continuous, injective and tends to `pole` in every coordinate, on both banks.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S27OC

open MoT.For MoT.S29N3B

variable {γ : ℝ} {r : RawChain HField} {t : Side} {i j : ℕ} {y y' : ℝ}

/-- The length of one bead. -/
structure Nic (γ : ℝ) (h : HField) : Prop where
  len : S16RB.Len γ h
  diffuse : diffuseSupport {0}ᶜ (qLen γ h)
  fin : ∀ s x, bankLen γ h s (Ioc 0 x) < ⊤

structure Good (γ : ℝ) (r : RawChain HField) : Prop where
  bead : ∀ i, (r i).isSome → Nic γ (fieldAt r i)
  labels : ∀ i j, (r i).isSome → (r j).isSome → lab r i = lab r j → i = j
  start : ∀ s i, (r i).isSome → S29N3B.before γ r s i < ⊤
  top : ∀ s (y : ℝ), ∃ i, (r i).isSome ∧ ENNReal.ofReal y < S29N3B.before γ r s i + bankTotal γ (fieldAt r i) s

theorem real_ne_pole (x : ℝ) : realPt x ≠ pole := OnePoint.coe_ne_infty _
theorem zero_ne_pole : pt 0 ≠ pole := OnePoint.coe_ne_infty _
theorem real_inj {a b : ℝ} (h : realPt a = realPt b) : a = b := by exact_mod_cast (OnePoint.coe_injective h : ((a : ℝ) : ℂ) = b)
theorem real_zero : realPt 0 = pt 0 := by simp [realPt]
theorem sign_inj {a b : ℝ} (h : t.sign * a = t.sign * b) : a = b := by cases t <;> simpa [Side.sign] using h
theorem sign_sign (x : ℝ) : t.sign * (t.sign * x) = x := by cases t <;> simp [Side.sign]

/-! ## The length on one bank -/

section One
variable {h : HField} (H : Nic γ h)
include H

theorem Nic.strict (s : Side) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : bankLen γ h s (Ioc 0 a) < bankLen γ h s (Ioc 0 b) := by
  have h1 : bankLen γ h s (Ioc 0 b) = bankLen γ h s (Ioc 0 a) + bankLen γ h s (Ioc a b) := by
    rw [← measure_union (disjoint_left.2 fun z hz hz' => not_lt.2 hz.2 hz'.1) measurableSet_Ioc, Ioc_union_Ioc_eq_Ioc ha hab.le]
  have h2 : 0 < bankLen γ h s (Ioc a b) := by
    refine lt_of_lt_of_le ?_ (measure_mono Ioo_subset_Ioc_self)
    rw [S16RB.bankLen_apply h s (fun z hz => ha.trans_lt hz.1) measurableSet_Ioo]
    refine H.diffuse.2 _ (fun z hz h0 => ?_) (isOpen_Ioo.preimage (continuous_const_mul _)) ⟨s.sign * ((a + b) / 2), ?_⟩
    · have h3 : s.sign * z ∈ Ioo a b := hz
      rw [show z = 0 from h0, mul_zero] at h3
      exact absurd h3.1 (not_lt.2 ha)
    · show s.sign * (s.sign * ((a + b) / 2)) ∈ Ioo a b
      rw [sign_sign]; constructor <;> linarith
  rw [h1]
  exact ENNReal.lt_add_right (H.fin s a).ne h2.ne'

/-- Every length which is not beyond the bank is reached. -/
theorem Nic.reach (s : Side) {l : ℝ≥0∞} {X : ℝ} (h0 : 0 < l) (hl : l < bankLen γ h s (Ioc 0 X)) : ∃ q : ℝ, 0 < q ∧ bankLen γ h s (Ioc 0 q) = l := by
  set ν := (bankLen γ h s).restrict (Ioc 0 X) with hν
  have hfin : IsFiniteMeasure ν := ⟨by rw [hν, Measure.restrict_apply MeasurableSet.univ, univ_inter]; exact H.fin s X⟩
  have hat : ∀ x, ν {x} = 0 := fun x => by
    refine le_antisymm ((Measure.restrict_apply_le _ _).trans ((Measure.restrict_apply_le _ _).trans ?_)) zero_le
    rw [Measure.map_apply (measurable_const_mul _) (measurableSet_singleton x)]
    refine (measure_mono (t := {s.sign * x}) fun z hz => ?_).trans (H.diffuse.1 _).le
    have hz : s.sign * z = x := hz
    show z = s.sign * x
    rw [← hz, sign_sign]
  have hI : ∀ x, ν (Iic x) = bankLen γ h s (Ioc 0 (min x X)) := fun x => by
    rw [hν, Measure.restrict_apply measurableSet_Iic]
    congr 1
    ext z; simp only [mem_inter_iff, mem_Iic, mem_Ioc, le_min_iff]; tauto
  have h1 : ν (Iic (S34J1.quant ν l)) = l :=
    S34J1.mass_quant hat h0 (by rw [hν, Measure.restrict_apply MeasurableSet.univ, univ_inter]; exact hl)
  rw [hI] at h1
  refine ⟨_, ?_, h1⟩
  by_contra h2
  rw [Ioc_eq_empty h2, measure_empty] at h1
  exact h0.ne h1

end One

/-! ## The coordinate of one bead -/

section Bead
variable (H : Good γ r) (hi : (r i).isSome)
include H hi

theorem pos_fin (t : Side) (x : ℝ) : bankPos γ r t i x < ⊤ := ENNReal.add_lt_top.2 ⟨H.start t i hi, (H.bead i hi).fin t x⟩

theorem pos_strict (t : Side) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : bankPos γ r t i a < bankPos γ r t i b :=
  ENNReal.add_lt_add_left (H.start t i hi).ne ((H.bead i hi).strict t ha hab)

omit H in
theorem vec_low (h : ENNReal.ofReal y ≤ before γ r t i) : bankVec γ r t y i = pt 0 := by
  unfold bankVec
  rw [ite_eq_left hi, ite_eq_left (by rwa [pos_zero])]

theorem vec_high (h : before γ r t i + bankTotal γ (fieldAt r i) t ≤ ENNReal.ofReal y) : bankVec γ r t y i = pole := by
  have h2 : ∀ x, 0 ≤ x → bankPos γ r t i x < ENNReal.ofReal y := fun x hx =>
    ((pos_strict H hi t hx (lt_add_one x)).trans_le ((le_iSup (bankPos γ r t i) _).trans_eq pos_sup)).trans_le h
  unfold bankVec
  rw [ite_eq_left hi, ite_eq_right (not_le.2 (h2 0 le_rfl)), ite_eq_right]
  rintro ⟨x, hx, h3⟩
  exact not_le.2 (h2 x (le_of_lt hx)) h3

/-- At a position which is reached at the distance `q`. -/
theorem vec_at {q : ℝ} (hq : 0 < q) (h : bankPos γ r t i q = ENNReal.ofReal y) : bankVec γ r t y i = realPt (t.sign * q) := by
  have hset : {x | 0 < x ∧ ENNReal.ofReal y ≤ bankPos γ r t i x} = Ici q := by
    ext x
    rw [← h]
    exact ⟨fun hx => not_lt.1 fun h' => not_lt.2 hx.2 (pos_strict H hi t hx.1.le h'), fun hx => ⟨hq.trans_le hx, S31B4.bankPos_mono r t i hx⟩⟩
  unfold bankVec
  rw [ite_eq_left hi, ite_eq_right (not_le.2 (by rw [← h]; exact pos_strict H hi t le_rfl hq)), ite_eq_left ⟨q, hq, h.ge⟩, hset, csInf_Ici]

theorem vec_mid (h : Inside γ r t i y) : ∃ q : ℝ, 0 < q ∧ bankVec γ r t y i = realPt (t.sign * q) ∧ bankPos γ r t i q = ENNReal.ofReal y := by
  obtain ⟨-, h1, h2⟩ := h
  have h2' := h2
  rw [← pos_sup] at h2
  obtain ⟨X, hX⟩ := lt_iSup_iff.1 h2
  have hb := (H.start t i hi).ne
  have e1 : ENNReal.ofReal y = before γ r t i + (ENNReal.ofReal y - before γ r t i) := (add_tsub_cancel_of_le h1.le).symm
  obtain ⟨q, q0, q1⟩ := (H.bead i hi).reach t (l := ENNReal.ofReal y - before γ r t i) (X := X) (tsub_pos_of_lt h1) (by
    refine (ENNReal.sub_lt_iff_lt_right hb h1.le).2 ?_
    rw [add_comm]; exact hX)
  have q2 : bankPos γ r t i q = ENNReal.ofReal y := by
    show before γ r t i + _ = _
    rw [q1, ← e1]
  exact ⟨q, q0, vec_at H hi q0 q2, q2⟩

/-- The three places. -/
theorem vec_cases (t : Side) (y : ℝ) : (ENNReal.ofReal y ≤ before γ r t i ∧ bankVec γ r t y i = pt 0) ∨
    (before γ r t i + bankTotal γ (fieldAt r i) t ≤ ENNReal.ofReal y ∧ bankVec γ r t y i = pole) ∨
    (Inside γ r t i y ∧ ∃ q : ℝ, 0 < q ∧ bankVec γ r t y i = realPt (t.sign * q) ∧ bankPos γ r t i q = ENNReal.ofReal y) := by
  rcases le_or_gt (ENNReal.ofReal y) (before γ r t i) with h | h
  · exact .inl ⟨h, vec_low hi h⟩
  rcases le_or_gt (before γ r t i + bankTotal γ (fieldAt r i) t) (ENNReal.ofReal y) with h' | h'
  · exact .inr (.inl ⟨h', vec_high H hi h'⟩)
  · exact .inr (.inr ⟨⟨hi, h, h'⟩, vec_mid H hi ⟨hi, h, h'⟩⟩)

end Bead

theorem real_ne_zero {q : ℝ} (hq : 0 < q) (t : Side) : realPt (t.sign * q) ≠ pt 0 := fun h => by
  rw [← real_zero, ← mul_zero t.sign] at h
  exact hq.ne' (sign_inj (real_inj h))

/-- The end of the bead before a later one. -/
theorem end_le (hi : (r i).isSome) (h : lab r i < lab r j) (t : Side) :
    before γ r t i + bankTotal γ (fieldAt r i) t ≤ before γ r t j := before_le hi h

/-! ## Continuity -/

/-- The point of the bank `t` at distance `e`. -/
def spot (t : Side) (e : ℝ≥0∞) : Sph := if e = ⊤ then pole else realPt (t.sign * e.toReal)

theorem spot_continuous (t : Side) : Continuous (spot t) := by
  refine continuous_iff_continuousAt.2 fun e => ?_
  by_cases he : e = ⊤
  · subst he
    show Tendsto (spot t) (𝓝 ⊤) (𝓝 (spot t ⊤))
    have e1 : spot t ⊤ = pole := ite_eq_left rfl
    rw [e1]
    intro U hU
    show ∀ᶠ u in 𝓝 ⊤, spot t u ∈ U
    obtain ⟨V, hVU, hV, hV0⟩ := mem_nhds_iff.1 hU
    have hK : IsCompact (pt ⁻¹' V)ᶜ := (OnePoint.isOpen_iff_of_mem hV0).1 hV |>.2
    obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    filter_upwards [lt_mem_nhds (show ENNReal.ofReal R < ⊤ from ENNReal.ofReal_lt_top)] with u hu
    refine hVU ?_
    by_cases hu' : u = ⊤
    · rw [hu', e1]; exact hV0
    · have h2 : spot t u = realPt (t.sign * u.toReal) := ite_eq_right hu'
      rw [h2]
      by_contra h3
      have h4 := hR ((t.sign * u.toReal : ℝ) : ℂ) h3
      rw [S31B4.norm_side t ENNReal.toReal_nonneg] at h4
      exact absurd hu (not_lt.2 (by rw [← ENNReal.ofReal_toReal hu']; exact ENNReal.ofReal_le_ofReal h4))
  · have h1 : ContinuousAt (fun u : ℝ≥0∞ => realPt (t.sign * u.toReal)) e := by
      have h2 : Continuous fun x : ℝ => realPt (t.sign * x) :=
        OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (continuous_const_mul _))
      exact h2.continuousAt.comp (ENNReal.tendsto_toReal he)
    refine h1.congr ?_
    filter_upwards [isOpen_ne.mem_nhds he] with u hu using (ite_eq_right hu).symm

/-- The distance from the opening mark of the bead `i` at the position `y`. -/
def far (γ : ℝ) (r : RawChain HField) (t : Side) (i : ℕ) (y : ℝ) : ℝ≥0∞ :=
  if ENNReal.ofReal y ≤ bankPos γ r t i 0 then 0
  else if ∃ x > 0, ENNReal.ofReal y ≤ bankPos γ r t i x then ENNReal.ofReal (sInf {x | 0 < x ∧ ENNReal.ofReal y ≤ bankPos γ r t i x}) else ⊤

theorem vec_eq_spot (hi : (r i).isSome) (y : ℝ) : bankVec γ r t y i = spot t (far γ r t i y) := by
  unfold bankVec far
  rw [ite_eq_left hi]
  split_ifs with h1 h2
  · simp [spot, real_zero]
  · rw [spot, ite_eq_right ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (Real.sInf_nonneg fun x hx => hx.1.le)]
  · simp [spot]

theorem far_mono (t : Side) (i : ℕ) : Monotone (far γ r t i) := fun y y' h => by
  have h0 := ENNReal.ofReal_le_ofReal h
  unfold far
  by_cases h1 : ENNReal.ofReal y ≤ bankPos γ r t i 0
  · rw [ite_eq_left h1]; exact zero_le
  rw [ite_eq_right h1, ite_eq_right fun h2 => h1 (h0.trans h2)]
  by_cases h2 : ∃ x > 0, ENNReal.ofReal y' ≤ bankPos γ r t i x
  · have h3 : ∃ x > 0, ENNReal.ofReal y ≤ bankPos γ r t i x := h2.imp fun x hx => ⟨hx.1, h0.trans hx.2⟩
    rw [ite_eq_left h2, ite_eq_left h3]
    obtain ⟨x, hx⟩ := h2
    exact ENNReal.ofReal_le_ofReal (csInf_le_csInf ⟨0, fun z hz => hz.1.le⟩ ⟨x, hx⟩ fun z hz => ⟨hz.1, h0.trans hz.2⟩)
  · rw [ite_eq_right h2]; exact le_top

theorem far_continuous (H : Good γ r) (hi : (r i).isSome) (t : Side) : Continuous (far γ r t i) := by
  refine (far_mono t i).continuous_of_denseRange (Dense.mono (s₁ := Iio (⊤ : ℝ≥0∞)) (fun e he => ?_)
    (show Dense (Iio (⊤ : ℝ≥0∞)) from fun e => by rw [closure_Iio' (a := (⊤ : ℝ≥0∞)) ⟨0, ENNReal.zero_lt_top⟩]; exact mem_Iic.2 le_top))
  have he : e ≠ ⊤ := ne_of_lt he
  rcases eq_or_ne e 0 with rfl | h0
  · exact ⟨0, by unfold far; rw [ite_eq_left (by simp)]⟩
  have hq : 0 < e.toReal := ENNReal.toReal_pos h0 he
  refine ⟨(bankPos γ r t i e.toReal).toReal, ?_⟩
  have hb : bankPos γ r t i e.toReal = ENNReal.ofReal (bankPos γ r t i e.toReal).toReal := (ENNReal.ofReal_toReal (pos_fin H hi t _).ne).symm
  have hset : {x | 0 < x ∧ bankPos γ r t i e.toReal ≤ bankPos γ r t i x} = Ici e.toReal := by
    ext x
    exact ⟨fun hx => not_lt.1 fun h' => not_lt.2 hx.2 (pos_strict H hi t hx.1.le h'), fun hx => ⟨hq.trans_le hx, S31B4.bankPos_mono r t i hx⟩⟩
  unfold far
  rw [← hb, ite_eq_right (not_le.2 (pos_strict H hi t le_rfl hq)), ite_eq_left ⟨_, hq, le_rfl⟩, hset, csInf_Ici, ENNReal.ofReal_toReal he]

theorem vec_off (hi : ¬ (r i).isSome) (y : ℝ) : bankVec γ r t y i = pt 0 := ite_eq_right hi

theorem vec_continuous (H : Good γ r) (t : Side) : Continuous (bankVec γ r t) := by
  refine continuous_pi fun i => ?_
  by_cases hi : (r i).isSome
  · rw [show (fun y => bankVec γ r t y i) = spot t ∘ far γ r t i from funext fun y => vec_eq_spot hi y]
    exact (spot_continuous t).comp (far_continuous H hi t)
  · rw [show (fun y => bankVec γ r t y i) = fun _ => pt 0 from funext fun y => vec_off hi y]
    exact continuous_const

theorem vec_start (t : Side) : bankVec γ r t 0 = fun _ => pt 0 := by
  funext i
  unfold bankVec
  split_ifs with h1 h2 h3
  · rfl
  · exact absurd (by simp) h2
  · exact absurd (by simp) h2
  · rfl

/-! ## Injectivity, and the end of the bank -/

theorem exists_inside (H : Good γ r) (t : Side) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : ∃ y ∈ Ioo a b, ∃ i, Inside γ r t i y := by
  have h1 := inside_ae (s := t) H.labels fun m hm => H.start t m hm
  rw [ae_restrict_iff' measurableSet_Ioi] at h1
  obtain ⟨y, hy, h2⟩ := S34J1.ex_of_ae h1 hab
  refine ⟨y, hy, ?_⟩
  rcases h2 (ha.trans_lt hy.1) with h3 | h3
  · exact h3
  · obtain ⟨i, hi, h4⟩ := H.top t y
    exact absurd h4 (h3 i hi).not_gt

theorem vec_ne (H : Good γ r) (t : Side) (h0 : 0 ≤ y) (h : y < y') : bankVec γ r t y ≠ bankVec γ r t y' := fun he => by
  obtain ⟨z, hz, i, hi, h1, h2⟩ := exists_inside H t h0 h
  have he := congrFun he i
  have hz0 : 0 < z := h0.trans_lt hz.1
  have a1 : ENNReal.ofReal y < ENNReal.ofReal z := (ENNReal.ofReal_lt_ofReal_iff hz0).2 hz.1
  have a2 : ENNReal.ofReal z < ENNReal.ofReal y' := (ENNReal.ofReal_lt_ofReal_iff (hz0.trans hz.2)).2 hz.2
  rcases vec_cases H hi t y with ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, q, q0, b2, b3⟩ <;>
    rcases vec_cases H hi t y' with ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, q', q0', c2, c3⟩ <;> rw [b2, c2] at he
  · exact absurd (h1.trans a2) (not_lt.2 c1)
  · exact zero_ne_pole he
  · exact real_ne_zero q0' t he.symm
  · exact zero_ne_pole he.symm
  · exact absurd (a1.trans h2) (not_lt.2 b1)
  · exact real_ne_pole _ he.symm
  · exact real_ne_zero q0 t he
  · exact real_ne_pole _ he
  · rw [sign_inj (real_inj he), c3] at b3
    exact absurd (a1.trans a2) (by rw [b3]; exact lt_irrefl _)

theorem vec_inj (H : Good γ r) (t : Side) : InjOn (bankVec γ r t) (Ici 0) := fun y hy y' hy' h => by
  rcases lt_trichotomy y y' with h1 | h1 | h1
  · exact absurd h (vec_ne H t hy h1)
  · exact h1
  · exact absurd h.symm (vec_ne H t hy' h1)

/-- Far out, every bead is passed. -/
theorem vec_end (H : Good γ r) (hi : (r i).isSome) (t : Side) : Tendsto (fun y => bankVec γ r t y i) atTop (𝓝 pole) := by
  have h1 : Tendsto (far γ r t i) atTop (𝓝 ⊤) := by
    refine tendsto_order.2 ⟨fun e he => ?_, fun e he => absurd he not_top_lt⟩
    obtain ⟨e', h1, h2⟩ := exists_between he
    have h3 : 0 < e'.toReal := ENNReal.toReal_pos (zero_le.trans_lt h1).ne' h2.ne
    filter_upwards [eventually_gt_atTop (bankPos γ r t i e'.toReal).toReal] with y hy
    have h4 : bankPos γ r t i e'.toReal < ENNReal.ofReal y := (ENNReal.lt_ofReal_iff_toReal_lt (pos_fin H hi t _).ne).2 hy
    unfold far
    rw [ite_eq_right (not_le.2 ((S31B4.bankPos_mono r t i h3.le).trans_lt h4))]
    split_ifs with h5
    · refine h1.trans_le ?_
      rw [← ENNReal.ofReal_toReal h2.ne]
      refine ENNReal.ofReal_le_ofReal (le_csInf h5 fun z hz => not_lt.1 fun h' => not_lt.2 hz.2 ((S31B4.bankPos_mono r t i h'.le).trans_lt h4))
    · exact he
  rw [show (fun y => bankVec γ r t y i) = spot t ∘ far γ r t i from funext fun y => vec_eq_spot hi y, show pole = spot t ⊤ from (ite_eq_left rfl).symm]
  exact ((spot_continuous t).tendsto ⊤).comp h1

end MoT.S27OC
