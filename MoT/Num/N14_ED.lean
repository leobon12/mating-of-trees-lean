import MoT.Num.N14_EA

/-! # A countable condition on normalized counts which implies their vague convergence -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace MoT.N14

/-- The normalized count at level `ε`. -/
def cm (α K : ℝ) (ν : ℝ → Measure ℝ) (ε : ℝ) : Measure ℝ := ENNReal.ofReal (ε ^ α / K) • ν ε

/-- The countable sequence of levels. -/
def ek (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

theorem ek_pos (k : ℕ) : 0 < ek k := by unfold ek; positivity

theorem tendsto_ek : Tendsto ek atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall ek_pos⟩

/-- The upper limit of the normalized counts of `[y, b)` along the levels `ek`. -/
def lsup (α K : ℝ) (ν : ℝ → Measure ℝ) (y b : ℝ) : ℝ≥0∞ :=
  limsup (fun k => cm α K ν (ek k) (Ico y b)) atTop

/-- The condition: the counts of rational intervals below `B` converge, the limit is small on short intervals away from `0`, and bounded. -/
structure CCond (α K : ℝ) (ν : ℝ → Measure ℝ) (B : ℚ) : Prop where
  lim : ∀ y b : ℚ, 0 < y → y ≤ b → b ≤ B →
    liminf (fun k => cm α K ν (ek k) (Ico (y : ℝ) b)) atTop = lsup α K ν y b
  cont : ∀ N n : ℕ, ∃ m : ℕ, ∀ y b : ℚ, 1 / ((N : ℚ) + 1) ≤ y → y ≤ b → b ≤ B → b - y ≤ 1 / ((m : ℚ) + 1) →
    lsup α K ν y b ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1))
  bdd : ∃ M : ℕ, ∀ y b : ℚ, 0 < y → y ≤ b → b ≤ B → lsup α K ν y b ≤ M

theorem measurableSet_ccond {X : Type*} [MeasurableSpace X] {α K : ℝ} {ν : X → ℝ → Measure ℝ} (B : ℚ)
    (h : ∀ k (y b : ℝ), Measurable fun x => cm α K (ν x) (ek k) (Ico y b)) :
    MeasurableSet {x | CCond α K (ν x) B} := by
  have hs : ∀ y b : ℝ, Measurable fun x => lsup α K (ν x) y b := fun y b => Measurable.limsup fun k => h k y b
  have hi : ∀ y b : ℝ, Measurable fun x => liminf (fun k => cm α K (ν x) (ek k) (Ico y b)) atTop :=
    fun y b => Measurable.liminf fun k => h k y b
  have e : {x | CCond α K (ν x) B} =
      (⋂ (y : ℚ) (b : ℚ) (_ : 0 < y) (_ : y ≤ b) (_ : b ≤ B),
        {x | liminf (fun k => cm α K (ν x) (ek k) (Ico (y : ℝ) b)) atTop = lsup α K (ν x) y b}) ∩
      (⋂ (N : ℕ) (n : ℕ), ⋃ m : ℕ, ⋂ (y : ℚ) (b : ℚ) (_ : 1 / ((N : ℚ) + 1) ≤ y) (_ : y ≤ b) (_ : b ≤ B)
        (_ : b - y ≤ 1 / ((m : ℚ) + 1)), {x | lsup α K (ν x) y b ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1))}) ∩
      (⋃ M : ℕ, ⋂ (y : ℚ) (b : ℚ) (_ : 0 < y) (_ : y ≤ b) (_ : b ≤ B), {x | lsup α K (ν x) y b ≤ M}) := by
    ext x
    simp only [mem_inter_iff, mem_iInter, mem_iUnion]
    exact ⟨fun c => ⟨⟨c.lim, c.cont⟩, c.bdd⟩, fun c => ⟨c.1.1, c.1.2, c.2⟩⟩
  rw [e]
  refine (MeasurableSet.inter ?_ ?_).inter ?_
  · exact .iInter fun y => .iInter fun b => .iInter fun _ => .iInter fun _ => .iInter fun _ =>
      measurableSet_eq_fun (hi _ _) (hs _ _)
  · exact .iInter fun N => .iInter fun n => .iUnion fun m => .iInter fun y => .iInter fun b => .iInter fun _ =>
      .iInter fun _ => .iInter fun _ => .iInter fun _ => measurableSet_le (hs _ _) measurable_const
  · exact .iUnion fun M => .iInter fun y => .iInter fun b => .iInter fun _ => .iInter fun _ => .iInter fun _ =>
      measurableSet_le (hs _ _) measurable_const

/-- The condition follows from a continuous limit. -/
theorem ccond_of_tendsto {α K : ℝ} {ν : ℝ → Measure ℝ} {B : ℚ} {H : ℝ → ℝ} (hH : Continuous H) (ha : Antitone H)
    (h : ∀ y b : ℚ, 0 < y → y ≤ b → b ≤ B →
      Tendsto (fun ε => cm α K ν ε (Ico (y : ℝ) b)) (𝓝[>] 0) (𝓝 (ENNReal.ofReal (H y - H b)))) :
    CCond α K ν B := by
  have hk : ∀ y b : ℚ, 0 < y → y ≤ b → b ≤ B →
      Tendsto (fun k => cm α K ν (ek k) (Ico (y : ℝ) b)) atTop (𝓝 (ENNReal.ofReal (H y - H b))) :=
    fun y b h1 h2 h3 => (h y b h1 h2 h3).comp tendsto_ek
  have hs : ∀ y b : ℚ, 0 < y → y ≤ b → b ≤ B → lsup α K ν y b = ENNReal.ofReal (H y - H b) :=
    fun y b h1 h2 h3 => (hk y b h1 h2 h3).limsup_eq
  refine ⟨fun y b h1 h2 h3 => ?_, fun N n => ?_, ?_⟩
  · rw [hs y b h1 h2 h3, (hk y b h1 h2 h3).liminf_eq]
  · have hu : UniformContinuousOn H (Icc (1 / ((N : ℝ) + 1)) B) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hH.continuousOn
    obtain ⟨d, hd, hd'⟩ := Metric.uniformContinuousOn_iff.1 hu (1 / ((n : ℝ) + 1)) (by positivity)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hd
    refine ⟨m, fun y b h1 h2 h3 h4 => ?_⟩
    have hy : 0 < y := lt_of_lt_of_le (by positivity) h1
    rw [hs y b hy h2 h3]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1' : 1 / ((N : ℝ) + 1) ≤ (y : ℝ) := by
      have := (Rat.cast_le (K := ℝ)).2 h1
      push_cast at this
      exact this
    have h2' : (y : ℝ) ≤ b := Rat.cast_le.2 h2
    have h3' : (b : ℝ) ≤ B := Rat.cast_le.2 h3
    have h4' : (b : ℝ) - y ≤ 1 / ((m : ℝ) + 1) := by
      have := (Rat.cast_le (K := ℝ)).2 h4
      push_cast at this
      exact this
    have := hd' y ⟨h1', h2'.trans h3'⟩ b ⟨h1'.trans h2', h3'⟩ (by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h2')]; exact h4'.trans_lt hm)
    rw [Real.dist_eq] at this
    exact (le_abs_self _).trans this.le
  · obtain ⟨M, hM⟩ := exists_nat_ge (H 0 - H B)
    refine ⟨M, fun y b h1 h2 h3 => ?_⟩
    rw [hs y b h1 h2 h3, ← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal (le_trans (sub_le_sub (ha ?_) (ha ?_)) hM)
    · exact_mod_cast h1.le
    · exact_mod_cast h3

variable {α K : ℝ} {ν : ℝ → Measure ℝ} {B : ℚ}

/-- The limit of the counts of `[x, B)`. -/
def tl (α K : ℝ) (ν : ℝ → Measure ℝ) (B : ℚ) (x : ℝ) : ℝ :=
  sSup ((fun y : ℚ => (lsup α K ν y B).toReal) '' {y : ℚ | 0 < y ∧ x ≤ y ∧ y ≤ B})

namespace CCond

variable (C : CCond α K ν B)
include C

theorem ne_top {y b : ℚ} (h1 : 0 < y) (h2 : y ≤ b) (h3 : b ≤ B) : lsup α K ν y b ≠ ⊤ := by
  obtain ⟨M, hM⟩ := C.bdd
  exact ne_top_of_le_ne_top (ENNReal.natCast_ne_top M) (hM y b h1 h2 h3)

theorem tendsto {y b : ℚ} (h1 : 0 < y) (h2 : y ≤ b) (h3 : b ≤ B) :
    Tendsto (fun k => cm α K ν (ek k) (Ico (y : ℝ) b)) atTop (𝓝 (lsup α K ν y b)) :=
  tendsto_of_liminf_eq_limsup (C.lim y b h1 h2 h3) rfl

theorem add {y b d : ℚ} (h1 : 0 < y) (h2 : y ≤ b) (h3 : b ≤ d) (h4 : d ≤ B) :
    lsup α K ν y d = lsup α K ν y b + lsup α K ν b d := by
  refine tendsto_nhds_unique (C.tendsto h1 (h2.trans h3) h4) ?_
  refine ((C.tendsto h1 h2 (h3.trans h4)).add (C.tendsto (h1.trans_le h2) h3 h4)).congr fun k => ?_
  have h2' : (y : ℝ) ≤ b := Rat.cast_le.2 h2
  have h3' : (b : ℝ) ≤ d := Rat.cast_le.2 h3
  rw [← measure_union (Ico_disjoint_Ico_same) measurableSet_Ico, Ico_union_Ico_eq_Ico h2' h3']

theorem bddT (x : ℝ) : BddAbove ((fun y : ℚ => (lsup α K ν y B).toReal) '' {y : ℚ | 0 < y ∧ x ≤ y ∧ y ≤ B}) := by
  obtain ⟨M, hM⟩ := C.bdd
  refine ⟨M, ?_⟩
  rintro _ ⟨y, ⟨h1, -, h3⟩, rfl⟩
  exact ENNReal.toReal_le_of_le_ofReal M.cast_nonneg (by rw [ENNReal.ofReal_natCast]; exact hM y B h1 h3 le_rfl)

theorem tl_nonneg (x : ℝ) : 0 ≤ tl α K ν B x :=
  Real.sSup_nonneg (by rintro _ ⟨y, -, rfl⟩; exact ENNReal.toReal_nonneg)

theorem le_tl {x : ℝ} {y : ℚ} (h1 : 0 < y) (h2 : x ≤ y) (h3 : y ≤ B) : (lsup α K ν y B).toReal ≤ tl α K ν B x :=
  le_csSup (C.bddT x) ⟨y, ⟨h1, h2, h3⟩, rfl⟩

theorem tl_anti : Antitone (tl α K ν B) := by
  intro x x' h
  refine Real.sSup_le ?_ (C.tl_nonneg x)
  rintro _ ⟨y, ⟨h1, h2, h3⟩, rfl⟩
  exact C.le_tl h1 (h.trans h2) h3

theorem tl_rat {y : ℚ} (h1 : 0 < y) (h3 : y ≤ B) : tl α K ν B y = (lsup α K ν y B).toReal := by
  refine le_antisymm (Real.sSup_le ?_ ENNReal.toReal_nonneg) (C.le_tl h1 le_rfl h3)
  rintro _ ⟨z, ⟨-, hz, hzB⟩, rfl⟩
  have hz' : y ≤ z := Rat.cast_le.1 hz
  refine ENNReal.toReal_mono (C.ne_top h1 h3 le_rfl) ?_
  rw [C.add h1 hz' hzB le_rfl]; exact le_add_self

theorem tl_B (hB : 0 < B) : tl α K ν B B = 0 := by
  rw [C.tl_rat hB le_rfl]
  simp [lsup]

theorem tl_of_ge (hB : 0 < B) {x : ℝ} (hx : (B : ℝ) ≤ x) : tl α K ν B x = 0 :=
  le_antisymm ((C.tl_anti hx).trans_eq (C.tl_B hB)) (C.tl_nonneg x)

theorem lsup_toReal {y b : ℚ} (h1 : 0 < y) (h2 : y ≤ b) (h3 : b ≤ B) :
    (lsup α K ν y b).toReal = tl α K ν B y - tl α K ν B b := by
  rw [C.tl_rat h1 (h2.trans h3), C.tl_rat (h1.trans_le h2) h3, C.add h1 h2 h3 le_rfl,
    ENNReal.toReal_add (C.ne_top h1 h2 h3) (C.ne_top (h1.trans_le h2) h3 le_rfl)]
  ring

/-- The modulus of continuity of the tail away from zero. -/
theorem tl_mod (hB : 0 < B) {c e : ℝ} (hc : 0 < c) (he : 0 < e) :
    ∃ d > 0, ∀ x x' : ℝ, c ≤ x → x ≤ x' → x' - x < d → tl α K ν B x - tl α K ν B x' ≤ e := by
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hc
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt he
  obtain ⟨m, hm⟩ := C.cont N n
  set d : ℝ := 1 / ((m : ℝ) + 1) / 2 with hd
  have hd0 : 0 < d := by positivity
  refine ⟨d, hd0, fun x x' hx hxx hlt => ?_⟩
  rw [sub_le_iff_le_add']
  refine Real.sSup_le ?_ (add_nonneg (C.tl_nonneg _) he.le)
  rintro _ ⟨y, ⟨h1, h2, h3⟩, rfl⟩
  rcases le_or_gt x' (y : ℝ) with hy | hy
  · exact (C.le_tl h1 hy h3).trans (le_add_of_nonneg_right he.le)
  -- a rational just above `x'`
  obtain ⟨y', y1, y2, y3, y4⟩ : ∃ y' : ℚ, y ≤ y' ∧ y' ≤ B ∧ (y' : ℝ) - y ≤ 2 * d ∧
      (lsup α K ν y' B).toReal ≤ tl α K ν B x' := by
    rcases lt_or_ge x' (B : ℝ) with hB' | hB'
    · obtain ⟨y', q1, q2⟩ := exists_rat_btwn (lt_min (lt_add_of_pos_right x' hd0) hB')
      have q3 := lt_of_lt_of_le q2 (min_le_left _ _)
      have q4 : y' ≤ B := Rat.cast_le.1 (q2.le.trans (min_le_right _ _))
      have q5 : y ≤ y' := Rat.cast_le.1 (hy.le.trans q1.le)
      exact ⟨y', q5, q4, by linarith, C.le_tl (h1.trans_le q5) q1.le q4⟩
    · have hyx : x ≤ (y : ℝ) := h2
      have hyB : (y : ℝ) ≤ B := Rat.cast_le.2 h3
      refine ⟨B, h3, le_rfl, by linarith, ?_⟩
      have : (lsup α K ν (B : ℝ) B).toReal = 0 := by simp [lsup]
      rw [this]; exact C.tl_nonneg _
  have hNy : 1 / ((N : ℚ) + 1) ≤ y := by
    refine (Rat.cast_le (K := ℝ)).1 ?_
    push_cast
    exact (hN.le.trans hx).trans h2
  have hmy : y' - y ≤ 1 / ((m : ℚ) + 1) := by
    refine (Rat.cast_le (K := ℝ)).1 ?_
    push_cast
    refine y3.trans (le_of_eq ?_)
    rw [hd]; ring
  have h4 := hm y y' hNy y1 y2 hmy
  change (lsup α K ν y B).toReal ≤ _
  rw [C.add h1 y1 y2 le_rfl, ENNReal.toReal_add (C.ne_top h1 y1 y2) (C.ne_top (h1.trans_le y1) y2 le_rfl),
    add_comm]
  exact add_le_add y4 ((ENNReal.toReal_le_of_le_ofReal (by positivity) h4).trans hn.le)

theorem tl_cont (hB : 0 < B) : Continuous (tl α K ν B) := by
  refine continuous_iff_continuousAt.2 fun x => Metric.continuousAt_iff.2 fun e he => ?_
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hc : ∀ z < 0, tl α K ν B z = tl α K ν B 0 := by
      intro z hz
      refine le_antisymm (Real.sSup_le ?_ (C.tl_nonneg _)) (C.tl_anti hz.le)
      rintro _ ⟨y, ⟨h1, -, h3⟩, rfl⟩
      exact C.le_tl h1 (Rat.cast_nonneg.2 h1.le) h3
    refine ⟨-x, by linarith, fun z hz => ?_⟩
    rw [Real.dist_eq, abs_lt] at hz
    rw [hc z (by linarith [hz.2]), hc x hx, dist_self]; exact he
  · have hBr : (0 : ℝ) < B := Rat.cast_pos.2 hB
    have hne : ((fun y : ℚ => (lsup α K ν y B).toReal) '' {y : ℚ | 0 < y ∧ (0 : ℝ) ≤ y ∧ y ≤ B}).Nonempty :=
      ⟨_, B, ⟨hB, hBr.le, le_rfl⟩, rfl⟩
    obtain ⟨_, ⟨y, ⟨h1, -, h3⟩, rfl⟩, hy⟩ := exists_lt_of_lt_csSup hne
      (show tl α K ν B 0 - e < tl α K ν B 0 by linarith)
    have hy0 : (0 : ℝ) < y := Rat.cast_pos.2 h1
    refine ⟨y, hy0, fun z hz => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_lt] at hz
    have hlo : tl α K ν B 0 - e < tl α K ν B z := lt_of_lt_of_le hy (C.le_tl h1 hz.2.le h3)
    have hhi : tl α K ν B z ≤ tl α K ν B 0 := by
      rcases le_or_gt 0 z with h | h
      · exact C.tl_anti h
      · refine Real.sSup_le ?_ (C.tl_nonneg _)
        rintro _ ⟨w, ⟨w1, -, w3⟩, rfl⟩
        exact C.le_tl w1 (Rat.cast_nonneg.2 w1.le) w3
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  · obtain ⟨d, hd, H⟩ := C.tl_mod hB (half_pos hx) (half_pos he)
    refine ⟨min d (x / 2), lt_min hd (half_pos hx), fun z hz => ?_⟩
    rw [Real.dist_eq, lt_min_iff, abs_lt, abs_lt] at hz
    rw [Real.dist_eq, abs_lt]
    rcases le_total z x with h | h
    · have h1 := H z x (by linarith [hz.2.1]) h (by linarith [hz.1.1])
      have h2 := C.tl_anti h
      constructor <;> linarith
    · have h1 := H x z (by linarith) h (by linarith [hz.1.2])
      have h2 := C.tl_anti h
      constructor <;> linarith

end CCond

/-! ### Convergence at every level -/

theorem cm_le_cm {α K : ℝ} (hα : 0 < α) (hK : 0 < K) {ν : ℝ → Measure ℝ}
    (hν : ∀ ε ε' : ℝ, 0 < ε → ε ≤ ε' → ν ε' ≤ ν ε) {ε ε₁ ε₂ : ℝ} (h1 : 0 < ε₁) (h2 : ε₁ ≤ ε) (h3 : ε ≤ ε₂) (A : Set ℝ) :
    cm α K ν ε A ≤ ENNReal.ofReal ((ε₂ / ε₁) ^ α) * cm α K ν ε₁ A ∧
      ENNReal.ofReal ((ε₁ / ε₂) ^ α) * cm α K ν ε₂ A ≤ cm α K ν ε A := by
  have h0 : 0 < ε := h1.trans_le h2
  have h02 : 0 < ε₂ := h0.trans_le h3
  simp only [cm, Measure.smul_apply, smul_eq_mul, ← mul_assoc]
  have e1 : ENNReal.ofReal ((ε₂ / ε₁) ^ α) * ENNReal.ofReal (ε₁ ^ α / K) = ENNReal.ofReal (ε₂ ^ α / K) := by
    rw [← ENNReal.ofReal_mul (by positivity), Real.div_rpow h02.le h1.le]
    congr 1
    have := (Real.rpow_pos_of_pos h1 α).ne'
    field_simp
  have e2 : ENNReal.ofReal ((ε₁ / ε₂) ^ α) * ENNReal.ofReal (ε₂ ^ α / K) = ENNReal.ofReal (ε₁ ^ α / K) := by
    rw [← ENNReal.ofReal_mul (by positivity), Real.div_rpow h1.le h02.le]
    congr 1
    have := (Real.rpow_pos_of_pos h02 α).ne'
    field_simp
  rw [e1, e2]
  constructor
  · exact mul_le_mul' (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (Real.rpow_le_rpow h0.le h3 hα.le) hK.le))
      (hν ε₁ ε h1 h2 A)
  · exact mul_le_mul' (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (Real.rpow_le_rpow h1.le h2 hα.le) hK.le))
      (hν ε ε₂ h0 h3 A)

theorem tendsto_cm_of_ek {α K : ℝ} (hα : 0 < α) (hK : 0 < K) {ν : ℝ → Measure ℝ}
    (hν : ∀ ε ε' : ℝ, 0 < ε → ε ≤ ε' → ν ε' ≤ ν ε) {A : Set ℝ} {L : ℝ≥0∞} (hL : L ≠ ⊤)
    (h : Tendsto (fun k => cm α K ν (ek k) A) atTop (𝓝 L)) : Tendsto (fun ε => cm α K ν ε A) (𝓝[>] 0) (𝓝 L) := by
  set n : ℝ → ℕ := fun ε => ⌊ε⁻¹⌋₊ with hn
  have hnt : Tendsto n (𝓝[>] 0) atTop := tendsto_nat_floor_atTop.comp tendsto_inv_nhdsGT_zero
  have hr : ∀ f : ℕ → ℝ, Tendsto f atTop (𝓝 1) → Tendsto (fun k => ENNReal.ofReal (f k ^ α)) atTop (𝓝 1) := by
    intro f hf
    have := ENNReal.tendsto_ofReal (hf.rpow_const (p := α) (Or.inl one_ne_zero))
    simpa using this
  have hq : Tendsto (fun k : ℕ => ek (k - 1) / ek k) atTop (𝓝 1) ∧ Tendsto (fun k : ℕ => ek k / ek (k - 1)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun k : ℕ => 1 + (k : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_inv_atTop_nhds_zero_nat.const_add (1 : ℝ)
    have e : ∀ᶠ k : ℕ in atTop, ek (k - 1) / ek k = 1 + (k : ℝ)⁻¹ := by
      filter_upwards [eventually_ge_atTop 1] with k hk
      have h0 : (k : ℝ) ≠ 0 := by positivity
      simp only [ek, Nat.cast_sub hk, Nat.cast_one, sub_add_cancel]
      field_simp
    have h2 := h1.congr' (e.mono fun _ h => h.symm)
    refine ⟨h2, ?_⟩
    have := h2.inv₀ one_ne_zero
    simpa [inv_div] using this
  have hm1 : Tendsto (fun k : ℕ => ENNReal.ofReal ((ek (k - 1) / ek k) ^ α) * cm α K ν (ek k) A) atTop (𝓝 L) := by
    have := ENNReal.Tendsto.mul (hr _ hq.1) (Or.inl one_ne_zero) h (Or.inr ENNReal.one_ne_top)
    simpa using this
  have hm2 : Tendsto (fun k : ℕ => ENNReal.ofReal ((ek k / ek (k - 1)) ^ α) * cm α K ν (ek (k - 1)) A) atTop (𝓝 L) := by
    have := ENNReal.Tendsto.mul (hr _ hq.2) (Or.inl one_ne_zero) (h.comp (tendsto_sub_atTop_nat 1))
      (Or.inr ENNReal.one_ne_top)
    simpa using this
  have key : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ek (n ε) ≤ ε ∧ ε ≤ ek (n ε - 1) := by
    filter_upwards [hnt.eventually_ge_atTop 1, self_mem_nhdsWithin] with ε h1 h0
    have h0' : (0 : ℝ) < ε := h0
    have a1 : (n ε : ℝ) ≤ ε⁻¹ := Nat.floor_le (inv_nonneg.2 h0'.le)
    have a2 : ε⁻¹ < (n ε : ℝ) + 1 := Nat.lt_floor_add_one _
    have a3 : (0 : ℝ) < n ε := by exact_mod_cast h1
    constructor
    · rw [ek, div_le_iff₀ (by positivity)]
      have := mul_lt_mul_of_pos_left a2 h0'
      rw [mul_inv_cancel₀ h0'.ne'] at this
      exact this.le
    · rw [ek, Nat.cast_sub h1, Nat.cast_one, sub_add_cancel, le_div_iff₀ a3]
      have := mul_le_mul_of_nonneg_left a1 h0'.le
      rwa [mul_inv_cancel₀ h0'.ne'] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hm2.comp hnt) (hm1.comp hnt) ?_ ?_
  · filter_upwards [key] with ε hε
    exact (cm_le_cm hα hK hν (ek_pos _) hε.1 hε.2 A).2
  · filter_upwards [key] with ε hε
    exact (cm_le_cm hα hK hν (ek_pos _) hε.1 hε.2 A).1

/-! ### The vague limit -/

theorem CCond.vague {α K : ℝ} (hα : 0 < α) (hK : 0 < K) {ν : ℝ → Measure ℝ}
    (hν : ∀ ε ε' : ℝ, 0 < ε → ε ≤ ε' → ν ε' ≤ ν ε) {B : ℚ} (hB : 0 < B) (C : CCond α K ν B) :
    ∃ m : Measure ℝ, IsFiniteMeasure m ∧ NoAtoms m ∧ m (Ioo (0 : ℝ) B)ᶜ = 0 ∧
      (∀ y : ℚ, 0 < y → y ≤ B → m (Ico (y : ℝ) B) = lsup α K ν y B) ∧
      (∀ y : ℚ, 0 < y → y < B → ∀ ε : ℝ, 0 < ε → cm α K ν ε (Ico (y : ℝ) B) < ⊤) ∧
      (∀ φ : ℝ → ℝ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ Ioo (0 : ℝ) B →
        Tendsto (fun ε => ∫ x, φ x ∂cm α K ν ε) (𝓝[>] 0) (𝓝 (∫ x, φ x ∂m))) := by
  have hTc := C.tl_cont hB
  have hTa := C.tl_anti
  have hBr : (0 : ℝ) < B := Rat.cast_pos.2 hB
  let G : StieltjesFunction ℝ := ⟨fun x => -tl α K ν B x, fun _ _ h => neg_le_neg (hTa h),
    fun x => hTc.neg.continuousWithinAt⟩
  have hGc : Continuous G := hTc.neg
  have hGx : ∀ x, G x = -tl α K ν B x := fun _ => rfl
  -- convergence on rational intervals, at every level
  have hrat : ∀ y b : ℚ, 0 < y → y ≤ b → b ≤ B →
      Tendsto (fun ε => cm α K ν ε (Ico (y : ℝ) b)) (𝓝[>] 0) (𝓝 (lsup α K ν y b)) :=
    fun y b h1 h2 h3 => tendsto_cm_of_ek hα hK hν (C.ne_top h1 h2 h3) (C.tendsto h1 h2 h3)
  have hfinr : ∀ y b : ℚ, 0 < y → y ≤ b → b ≤ B → ∀ᶠ ε in 𝓝[>] 0, cm α K ν ε (Ico (y : ℝ) b) < ⊤ :=
    fun y b h1 h2 h3 => (hrat y b h1 h2 h3).eventually_lt_const (C.ne_top h1 h2 h3).lt_top
  have hrat' : ∀ y b : ℚ, 0 < y → y ≤ b → b ≤ B →
      Tendsto (fun ε => (cm α K ν ε (Ico (y : ℝ) b)).toReal) (𝓝[>] 0) (𝓝 (tl α K ν B y - tl α K ν B b)) := by
    intro y b h1 h2 h3
    rw [← C.lsup_toReal h1 h2 h3]
    exact (ENNReal.tendsto_toReal (C.ne_top h1 h2 h3)).comp (hrat y b h1 h2 h3)
  -- the rationals just below a real number
  have hbelow : ∀ y : ℝ, 0 < y → y ≤ B → ∀ d > 0, ∃ y1 : ℚ, 0 < y1 ∧ y - d < y1 ∧ (y1 : ℝ) < y := by
    intro y hy _ d hd
    obtain ⟨q, q1, q2⟩ := exists_rat_btwn (max_lt (sub_lt_self y hd) hy)
    exact ⟨q, Rat.cast_pos.1 ((le_max_right _ _).trans_lt q1), (le_max_left _ _).trans_lt q1, q2⟩
  have hsmall : ∀ y : ℝ, 0 < y → y ≤ B → ∃ y1 : ℚ, 0 < y1 ∧ (y1 : ℝ) < y := fun y hy hyB => by
    obtain ⟨q, q1, -, q2⟩ := hbelow y hy hyB 1 one_pos
    exact ⟨q, q1, q2⟩
  have hfin : ∀ y b : ℝ, 0 < y → b ≤ B → ∀ᶠ ε in 𝓝[>] 0, cm α K ν ε (Ico y b) < ⊤ := by
    intro y b hy hb
    rcases le_or_gt b y with h | h
    · simp [Ico_eq_empty_of_le h]
    obtain ⟨y1, q1, q2⟩ := hsmall y hy (h.le.trans hb)
    have hyB : y1 ≤ B := Rat.cast_le.1 (q2.le.trans (h.le.trans hb))
    exact (hfinr y1 B q1 hyB le_rfl).mono fun ε hε =>
      (measure_mono (Ico_subset_Ico q2.le hb)).trans_lt hε
  have hreal : ∀ y b : ℝ, 0 < y → y ≤ b → b ≤ B →
      Tendsto (fun ε => (cm α K ν ε (Ico y b)).toReal) (𝓝[>] 0) (𝓝 (tl α K ν B y - tl α K ν B b)) := by
    intro y b hy hyb hbB
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · rcases lt_or_ge a 0 with h0 | h0
      · exact Eventually.of_forall fun ε => h0.trans_le ENNReal.toReal_nonneg
      have hlt : y < b := by
        refine lt_of_le_of_ne hyb fun h => ?_
        rw [h, sub_self] at ha; linarith
      set e := tl α K ν B y - tl α K ν B b - a with he
      have he0 : 0 < e := by linarith
      obtain ⟨d1, hd1, H1⟩ := Metric.continuousAt_iff.1 (hTc.continuousAt (x := y)) (e / 2) (half_pos he0)
      obtain ⟨d2, hd2, H2⟩ := Metric.continuousAt_iff.1 (hTc.continuousAt (x := b)) (e / 2) (half_pos he0)
      set d := min (min d1 d2) ((b - y) / 2) with hd
      have hd0 : 0 < d := lt_min (lt_min hd1 hd2) (by linarith)
      have hdd1 : d ≤ d1 := (min_le_left _ _).trans (min_le_left _ _)
      have hdd2 : d ≤ d2 := (min_le_left _ _).trans (min_le_right _ _)
      have hdd3 : d ≤ (b - y) / 2 := min_le_right _ _
      obtain ⟨y2, p1, p2⟩ := exists_rat_btwn (lt_add_of_pos_right y hd0)
      obtain ⟨b1, s1, s2⟩ := exists_rat_btwn (sub_lt_self b hd0)
      have hy2 : 0 < y2 := Rat.cast_pos.1 (hy.trans p1)
      have h12 : y2 ≤ b1 := Rat.cast_le.1 (by linarith : (y2 : ℝ) ≤ b1)
      have h1B : b1 ≤ B := Rat.cast_le.1 (s2.le.trans hbB)
      have t1 := H1 (x := (y2 : ℝ)) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
      have t2 := H2 (x := (b1 : ℝ)) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
      rw [Real.dist_eq, abs_lt] at t1 t2
      have hlim : a < tl α K ν B y2 - tl α K ν B b1 := by linarith [t1.1, t2.2]
      filter_upwards [(hrat' y2 b1 hy2 h12 h1B).eventually_const_lt hlim, hfin y b hy hbB] with ε h1 h2
      exact h1.trans_le (ENNReal.toReal_mono h2.ne (measure_mono (Ico_subset_Ico p1.le s2.le)))
    · set e := a - (tl α K ν B y - tl α K ν B b) with he
      have he0 : 0 < e := by linarith
      obtain ⟨d1, hd1, H1⟩ := Metric.continuousAt_iff.1 (hTc.continuousAt (x := y)) (e / 2) (half_pos he0)
      obtain ⟨d2, hd2, H2⟩ := Metric.continuousAt_iff.1 (hTc.continuousAt (x := b)) (e / 2) (half_pos he0)
      obtain ⟨y1, q1, q2, q3⟩ := hbelow y hy (hyb.trans hbB) d1 hd1
      obtain ⟨b2, r1, r2, r3⟩ : ∃ b2 : ℚ, b ≤ b2 ∧ (b2 : ℝ) < b + d2 ∧ b2 ≤ B := by
        rcases hbB.lt_or_eq with h | h
        · obtain ⟨q, s1, s2⟩ := exists_rat_btwn (lt_min (lt_add_of_pos_right b hd2) h)
          exact ⟨q, s1.le, s2.trans_le (min_le_left _ _), Rat.cast_le.1 (s2.le.trans (min_le_right _ _))⟩
        · exact ⟨B, h.le, by rw [← h]; linarith, le_rfl⟩
      have h12 : y1 ≤ b2 := Rat.cast_le.1 (q3.le.trans (hyb.trans r1))
      have t1 := H1 (x := (y1 : ℝ)) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
      have t2 := H2 (x := (b2 : ℝ)) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
      rw [Real.dist_eq, abs_lt] at t1 t2
      have hlim : tl α K ν B y1 - tl α K ν B b2 < a := by linarith [t1.2, t2.1]
      filter_upwards [(hrat' y1 b2 q1 h12 r3).eventually_lt_const hlim, hfinr y1 b2 q1 h12 r3] with ε h1 h2
      exact (ENNReal.toReal_mono h2.ne (measure_mono (Ico_subset_Ico q3.le r1))).trans_lt h1
  -- the restricted counts
  have hres : ∀ ε (y b : ℝ), (cm α K ν ε).restrict (Iio (B : ℝ)) (Ico y b) = cm α K ν ε (Ico y (min b B)) := by
    intro ε y b
    rw [Measure.restrict_apply measurableSet_Ico]
    congr 1
    ext x; simp only [mem_inter_iff, mem_Ico, mem_Iio, lt_min_iff]; tauto
  have hmain := tendsto_integral_of_Ico (l := 𝓝[>] (0 : ℝ)) (μ := fun ε => (cm α K ν ε).restrict (Iio (B : ℝ))) G hGc
    (fun a b ha => by simpa only [hres] using hfin a (min b B) ha (min_le_right _ _))
    (fun a b ha hab => by
      simp only [measureReal_def, hres]
      have e : G b - G a = tl α K ν B a - tl α K ν B b := by rw [hGx, hGx]; ring
      rw [e]
      rcases le_or_gt a (min b B) with h | h
      · have eb : tl α K ν B (min b B) = tl α K ν B b := by
          rcases le_total b B with h' | h'
          · rw [min_eq_left h']
          · rw [min_eq_right h', C.tl_B hB, C.tl_of_ge hB h']
        rw [← eb]; exact hreal a _ ha h (min_le_right _ _)
      · have hBa : (B : ℝ) < a := by
          rcases min_lt_iff.1 h with h' | h'
          · exact absurd hab (not_le.2 h')
          · exact h'
        rw [C.tl_of_ge hB hBa.le, C.tl_of_ge hB (hBa.le.trans hab), sub_self]
        simp [Ico_eq_empty_of_le h.le])
  -- the properties of the limit
  have hbot : Tendsto G atBot (𝓝 (-tl α K ν B 0)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
    rw [hGx]; congr 1
    refine le_antisymm (hTa hx) (Real.sSup_le ?_ (C.tl_nonneg _))
    rintro _ ⟨y, ⟨h1, -, h3⟩, rfl⟩
    exact C.le_tl h1 (Rat.cast_nonneg.2 h1.le) h3
  have htop : Tendsto G atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (B : ℝ)] with x hx
    rw [hGx, C.tl_of_ge hB hx, neg_zero]
  have hleft : ∀ x, Function.leftLim G x = G x := fun x => hGc.continuousWithinAt.leftLim_eq
  have huniv : G.measure univ = ENNReal.ofReal (tl α K ν B 0) := by
    rw [G.measure_univ hbot htop, sub_neg_eq_add, zero_add]
  refine ⟨G.measure, ⟨by rw [huniv]; exact ENNReal.ofReal_lt_top⟩, ⟨fun x => ?_⟩, ?_, fun y h1 h2 => ?_, ?_, ?_⟩
  · rw [G.measure_singleton, hleft, sub_self, ENNReal.ofReal_zero]
  · have e : (Ioo (0 : ℝ) B)ᶜ = Iic 0 ∪ Ici (B : ℝ) := by
      ext x
      simp only [mem_compl_iff, mem_Ioo, not_and_or, not_lt, mem_union, mem_Iic, mem_Ici]
    rw [e]
    refine measure_union_null ?_ ?_
    · rw [G.measure_Iic hbot]
      simp [hGx]
    · rw [G.measure_Ici htop, hleft, hGx, C.tl_B hB]
      simp
  · rw [G.measure_Ico, hleft, hleft, hGx, hGx, C.tl_B hB, C.tl_rat h1 h2, neg_zero, zero_sub, neg_neg,
      ENNReal.ofReal_toReal (C.ne_top h1 h2 le_rfl)]
  · intro y h1 h2 ε hε
    obtain ⟨ε', h3, h4⟩ := ((hfinr y B h1 h2.le le_rfl).and (Ioo_mem_nhdsGT hε)).exists
    refine lt_of_le_of_lt (cm_le_cm hα hK hν h4.1 h4.2.le le_rfl _).1 (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h3)
  · intro φ hφ hc hs
    have := hmain φ hφ hc (hs.trans Ioo_subset_Ioi_self)
    refine this.congr fun ε => ?_
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    exact image_eq_zero_of_notMem_tsupport fun h => hx (hs h).2

end MoT.N14
