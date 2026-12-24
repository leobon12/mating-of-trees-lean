import MoT.S22G7AC
import MoT.S22G7AD

/-!
# 22.G7a, part E: the distance `f`; the good event under the tilt

`dist γ δ c₁ K t h` is the largest `2^{-m}/8` up to which both lengths are less than `δ`, if the disks `K z`, `z ∈ t`, have area at least `c₁`; else `0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S22G7A

open Anc S04L4 S04L5 S03S2

variable {γ : ℝ}

/-- The radii `2^{-m}/8`. -/
def rad (m : ℕ) : ℝ := (1 / 2) ^ m / 8

theorem rad_pos (m : ℕ) : 0 < rad m := by unfold rad; positivity

theorem rad_anti : Antitone rad := fun a b h => by
  unfold rad
  have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) h
  linarith

theorem rad_le (m : ℕ) : rad m ≤ 1 / 8 := (rad_anti (Nat.zero_le m)).trans (by simp [rad])

/-- The disks have area, and both lengths up to `rad m` are short. -/
def Tst (γ δ c₁ ρ : ℝ) (t : Set ℂ) (m : ℕ) : Set HField :=
  {h | (∀ z ∈ t, ENNReal.ofReal c₁ ≤ qArea γ h (Metric.closedBall z ρ)) ∧ ∀ i, bankLen γ h i (Ioc 0 (rad m)) < ENNReal.ofReal δ}

theorem measurableSet_Tst (γ δ c₁ ρ : ℝ) {t : Set ℂ} (ht : t.Finite) (m : ℕ) : MeasurableSet (Tst γ δ c₁ ρ t m) := by
  have e : Tst γ δ c₁ ρ t m = (⋂ z ∈ t, {h | ENNReal.ofReal c₁ ≤ qArea γ h (Metric.closedBall z ρ)}) ∩
      ({h | bankLen γ h .left (Ioc 0 (rad m)) < ENNReal.ofReal δ} ∩ {h | bankLen γ h .right (Ioc 0 (rad m)) < ENNReal.ofReal δ}) := by
    ext h
    simp only [Tst, mem_inter_iff, mem_iInter, mem_ofPred_eq]
    exact and_congr_right fun _ => ⟨fun H => ⟨H _, H _⟩, fun H i => by cases i; exacts [H.1, H.2]⟩
  rw [e]
  refine (ht.measurableSet_biInter fun z _ => measurableSet_le measurable_const (measurable_area γ Metric.isClosed_closedBall.measurableSet)).inter ?_
  exact (measurableSet_lt (measurable_len γ _ _) measurable_const).inter (measurableSet_lt (measurable_len γ _ _) measurable_const)

/-- The distance. -/
def dist (γ δ c₁ ρ : ℝ) (t : Set ℂ) (h : HField) : ℝ := ⨆ m, (Tst γ δ c₁ ρ t m).indicator (fun _ => rad m) h

variable {δ c₁ ρ : ℝ} {t : Set ℂ}

theorem term_mem (m : ℕ) (h : HField) : (Tst γ δ c₁ ρ t m).indicator (fun _ => rad m) h ∈ Icc (0 : ℝ) (1 / 8) := by
  by_cases hm : h ∈ Tst γ δ c₁ ρ t m
  · rw [indicator_of_mem hm]; exact ⟨(rad_pos m).le, rad_le m⟩
  · rw [indicator_of_notMem hm]; norm_num

theorem term_bdd (h : HField) : BddAbove (range fun m => (Tst γ δ c₁ ρ t m).indicator (fun _ => rad m) h) :=
  ⟨1 / 8, by rintro _ ⟨m, rfl⟩; exact (term_mem m h).2⟩

theorem measurable_dist (ht : t.Finite) : Measurable (dist γ δ c₁ ρ t) :=
  Measurable.iSup fun m => measurable_const.indicator (measurableSet_Tst γ δ c₁ ρ ht m)

theorem dist_mem (h : HField) : dist γ δ c₁ ρ t h ∈ Ico (0 : ℝ) (1 / 4) :=
  ⟨(term_mem 0 h).1.trans (le_ciSup (term_bdd h) 0), (ciSup_le fun m => (term_mem m h).2).trans_lt (by norm_num)⟩

theorem le_dist {m : ℕ} {h : HField} (hm : h ∈ Tst γ δ c₁ ρ t m) : rad m ≤ dist γ δ c₁ ρ t h := by
  have := le_ciSup (term_bdd (γ := γ) (δ := δ) (c₁ := c₁) (ρ := ρ) (t := t) h) m
  rwa [indicator_of_mem hm] at this

/-- Where the distance is positive, both tests hold up to it. -/
theorem dist_spec {h : HField} (h0 : 0 < dist γ δ c₁ ρ t h) : (∀ i, bankLen γ h i (Ioc 0 (dist γ δ c₁ ρ t h)) < ENNReal.ofReal δ) ∧
    ∀ z ∈ t, ENNReal.ofReal c₁ ≤ qArea γ h (Metric.closedBall z ρ) := by
  classical
  have hex : ∃ m, h ∈ Tst γ δ c₁ ρ t m := by
    by_contra hn
    push Not at hn
    refine absurd h0 (not_lt.2 (ciSup_le fun m => ?_))
    rw [indicator_of_notMem (hn m)]
  have hm := Nat.find_spec hex
  have hle : dist γ δ c₁ ρ t h ≤ rad (Nat.find hex) := by
    refine ciSup_le fun m => ?_
    by_cases hh : h ∈ Tst γ δ c₁ ρ t m
    · rw [indicator_of_mem hh]; exact rad_anti (Nat.find_min' hex hh)
    · rw [indicator_of_notMem hh]; exact (rad_pos _).le
  exact ⟨fun i => (measure_mono (Ioc_subset_Ioc_right hle)).trans_lt (hm.2 i), hm.1⟩

/-- If both tests hold up to `x ≤ 1/8`, the distance is at least `x/2`. -/
theorem half_le_dist {h : HField} {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1 / 8) (ha : ∀ z ∈ t, ENNReal.ofReal c₁ ≤ qArea γ h (Metric.closedBall z ρ))
    (hl : ∀ i, bankLen γ h i (Ioc 0 x) < ENNReal.ofReal δ) : x / 2 ≤ dist γ δ c₁ ρ t h := by
  obtain ⟨n, h1, h2⟩ := exists_nat_pow_near_of_lt_one (x := 8 * x) (y := (1 / 2 : ℝ)) (by linarith) (by linarith) (by norm_num) (by norm_num)
  have h3 : rad (n + 1) ≤ x := by unfold rad; linarith
  refine le_trans ?_ (le_dist ⟨ha, fun i => (measure_mono (Ioc_subset_Ioc_right h3)).trans_lt (hl i)⟩)
  unfold rad
  rw [pow_succ]
  linarith

/-! ## The bad events under the tilt -/

variable {d q y : ℝ}

/-- `wt` on the sample. -/
def wS (q y : ℝ) (z : (HalfPath × HalfPath) × HField) : ℝ≥0∞ := wt q y z.1.2

theorem measurable_wS (q y : ℝ) : Measurable (wS q y) := (measurable_wt q y).comp measurable_fst.snd

theorem mp_mid (d : ℝ) : MeasurePreserving (fun z : (HalfPath × HalfPath) × HField => z.1.2) (Pr d) (Cl 2 d) :=
  measurePreserving_snd.comp measurePreserving_fst

theorem wS_one (hd : 0 ≤ d) (hq : 0 < q) (hy : 0 < y) : ∫⁻ z, wS q y z ∂Pr d = Zt d q y :=
  ((mp_mid d).lintegral_comp (measurable_wt q y)).trans (tilt_one hd hq hy)

/-- The left half. -/
theorem bad_left (hd : 0 ≤ d) (hq : 0 < q) (hy : 0 < y) (t : ℝ≥0) {M : ℝ} (hM : M < y) :
    ∫⁻ z, wS q y z * {x : HalfPath | Lev.lastVisit x y < t ∨ x ∈ Hi t M}.indicator 1 z.1.2 ∂Pr d ≤
      Zt d q y * Cl 2 (√(d ^ 2 + 4 * q)) (Hi t M) := by
  have mS : MeasurableSet {x : HalfPath | Lev.lastVisit x y < t ∨ x ∈ Hi t M} :=
    (measurableSet_lt (S04L2.measurable_lastVisit y) measurable_const).union (measurableSet_Hi t M)
  have h := (mp_mid d).lintegral_comp (f := fun x => wt q y x * {x : HalfPath | Lev.lastVisit x y < t ∨ x ∈ Hi t M}.indicator 1 x)
    ((measurable_wt q y).mul (measurable_one.indicator mS))
  exact h.le.trans (tilt_pre hd hq hy t hM)

/-- The right half. -/
theorem bad_right (hd : 0 ≤ d) (hq : 0 < q) (hy : 0 < y) {S : Set HalfPath} (hS : MeasurableSet S) :
    ∫⁻ z, wS q y z * S.indicator 1 z.1.1 ∂Pr d = Zt d q y * Dl 2 d S := by
  have m1 : Measurable (S.indicator (1 : HalfPath → ℝ≥0∞)) := measurable_one.indicator hS
  have h := (measurePreserving_fst (μ := (Dl 2 d).prod (Cl 2 d)) (ν := gaussField hWin latH)).lintegral_comp
    (f := fun p : HalfPath × HalfPath => S.indicator (1 : HalfPath → ℝ≥0∞) p.1 * wt q y p.2)
    ((m1.comp measurable_fst).mul ((measurable_wt q y).comp measurable_snd))
  rw [lintegral_prod_mul m1.aemeasurable (measurable_wt q y).aemeasurable, tilt_one hd hq hy, lintegral_indicator_one hS, mul_comm] at h
  rw [← h]
  exact lintegral_congr fun z => mul_comm _ _

/-- The lateral field. -/
theorem bad_lat (hd : 0 ≤ d) (hq : 0 < q) (hy : 0 < y) {S : Set HField} (hS : MeasurableSet S) :
    ∫⁻ z, wS q y z * S.indicator 1 z.2 ∂Pr d = Zt d q y * gaussField hWin latH S := by
  have m1 : Measurable (S.indicator (1 : HField → ℝ≥0∞)) := measurable_one.indicator hS
  have h := (mp_left d).lintegral_comp (f := fun p : HalfPath × HField => wt q y p.1 * S.indicator (1 : HField → ℝ≥0∞) p.2)
    (((measurable_wt q y).comp measurable_fst).mul (m1.comp measurable_snd))
  rw [lintegral_prod_mul (measurable_wt q y).aemeasurable m1.aemeasurable, tilt_one hd hq hy, lintegral_indicator_one hS] at h
  exact h

/-- The length after `T_y`. -/
theorem bad_len (hd : 0 ≤ d) (hq : 0 < q) (hy : 0 < y) (s : Side) (L : ℝ) :
    ∫⁻ z, wS q y z * {z : HalfPath × HField | ENNReal.ofReal L ≤ Lam γ s z}.indicator 1
      (S04L2.fwdT y (Lev.lastVisit z.1.2 y, z.1.2), lat y (z.1.2, z.2)) ∂Pr d =
      Zt d q y * (Cl 2 d).prod (gaussField hWin latH) {z | ENNReal.ofReal L ≤ Lam γ s z} := by
  have mS : MeasurableSet {z : HalfPath × HField | ENNReal.ofReal L ≤ Lam γ s z} := measurableSet_le measurable_const (measurable_Lam γ s)
  have h := tilt_lat (d := d) (q := q) (y := y) hd hq hy (measurable_one.indicator mS)
  rw [lintegral_indicator_one mS] at h
  exact h

end MoT.S22G7A
