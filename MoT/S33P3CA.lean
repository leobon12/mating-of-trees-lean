import MoT.S31B4C
import MoT.S33J1A

/-!
# Piece 33.P3c, part A: descents and passages of a good path (deterministic)

`c_v = circleTime x v 0` is the end of the descent of the jump `v`. The end is after `v`, different jumps have different ends, and no passage
time `τ_y` of the line lies in `[v, c_v]`; so `v < τ_y` iff `c_v ≤ τ_y`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S33P3C

open MoT.Lev MoT.S33J1

variable {x : ℝ≥0 → ℝ} {v w : ℝ≥0} {u y : ℝ}

/-- The end of the descent of the jump `v`. -/
def cl (x : ℝ≥0 → ℝ) (v : ℝ≥0) : ℝ≥0 := circleTime x v 0

/-- The passage of a good path at the height `u` of the circle of `v`. -/
theorem circle_time (hx : IsGoodPath x) (hv : v ∈ jumps x) (hu : u ∈ Icc 0 (jump x v)) : Pass x v u (circleTime x v u) := by
  set m := Function.leftLim x v + u with hm
  have hxv : m ≤ x v := by have h1 : jump x v = x v - Function.leftLim x v := rfl; linarith [hu.2]
  set τ := circleTime x v u with hτ
  have hne : {t | v ≤ t ∧ x t < m}.Nonempty := by
    by_contra h
    refine hx.unbdd ?_
    obtain ⟨b, hb⟩ := bdd hx.cadlag 0 v
    refine ⟨min b m, ?_⟩
    rintro _ ⟨t, rfl⟩
    rcases le_total t v with h1 | h1
    · exact (min_le_left _ _).trans (hb ⟨t, ⟨zero_le, h1⟩, rfl⟩)
    · by_contra ht
      exact h ⟨t, h1, (not_le.1 ht).trans_le (min_le_right _ _)⟩
  have hle0 : v ≤ τ := le_csInf hne fun q hq => hq.1
  have hbefore : ∀ q ∈ Ico v τ, m ≤ x q := fun q hq => by
    by_contra h
    exact notMem_of_lt_csInf hq.2 (OrderBot.bddBelow _) ⟨hq.1, not_le.1 h⟩
  refine ⟨hle0, hbefore, le_antisymm ?_ ?_⟩
  · by_contra h
    rw [not_le] at h
    have h1 : ∀ᶠ t in 𝓝[>] τ, m < x t := (hx.cadlag.isRightContinuous τ).eventually (lt_mem_nhds h)
    obtain ⟨b, hb, hb'⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 h1
    obtain ⟨t, ht, htb⟩ := exists_lt_of_csInf_lt hne hb
    have h3 : τ ≤ t := csInf_le (OrderBot.bddBelow _) ht
    rcases h3.lt_or_eq with h2 | h2
    · have h4 : m < x t := hb' ⟨h2, htb⟩
      exact lt_asymm ht.2 h4
    · rw [h2] at h; exact lt_asymm ht.2 h
  · rcases hle0.eq_or_lt with h0 | h0
    · rw [← h0]; exact hxv
    · exact (le_left hx.cadlag h0 hbefore).trans (sub_nonneg.1 (hx.up τ))

theorem cl_pass (hx : IsGoodPath x) (hv : v ∈ jumps x) :
    v < cl x v ∧ (∀ q ∈ Ico v (cl x v), Function.leftLim x v ≤ x q) ∧ x (cl x v) = Function.leftLim x v := by
  have h0 : 0 < jump x v := hv
  obtain ⟨h1, h2, h3⟩ := circle_time hx hv (u := 0) ⟨le_rfl, h0.le⟩
  simp only [add_zero] at h2 h3
  refine ⟨h1.lt_of_ne fun h => ?_, h2, h3⟩
  rw [← h] at h3
  have : jump x v = x v - Function.leftLim x v := rfl
  rw [this, h3, sub_self] at h0
  exact lt_irrefl _ h0

theorem cl_pos (hx : IsGoodPath x) (hv : v ∈ jumps x) : 0 < cl x v := (jump_pos hv).trans (cl_pass hx hv).1

/-- The passages of a circle lie in its descent. -/
theorem circle_between (hx : IsGoodPath x) (hv : v ∈ jumps x) (hu : u ∈ Icc 0 (jump x v)) :
    v ≤ circleTime x v u ∧ circleTime x v u ≤ cl x v := by
  have h := circle_time hx hv hu
  refine ⟨h.le, ?_⟩
  by_contra hc
  rw [not_le] at hc
  obtain ⟨h1, -, h3⟩ := cl_pass hx hv
  have h4 := h.above _ ⟨h1.le, hc⟩
  rw [h3] at h4
  have hu0 : u = 0 := le_antisymm (by linarith) hu.1
  rw [hu0] at hc
  exact lt_irrefl _ hc

/-- Different circles have different ends. -/
theorem cl_inj (hx : IsGoodPath x) (hv : v ∈ jumps x) (hw : w ∈ jumps x) (h : cl x v = cl x w) : v = w := by
  have key : ∀ {v w : ℝ≥0}, v ∈ jumps x → w ∈ jumps x → cl x v = cl x w → ¬ v < w := fun {v w} hv hw h hlt => by
    obtain ⟨-, h2, h3⟩ := cl_pass hx hv
    obtain ⟨k1, -, k3⟩ := cl_pass hx hw
    have h4 := hx.strict w hw v hlt
    rw [← k3, ← h, h3] at h4
    refine absurd h4 (not_lt.2 (le_csInf ⟨_, v, ⟨le_rfl, hlt⟩, rfl⟩ ?_))
    rintro _ ⟨q, hq, rfl⟩
    exact h2 q ⟨hq.1, hq.2.trans (h ▸ k1)⟩
  exact le_antisymm (not_lt.1 (key hw hv h.symm)) (not_lt.1 (key hv hw h))

/-- **No passage time of the line lies in a descent.** -/
theorem no_line (hx : IsGoodPath x) (hv : v ∈ jumps x) (hy : 0 ≤ y) (h1 : v ≤ lineTime x y) : cl x v < lineTime x y := by
  by_contra h
  rw [not_lt] at h
  obtain ⟨-, h2, h3⟩ := cl_pass hx hv
  obtain ⟨k1, k2, -⟩ := S31B4.line_time hx hy
  have h4 : Function.leftLim x v ≤ -y := by
    rw [← k1]
    rcases h.lt_or_eq with h | h
    · exact h2 _ ⟨h1, h⟩
    · rw [h, h3]
  have hv0 := jump_pos hv
  refine absurd ((hx.strict v hv 0 hv0).trans_le h4) (not_lt.2 (le_csInf ⟨_, 0, ⟨le_rfl, hv0⟩, rfl⟩ ?_))
  rintro _ ⟨q, hq, rfl⟩
  exact k2 q (hq.2.trans_le h1)

theorem cl_le_iff (hx : IsGoodPath x) (hv : v ∈ jumps x) (hy : 0 ≤ y) : cl x v ≤ lineTime x y ↔ v ≤ lineTime x y :=
  ⟨fun h => (cl_pass hx hv).1.le.trans h, fun h => (no_line hx hv hy h).le⟩

theorem cl_ne (hx : IsGoodPath x) (hv : v ∈ jumps x) (hy : 0 ≤ y) : cl x v ≠ lineTime x y := fun h =>
  (no_line hx hv hy (h ▸ (cl_pass hx hv).1.le)).ne h

/-- The passage times of the line increase strictly. -/
theorem line_strict (hx : IsGoodPath x) {y y' : ℝ} (hy : 0 ≤ y) (h : y < y') : lineTime x y < lineTime x y' := by
  have h1 := (S31B4.line_time hx hy).1
  obtain ⟨h2, h3, -⟩ := S31B4.line_time hx (hy.trans h.le)
  rcases lt_trichotomy (lineTime x y) (lineTime x y') with h4 | h4 | h4
  · exact h4
  · rw [h4, h2] at h1; linarith
  · have := (S31B4.line_time hx hy).2.1 _ h4
    rw [h2] at this; linarith

theorem line_le_iff (hx : IsGoodPath x) {y y' : ℝ} (hy : 0 ≤ y) (hy' : 0 ≤ y') : lineTime x y ≤ lineTime x y' ↔ y ≤ y' := by
  constructor
  · intro h; by_contra hc; exact absurd (line_strict hx hy' (not_le.1 hc)) (not_lt.2 h)
  · intro h; rcases h.lt_or_eq with h | h
    · exact (line_strict hx hy h).le
    · rw [h]

/-- The passage times of the whole numbers go to infinity. -/
theorem exists_nat_lt (hx : IsGoodPath x) (t : ℝ≥0) : ∃ N : ℕ, 0 < N ∧ t < lineTime x N := by
  obtain ⟨m, hm⟩ := bdd hx.cadlag 0 t
  obtain ⟨N, hN⟩ := exists_nat_gt (max (-m) 0)
  have hN0 : (0 : ℝ) < N := (le_max_right _ _).trans_lt hN
  refine ⟨N, by exact_mod_cast hN0, ?_⟩
  by_contra h
  have h1 := hm ⟨_, ⟨zero_le, not_lt.1 h⟩, rfl⟩
  rw [(S31B4.line_time hx hN0.le).1] at h1
  linarith [(le_max_left (-m) 0).trans_lt hN]

end MoT.S33P3C
