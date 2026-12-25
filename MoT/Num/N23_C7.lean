import MoT.Num.N23_C7Mass
import IGBlueprint.Lib.N1_1LiftMeas
import IGBlueprint.Lib.N17_2Window

/-! # From squares to arcs

For one curve, without probability. The squares and the curve satisfy the assumptions of `N23_C7Area` (`arcData`): nine squares of a
fine level cover a small ball, finitely many squares cover a neighbourhood of a compact set. So every arc `[s,t]` with
`0 < s ≤ t < 1` has a finite content, and the contents come from a measure `m` on the times without atoms. The strips have interiors
which contain the sides of the square, so the curve spends no time on them, and `m` gives every square its limit
(`N23_C7Mass`). The clauses `children` and `off` of `BoxLimits` are not used. The value at infinity is read as `0`, which lies in no
square with `k ≥ 1`. For the chord the hypotheses on `A` hold almost surely: `ae_chord_shape` in `N23_ContRoot`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real
open IGBlueprint

namespace MoT.N23

namespace Arcs

/-! ### Dyadic squares -/

theorem side_pos (n : ℤ) : (0 : ℝ) < (2 : ℝ) ^ (-n) := by positivity

theorem sq_eq (n j : ℤ) (k : ℕ) : dyadicSquare n j k =
    Ico ((j : ℝ) * (2 : ℝ) ^ (-n)) (((j : ℝ) + 1) * (2 : ℝ) ^ (-n)) ×ℂ
      Ico ((k : ℝ) * (2 : ℝ) ^ (-n)) (((k : ℝ) + 1) * (2 : ℝ) ^ (-n)) := rfl

theorem closure_sq (n j : ℤ) (k : ℕ) : closure (dyadicSquare n j k) =
    Icc ((j : ℝ) * (2 : ℝ) ^ (-n)) (((j : ℝ) + 1) * (2 : ℝ) ^ (-n)) ×ℂ
      Icc ((k : ℝ) * (2 : ℝ) ^ (-n)) (((k : ℝ) + 1) * (2 : ℝ) ^ (-n)) := by
  have h := side_pos n
  rw [sq_eq, Complex.closure_reProdIm, closure_Ico (by nlinarith), closure_Ico (by nlinarith)]

theorem compact_sq (n j : ℤ) (k : ℕ) : IsCompact (closure (dyadicSquare n j k)) := by
  rw [closure_sq]
  exact isCompact_Icc.reProdIm isCompact_Icc

theorem closure_sq_H (n j : ℤ) {k : ℕ} (hk : 0 < k) : closure (dyadicSquare n j k) ⊆ IGBlueprint.H := by
  rw [closure_sq]
  intro z hz
  have h1 : (0 : ℝ) < k := by exact_mod_cast hk
  have h2 : (k : ℝ) * (2 : ℝ) ^ (-n) ≤ z.im := hz.2.1
  exact (mul_pos h1 (side_pos n)).trans_le h2

theorem measurable_sq (n j : ℤ) (k : ℕ) : MeasurableSet (dyadicSquare n j k) :=
  (measurableSet_Ico.preimage Complex.measurable_re).inter (measurableSet_Ico.preimage Complex.measurable_im)

theorem mem_floor {q : ℝ} (hq : 0 < q) (x : ℝ) : x ∈ Ico ((⌊x / q⌋ : ℝ) * q) (((⌊x / q⌋ : ℝ) + 1) * q) :=
  ⟨(le_div_iff₀ hq).1 (Int.floor_le _), (div_lt_iff₀ hq).1 (Int.lt_floor_add_one _)⟩

theorem mem_floor_nat {q : ℝ} (hq : 0 < q) {x : ℝ} (hx : 0 ≤ x) :
    x ∈ Ico ((⌊x / q⌋₊ : ℝ) * q) (((⌊x / q⌋₊ : ℝ) + 1) * q) :=
  ⟨(le_div_iff₀ hq).1 (Nat.floor_le (by positivity)), (div_lt_iff₀ hq).1 (Nat.lt_floor_add_one _)⟩

theorem exists_sq (n : ℤ) {z : ℂ} (hz : 0 ≤ z.im) : ∃ (j : ℤ) (k : ℕ), z ∈ dyadicSquare n j k :=
  ⟨_, _, mem_floor (side_pos n) z.re, mem_floor_nat (side_pos n) hz⟩

/-- Two points at distance less than `q` lie in the same or in neighbouring cells. -/
theorem idx_near {q x y : ℝ} (hq : 0 < q) {i j : ℤ} (hx : x ∈ Ico ((i : ℝ) * q) (((i : ℝ) + 1) * q))
    (hy : y ∈ Ico ((j : ℝ) * q) (((j : ℝ) + 1) * q)) (h : |x - y| < q) : i ≤ j + 1 := by
  rw [abs_lt] at h
  have h1 : (i : ℝ) * q < ((j : ℝ) + 2) * q := by linarith [hx.1, hy.2, h.2]
  have h2 : (i : ℝ) < (j : ℝ) + 2 := lt_of_mul_lt_mul_right h1 hq.le
  have h3 : i < j + 2 := by exact_mod_cast h2
  omega

theorem idx_eq {q x : ℝ} (hq : 0 < q) {i j : ℤ} (hx : x ∈ Ico ((i : ℝ) * q) (((i : ℝ) + 1) * q))
    (hy : x ∈ Ico ((j : ℝ) * q) (((j : ℝ) + 1) * q)) : i = j := by
  have h1 : (i : ℝ) < (j : ℝ) + 1 := lt_of_mul_lt_mul_right (hx.1.trans_lt hy.2) hq.le
  have h2 : (j : ℝ) < (i : ℝ) + 1 := lt_of_mul_lt_mul_right (hy.1.trans_lt hx.2) hq.le
  have h3 : i < j + 1 := by exact_mod_cast h1
  have h4 : j < i + 1 := by exact_mod_cast h2
  omega

theorem sq_disjoint (n : ℤ) {p p' : ℤ × ℕ} (h : p ≠ p') :
    Disjoint (dyadicSquare n p.1 p.2) (dyadicSquare n p'.1 p'.2) := by
  rw [Set.disjoint_left]
  intro z hz hz'
  apply h
  have h1 := idx_eq (side_pos n) hz.1 hz'.1
  have h2 := idx_eq (side_pos n) (i := (p.2 : ℤ)) (j := (p'.2 : ℤ)) (by exact_mod_cast hz.2) (by exact_mod_cast hz'.2)
  exact Prod.ext h1 (by exact_mod_cast h2)

theorem sq_dist {n j : ℤ} {k : ℕ} {z w : ℂ} (hz : z ∈ dyadicSquare n j k) (hw : w ∈ dyadicSquare n j k) :
    dist z w ≤ 2 * (2 : ℝ) ^ (-n) := by
  rw [Complex.dist_eq]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h1 : |(z - w).re| ≤ (2 : ℝ) ^ (-n) := by
    rw [Complex.sub_re, abs_le]
    constructor <;> linarith [hz.1.1, hz.1.2, hw.1.1, hw.1.2]
  have h2 : |(z - w).im| ≤ (2 : ℝ) ^ (-n) := by
    rw [Complex.sub_im, abs_le]
    constructor <;> linarith [hz.2.1, hz.2.2, hw.2.1, hw.2.2]
  linarith

theorem exists_side {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (2 : ℝ) ^ (-(n : ℤ)) < ε := by
  have h : Tendsto (fun n : ℕ => ((1 : ℝ) / 2) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.eventually (Iio_mem_nhds hε))
  refine ⟨N, fun n hn => ?_⟩
  have h1 : ((1 : ℝ) / 2) ^ n < ε := hN n hn
  rwa [zpow_neg, zpow_natCast, ← inv_pow, ← one_div]

theorem isOpen_H : IsOpen IGBlueprint.H := isOpen_lt continuous_const Complex.continuous_im

/-! ### The two facts on scaled areas -/

section Squares

variable {d : ℝ} {A : Curve}

theorem balls (h5 : BoxLimits d A) (h6 : SmallBoxes d A) (p : ℂ) (hp : p ∈ IGBlueprint.H) (η : ℝ≥0∞) (hη : 0 < η) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ r in atTop, area d (Metric.ball p ρ) A.finiteTrace r ≤ η := by
  have hp' : 0 < p.im := hp
  have hKH : Metric.closedBall p (p.im / 2) ⊆ IGBlueprint.H := by
    intro z hz
    have h1 : |(z - p).im| ≤ p.im / 2 := (Complex.abs_im_le_norm _).trans (by
      rw [← Complex.dist_eq]
      exact hz)
    rw [Complex.sub_im, abs_le] at h1
    show 0 < z.im
    linarith [h1.1]
  have hη9 : 0 < η / 9 := ENNReal.div_pos hη.ne' (by norm_num)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 ((h6 _ (isCompact_closedBall p (p.im / 2)) hKH).eventually (Iio_mem_nhds hη9))
  obtain ⟨N₂, hN₂⟩ := exists_side (show 0 < p.im / 8 by positivity)
  set n := max N₁ N₂
  have hsup := hN₁ n (le_max_left _ _)
  have hside := hN₂ n (le_max_right _ _)
  have hq := side_pos (n : ℤ)
  set q : ℝ := (2 : ℝ) ^ (-(n : ℤ)) with hqdef
  obtain ⟨j₀, k₀, hjk⟩ := exists_sq (n : ℤ) hp'.le
  have hp1 := hjk.1
  have hp2 := hjk.2
  rw [← hqdef] at hp1 hp2
  have hk2 : 2 ≤ k₀ := by
    by_contra h
    have h1 : (k₀ : ℝ) ≤ 1 := by exact_mod_cast (by omega : k₀ ≤ 1)
    nlinarith [hp2.2]
  set F : Finset (ℤ × ℕ) := Finset.Icc (j₀ - 1) (j₀ + 1) ×ˢ Finset.Icc (k₀ - 1) (k₀ + 1) with hF
  have hcard : F.card ≤ 9 := by
    rw [hF, Finset.card_product, Int.card_Icc, Nat.card_Icc]
    have h1 : (j₀ + 1 + 1 - (j₀ - 1)).toNat = 3 := by omega
    have h2 : k₀ + 1 + 1 - (k₀ - 1) = 3 := by omega
    rw [h1, h2]
  have hFk : ∀ i ∈ F, 0 < i.2 := fun i hi => by
    have := (Finset.mem_Icc.1 (Finset.mem_product.1 hi).2).1
    omega
  have hFK : ∀ i ∈ F, dyadicSquare n i.1 i.2 ⊆ Metric.closedBall p (p.im / 2) := by
    intro i hi z hz
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hi
    rw [Finset.mem_Icc] at h1 h2
    have a1 : (j₀ : ℝ) - 1 ≤ i.1 := by exact_mod_cast h1.1
    have a2 : (i.1 : ℝ) ≤ j₀ + 1 := by exact_mod_cast h1.2
    have a3 : (k₀ : ℝ) ≤ i.2 + 1 := by exact_mod_cast (by omega : k₀ ≤ i.2 + 1)
    have a4 : (i.2 : ℝ) ≤ k₀ + 1 := by exact_mod_cast h2.2
    have z1 := hz.1
    have z2 := hz.2
    rw [← hqdef] at z1 z2
    have b1 : |(z - p).re| ≤ 2 * q := by
      rw [Complex.sub_re, abs_le]
      constructor <;> nlinarith [z1.1, z1.2, hp1.1, hp1.2]
    have b2 : |(z - p).im| ≤ 2 * q := by
      rw [Complex.sub_im, abs_le]
      constructor <;> nlinarith [z2.1, z2.2, hp2.1, hp2.2]
    rw [Metric.mem_closedBall, Complex.dist_eq]
    linarith [Complex.norm_le_abs_re_add_abs_im (z - p)]
  refine ⟨q, hq, ?_⟩
  have hev : ∀ᶠ r in atTop, ∀ i ∈ F, area d (dyadicSquare n i.1 i.2) A.finiteTrace r ≤ η / 9 := by
    rw [Filter.eventually_all_finset]
    intro i hi
    have hlt : boxLim d A (dyadicSquare n i.1 i.2) < η / 9 := by
      refine lt_of_le_of_lt ?_ hsup
      exact le_iSup₂_of_le i.1 i.2 (le_iSup₂_of_le (hFk i hi) (hFK i hi) le_rfl)
    exact ((h5.conv n i.1 i.2 (hFk i hi)).eventually (Iio_mem_nhds hlt)).mono fun r hr => le_of_lt hr
  filter_upwards [hev] with r hr
  calc area d (Metric.ball p q) A.finiteTrace r
      ≤ ∑ i ∈ F, area d (dyadicSquare n i.1 i.2) A.finiteTrace r := by
        refine area_le_sum F _ (fun _ => A.finiteTrace) ?_
        rintro z ⟨hz, hzn⟩
        have hz' : ‖z - p‖ < q := by
          rw [← Complex.dist_eq]
          exact hz
        have c1 : |z.re - p.re| < q := by simpa using (Complex.abs_re_le_norm (z - p)).trans_lt hz'
        have c2 : |z.im - p.im| < q := by simpa using (Complex.abs_im_le_norm (z - p)).trans_lt hz'
        have hz0 : 0 ≤ z.im := by
          rw [abs_lt] at c2
          linarith [c2.1]
        obtain ⟨j, k, hzs⟩ := exists_sq (n : ℤ) hz0
        have z1 := hzs.1
        have z2 := hzs.2
        rw [← hqdef] at z1 z2
        have i1 := idx_near hq z1 hp1 c1
        have i2 := idx_near hq hp1 z1 (by rwa [abs_sub_comm])
        have i3 := idx_near hq (i := (k : ℤ)) (j := (k₀ : ℤ)) (by exact_mod_cast z2) (by exact_mod_cast hp2) c2
        have i4 := idx_near hq (i := (k₀ : ℤ)) (j := (k : ℤ)) (by exact_mod_cast hp2) (by exact_mod_cast z2)
          (by rwa [abs_sub_comm])
        refine mem_iUnion₂.2 ⟨(j, k), ?_, hzs, hzn⟩
        rw [hF, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only <;> omega
    _ ≤ ∑ _i ∈ F, η / 9 := Finset.sum_le_sum hr
    _ = F.card * (η / 9) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 9 * (η / 9) := by
        gcongr
        exact_mod_cast hcard
    _ = η := ENNReal.mul_div_cancel (by norm_num) (by norm_num)

theorem squares (h5 : BoxLimits d A) (K : Set ℂ) (hK : IsCompact K) (hKH : K ⊆ IGBlueprint.H) (ε : ℝ) (hε : 0 < ε) :
    ∃ (G : Set ℂ) (δ : ℝ), 0 < δ ∧ Metric.cthickening δ K ⊆ G ∧ G ⊆ Metric.cthickening ε K ∧
      ∃ L : ℝ≥0∞, L ≠ ∞ ∧ Tendsto (area d G A.finiteTrace) atTop (𝓝 L) := by
  obtain ⟨ε₀, hε₀, hε₀H⟩ := hK.exists_cthickening_subset_open isOpen_H hKH
  set ε₁ := min ε ε₀ with hε₁def
  have hε₁ : 0 < ε₁ := lt_min hε hε₀
  have hH : Metric.cthickening ε₁ K ⊆ IGBlueprint.H := (Metric.cthickening_mono (min_le_right _ _) K).trans hε₀H
  obtain ⟨n, hn⟩ := exists_side (show 0 < ε₁ / 4 by positivity)
  have hside := hn n le_rfl
  have hq := side_pos (n : ℤ)
  set q : ℝ := (2 : ℝ) ^ (-(n : ℤ)) with hqdef
  have hδ : 0 < ε₁ / 2 := by positivity
  set I : Set (ℤ × ℕ) := {i | (dyadicSquare n i.1 i.2 ∩ Metric.cthickening (ε₁ / 2) K).Nonempty} with hI
  have hfin : I.Finite := by
    obtain ⟨R, hR⟩ := hK.isBounded.cthickening (δ := ε₁ / 2) |>.exists_norm_le
    refine ((Set.finite_Icc ⌊-R / q⌋ ⌊R / q⌋).prod (Set.finite_Iic ⌊R / q⌋₊)).subset ?_
    rintro ⟨j, k⟩ ⟨w, hw, hwK⟩
    have hwR := hR w hwK
    have h1 := abs_le.1 ((Complex.abs_re_le_norm w).trans hwR)
    have h2 := abs_le.1 ((Complex.abs_im_le_norm w).trans hwR)
    have w1 := hw.1
    have w2 := hw.2
    rw [← hqdef] at w1 w2
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have h3 : -R / q < (j : ℝ) + 1 := (div_lt_iff₀ hq).2 (h1.1.trans_lt w1.2)
      have h4 : ⌊-R / q⌋ < j + 1 := Int.floor_lt.2 (by exact_mod_cast h3)
      show ⌊-R / q⌋ ≤ j
      omega
    · exact Int.le_floor.2 ((le_div_iff₀ hq).2 (w1.1.trans h1.2))
    · exact Nat.le_floor ((le_div_iff₀ hq).2 (w2.1.trans h2.2))
  set F := hfin.toFinset with hF
  have hmem : ∀ i, i ∈ F ↔ (dyadicSquare n i.1 i.2 ∩ Metric.cthickening (ε₁ / 2) K).Nonempty := fun i => hfin.mem_toFinset
  have hsub : ∀ i ∈ F, dyadicSquare n i.1 i.2 ⊆ Metric.cthickening ε₁ K := by
    intro i hi z hz
    obtain ⟨w, hw, hwK⟩ := (hmem i).1 hi
    rw [hK.cthickening_eq_biUnion_closedBall hδ.le] at hwK
    obtain ⟨y, hy, hwy⟩ := mem_iUnion₂.1 hwK
    refine Metric.mem_cthickening_of_dist_le z y ε₁ K hy ?_
    have h1 : dist z w ≤ 2 * q := sq_dist hz hw
    have h2 : dist w y ≤ ε₁ / 2 := hwy
    linarith [dist_triangle z w y]
  have hpos : ∀ i ∈ F, 0 < i.2 := by
    intro i hi
    rw [Nat.pos_iff_ne_zero]
    intro h0
    have hz : (⟨(i.1 : ℝ) * q, 0⟩ : ℂ) ∈ dyadicSquare n i.1 i.2 := by
      refine ⟨⟨le_rfl, ?_⟩, ?_, ?_⟩
      · show (i.1 : ℝ) * q < ((i.1 : ℝ) + 1) * q
        linarith
      · show ((i.2 : ℕ) : ℝ) * q ≤ 0
        simp [h0]
      · show (0 : ℝ) < ((i.2 : ℕ) + 1) * q
        positivity
    exact lt_irrefl (0 : ℝ) (hH (hsub i hi hz))
  refine ⟨⋃ i ∈ F, dyadicSquare n i.1 i.2, ε₁ / 2, hδ, ?_, ?_, ∑ i ∈ F, boxLim d A (dyadicSquare n i.1 i.2), ?_, ?_⟩
  · intro z hz
    have hz0 : 0 < z.im := hH (Metric.cthickening_mono (by linarith) K hz)
    obtain ⟨j, k, hjk⟩ := exists_sq (n : ℤ) hz0.le
    exact mem_iUnion₂.2 ⟨(j, k), (hmem _).2 ⟨z, hjk, hz⟩, hjk⟩
  · exact iUnion₂_subset fun i hi => (hsub i hi).trans (Metric.cthickening_mono (min_le_left _ _) K)
  · exact (ENNReal.sum_lt_top.2 fun i hi => (h5.finite n i.1 i.2 (hpos i hi)).lt_top).ne
  · have e : area d (⋃ i ∈ F, dyadicSquare n i.1 i.2) A.finiteTrace =
        fun r => ∑ i ∈ F, boxApprox d A (dyadicSquare n i.1 i.2) r := by
      funext r
      unfold area boxApprox
      rw [← Finset.sum_mul, iUnion₂_inter, measure_biUnion_finset]
      · rfl
      · exact fun i _ j _ hij => (sq_disjoint n hij).mono inter_subset_left inter_subset_left
      · exact fun i _ => (measurable_sq n i.1 i.2).inter isClosed_near.measurableSet
    rw [e]
    exact tendsto_finsetSum _ fun i hi => h5.conv n i.1 i.2 (hpos i hi)

end Squares

/-! ### The strips contain the sides in their interiors -/

/-- If `y` is near `x` and lies in a cell, then `x` lies in the closed cell. -/
theorem edge {q : ℝ} (hq : 0 < q) (x : ℝ) : ∃ ε : ℝ, 0 < ε ∧ ∀ y : ℝ, |y - x| < ε → ∀ j : ℤ,
    y ∈ Ico ((j : ℝ) * q) (((j : ℝ) + 1) * q) → x ∈ Icc ((j : ℝ) * q) (((j : ℝ) + 1) * q) := by
  have h1 : 0 < ((⌊x / q⌋ : ℝ) + 1) * q - x := sub_pos.2 (mem_floor hq x).2
  have h2 : 0 < x - ((⌈x / q⌉ : ℝ) - 1) * q := by
    have := (lt_div_iff₀ hq).1 (sub_lt_iff_lt_add.2 (Int.ceil_lt_add_one (x / q)))
    linarith
  refine ⟨_, lt_min h1 h2, fun y hy j hyj => ?_⟩
  obtain ⟨hy1, hy2⟩ := lt_min_iff.1 hy
  rw [abs_lt] at hy1 hy2
  constructor
  · by_contra h
    have h3 : x / q < j := (div_lt_iff₀ hq).2 (not_le.1 h)
    have h4 : (⌊x / q⌋ : ℝ) + 1 ≤ j := by exact_mod_cast Int.floor_lt.2 h3
    have h5 := mul_le_mul_of_nonneg_right h4 hq.le
    linarith [hy1.2, hyj.1]
  · by_contra h
    have h3 : ((j + 1 : ℤ) : ℝ) < x / q := by
      push_cast
      exact (lt_div_iff₀ hq).2 (not_le.1 h)
    have h4 : ((j : ℝ) + 1) + 1 ≤ ⌈x / q⌉ := by exact_mod_cast Int.lt_ceil.2 h3
    have h5 := mul_le_mul_of_nonneg_right (sub_le_sub_right h4 1) hq.le
    have h6 : ((j : ℝ) + 1 + 1 - 1) * q = ((j : ℝ) + 1) * q := by ring
    linarith [hy2.1, hyj.2]

theorem frontier_strip (n j : ℤ) {k : ℕ} (hk : 0 < k) (m : ℤ) :
    frontier (dyadicSquare n j k) ⊆ interior (strip (dyadicSquare n j k) m) := by
  intro z hz
  have hz0 : 0 < z.im := closure_sq_H n j hk (frontier_subset_closure hz)
  obtain ⟨ε₁, h1, e1⟩ := edge (side_pos m) z.re
  obtain ⟨ε₂, h2, e2⟩ := edge (side_pos m) z.im
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨min (min ε₁ ε₂) z.im, lt_min (lt_min h1 h2) hz0, fun w hw => ?_⟩
  have hw' : ‖w - z‖ < min (min ε₁ ε₂) z.im := by
    rw [← Complex.dist_eq]
    exact hw
  have c1 : |w.re - z.re| < min (min ε₁ ε₂) z.im := by simpa using (Complex.abs_re_le_norm (w - z)).trans_lt hw'
  have c2 : |w.im - z.im| < min (min ε₁ ε₂) z.im := by simpa using (Complex.abs_im_le_norm (w - z)).trans_lt hw'
  have hw0 : 0 ≤ w.im := by
    have := (abs_lt.1 (c2.trans_le (min_le_right _ _))).1
    linarith
  obtain ⟨j', k', hjk⟩ := exists_sq m hw0
  refine mem_iUnion.2 ⟨j', mem_iUnion₂.2 ⟨k', ⟨z, ?_, hz⟩, hjk⟩⟩
  rw [closure_sq]
  refine ⟨e1 w.re (c1.trans_le ((min_le_left _ _).trans (min_le_left _ _))) j' hjk.1, ?_⟩
  have := e2 w.im (c2.trans_le ((min_le_left _ _).trans (min_le_right _ _))) k' (by exact_mod_cast hjk.2)
  exact_mod_cast this

/-! ### The curve -/

theorem exists_Ioo {B : Set ℝ} (hB : IsCompact B) (h : B ⊆ Ioo 0 1) :
    ∃ s t : ℝ, 0 < s ∧ s < t ∧ t < 1 ∧ B ⊆ Ioo s t := by
  rcases B.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1 / 4, 3 / 4, by norm_num, by norm_num, by norm_num, empty_subset _⟩
  · obtain ⟨a, ha, ha'⟩ := hB.exists_isLeast hne
    obtain ⟨b, hb, hb'⟩ := hB.exists_isGreatest hne
    have h1 := h ha
    have h2 := h hb
    have h3 : a ≤ b := ha' hb
    refine ⟨a / 2, (1 + b) / 2, by linarith [h1.1], by linarith [h1.1, h2.2], by linarith [h2.2], fun u hu => ?_⟩
    have h4 := ha' hu
    have h5 := hb' hu
    constructor <;> linarith [h1.1, h2.2]

section Shape

variable {A : Curve}

theorem pt_inj {z w : ℂ} (h : pt z = pt w) : z = w := OnePoint.coe_injective h

theorem run_ne_pole (hs : A.Simple) (hc : halfChord A) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : A.run t ≠ pole := by
  intro h
  have h1 : A.run 1 = pole := hc.2.1
  have := hs ⟨ht.1, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ (h.trans h1.symm)
  exact ht.2.ne this

theorem pt_point (hs : A.Simple) (hc : halfChord A) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : pt (point A t) = A.run t := by
  obtain ⟨w, h⟩ := OnePoint.ne_infty_iff_exists.1 (run_ne_pole hs hc ht)
  unfold point
  rw [← h]
  rfl

theorem point_eq {z : ℂ} {t : ℝ} (h : pt z = A.run t) : point A t = z := by
  unfold point
  rw [← h]
  rfl

theorem point_inj (hs : A.Simple) (hc : halfChord A) : InjOn (point A) (Ioo 0 1) := fun a ha b hb h =>
  hs ⟨ha.1.le, ha.2.le⟩ ⟨hb.1.le, hb.2.le⟩ (by
    rw [← pt_point hs hc ⟨ha.1.le, ha.2⟩, ← pt_point hs hc ⟨hb.1.le, hb.2⟩, h])

theorem point_H (hs : A.Simple) (hc : halfChord A) (hr : A.realTrace = {0}) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    point A t ∈ IGBlueprint.H := by
  have htI : t ∈ unitInterval := ⟨ht.1.le, ht.2.le⟩
  have hpt := pt_point hs hc (t := t) ⟨ht.1.le, ht.2⟩
  have h1 : pt (point A t) ∈ closure half := by
    rw [hpt]
    exact hc.2.2 (mem_image_of_mem _ htI)
  have h2 : point A t ∈ closure IGBlueprint.H := by
    rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image]
    exact h1
  have hH : IGBlueprint.H ⊆ {z : ℂ | 0 ≤ z.im} := fun z hz => by
    have hz' : 0 < z.im := hz
    exact hz'.le
  have h3 : 0 ≤ (point A t).im := closure_minimal hH (isClosed_le continuous_const Complex.continuous_im) h2
  refine lt_of_le_of_ne h3 fun h0 => ?_
  have h4 : ((point A t).re : ℂ) = point A t := Complex.ext rfl (by simpa using h0)
  have h5 : (point A t).re ∈ A.realTrace := by
    show pt (((point A t).re : ℝ) : ℂ) ∈ A.trace
    rw [h4, hpt]
    exact mem_image_of_mem _ htI
  rw [hr] at h5
  have h6 : point A t = 0 := by
    rw [← h4, mem_singleton_iff.1 h5]
    simp
  have h7 : A.run 0 = pt 0 := hc.1
  have := hs htI ⟨le_rfl, zero_le_one⟩ (by rw [← hpt, h6, h7])
  exact ht.1.ne' this

theorem arcData {d : ℝ} (hs : A.Simple) (hc : halfChord A) (hr : A.realTrace = {0}) (h5 : BoxLimits d A)
    (h6 : SmallBoxes d A) : Data d A.finiteTrace (point A) where
  closed := (((isCompact_Icc (a := (0 : ℝ)) (b := 1)).image (Lib.N17_2Window.continuous_run A)).isClosed).preimage
    OnePoint.continuous_coe
  cont := by
    rw [OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff]
    exact (Lib.N17_2Window.continuous_run A).continuousOn.congr fun t ht => pt_point hs hc ⟨ht.1.le, ht.2⟩
  maps := fun t ht => point_H hs hc hr ht
  sub := fun t ht => by
    show pt (point A t) ∈ A.trace
    rw [pt_point hs hc ⟨ht.1.le, ht.2⟩]
    exact mem_image_of_mem _ ⟨ht.1.le, ht.2.le⟩
  inj := point_inj hs hc
  rest := fun s t h0 h1 => by
    have e : A.finiteTrace \ point A '' Ioo s t = pt ⁻¹' (A.run '' (Icc 0 1 \ Ioo s t)) := by
      ext z
      constructor
      · rintro ⟨⟨u, hu, huz⟩, hn⟩
        exact ⟨u, ⟨hu, fun h => hn ⟨u, h, point_eq huz.symm⟩⟩, huz⟩
      · rintro ⟨u, ⟨hu, hn⟩, huz⟩
        refine ⟨⟨u, hu, huz⟩, ?_⟩
        rintro ⟨v, hv, rfl⟩
        have hv0 : 0 ≤ v := (h0.trans hv.1).le
        have hv1 : v < 1 := hv.2.trans h1
        rw [pt_point hs hc ⟨hv0, hv1⟩] at huz
        exact hn (hs hu ⟨hv0, hv1.le⟩ huz ▸ hv)
    rw [e]
    exact ((isCompact_Icc.diff isOpen_Ioo).image (Lib.N17_2Window.continuous_run A)).isClosed.preimage OnePoint.continuous_coe
  esc := fun C hC hCH => by
    have hB : IsCompact (Icc (0 : ℝ) 1 ∩ A.run ⁻¹' (pt '' C)) :=
      isCompact_Icc.inter_right (((hC.image OnePoint.continuous_coe).isClosed).preimage (Lib.N17_2Window.continuous_run A))
    have hB1 : Icc (0 : ℝ) 1 ∩ A.run ⁻¹' (pt '' C) ⊆ Ioo 0 1 := by
      rintro u ⟨hu, z, hz, hzu⟩
      refine ⟨lt_of_le_of_ne hu.1 ?_, lt_of_le_of_ne hu.2 ?_⟩
      · rintro rfl
        have h7 : A.run 0 = pt 0 := hc.1
        have h8 : z = 0 := pt_inj (hzu.trans h7)
        have h9 : 0 < z.im := hCH hz
        rw [h8] at h9
        exact lt_irrefl _ h9
      · rintro rfl
        have h7 : A.run 1 = pole := hc.2.1
        exact OnePoint.coe_ne_infty z (hzu.trans h7)
    obtain ⟨s, t, h1, h2, h3, h4⟩ := exists_Ioo hB hB1
    refine ⟨s, t, h1, h2, h3, ?_⟩
    rintro z ⟨hz, u, hu, huz⟩
    exact ⟨u, h4 ⟨hu, z, hz, huz.symm⟩, point_eq huz.symm⟩
  balls := balls h5 h6
  squares := squares h5

theorem arc_eq (hs : A.Simple) (hc : halfChord A) {s t : ℝ} (h0 : 0 < s) (h1 : t < 1) :
    arc A s t = point A '' Icc s t := by
  ext z
  constructor
  · rintro ⟨u, hu, huz⟩
    exact ⟨u, hu, point_eq huz.symm⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u, hu, (pt_point hs hc ⟨h0.le.trans hu.1, hu.2.trans_lt h1⟩).symm⟩

end Shape

theorem hasContent_of {d : ℝ} {K : Set ℂ} (hne : K.Nonempty) {c : ℝ≥0∞} (h : Tendsto (area d univ K) atTop (𝓝 c)) :
    HasContent d K c := by
  have hlog : Tendsto (fun ε : ℝ => -Real.log ε) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  refine (h.comp hlog).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : 0 < ε := hε
  show area d univ K (-Real.log ε) = _
  unfold area near
  rw [neg_neg, Real.exp_log hε', univ_inter, Real.rpow_def_of_pos hε']
  congr 2
  · ext z
    show Metric.infDist z K ≤ ε ↔ Metric.infEDist z K ≤ ENNReal.ofReal ε
    rw [ENNReal.le_ofReal_iff_toReal_le (Metric.infEDist_ne_top hne) hε'.le]
    rfl
  · congr 1
    ring

end Arcs

/-- **From squares to arcs.** -/
theorem exists_arcMeasure {d : ℝ} (hd : d ∈ Ioo 1 2) {A : Curve} (hs : A.Simple) (hc : halfChord A)
    (hr : A.realTrace = {0}) (h5 : BoxLimits d A) (h6 : SmallBoxes d A) :
    ∃ m : Measure ℝ, IsArcMeasure d A m ∧ BoxMass d A m := by
  have _ := hd
  have D := Arcs.arcData hs hc hr h5 h6
  obtain ⟨m, hm1, hm2, hm3⟩ := D.exists_measure
  have hm : Arcs.IsLen d (point A) m := ⟨hm1, hm2, hm3⟩
  refine ⟨m, ⟨hm1, fun s t h0 hst h1 => ?_, fun s t h0 h1 => ?_, hm3⟩, fun n j k hk => ?_⟩
  · rw [Arcs.arc_eq hs hc h0 h1, hm2 s t h0 hst h1]
    exact Arcs.hasContent_of (Arcs.Data.arc_ne hst) (D.tendsto_len h0 hst h1)
  · by_cases hst : s ≤ t
    · rw [hm2 s t h0 hst h1]
      exact D.len_ne_top h0 hst h1
    · rw [Icc_eq_empty hst, measure_empty]
      exact ENNReal.zero_ne_top
  · have : BorelSpace Sph := ⟨rfl⟩
    have hmeas : Measurable (point A) := Lib.N1_1.measurable_value.comp (Lib.N17_2Window.continuous_run A).measurable
    rw [Measure.map_apply hmeas (Arcs.measurable_sq n j k)]
    exact D.boxMass hm (Arcs.compact_sq n j k) (Arcs.closure_sq_H n j hk)
      (fun l : ℕ => Arcs.frontier_strip n j hk l) (h5.strips n j k hk)

end MoT.N23
