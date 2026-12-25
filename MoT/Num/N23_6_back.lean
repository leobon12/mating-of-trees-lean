import MoT.Num.N23_6_fwd
import IGBlueprint.Lib.N1_1LiftMeas
import IGBlueprint.Lib.N47_3FinThr
import IGBlueprint.Lib.N10_3FinVal
import IGBlueprint.Lib.N40_2CorWord
import IGBlueprint.Lib.ExtWangWuLevelPath

/-! # 23.6, a: the two-sided contacts from the forward contacts

`contactsNull_of_fwd` is deterministic. Let `A` be covered by conformal images of pieces of curves which have their content
measure, stay in the upper half plane, and satisfy the second moment `Energy` over the dyadic squares. If the contacts of each
simple piece with the later times carry no mass (`ContactsForwardNull`), then so do the contacts with all other times.

For a piece before the piece under consideration, the forward property gives that the common set `K` of the two has zero mass on
the earlier piece, so zero content. Then the number of squares of side `2⁻ⁿ` which meet `K` is `o(2^{dn})`, this survives the
change of chart, and Cauchy-Schwarz with `Energy` gives that the chord measure of `K` vanishes.

`ae_energy` and `ae_inHalf` give the two properties for almost every chord. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.N23.Rays

/-! ### Dyadic squares -/

/-- The indices of the square of side `2⁻ⁿ` which holds `z`. -/
def sqIdx (n : ℕ) (z : ℂ) : ℤ × ℤ := (⌊z.re * 2 ^ n⌋, ⌊z.im * 2 ^ n⌋)

theorem measurable_sqIdx (n : ℕ) : Measurable (sqIdx n) :=
  (Complex.measurable_re.mul_const _).floor.prodMk (Complex.measurable_im.mul_const _).floor

theorem measurableSet_square (n : ℕ) (i : ℤ × ℤ) : MeasurableSet (sqIdx n ⁻¹' {i}) :=
  measurable_sqIdx n (measurableSet_singleton i)

theorem finite_sqIdx (n : ℕ) {K : Set ℂ} (hK : Bornology.IsBounded K) : (sqIdx n '' K).Finite := by
  obtain ⟨R, hR⟩ := hK.exists_norm_le
  refine ((Set.finite_Icc ⌊-R * 2 ^ n⌋ ⌊R * 2 ^ n⌋).prod (Set.finite_Icc ⌊-R * 2 ^ n⌋ ⌊R * 2 ^ n⌋)).subset ?_
  rintro _ ⟨z, hz, rfl⟩
  have h1 := abs_le.1 ((Complex.abs_re_le_norm z).trans (hR z hz))
  have h2 := abs_le.1 ((Complex.abs_im_le_norm z).trans (hR z hz))
  have h2n : (0 : ℝ) ≤ 2 ^ n := by positivity
  exact ⟨⟨Int.floor_le_floor (mul_le_mul_of_nonneg_right h1.1 h2n),
      Int.floor_le_floor (mul_le_mul_of_nonneg_right h1.2 h2n)⟩,
    ⟨Int.floor_le_floor (mul_le_mul_of_nonneg_right h2.1 h2n),
      Int.floor_le_floor (mul_le_mul_of_nonneg_right h2.2 h2n)⟩⟩

theorem norm_sub_le_of_sqIdx {n : ℕ} {z w : ℂ} (h : sqIdx n z = sqIdx n w) : ‖z - w‖ ≤ 2 * ((2 : ℝ) ^ n)⁻¹ := by
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have key : ∀ x y : ℝ, ⌊x * 2 ^ n⌋ = ⌊y * 2 ^ n⌋ → |x - y| ≤ ((2 : ℝ) ^ n)⁻¹ := by
    intro x y hxy
    have h1 := Int.abs_sub_lt_one_of_floor_eq_floor hxy
    rw [← sub_mul, abs_mul, abs_of_pos h2n] at h1
    rw [inv_eq_one_div, le_div_iff₀ h2n]
    exact h1.le
  have h1 := key _ _ (congrArg Prod.fst h)
  have h2 := key _ _ (congrArg Prod.snd h)
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re, Complex.sub_im]
  linarith

theorem volume_square (n : ℕ) (i : ℤ × ℤ) :
    volume (sqIdx n ⁻¹' {i}) = ENNReal.ofReal ((((2 : ℝ) ^ n)⁻¹) ^ 2) := by
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have e : sqIdx n ⁻¹' {i} = Complex.measurableEquivRealProd ⁻¹'
      (Ico ((i.1 : ℝ) / 2 ^ n) (((i.1 : ℝ) + 1) / 2 ^ n) ×ˢ Ico ((i.2 : ℝ) / 2 ^ n) (((i.2 : ℝ) + 1) / 2 ^ n)) := by
    ext z
    simp only [mem_preimage, mem_singleton_iff, sqIdx, Prod.ext_iff, Int.floor_eq_iff, mem_prod, mem_Ico,
      Complex.measurableEquivRealProd_apply, div_le_iff₀ h2n, lt_div_iff₀ h2n]
  rw [e, Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Ico, Real.volume_Ico]
  have h1 : ∀ x : ℝ, (x + 1) / 2 ^ n - x / 2 ^ n = ((2 : ℝ) ^ n)⁻¹ := fun x => by
    field_simp
    ring
  rw [h1, h1, ← ENNReal.ofReal_mul (by positivity), sq]

/-- A set of zero `d`-content meets `o(2^{dn})` squares of side `2⁻ⁿ`. -/
theorem tendsto_count_of_zero_content {d : ℝ} {K : Set ℂ} (hK : Bornology.IsBounded K) (h0 : HasContent d K 0) :
    Tendsto (fun n : ℕ => ((finite_sqIdx n hK).toFinset.card : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ (-d * n)))
      atTop (𝓝 0) := by
  set s : ℕ → ℝ := fun n => ((2 : ℝ) ^ n)⁻¹ with hs
  have hspos : ∀ n, 0 < s n := fun n => by positivity
  have hε : Tendsto (fun n => 2 * s n) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have h := (tendsto_inv_atTop_zero.comp
        (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ)))).const_mul (2 : ℝ)
      rw [mul_zero] at h
      exact h
    · exact mem_Ioi.2 (by have := hspos n; positivity)
  have h1 := h0.comp hε
  have h2 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ((2 : ℝ) ^ (2 - d))) h1 (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le') (fun n => ?_)
  set T := (finite_sqIdx n hK).toFinset with hT
  have hsq : (T.card : ℝ≥0∞) * ENNReal.ofReal (s n ^ 2) ≤ volume (Metric.cthickening (2 * s n) K) := by
    have hd : (T : Set (ℤ × ℤ)).PairwiseDisjoint fun i => sqIdx n ⁻¹' {i} := fun i _ j _ hij =>
      Disjoint.preimage _ (disjoint_singleton.2 hij)
    calc (T.card : ℝ≥0∞) * ENNReal.ofReal (s n ^ 2) = ∑ i ∈ T, volume (sqIdx n ⁻¹' {i}) := by
          simp only [volume_square, Finset.sum_const, nsmul_eq_mul, hs]
      _ = volume (⋃ i ∈ T, sqIdx n ⁻¹' {i}) :=
          (measure_biUnion_finset hd fun i _ => measurableSet_square n i).symm
      _ ≤ _ := by
          refine measure_mono (iUnion₂_subset fun i hi z hz => ?_)
          obtain ⟨w, hw, hwi⟩ := (finite_sqIdx n hK).mem_toFinset.1 hi
          have h : sqIdx n z = sqIdx n w := (mem_singleton_iff.1 hz).trans hwi.symm
          exact Metric.mem_cthickening_of_dist_le z w _ K hw
            (by rw [dist_eq_norm]; exact norm_sub_le_of_sqIdx h)
  have hpow : (2 : ℝ) ^ (-d * n) = (2 : ℝ) ^ (2 - d) * (s n ^ 2 * (2 * s n) ^ (d - 2)) := by
    have e1 : s n = (2 : ℝ) ^ (-(n : ℝ)) := by
      rw [Real.rpow_neg two_pos.le, Real.rpow_natCast]
    have e2 : 2 * s n = (2 : ℝ) ^ (1 - (n : ℝ)) := by
      rw [sub_eq_add_neg, Real.rpow_add two_pos, Real.rpow_one, e1]
    have e3 : s n ^ 2 = (2 : ℝ) ^ (-(n : ℝ) + -(n : ℝ)) := by
      rw [Real.rpow_add two_pos, ← e1, sq]
    rw [e2, e3, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    congr 1
    ring
  calc (T.card : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ (-d * n))
      = ENNReal.ofReal ((2 : ℝ) ^ (2 - d)) *
          ((T.card : ℝ≥0∞) * ENNReal.ofReal (s n ^ 2) * ENNReal.ofReal ((2 * s n) ^ (d - 2))) := by
        rw [hpow, ENNReal.ofReal_mul (Real.rpow_nonneg two_pos.le _), ENNReal.ofReal_mul (sq_nonneg _)]
        ring
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (2 - d)) *
          (volume (Metric.cthickening (2 * s n) K) * ENNReal.ofReal ((2 * s n) ^ (d - 2))) :=
        mul_le_mul_right (mul_le_mul_left hsq _) _

/-- A Lipschitz image meets a bounded multiple of as many squares. -/
theorem card_image_le {L : ℝ≥0} {g : ℂ → ℂ} {K : Set ℂ} (hg : LipschitzOnWith L g K) (hK : Bornology.IsBounded K)
    (hgK : Bornology.IsBounded (g '' K)) :
    ∃ c : ℕ, ∀ n, (finite_sqIdx n hgK).toFinset.card ≤ c * (finite_sqIdx n hK).toFinset.card := by
  set R : ℤ := ⌈2 * (L : ℝ)⌉ with hR
  refine ⟨(Finset.Icc (-R) R).card * (Finset.Icc (-R) R).card, fun n => ?_⟩
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  set T := (finite_sqIdx n hK).toFinset with hT
  have hrep : ∀ i : T, ∃ w ∈ K, sqIdx n w = (i : ℤ × ℤ) := fun i => (finite_sqIdx n hK).mem_toFinset.1 i.2
  choose w hwK hwi using hrep
  set j : T → ℤ × ℤ := fun i => sqIdx n (g (w i)) with hj
  set B : T → Finset (ℤ × ℤ) := fun i =>
    Finset.Icc ((j i).1 - R) ((j i).1 + R) ×ˢ Finset.Icc ((j i).2 - R) ((j i).2 + R) with hB
  have hBc : ∀ i, (B i).card = (Finset.Icc (-R) R).card * (Finset.Icc (-R) R).card := by
    intro i
    have h1 : ∀ a : ℤ, (Finset.Icc (a - R) (a + R)).card = (Finset.Icc (-R) R).card := fun a => by
      rw [Int.card_Icc, Int.card_Icc]
      congr 1
      omega
    rw [hB, Finset.card_product, h1, h1]
  have hfl : ∀ a b : ℝ, |a - b| ≤ 2 * L → ⌊a⌋ ∈ Finset.Icc (⌊b⌋ - R) (⌊b⌋ + R) := by
    have h1 : ∀ a b : ℝ, a ≤ b + 2 * L → ⌊a⌋ ≤ ⌊b⌋ + R := by
      intro a b hab
      refine Int.floor_le_iff.2 ?_
      have h2 := Int.lt_floor_add_one b
      have h3 := Int.le_ceil (2 * (L : ℝ))
      push_cast
      rw [hR]
      linarith
    intro a b hab
    have h := abs_le.1 hab
    have h2 := h1 a b (by linarith [h.2])
    have h3 := h1 b a (by linarith [h.1])
    exact Finset.mem_Icc.2 ⟨by omega, h2⟩
  have hsub : (finite_sqIdx n hgK).toFinset ⊆ T.attach.biUnion B := by
    intro i hi
    obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := (finite_sqIdx n hgK).mem_toFinset.1 hi
    have hzT : sqIdx n z ∈ T := (finite_sqIdx n hK).mem_toFinset.2 ⟨z, hz, rfl⟩
    set i0 : T := ⟨sqIdx n z, hzT⟩ with hi0
    have hd : ‖g z - g (w i0)‖ ≤ L * (2 * ((2 : ℝ) ^ n)⁻¹) := by
      have h1 := hg.dist_le_mul z hz (w i0) (hwK i0)
      rw [dist_eq_norm, dist_eq_norm] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (norm_sub_le_of_sqIdx (hwi i0).symm) L.2)
    have hd' : ‖g z - g (w i0)‖ * 2 ^ n ≤ 2 * L := by
      refine (mul_le_mul_of_nonneg_right hd h2n.le).trans_eq ?_
      field_simp
    have key : ∀ x y : ℝ, |x - y| ≤ ‖g z - g (w i0)‖ → |x * 2 ^ n - y * 2 ^ n| ≤ 2 * L := by
      intro x y hxy
      rw [← sub_mul, abs_mul, abs_of_pos h2n]
      exact (mul_le_mul_of_nonneg_right hxy h2n.le).trans hd'
    refine Finset.mem_biUnion.2 ⟨i0, Finset.mem_attach _ _, Finset.mem_product.2 ⟨?_, ?_⟩⟩
    · refine hfl _ _ (key _ _ ?_)
      rw [← Complex.sub_re]
      exact Complex.abs_re_le_norm _
    · refine hfl _ _ (key _ _ ?_)
      rw [← Complex.sub_im]
      exact Complex.abs_im_le_norm _
  calc (finite_sqIdx n hgK).toFinset.card ≤ (T.attach.biUnion B).card := Finset.card_le_card hsub
    _ ≤ T.attach.card * ((Finset.Icc (-R) R).card * (Finset.Icc (-R) R).card) :=
        Finset.card_biUnion_le_card_mul _ _ _ fun i _ => (hBc i).le
    _ = _ := by rw [Finset.card_attach, mul_comm]

/-! ### The inverse of the chart -/

theorem exists_lipschitz_inverse {U : Set ℂ} {f : ℂ → ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hfi : InjOn f U) (hf' : ∀ z ∈ U, deriv f z ≠ 0) {P : Set ℂ} (hP : IsCompact P) (hPU : P ⊆ U) :
    ∃ L : ℝ≥0, ∀ z ∈ P, ∀ w ∈ P, ‖z - w‖ ≤ L * ‖f z - f w‖ := by
  by_contra hcon
  push Not at hcon
  choose z hz w hw hlt using fun n : ℕ => hcon n
  obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, φ, hφ, hlim⟩ :=
    (hP.prod hP).tendsto_subseq (x := fun n => (z n, w n)) fun n => ⟨hz n, hw n⟩
  have hza : Tendsto (fun n => z (φ n)) atTop (𝓝 a) := (continuous_fst.tendsto _).comp hlim
  have hwb : Tendsto (fun n => w (φ n)) atTop (𝓝 b) := (continuous_snd.tendsto _).comp hlim
  have hfat : ∀ u ∈ P, Tendsto f (𝓝 u) (𝓝 (f u)) := fun u hu =>
    (hf.continuousOn.continuousAt (hU.mem_nhds (hPU hu))).tendsto
  have hfab : f a = f b := by
    have h1 : Tendsto (fun n => ‖f (z (φ n)) - f (w (φ n))‖) atTop (𝓝 ‖f a - f b‖) :=
      (((hfat a ha).comp hza).sub ((hfat b hb).comp hwb)).norm
    have h2 : Tendsto (fun n => ‖f (z (φ n)) - f (w (φ n))‖) atTop (𝓝 0) := by
      obtain ⟨M, hM⟩ := hP.isBounded.exists_norm_le
      have h3 : Tendsto (fun n => (2 * M) / (φ n : ℝ)) atTop (𝓝 0) :=
        (tendsto_const_div_atTop_nhds_zero_nat (2 * M)).comp hφ.tendsto_atTop
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h3
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < φ n := by
        have : 1 ≤ φ n := hn.trans hφ.le_apply
        exact_mod_cast this
      rw [le_div_iff₀ hn0, mul_comm]
      have h4 := hlt (φ n)
      push_cast at h4
      have h5 : ‖z (φ n) - w (φ n)‖ ≤ 2 * M :=
        (norm_sub_le _ _).trans (by linarith [hM _ (hz (φ n)), hM _ (hw (φ n))])
      linarith
    exact sub_eq_zero.1 (norm_eq_zero.1 (tendsto_nhds_unique h1 h2))
  have hab : a = b := hfi (hPU ha) (hPU hb) hfab
  subst hab
  have hs : HasStrictDerivAt f (deriv f a) a := (hf.analyticAt (hU.mem_nhds (hPU ha))).hasStrictDerivAt
  have hc0 : 0 < ‖deriv f a‖ := norm_pos_iff.2 (hf' a (hPU ha))
  have h3 := hs.hasStrictFDerivAt.isLittleO.def (half_pos hc0)
  have h4 := (hza.prodMk_nhds hwb).eventually h3
  have h5 : ∀ᶠ n in atTop, 2 / ‖deriv f a‖ < (φ n : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).eventually_gt_atTop _
  obtain ⟨n, h6, h7⟩ := (h4.and h5).exists
  set u := z (φ n) with hu
  set v := w (φ n) with hv
  have h8 : ‖f u - f v - (u - v) * deriv f a‖ ≤ ‖deriv f a‖ / 2 * ‖u - v‖ := by
    simpa [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] using h6
  have h9 : ‖(u - v) * deriv f a‖ - ‖f u - f v‖ ≤ ‖f u - f v - (u - v) * deriv f a‖ := by
    rw [norm_sub_rev (f u - f v)]
    exact norm_sub_norm_le _ _
  rw [norm_mul] at h9
  have h10 : ‖u - v‖ ≤ 2 / ‖deriv f a‖ * ‖f u - f v‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc0]
    nlinarith
  have h11 := hlt (φ n)
  rw [← hu, ← hv] at h11
  push_cast at h11
  have h12 := mul_le_mul_of_nonneg_right h7.le (norm_nonneg (f u - f v))
  linarith

/-! ### The content of a set of no mass on a piece -/

theorem volume_cthickening_biUnion_le {ι : Type*} (G : Finset ι) (S : ι → Set ℂ) (ε : ℝ) :
    volume (Metric.cthickening ε (⋃ i ∈ G, S i)) ≤ ∑ i ∈ G, volume (Metric.cthickening ε (S i)) := by
  classical
  induction G using Finset.induction with
  | empty => simp
  | insert i G hi ih =>
    rw [Finset.set_biUnion_insert, Metric.cthickening_union, Finset.sum_insert hi]
    exact (measure_union_le _ _).trans (add_le_add le_rfl ih)

theorem hasContent_zero_of_null {d : ℝ} {c : ℝ → ℂ} {s t : ℝ} (hst : s < t) {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν0 : ∀ u, ν {u} = 0) (hcont : ∀ p q, s ≤ p → p ≤ q → q ≤ t → HasContent d (c '' Icc p q) (ν (Icc p q)))
    {Z : Set ℝ} (hZc : IsClosed Z) (hZst : Z ⊆ Icc s t) (hZ : ν Z = 0) : HasContent d (c '' Z) 0 := by
  rw [HasContent, ENNReal.tendsto_nhds_zero]
  intro δ hδ
  obtain ⟨h0, hh0, hsmall⟩ : ∃ h0 : ℝ, 0 < h0 ∧ ν (Metric.cthickening h0 Z) < δ := by
    have hlim : Tendsto (fun h => ν (Metric.cthickening h Z)) (𝓝[>] 0) (𝓝 0) := by
      have := (tendsto_measure_cthickening_of_isClosed (μ := ν) (s := Z) ⟨1, one_pos, measure_ne_top ν _⟩
        hZc).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      rwa [hZ] at this
    obtain ⟨h0, h1, h2⟩ := ((hlim.eventually_lt_const hδ).and self_mem_nhdsWithin).exists
    exact ⟨h0, h2, h1⟩
  obtain ⟨N, hN⟩ := exists_nat_gt ((t - s) / h0)
  have hN0 : (0 : ℝ) < N := (div_pos (sub_pos.2 hst) hh0).trans hN
  have hN1 : 0 < N := by exact_mod_cast hN0
  set h : ℝ := (t - s) / N with hh
  have hhpos : 0 < h := div_pos (sub_pos.2 hst) hN0
  have hhh0 : h ≤ h0 := by
    rw [hh, div_le_iff₀ hN0]
    rw [div_lt_iff₀ hh0] at hN
    linarith
  have hNh : (N : ℝ) * h = t - s := mul_div_cancel₀ _ hN0.ne'
  set cell : ℕ → Set ℝ := fun r => Icc (s + r * h) (s + (r + 1) * h) with hcell
  set G : Finset ℕ := (Finset.range N).filter fun r => (cell r ∩ Z).Nonempty with hG
  have hGN : ∀ r ∈ G, r < N := fun r hr => Finset.mem_range.1 (Finset.mem_filter.1 hr).1
  have hle : ∀ r : ℕ, s + (r : ℝ) * h ≤ s + ((r : ℝ) + 1) * h := fun r => by nlinarith
  have hbounds : ∀ r ∈ G, s ≤ s + (r : ℝ) * h ∧ s + ((r : ℝ) + 1) * h ≤ t := by
    intro r hr
    have h1 : (r : ℝ) + 1 ≤ N := by exact_mod_cast hGN r hr
    have h2 := mul_le_mul_of_nonneg_right h1 hhpos.le
    have h3 : 0 ≤ (r : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hhpos.le
    constructor <;> linarith
  have hcellZ : ∀ r ∈ G, cell r ⊆ Metric.cthickening h0 Z := by
    intro r hr u hu
    obtain ⟨v, hv, hvZ⟩ := (Finset.mem_filter.1 hr).2
    refine Metric.mem_cthickening_of_dist_le u v h0 Z hvZ (le_trans ?_ hhh0)
    rw [Real.dist_eq, abs_le]
    simp only [hcell, mem_Icc] at hu hv
    constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]
  have hcover : Z ⊆ ⋃ r ∈ G, cell r := by
    intro u hu
    have hus := hZst hu
    have h1 : 0 ≤ (u - s) / h := div_nonneg (by linarith [hus.1]) hhpos.le
    set r := min ⌊(u - s) / h⌋₊ (N - 1) with hr
    have hrN : r < N := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hN1 one_pos)
    have huc : u ∈ cell r := by
      constructor
      · have : (r : ℝ) * h ≤ u - s :=
          (le_div_iff₀ hhpos).1 ((Nat.cast_le.2 (min_le_left _ _)).trans (Nat.floor_le h1))
        linarith
      · rcases le_total ⌊(u - s) / h⌋₊ (N - 1) with hl | hl
        · have h2 : u - s < ((r : ℝ) + 1) * h := by
            rw [hr, min_eq_left hl]
            exact (div_lt_iff₀ hhpos).1 (Nat.lt_floor_add_one _)
          linarith
        · have h2 : r + 1 = N := by rw [hr, min_eq_right hl]; omega
          have h3 : ((r : ℝ) + 1) * h = t - s := by
            rw [← hNh, ← h2]; push_cast; ring
          linarith [hus.2]
    exact mem_biUnion (Finset.mem_filter.2 ⟨Finset.mem_range.2 hrN, u, huc, hu⟩) huc
  have hsum : ∑ r ∈ G, ν (cell r) < δ := by
    have hdis : (G : Set ℕ).Pairwise fun i j => AEDisjoint ν (cell i) (cell j) := by
      have key : ∀ i j : ℕ, i < j → ν (cell i ∩ cell j) = 0 := by
        intro i j hij
        refine measure_mono_null (fun u hu => ?_) (hν0 (s + j * h))
        have h1 : ((i : ℝ) + 1) * h ≤ (j : ℝ) * h :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hhpos.le
        exact le_antisymm (by linarith [hu.1.2]) hu.2.1
      intro i _ j _ hij
      rcases lt_or_gt_of_ne hij with hl | hl
      · exact key i j hl
      · show ν (cell i ∩ cell j) = 0
        rw [inter_comm]
        exact key j i hl
    rw [← measure_biUnion_finset₀ hdis fun r _ => measurableSet_Icc.nullMeasurableSet]
    exact (measure_mono (iUnion₂_subset hcellZ)).trans_lt hsmall
  have hlim : Tendsto (fun ε => ∑ r ∈ G, volume (Metric.cthickening ε (c '' cell r)) * ENNReal.ofReal (ε ^ (d - 2)))
      (𝓝[>] 0) (𝓝 (∑ r ∈ G, ν (cell r))) :=
    tendsto_finsetSum _ fun r hr => hcont _ _ (hbounds r hr).1 (hle r) (hbounds r hr).2
  filter_upwards [hlim.eventually_lt_const hsum] with ε hε
  refine le_trans ?_ hε.le
  rw [← Finset.sum_mul]
  refine mul_le_mul_left ((measure_mono (Metric.cthickening_subset_of_subset _ ?_)).trans
    (volume_cthickening_biUnion_le G (fun r => c '' cell r) ε)) _
  refine (image_mono hcover).trans ?_
  rw [image_iUnion₂]

/-- The common set of a piece and a later piece has no content. -/
theorem hasContent_zero_inter {d : ℝ} {A : Curve} {a b a' b' : ℝ} {ν ν' : Measure ℝ} (h : Patch d A a b ν)
    (h' : Patch d A a' b' ν') (hcon : ContactsForwardNull d A) {s t p q : ℝ} (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (htp : t < p) (ha'p : a' ≤ p) (hqb' : q ≤ b') :
    HasContent d (point A '' Icc s t ∩ point A '' Icc p q) 0 := by
  have := h.isFinite
  have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc has htb
  have hsub' : Icc p q ⊆ Icc a' b' := Icc_subset_Icc ha'p hqb'
  have hfin : ∀ u ∈ Icc s t, A.run u = pt (point A u) := fun u hu => h.fin u (hsub hu)
  have hfin' : ∀ u ∈ Icc p q, A.run u = pt (point A u) := fun u hu => h'.fin u (hsub' hu)
  have hcont : ∀ s' t', s ≤ s' → s' ≤ t' → t' ≤ t → HasContent d (arc A s' t') (ν (Icc s' t')) :=
    fun s' t' h1 h2 h3 => h.content s' t' (has.trans h1) h2 (h3.trans htb)
  have hJ : Icc p q ⊆ Ioo t 1 := fun v hv =>
    ⟨htp.trans_le hv.1, (hv.2.trans hqb').trans_lt h'.lt_one⟩
  have h0 := hcon s t (h.pos.trans_le has) hst.le (htb.trans_lt h.lt_one) (h.inj.mono hsub) hfin ν h.diffuse
    (measure_ne_top ν _) hcont (Icc p q) isCompact_Icc hJ
  set Z : Set ℝ := Icc s t ∩ point A ⁻¹' (point A '' Icc p q) with hZ
  have hZc : IsClosed Z :=
    (continuousOn_point hfin).preimage_isClosed_of_isClosed isClosed_Icc
      (isCompact_Icc.image_of_continuousOn (continuousOn_point hfin')).isClosed
  have hZ0 : ν Z = 0 := by
    refine measure_mono_null (fun u hu => ?_) h0
    obtain ⟨v, hv, huv⟩ := hu.2
    exact ⟨hu.1, v, hv, by rw [hfin' v hv, hfin u hu.1, huv]⟩
  have key := hasContent_zero_of_null (d := d) (c := point A) hst h.diffuse
    (fun p' q' h1 h2 h3 => by
      rw [← arc_eq fun u hu => hfin u ⟨h1.trans hu.1, hu.2.trans h3⟩]
      exact hcont p' q' h1 h2 h3) hZc inter_subset_left hZ0
  rwa [hZ, image_inter_preimage] at key

/-! ### The chord measure of a set of no content -/

/-- The second moment of the chord measure over the dyadic squares, along infinitely many scales. -/
def Energy (d : ℝ) (C : Curve) (m : Measure ℝ) : Prop :=
  ∀ K : Set ℂ, IsCompact K → K ⊆ IGBlueprint.H → ∃ M : ℝ≥0, ∃ᶠ n : ℕ in atTop, ∀ G : Finset (ℤ × ℤ),
    (G : Set (ℤ × ℤ)) ⊆ sqIdx n '' K →
      ∑ i ∈ G, (m (point C ⁻¹' (sqIdx n ⁻¹' {i}))) ^ 2 ≤ M * ENNReal.ofReal ((2 : ℝ) ^ (-d * n))

/-- The curve is in the open half plane at the interior times. -/
def InHalf (C : Curve) : Prop := ∀ u ∈ Ioo (0 : ℝ) 1, point C u ∈ IGBlueprint.H

theorem null_of_zero_content {d : ℝ} {C : Curve} {m : Measure ℝ} (hE : Energy d C m) {J : Set ℝ} (hJ : m J ≠ ∞)
    {K : Set ℂ} (hK : IsCompact K) (h0 : HasContent d K 0) {g : ℂ → ℂ} {L : ℝ≥0} (hg : LipschitzOnWith L g K)
    (hH : g '' K ⊆ IGBlueprint.H) : m.restrict J (point C ⁻¹' (g '' K)) = 0 := by
  have hgK : IsCompact (g '' K) := hK.image_of_continuousOn hg.continuousOn
  obtain ⟨M, hM⟩ := hE _ hgK hH
  obtain ⟨c0, hc0⟩ := card_image_le hg hK.isBounded hgK.isBounded
  have : IsFiniteMeasure (m.restrict J) := isFiniteMeasure_restrict.2 hJ
  set ρ := m.restrict J with hρ
  set S := point C ⁻¹' (g '' K) with hS
  set N : ℕ → ℝ≥0∞ := fun n =>
    ((finite_sqIdx n hK.isBounded).toFinset.card : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ (-d * n)) with hN
  have hlim : Tendsto (fun n => ((c0 : ℝ≥0∞) * M) * N n) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (a := (c0 : ℝ≥0∞) * M) (tendsto_count_of_zero_content hK.isBounded h0)
      (Or.inr (ENNReal.mul_ne_top (ENNReal.natCast_ne_top c0) ENNReal.coe_ne_top))
    rwa [mul_zero] at this
  have hfr : ∃ᶠ n in atTop, ρ S ^ 2 ≤ ((c0 : ℝ≥0∞) * M) * N n := by
    refine hM.mono fun n hn => ?_
    set G := (finite_sqIdx n hgK.isBounded).toFinset with hG
    set x : ℤ × ℤ → ℝ≥0∞ := fun i => ρ (point C ⁻¹' (sqIdx n ⁻¹' {i})) with hx
    have h1 : ρ S ≤ ∑ i ∈ G, x i := by
      refine (measure_mono fun u hu => ?_).trans (measure_biUnion_finset_le _ _)
      exact mem_biUnion ((finite_sqIdx n hgK.isBounded).mem_toFinset.2 ⟨point C u, hu, rfl⟩) rfl
    have h2 : (∑ i ∈ G, x i) ^ 2 ≤ (G.card : ℝ≥0∞) * ∑ i ∈ G, x i ^ 2 := by
      have h := ENNReal.rpow_sum_le_const_mul_sum_rpow G x (p := 2) one_le_two
      norm_num [ENNReal.rpow_two] at h
      exact h
    have h3 : ∑ i ∈ G, x i ^ 2 ≤ M * ENNReal.ofReal ((2 : ℝ) ^ (-d * n)) := by
      refine le_trans (Finset.sum_le_sum fun i _ => ?_) (hn G (by rw [hG, Set.Finite.coe_toFinset]))
      exact pow_le_pow_left' (Measure.restrict_apply_le _ _) 2
    have h4 : (G.card : ℝ≥0∞) ≤ (c0 : ℝ≥0∞) * ((finite_sqIdx n hK.isBounded).toFinset.card : ℝ≥0∞) := by
      exact_mod_cast hc0 n
    calc ρ S ^ 2 ≤ (∑ i ∈ G, x i) ^ 2 := pow_le_pow_left' h1 2
      _ ≤ (G.card : ℝ≥0∞) * ∑ i ∈ G, x i ^ 2 := h2
      _ ≤ ((c0 : ℝ≥0∞) * ((finite_sqIdx n hK.isBounded).toFinset.card : ℝ≥0∞)) *
          (M * ENNReal.ofReal ((2 : ℝ) ^ (-d * n))) := mul_le_mul' h4 h3
      _ = ((c0 : ℝ≥0∞) * M) * N n := by rw [hN]; ring
  have h5 : (0 : ℝ≥0∞) ∈ Ici (ρ S ^ 2) := isClosed_Ici.mem_of_frequently_of_tendsto hfr hlim
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h5 zero_le')

/-! ### The patch measure as a change of chart -/

/-- The mass which the chart puts on the times of the ray. -/
def chartMeas (d : ℝ) (C : Curve) (σ : ℝ ≃o ℝ) (f : ℂ → ℂ) (m : Measure ℝ) (a b : ℝ) : Measure ℝ :=
  ((m.restrict (Icc (σ a) (σ b))).withDensity fun u => ENNReal.ofReal (‖deriv f (point C u)‖ ^ d)).map σ.symm

theorem chartMeas_content {d : ℝ} (hd : d ∈ Ioo 1 2) (hchart : type_of% @content_change_of_chart)
    {A C : Curve} {a b : ℝ} {σ : ℝ ≃o ℝ} {U : Set ℂ} {f : ℂ → ℂ} {m : Measure ℝ} (hm : IsContentMeasure d C m)
    (ha' : 0 < σ a) (hb' : σ b < 1) (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hfi : InjOn f U)
    (hi : InjOn (point C) (Icc (σ a) (σ b)))
    (hC : ∀ u ∈ Icc (σ a) (σ b), C.run u = pt (point C u) ∧ point C u ∈ U)
    (hA : ∀ s ∈ Icc a b, A.run s = pt (f (point C (σ s)))) {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    HasContent d (arc A s t) (chartMeas d C σ f m a b (Icc s t)) := by
  set J := Icc (σ a) (σ b) with hJ
  have hcc : ContinuousOn (point C) J := continuousOn_point fun u hu => (hC u hu).1
  have hmaps : MapsTo (point C) J U := fun u hu => (hC u hu).2
  have hfin : m J ≠ ∞ := hm.finite _ _ ha' hb'
  have hpA : ∀ u ∈ Icc a b, point A u = f (point C (σ u)) := fun u hu => by
    show value (A.run u) = _
    rw [hA u hu]; rfl
  have hfinA : ∀ u ∈ Icc a b, A.run u = pt (point A u) := fun u hu => by rw [hpA u hu, hA u hu]
  have hsub : Icc (σ s) (σ t) ⊆ J := Icc_subset_Icc (σ.monotone hs) (σ.monotone ht)
  have hcont : ∀ p q, σ a ≤ p → p ≤ q → q ≤ σ b → HasContent d (point C '' Icc p q) (m (Icc p q)) := by
    intro p q hp hpq hq
    rw [← arc_eq fun u hu => (hC u ⟨hp.trans hu.1, hu.2.trans hq⟩).1]
    exact hm.content p q (ha'.trans_le hp) hpq (hq.trans_lt hb')
  have key := hchart hd hcc hi m hm.diffuse hfin hcont hU hmaps hf hfi (σ s) (σ t) (σ.monotone hs)
    (σ.monotone hst) (σ.monotone ht)
  have e : arc A s t = (f ∘ point C) '' Icc (σ s) (σ t) := by
    rw [arc_eq fun u hu => hfinA u ⟨hs.trans hu.1, hu.2.trans ht⟩, ← σ.image_Icc, image_image]
    exact image_congr fun u hu => hpA u ⟨hs.trans hu.1, hu.2.trans ht⟩
  have hpre : σ.symm ⁻¹' Icc s t = Icc (σ s) (σ t) := by
    rw [← σ.image_Icc, σ.image_eq_preimage_symm]
  have e2 : chartMeas d C σ f m a b (Icc s t) =
      ∫⁻ u in Icc (σ s) (σ t), ENNReal.ofReal (‖deriv f (point C u)‖ ^ d) ∂m := by
    rw [chartMeas, Measure.map_apply σ.symm.continuous.measurable measurableSet_Icc, hpre,
      withDensity_apply _ measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
      inter_eq_self_of_subset_left hsub]
  rw [e, e2]
  exact key

theorem chartMeas_zero {d : ℝ} {C : Curve} {σ : ℝ ≃o ℝ} {f : ℂ → ℂ} {m : Measure ℝ} {a b : ℝ} {E : Set ℝ}
    (hE : MeasurableSet E) (h0 : m.restrict (Icc (σ a) (σ b)) (σ '' E) = 0) : chartMeas d C σ f m a b E = 0 := by
  rw [chartMeas, Measure.map_apply σ.symm.continuous.measurable hE, ← σ.image_eq_preimage_symm]
  exact withDensity_absolutelyContinuous _ _ h0

/-! ### Lemma 1 -/

/-- **The two-sided contacts from the forward contacts.** -/
theorem contactsNull_of_fwd {d : ℝ} (hd : d ∈ Ioo 1 2) (hchart : type_of% @content_change_of_chart)
    {m : Curve → Measure ℝ} {A : Curve}
    (hc : Covered {C | IsContentMeasure d C (m C) ∧ Energy d C (m C) ∧ InHalf C} A)
    (hcon : ContactsForwardNull d A) : ContactsNull d A := by
  obtain ⟨C, a, b, σ, U, f, hcov, h⟩ := hc
  have hpatch : ∀ k, ∃ μ : Measure ℝ, Patch d A (a k) (b k) μ := by
    intro k
    obtain ⟨hS, ha, hab, hb, ha', hb', hU, hf, hfi, hf', hi, hC, hA⟩ := h k
    exact patch_of_chart hd hchart hS.1 ha hab hb ha' hb' hU hf hfi hf' hi hC hA
  choose ν hν using hpatch
  intro x y hx hxy hy hinj hfin μ hμ0 hcont J hJ hJ01 hJd
  set χ : ℕ → Measure ℝ := fun k => chartMeas d (C k) (σ k) (f k) (m (C k)) (a k) (b k) with hχ
  have hχc : ∀ k s t, a k ≤ s → s ≤ t → t ≤ b k → HasContent d (arc A s t) (χ k (Icc s t)) := by
    intro k s t hs hst ht
    obtain ⟨hS, _, _, _, ha', hb', hU, hf, hfi, _, hi, hC, hA⟩ := h k
    exact chartMeas_content hd hchart hS.1 ha' hb' hU hf hfi hi hC hA hs hst ht
  -- on the part of `[x, y]` in one chart, `μ` is the mass of the chart
  have heq : ∀ k (E : Set ℝ), E ⊆ Icc (max x (a k)) (min y (b k)) → μ E = χ k E := by
    intro k E hE
    set p := max x (a k) with hp
    set q := min y (b k) with hq
    have hfinite : IsFiniteMeasure ((χ k).restrict (Icc p q)) := by
      refine isFiniteMeasure_restrict.2 ?_
      rcases le_or_gt p q with hpq | hpq
      · have h1 : a k ≤ p := le_max_right _ _
        have h2 : q ≤ b k := min_le_right _ _
        have := (hν k).isFinite
        rw [hasContent_unique (hχc k p q h1 hpq h2) ((hν k).content p q h1 hpq h2)]
        exact measure_ne_top _ _
      · rw [Icc_eq_empty (not_le.2 hpq), measure_empty]
        exact ENNReal.zero_ne_top
    have hres : (χ k).restrict (Icc p q) = μ.restrict (Icc p q) := by
      refine Measure.ext_of_Icc _ _ fun s t _ => ?_
      rw [Measure.restrict_apply measurableSet_Icc, Measure.restrict_apply measurableSet_Icc, Icc_inter_Icc]
      rcases le_or_gt (s ⊔ p) (t ⊓ q) with hle | hlt
      · have h1 : a k ≤ s ⊔ p := (le_max_right x (a k)).trans le_sup_right
        have h2 : t ⊓ q ≤ b k := inf_le_right.trans (min_le_right _ _)
        have h3 : x ≤ s ⊔ p := (le_max_left x (a k)).trans le_sup_right
        have h4 : t ⊓ q ≤ y := inf_le_right.trans (min_le_left _ _)
        exact hasContent_unique (hχc k _ _ h1 hle h2) (hcont _ _ h3 hle h4)
      · rw [Icc_eq_empty (not_le.2 hlt), measure_empty, measure_empty]
    rw [← Measure.restrict_eq_self μ hE, ← Measure.restrict_eq_self (χ k) hE, hres]
  have hcovxy : Icc x y ⊆ ⋃ k, Ioo (a k) (b k) := fun u hu =>
    mem_iUnion.2 (hcov u ⟨hx.trans_le hu.1, hu.2.trans_lt hy⟩)
  have hμxy : μ (Icc x y) ≠ ∞ := by
    obtain ⟨F, hF⟩ := isCompact_Icc.elim_finite_subcover (fun k => Ioo (a k) (b k)) (fun _ => isOpen_Ioo) hcovxy
    have h1 : Icc x y ⊆ ⋃ k ∈ F, Icc (max x (a k)) (min y (b k)) := by
      intro u hu
      obtain ⟨k, hk, huk⟩ := mem_iUnion₂.1 (hF hu)
      exact mem_biUnion hk ⟨max_le hu.1 huk.1.le, le_min hu.2 huk.2.le⟩
    refine ne_top_of_le_ne_top (b := ∑ k ∈ F, μ (Icc (max x (a k)) (min y (b k)))) ?_
      ((measure_mono h1).trans (measure_biUnion_finset_le _ _))
    refine ENNReal.sum_ne_top.2 fun k _ => ?_
    rw [heq k _ subset_rfl]
    rcases le_or_gt (max x (a k)) (min y (b k)) with hpq | hpq
    · have h1 : a k ≤ max x (a k) := le_max_right _ _
      have h2 : min y (b k) ≤ b k := min_le_right _ _
      have := (hν k).isFinite
      rw [hasContent_unique (hχc k _ _ h1 hpq h2) ((hν k).content _ _ h1 hpq h2)]
      exact measure_ne_top _ _
    · rw [Icc_eq_empty (not_le.2 hpq), measure_empty]
      exact ENNReal.zero_ne_top
  have hsplit : {u | u ∈ Icc x y ∧ A.run u ∈ A.run '' J} ⊆
      {u | u ∈ Icc x y ∧ A.run u ∈ A.run '' (J ∩ Iic x)} ∪ {u | u ∈ Icc x y ∧ A.run u ∈ A.run '' (J ∩ Ici y)} := by
    rintro u ⟨hu, v, hv, huv⟩
    rcases le_or_gt v x with hvx | hvx
    · exact Or.inl ⟨hu, v, ⟨hv, hvx⟩, huv⟩
    refine Or.inr ⟨hu, v, ⟨hv, ?_⟩, huv⟩
    by_contra hvy
    exact disjoint_left.1 hJd ⟨hvx.le, (not_le.1 hvy).le⟩ hv
  refine measure_mono_null hsplit (measure_union_null ?_ ?_)
  swap
  · -- the later times
    refine hcon x y hx hxy hy hinj hfin μ hμ0 hμxy hcont (J ∩ Ici y) (hJ.inter_right isClosed_Ici) fun v hv => ?_
    refine ⟨lt_of_le_of_ne hv.2 fun hyv => ?_, (hJ01 hv.1).2⟩
    exact disjoint_left.1 hJd (right_mem_Icc.2 hxy) (hyv ▸ hv.1)
  -- the earlier times
  rcases (J ∩ Iic x).eq_empty_or_nonempty with he | hne
  · rw [he]
    simp
  obtain ⟨M, hM, hMmax⟩ := (hJ.inter_right isClosed_Iic).exists_isGreatest hne
  have hMx : M < x := lt_of_le_of_ne hM.2 fun hMx =>
    disjoint_left.1 hJd (left_mem_Icc.2 hxy) (hMx ▸ hM.1)
  set M' := (M + x) / 2 with hM'
  have hMM' : M < M' := by rw [hM']; linarith
  have hM'x : M' < x := by rw [hM']; linarith
  have hcov1 : {u | u ∈ Icc x y ∧ A.run u ∈ A.run '' (J ∩ Iic x)} ⊆ ⋃ k, ⋃ l,
      {u | u ∈ Icc (max x (a k)) (min y (b k)) ∧ a l < M' ∧ A.run u ∈ A.run '' Icc (a l) (min (b l) M')} := by
    rintro u ⟨hu, v, hv, huv⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hcovxy hu)
    obtain ⟨l, hl⟩ := hcov v (hJ01 hv.1)
    have hvM : v < M' := (hMmax hv).trans_lt hMM'
    exact mem_iUnion₂.2 ⟨k, l, ⟨max_le hu.1 hk.1.le, le_min hu.2 hk.2.le⟩, hl.1.trans hvM,
      v, ⟨hl.1.le, le_min hl.2.le hvM.le⟩, huv⟩
  refine measure_mono_null hcov1 (measure_iUnion_null fun k => measure_iUnion_null fun l => ?_)
  by_cases hl : a l < M'
  swap
  · exact measure_mono_null (fun u hu => absurd hu.2.1 hl) (measure_empty (μ := μ))
  set s := a l with hs
  set t := min (b l) M' with ht
  set p := max x (a k) with hp
  set q := min y (b k) with hq
  have hst : s < t := lt_min (hν l).lt hl
  have htp : t < p := (min_le_right _ _).trans_lt (hM'x.trans_le (le_max_left _ _))
  set W : Set ℝ := Icc p q ∩ point A ⁻¹' (point A '' Icc s t) with hW
  have hfinst : ∀ u ∈ Icc s t, A.run u = pt (point A u) := fun u hu =>
    (hν l).fin u ⟨hu.1, hu.2.trans (min_le_left _ _)⟩
  have hfinpq : ∀ u ∈ Icc p q, A.run u = pt (point A u) := fun u hu =>
    (hν k).fin u ⟨(le_max_right _ _).trans hu.1, hu.2.trans (min_le_right _ _)⟩
  have hsub : {u | u ∈ Icc p q ∧ s < M' ∧ A.run u ∈ A.run '' Icc s t} ⊆ W := by
    rintro u ⟨hu, _, v, hv, huv⟩
    exact ⟨hu, v, hv, OnePoint.coe_injective ((hfinst v hv).symm.trans (huv.trans (hfinpq u hu)))⟩
  refine measure_mono_null hsub ?_
  have hWm : MeasurableSet W :=
    ((continuousOn_point hfinpq).preimage_isClosed_of_isClosed isClosed_Icc
      (isCompact_Icc.image_of_continuousOn (continuousOn_point hfinst)).isClosed).measurableSet
  rw [heq k W inter_subset_left]
  refine chartMeas_zero hWm ?_
  obtain ⟨hS, ha, _, hb, ha', hb', hU, hf, hfi, hf', hi, hC, hA⟩ := h k
  set Jk := Icc (σ k (a k)) (σ k (b k)) with hJk
  set P := point (C k) '' Jk with hP
  have hPc : IsCompact P := isCompact_Icc.image_of_continuousOn (continuousOn_point fun u hu => (hC u hu).1)
  have hPU : P ⊆ U k := by
    rintro _ ⟨u, hu, rfl⟩
    exact (hC u hu).2
  have hPH : P ⊆ IGBlueprint.H := by
    rintro _ ⟨u, hu, rfl⟩
    exact hS.2.2 u ⟨ha'.trans_le hu.1, hu.2.trans_lt hb'⟩
  obtain ⟨L, hL⟩ := exists_lipschitz_inverse hU hf hfi hf' hPc hPU
  set g : ℂ → ℂ := Function.invFunOn (f k) P with hg
  have hgf : ∀ z ∈ P, g (f k z) = z := fun z hz => (hfi.mono hPU).leftInvOn_invFunOn hz
  have hgL : LipschitzOnWith L g (f k '' P) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
    rw [hgf z hz, hgf w hw, dist_eq_norm, dist_eq_norm]
    exact hL z hz w hw
  have hpqk : ∀ u ∈ Icc p q, u ∈ Icc (a k) (b k) := fun u hu =>
    ⟨(le_max_right _ _).trans hu.1, hu.2.trans (min_le_right _ _)⟩
  have hσJ : ∀ u ∈ Icc (a k) (b k), σ k u ∈ Jk := fun u hu => ⟨(σ k).monotone hu.1, (σ k).monotone hu.2⟩
  have hpA : ∀ u ∈ Icc (a k) (b k), point A u = f k (point (C k) (σ k u)) := fun u hu => by
    show value (A.run u) = _
    rw [hA u hu]; rfl
  set K := point A '' Icc s t ∩ point A '' Icc p q with hK
  have hKc : IsCompact K := (isCompact_Icc.image_of_continuousOn (continuousOn_point hfinst)).inter
    (isCompact_Icc.image_of_continuousOn (continuousOn_point hfinpq))
  have hKP : K ⊆ f k '' P := by
    rintro _ ⟨_, ⟨u, hu, rfl⟩⟩
    rw [hpA u (hpqk u hu)]
    exact ⟨_, ⟨_, hσJ u (hpqk u hu), rfl⟩, rfl⟩
  have hK0 : HasContent d K 0 :=
    hasContent_zero_inter (hν l) (hν k) hcon le_rfl hst (min_le_left _ _) htp (le_max_right _ _) (min_le_right _ _)
  have hgK : g '' K ⊆ IGBlueprint.H := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨w, hw, rfl⟩ := hKP hz
    rw [hgf w hw]
    exact hPH hw
  have h0 := null_of_zero_content hS.2.1 (J := Jk) (hS.1.finite _ _ ha' hb') hKc hK0 (hgL.mono hKP) hgK
  refine measure_mono_null ?_ h0
  rintro _ ⟨u, hu, rfl⟩
  have huk := hpqk u hu.1
  refine ⟨point A u, ⟨hu.2, u, hu.1, rfl⟩, ?_⟩
  rw [hpA u huk]
  exact hgf _ ⟨_, hσJ u huk, rfl⟩

/-! ### Lemma 2: almost every chord -/

theorem measurable_run_fixed (A : Curve) : Measurable A.run := by
  have : BorelSpace Sph := ⟨rfl⟩
  exact (continuous_run A).measurable

theorem measurable_point_fixed (A : Curve) : Measurable (point A) :=
  IGBlueprint.Lib.N1_1.measurable_value.comp (measurable_run_fixed A)

theorem measurable_point_pair : Measurable fun p : Curve × ℝ => point p.1 p.2 :=
  IGBlueprint.Lib.N1_1.measurable_value.comp IGBlueprint.Lib.N47_3Fin.meas_rt

/-- The masses which a Borel choice of content measures gives to the preimage of a Borel set of the plane depend on the curve
measurably, up to a null set. -/
theorem aemeasurable_mass {d : ℝ} {m : Curve → Measure ℝ} (hm : Measurable m) {P : Measure Curve}
    (hae : ∀ᵐ A ∂P, IsContentMeasure d A (m A)) {S : Set ℂ} (hS : MeasurableSet S) :
    AEMeasurable (fun A => m A (point A ⁻¹' S)) P := by
  set I : ℕ → Set ℝ := fun N => Icc (1 / ((N : ℝ) + 2)) (1 - 1 / ((N : ℝ) + 2)) with hI
  have hIm : ∀ N, MeasurableSet (I N) := fun N => measurableSet_Icc
  set E : Set (Curve × ℝ) := (fun p : Curve × ℝ => point p.1 p.2) ⁻¹' S with hE
  have hEm : MeasurableSet E := measurable_point_pair hS
  have hres : ∀ N, Measurable fun A => (m A).restrict (I N) := by
    intro N
    refine Measure.measurable_of_measurable_coe _ fun t ht => ?_
    simp only [Measure.restrict_apply ht]
    exact (Measure.measurable_coe (ht.inter (hIm N))).comp hm
  have hF : ∀ N M : ℕ, ∃ F : Curve → ℝ≥0∞, Measurable F ∧
      ∀ A, m A (I N) ≤ M → F A = (m A).restrict (I N) (Prod.mk A ⁻¹' E) := by
    intro N M
    set B : Set Curve := {A | m A (I N) ≤ M} with hB
    have hBm : MeasurableSet B := measurableSet_le ((Measure.measurable_coe (hIm N)).comp hm) measurable_const
    set κ : Kernel Curve ℝ :=
      ⟨fun A => if A ∈ B then (m A).restrict (I N) else 0, Measurable.ite hBm (hres N) measurable_const⟩ with hκ
    have : IsFiniteKernel κ := by
      refine ⟨⟨M, ENNReal.natCast_lt_top M, fun A => ?_⟩⟩
      change (if A ∈ B then (m A).restrict (I N) else 0) univ ≤ M
      split_ifs with hA
      · rw [Measure.restrict_apply_univ]; exact hA
      · simp
    refine ⟨fun A => κ A (Prod.mk A ⁻¹' E), Kernel.measurable_kernel_prodMk_left hEm, fun A hA => ?_⟩
    change (if A ∈ B then (m A).restrict (I N) else 0) _ = _
    rw [if_pos (show A ∈ B from hA)]
  choose F hFm hFe using hF
  refine ⟨fun A => ⨆ N, ⨅ M₀ : ℕ, ⨆ M, ⨆ _ : M₀ ≤ M, F N M A,
    Measurable.iSup fun N => Measurable.iInf fun M₀ => Measurable.iSup fun M =>
      Measurable.iSup fun _ => hFm N M, ?_⟩
  filter_upwards [hae] with A hA
  have hIfin : ∀ N, m A (I N) ≠ ∞ := fun N => by
    have h1 : (0 : ℝ) < 1 / ((N : ℝ) + 2) := by positivity
    exact hA.finite _ _ h1 (by linarith)
  have hval : ∀ N, (⨅ M₀ : ℕ, ⨆ M, ⨆ _ : M₀ ≤ M, F N M A) = m A (I N ∩ point A ⁻¹' S) := by
    intro N
    have hv : ∀ M : ℕ, m A (I N) ≤ M → F N M A = m A (I N ∩ point A ⁻¹' S) := by
      intro M hM
      rw [hFe N M A hM, Measure.restrict_apply' (hIm N), inter_comm]
      rfl
    obtain ⟨M1, hM1⟩ := ENNReal.exists_nat_gt (hIfin N)
    have hbig : ∀ M, M1 ≤ M → F N M A = m A (I N ∩ point A ⁻¹' S) := fun M hM =>
      hv M (hM1.le.trans (by exact_mod_cast hM))
    refine le_antisymm (iInf_le_of_le M1 (iSup₂_le fun M hM => (hbig M hM).le)) (le_iInf fun M₀ => ?_)
    exact le_iSup₂_of_le (max M₀ M1) (le_max_left _ _) (hbig _ (le_max_right _ _)).ge
  simp only [hval]
  have hmono : Monotone fun N => I N ∩ point A ⁻¹' S := by
    intro N N' hN
    have h1 : 1 / ((N' : ℝ) + 2) ≤ 1 / ((N : ℝ) + 2) :=
      one_div_le_one_div_of_le (by positivity) (by have : (N : ℝ) ≤ N' := by exact_mod_cast hN
                                                   linarith)
    exact inter_subset_inter_left _ (Icc_subset_Icc h1 (by linarith))
  rw [← hmono.measure_iUnion, ← iUnion_inter]
  have hU : ⋃ N, I N = Ioo (0 : ℝ) 1 := by
    ext u
    constructor
    · intro hu
      obtain ⟨N, hN⟩ := mem_iUnion.1 hu
      have h1 : (0 : ℝ) < 1 / ((N : ℝ) + 2) := by positivity
      exact ⟨h1.trans_le hN.1, by linarith [hN.2]⟩
    · intro hu
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (lt_min hu.1 (sub_pos.2 hu.2))
      have h1 : 1 / ((N : ℝ) + 2) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have h2 := hN.trans_le (min_le_left _ _)
      have h3 := hN.trans_le (min_le_right _ _)
      exact mem_iUnion.2 ⟨N, by linarith, by linarith⟩
  rw [hU]
  refine le_antisymm ?_ (measure_mono inter_subset_right)
  have h1 : point A ⁻¹' S ⊆ (Ioo (0 : ℝ) 1 ∩ point A ⁻¹' S) ∪ (Ioo (0 : ℝ) 1)ᶜ := fun u hu => by
    by_cases h : u ∈ Ioo (0 : ℝ) 1
    · exact Or.inl ⟨h, hu⟩
    · exact Or.inr h
  refine (measure_mono h1).trans ((measure_union_le _ _).trans ?_)
  rw [hA.supp, add_zero]

/-- **The second moment along infinitely many scales, for almost every chord.** -/
theorem ae_energy (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (m : Curve → Measure ℝ) (hm : IsChordContent γ m) :
    ∀ᵐ A ∂adjLaw (γ ^ 2) 0 0, Energy (dim γ) A (m A) := by
  obtain ⟨hmm, hae, C, hC⟩ := hm
  set P := adjLaw (γ ^ 2) 0 0 with hP
  set d := dim γ with hd
  set K : ℕ → Set ℂ := fun j => {z | 1 / ((j : ℝ) + 1) ≤ z.im ∧ ‖z‖ ≤ j} with hK
  have hcpt : ∀ (e R : ℝ), IsCompact {z : ℂ | e ≤ z.im ∧ ‖z‖ ≤ R} := by
    intro e R
    have h1 : {z : ℂ | e ≤ z.im ∧ ‖z‖ ≤ R} = Metric.closedBall 0 R ∩ {z | e ≤ z.im} := by
      ext z
      simp [and_comm]
    rw [h1]
    exact (isCompact_closedBall 0 R).inter_right (isClosed_le continuous_const Complex.continuous_im)
  have hKb : ∀ j, Bornology.IsBounded (K j) := fun j => (hcpt _ _).isBounded
  have hj : ∀ j : ℕ, ∀ᵐ A ∂P, ∃ M : ℝ≥0, ∃ᶠ n : ℕ in atTop, ∀ G : Finset (ℤ × ℤ),
      (G : Set (ℤ × ℤ)) ⊆ sqIdx n '' K j →
        ∑ i ∈ G, (m A (point A ⁻¹' (sqIdx n ⁻¹' {i}))) ^ 2 ≤ M * ENNReal.ofReal ((2 : ℝ) ^ (-d * n)) := by
    intro j
    set T : ℕ → Finset (ℤ × ℤ) := fun n => (finite_sqIdx n (hKb j)).toFinset with hT
    set w : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal ((2 : ℝ) ^ (d * n)) with hw
    set w' : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal ((2 : ℝ) ^ (-d * n)) with hw'
    have hww : ∀ n, w n * w' n = 1 := fun n => by
      rw [hw, hw']
      change ENNReal.ofReal _ * ENNReal.ofReal _ = 1
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg two_pos.le _), ← Real.rpow_add two_pos,
        show d * (n : ℝ) + -d * n = 0 by ring, Real.rpow_zero, ENNReal.ofReal_one]
    set X : ℕ → Curve → ℝ≥0∞ := fun n A => w n * ∑ i ∈ T n, (m A (point A ⁻¹' (sqIdx n ⁻¹' {i}))) ^ 2 with hX
    have hmass : ∀ n i, AEMeasurable (fun A => (m A (point A ⁻¹' (sqIdx n ⁻¹' {i}))) ^ 2) P := fun n i =>
      (aemeasurable_mass hmm hae (measurableSet_square n i)).pow_const 2
    have hXm : ∀ n, AEMeasurable (X n) P := fun n =>
      (Finset.aemeasurable_fun_sum _ fun i _ => hmass n i).const_mul _
    set e : ℝ := 1 / (2 * ((j : ℝ) + 1)) with he
    have he0 : 0 < e := by positivity
    set K' : Set ℂ := {z | e ≤ z.im ∧ ‖z‖ ≤ j + 1} with hK'
    have hgreen : ∫⁻ z in K', ENNReal.ofReal (green γ z) < ∞ := by
      have hcont : ContinuousOn (green γ) K' := by
        intro z hz
        have h1 : 0 < z.im := he0.trans_le hz.1
        have h2 : 0 < ‖z‖ := h1.trans_le ((le_abs_self _).trans (Complex.abs_im_le_norm z))
        unfold green
        refine ContinuousAt.continuousWithinAt (ContinuousAt.mul ?_ ?_)
        · exact Complex.continuous_im.continuousAt.rpow_const (Or.inl h1.ne')
        · exact (Complex.continuous_im.continuousAt.div continuous_norm.continuousAt h2.ne').rpow_const
            (Or.inl (div_pos h1 h2).ne')
      obtain ⟨B, hB⟩ := (hcpt e (j + 1)).exists_bound_of_continuousOn hcont
      calc ∫⁻ z in K', ENNReal.ofReal (green γ z) ≤ ∫⁻ _ in K', ENNReal.ofReal B :=
            setLIntegral_mono measurable_const fun z hz =>
              ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hB z hz))
        _ = ENNReal.ofReal B * volume K' := setLIntegral_const _ _
        _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hcpt e (j + 1)).measure_lt_top
    have hsmall : ∀ᶠ n : ℕ in atTop, 2 * ((2 : ℝ) ^ n)⁻¹ ≤ e ∧ 2 * ((2 : ℝ) ^ n)⁻¹ ≤ 1 := by
      have h := (tendsto_inv_atTop_zero.comp
        (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ)))).const_mul (2 : ℝ)
      rw [mul_zero] at h
      exact (h.eventually (Iic_mem_nhds he0)).and (h.eventually (Iic_mem_nhds one_pos))
    have hbound : ∀ᶠ n : ℕ in atTop, ∫⁻ A, X n A ∂P ≤ C * ∫⁻ z in K', ENNReal.ofReal (green γ z) := by
      filter_upwards [hsmall] with n hn
      have h2n : (0 : ℝ) < 2 ^ n := by positivity
      -- the squares which meet `K j` lie in `K'`, above the real line
      have hsq : ∀ i ∈ T n, 0 < i.2 ∧ sqIdx n ⁻¹' {i} ⊆ K' := by
        intro i hi
        obtain ⟨z, hz, hzi⟩ := (finite_sqIdx n (hKb j)).mem_toFinset.1 hi
        have h1 : 2 * e = 1 / ((j : ℝ) + 1) := by rw [he]; field_simp
        have h2 : 2 * e ≤ z.im := h1 ▸ hz.1
        constructor
        · rw [← hzi]
          show 0 < ⌊z.im * 2 ^ n⌋
          have h3 : ((2 : ℝ) ^ n)⁻¹ ≤ z.im := by
            have h4 : (0 : ℝ) < ((2 : ℝ) ^ n)⁻¹ := by positivity
            linarith [hn.1]
          have h5 : 1 ≤ z.im * 2 ^ n := by
            have h6 := mul_le_mul_of_nonneg_right h3 h2n.le
            rwa [inv_mul_cancel₀ h2n.ne'] at h6
          exact Int.floor_pos.2 h5
        · intro v hv
          have h3 : ‖v - z‖ ≤ 2 * ((2 : ℝ) ^ n)⁻¹ :=
            norm_sub_le_of_sqIdx ((mem_singleton_iff.1 hv).trans hzi.symm)
          have h4 := abs_le.1 ((Complex.abs_im_le_norm (v - z)).trans h3)
          rw [Complex.sub_im] at h4
          refine ⟨by linarith [h4.1, hn.1], ?_⟩
          have h5 := norm_le_norm_add_norm_sub' v z
          linarith [hz.2, hn.2]
      have hQ : ∀ i ∈ T n, ∫⁻ A, (m A (point A ⁻¹' (sqIdx n ⁻¹' {i}))) ^ 2 ∂P ≤
          C * w' n * ∫⁻ z in sqIdx n ⁻¹' {i}, ENNReal.ofReal (green γ z) := by
        intro i hi
        have hk : ((i.2.toNat : ℕ) : ℝ) = (i.2 : ℝ) := by
          have h := Int.toNat_of_nonneg (hsq i hi).1.le
          exact_mod_cast h
        have hdy : dyadicSquare n i.1 i.2.toNat = sqIdx n ⁻¹' {i} := by
          ext z
          have h2 : (2 : ℝ) ^ (-(n : ℤ)) = ((2 : ℝ) ^ n)⁻¹ := by rw [zpow_neg, zpow_natCast]
          simp only [dyadicSquare, mem_setOf_eq, mem_Ico, hk, h2, mem_preimage, mem_singleton_iff, sqIdx,
            Prod.ext_iff, Int.floor_eq_iff, ← div_eq_mul_inv, div_le_iff₀ h2n, lt_div_iff₀ h2n]
        have h := hC n i.1 i.2.toNat (by have := (hsq i hi).1; omega)
        rw [hdy] at h
        have h1 : ∀ A, (m A).map (point A) (sqIdx n ⁻¹' {i}) = m A (point A ⁻¹' (sqIdx n ⁻¹' {i})) :=
          fun A => Measure.map_apply (measurable_point_fixed A) (measurableSet_square n i)
        simp only [h1] at h
        refine h.trans_eq ?_
        rw [hw', hd]
        push_cast
        rfl
      calc ∫⁻ A, X n A ∂P = w n * ∑ i ∈ T n, ∫⁻ A, (m A (point A ⁻¹' (sqIdx n ⁻¹' {i}))) ^ 2 ∂P := by
            rw [hX]
            change ∫⁻ A, w n * ∑ i ∈ T n, (m A (point A ⁻¹' (sqIdx n ⁻¹' {i}))) ^ 2 ∂P = _
            rw [lintegral_const_mul'' _ (Finset.aemeasurable_fun_sum _ fun i _ => hmass n i),
              lintegral_finsetSum' _ fun i _ => hmass n i]
        _ ≤ w n * ∑ i ∈ T n, C * w' n * ∫⁻ z in sqIdx n ⁻¹' {i}, ENNReal.ofReal (green γ z) :=
            mul_le_mul_right (Finset.sum_le_sum hQ) _
        _ = C * ∑ i ∈ T n, ∫⁻ z in sqIdx n ⁻¹' {i}, ENNReal.ofReal (green γ z) := by
            rw [← Finset.mul_sum, ← mul_assoc, show w n * (C * w' n) = C * (w n * w' n) by ring, hww, mul_one]
        _ ≤ C * ∫⁻ z in K', ENNReal.ofReal (green γ z) := by
            have hdis : (T n : Set (ℤ × ℤ)).PairwiseDisjoint fun i => sqIdx n ⁻¹' {i} := fun i _ j' _ hij =>
              Disjoint.preimage _ (disjoint_singleton.2 hij)
            rw [← lintegral_biUnion_finset hdis fun i _ => measurableSet_square n i]
            exact mul_le_mul_right (lintegral_mono_set (iUnion₂_subset fun i hi => (hsq i hi).2)) _
    have hfatou : ∫⁻ A, liminf (fun n => X n A) atTop ∂P < ∞ := by
      refine (lintegral_liminf_le' hXm).trans_lt ?_
      refine lt_of_le_of_lt (b := (C : ℝ≥0∞) * ∫⁻ z in K', ENNReal.ofReal (green γ z)) ?_
        (ENNReal.mul_lt_top ENNReal.coe_lt_top hgreen)
      exact liminf_le_of_frequently_le' hbound.frequently
    have hXl : AEMeasurable (fun A => liminf (fun n => X n A) atTop) P := by
      refine ⟨fun A => liminf (fun n => (hXm n).mk (X n) A) atTop,
        Measurable.liminf fun n => (hXm n).measurable_mk, ?_⟩
      filter_upwards [ae_all_iff.2 fun n => (hXm n).ae_eq_mk] with A hA
      exact congrArg (fun g : ℕ → ℝ≥0∞ => liminf g atTop) (funext hA)
    have hfin := ae_lt_top' hXl hfatou.ne
    filter_upwards [hfin] with A hA
    obtain ⟨M, hM⟩ : ∃ M : ℕ, liminf (fun n => X n A) atTop < M := ENNReal.exists_nat_gt hA.ne
    refine ⟨M, (frequently_lt_of_liminf_lt (by isBoundedDefault) hM).mono fun n hn G hG => ?_⟩
    have hGT : G ⊆ T n := fun i hi => (finite_sqIdx n (hKb j)).mem_toFinset.2 (hG hi)
    refine (Finset.sum_le_sum_of_subset hGT).trans ?_
    calc ∑ i ∈ T n, (m A (point A ⁻¹' (sqIdx n ⁻¹' {i}))) ^ 2 = w' n * X n A := by
          rw [hX]
          change _ = w' n * (w n * _)
          rw [← mul_assoc, mul_comm (w' n), hww, one_mul]
      _ ≤ w' n * (M : ℝ≥0) := mul_le_mul_right (by exact_mod_cast hn.le) _
      _ = _ := mul_comm _ _
  filter_upwards [ae_all_iff.2 hj] with A hA S hS hSH
  obtain ⟨j, hjS⟩ : ∃ j, S ⊆ K j := by
    rcases S.eq_empty_or_nonempty with h | h
    · exact ⟨0, h ▸ empty_subset _⟩
    obtain ⟨z0, hz0, hmin⟩ := hS.exists_isMinOn h Complex.continuous_im.continuousOn
    obtain ⟨R, hR⟩ := hS.isBounded.exists_norm_le
    have h0 : 0 < z0.im := hSH hz0
    obtain ⟨j1, hj1⟩ := exists_nat_one_div_lt h0
    obtain ⟨j2, hj2⟩ := exists_nat_ge R
    refine ⟨max j1 j2, fun z hz => ⟨?_, ?_⟩⟩
    · have h1 : 1 / (((max j1 j2 : ℕ) : ℝ) + 1) ≤ 1 / ((j1 : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity)
          (by have : (j1 : ℝ) ≤ (max j1 j2 : ℕ) := by exact_mod_cast le_max_left j1 j2
              linarith)
      exact (h1.trans hj1.le).trans (hmin hz)
    · exact (hR z hz).trans (hj2.trans (by exact_mod_cast le_max_right j1 j2))
  obtain ⟨M, hM⟩ := hA j
  exact ⟨M, hM.mono fun n hn G hG => hn G (hG.trans (image_mono hjS))⟩

/-- Almost every chord is in the open half plane at its interior times. -/
theorem ae_inHalf (γ : ℝ) (hγ : γ ∈ Ioo 0 2) : ∀ᵐ A ∂adjLaw (γ ^ 2) 0 0, InHalf A := by
  have hq0 : 0 < γ ^ 2 := pow_pos hγ.1 2
  have hq4 : γ ^ 2 < 4 := by nlinarith [hγ.1, hγ.2]
  have hk : ordinary (γ ^ 2) := ⟨hq0, hq4.le⟩
  have hw : (Word.adjacent 0 0).legal :=
    IGBlueprint.Lib.ExtWangWuLevel.legal_adjacent (by norm_num) (by norm_num)
  have h1 := IGBlueprint.Lib.N10_3Fin.ae_chord hk hw
  have h2 := IGBlueprint.Lib.N40_2Cor.ae_chord hk hw Side.left
  have h3 := IGBlueprint.Lib.N40_2Cor.ae_chord hk hw Side.right
  change ∀ᵐ A ∂chordal (γ ^ 2) (.adjacent 0 0), InHalf A
  filter_upwards [h1, h2, h3] with c ⟨hc, hs⟩ hl hr u hu
  have huI : u ∈ unitInterval := ⟨hu.1.le, hu.2.le⟩
  have h0 : c.run 0 = pt 0 := hc.1
  have hf : c.run 1 = pole := hc.2.1
  have hne0 : c.run u ≠ pt 0 := fun h =>
    hu.1.ne' (hs huI ⟨le_rfl, zero_le_one⟩ (h.trans h0.symm))
  have hne1 : c.run u ≠ pole := fun h =>
    hu.2.ne (hs huI ⟨zero_le_one, le_rfl⟩ (h.trans hf.symm))
  obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 hne1
  have hz' : c.run u = pt z := hz.symm
  have hpt : point c u = z := by
    show value (c.run u) = z
    rw [hz']; rfl
  rw [hpt]
  have hcl : z ∈ closure IGBlueprint.H := by
    have h4 : c.run u ∈ closure (half : Set Sph) := hc.2.2 ⟨u, huI, rfl⟩
    rw [hz'] at h4
    have h5 : IsOpenEmbedding (fun w : ℂ => pt w) := OnePoint.isOpenEmbedding_coe
    rw [h5.isInducing.closure_eq_preimage_closure_image]
    exact h4
  have him : 0 ≤ z.im := by
    have h4 : closure IGBlueprint.H ⊆ {w : ℂ | 0 ≤ w.im} :=
      closure_minimal (fun w (hw : 0 < w.im) => hw.le) (isClosed_le continuous_const Complex.continuous_im)
    exact h4 hcl
  rcases eq_or_lt_of_le him with h | h
  swap
  · exact h
  exfalso
  have hzre : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl (by simpa using h)
  have hreal : z.re ∈ c.realTrace := by
    show realPt z.re ∈ c.trace
    refine ⟨u, huI, ?_⟩
    rw [hz']
    show pt z = pt ((z.re : ℝ) : ℂ)
    rw [hzre]
  have hre : z.re ≠ 0 := fun hre => hne0 (by rw [hz', ← hzre, hre, Complex.ofReal_zero])
  have hcum : ∀ s : Side, (Word.adjacent 0 0).cum s |z.re| = 0 := by
    intro s
    cases s <;> exact Finset.sum_eq_zero fun i _ => by fin_cases i; simp [Word.adjacent, Word.atSide, Side.select]
  have hav : avoid (γ ^ 2) < 0 := by unfold avoid; linarith
  rcases lt_or_gt_of_ne hre with h' | h'
  · have h6 := (hl z.re hreal (show 0 < Side.left.sign * z.re by simp [Side.sign, h'])).2
    rw [hcum] at h6
    exact absurd h6 (not_lt.2 hav.le)
  · have h6 := (hr z.re hreal (show 0 < Side.right.sign * z.re by simp [Side.sign, h'])).2
    rw [hcum] at h6
    exact absurd h6 (not_lt.2 hav.le)

end MoT.N23.Rays

namespace MoT.N23.Piece

open MoT.N23.Rays

/-- **The two-sided contacts of the frontier rays from the forward contacts.** -/
theorem n23_6_contacts_of_fwd (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (m : Curve → Measure ℝ) (hm : IsChordContent γ m)
    (hchart : type_of% @content_change_of_chart)
    (hcov : ∀ S : Set Curve, (∀ᵐ C ∂adjLaw (γ ^ 2) 0 0, C ∈ S) →
      ∀ t : ℝ, ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, Covered S (Sfc.walk (γ ^ 2) c t i))
    (hcon : ∀ t : ℝ, ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, ContactsForwardNull (dim γ) (Sfc.walk (γ ^ 2) c t i)) :
    ∀ t : ℝ, ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, ContactsNull (dim γ) (Sfc.walk (γ ^ 2) c t i) := by
  intro t
  have hd : dim γ ∈ Ioo 1 2 := by
    have h1 := hγ.1
    have h2 := hγ.2
    constructor <;> unfold dim <;> nlinarith
  have hS : ∀ᵐ C ∂adjLaw (γ ^ 2) 0 0,
      C ∈ {C : Curve | IsContentMeasure (dim γ) C (m C) ∧ Energy (dim γ) C (m C) ∧ InHalf C} := by
    filter_upwards [hm.2.1, ae_energy γ hγ m hm, ae_inHalf γ hγ] with C h1 h2 h3
    exact ⟨h1, h2, h3⟩
  filter_upwards [hcov _ hS t, hcon t] with c h1 h2 i
  exact contactsNull_of_fwd hd hchart (h1 i) (h2 i)

end MoT.N23.Piece

#print axioms MoT.N23.Rays.contactsNull_of_fwd
#print axioms MoT.N23.Rays.ae_energy
#print axioms MoT.N23.Rays.ae_inHalf
#print axioms MoT.N23.Piece.n23_6_contacts_of_fwd
