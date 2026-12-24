import MoT.Sec27
import MoT.S32L3A

/-!
# 32.L3, part D: the test function, and both sides of the compensation formula on one path
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S32L3

open MoT.Lev MoT.Sk31 MoT.Sec27 MoT.S32L6C

variable {G : (ℝ≥0 → ℝ) × ℝ × ℝ → ℝ≥0∞}

/-- The data allow the label `≤ 1`. -/
def Early (x : ℝ≥0 × (ℕ → ℝ) × (ℕ → ℝ≥0)) : Prop := 0 < x.1 ∧ ∀ m, q m < x.1 → x.2.2 m ≤ 1

/-- **The test**: label `≤ 1`, the jump `z` is larger than the height, and then `G` of (path read back, height, `z` minus height). -/
def test (G : (ℝ≥0 → ℝ) × ℝ × ℝ → ℝ≥0∞) (w : (ℝ≥0 × (ℕ → ℝ) × (ℕ → ℝ≥0)) × ℝ) : ℝ≥0∞ :=
  if Early w.1 ∧ ht w.1 < w.2 then G (bk w.1, ht w.1, w.2 - ht w.1) else 0

theorem measurable_ht : Measurable ht :=
  (measurable_lc.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).sub
    (measurable_old.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))

theorem measurableSet_early : MeasurableSet {x | Early x} := by
  have : {x | Early x} = {x : ℝ≥0 × (ℕ → ℝ) × (ℕ → ℝ≥0) | 0 < x.1} ∩ ⋂ m, ({x | q m < x.1}ᶜ ∪ {x | x.2.2 m ≤ 1}) := by
    ext x
    simp only [Early, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_union, mem_compl_iff, imp_iff_not_or]
  rw [this]
  refine (measurableSet_lt measurable_const measurable_fst).inter (.iInter fun m =>
    (measurableSet_lt measurable_const measurable_fst).compl.union (measurableSet_le ?_ measurable_const))
  exact (measurable_pi_apply m).comp (measurable_snd.comp measurable_snd)

theorem measurable_test (hG : Measurable G) : Measurable (test G) := by
  have h1 : Measurable fun w : (ℝ≥0 × (ℕ → ℝ) × (ℕ → ℝ≥0)) × ℝ => ht w.1 := measurable_ht.comp measurable_fst
  refine Measurable.ite ((measurable_fst measurableSet_early).inter (measurableSet_lt h1 measurable_snd)) ?_ measurable_const
  exact hG.comp ((measurable_bk.comp measurable_fst).prodMk (h1.prodMk (measurable_snd.sub h1)))

variable {y : ℝ≥0 → ℝ} {ℓ : ℝ≥0 → ℝ≥0} {t : ℝ≥0}

theorem early_iff (hc : Continuous ℓ) (hm : Monotone ℓ) (h0 : 0 < t) : Early (st y ℓ t) ↔ ℓ t ≤ 1 := by
  have e : ∀ m, q m < t → (st y ℓ t).2.2 m = ℓ (q m) := fun m hm => ite_eq_left hm
  constructor
  · rintro ⟨-, h⟩
    by_contra hlt
    have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h0⟩
    have h1 : ∀ᶠ u in 𝓝 t, 1 < ℓ u := hc.continuousAt.eventually (lt_mem_nhds (not_le.1 hlt))
    have h1' : ∀ᶠ u in 𝓝[<] t, 1 < ℓ u := h1.filter_mono nhdsWithin_le_nhds
    obtain ⟨u, hu, hut⟩ := (h1'.and self_mem_nhdsWithin).exists
    obtain ⟨m, h2, h3⟩ := exists_q (show u < t from hut)
    have h4 := h m h3
    rw [e m h3] at h4
    exact absurd (hu.trans_le (hm h2.le)) (not_lt.2 h4)
  · refine fun h => ⟨h0, fun m h1 => ?_⟩
    rw [e m h1]
    exact (hm (le_of_lt h1)).trans h

/-! ## The sum over the jumps -/

theorem sum_side (h : Path1 y ℓ) : ∑' r : jumps (fun s => -y s), test G (st y ℓ r, jump (fun s => -y s) r) =
    ∑' v : {v // v ∈ gapLabels ℓ ∧ v ≤ 1}, G (backExc ℓ y v, preHeight ℓ y v, undershoot ℓ y v) := by
  have hj : ∀ r, jump (fun s => -y s) r = Function.leftLim y r - y r := fun r => by rw [jump_neg h.cad, jump]; ring
  have hgap : ∀ v ∈ gapLabels ℓ, IsGap (infSet y) (invL ℓ v) (invR ℓ v) := fun v hv => by
    have hi := clock_inv h.clock v
    exact (MoT.SGAP.isGap_iff h.clock (zero_mem y) _ _).2 ⟨by rwa [hi], by rw [hi], by rw [hi]⟩
  have hJ : ∀ v ∈ gapLabels ℓ, invR ℓ v ∈ jumps fun s => -y s := fun v hv => by
    obtain ⟨-, h2, h3, -⟩ := h.lad.gap _ _ (hgap v hv)
    show 0 < jump (fun s => -y s) (invR ℓ v)
    rw [hj]; linarith
  let g : {v // v ∈ gapLabels ℓ ∧ v ≤ 1} → jumps fun s => -y s := fun v => ⟨invR ℓ v, hJ v v.2.1⟩
  have hg : Function.Injective g := fun v w hvw => by
    have h1 : invR ℓ v = invR ℓ w := congrArg Subtype.val hvw
    refine Subtype.ext ?_
    rw [← clock_inv h.clock v, h1, clock_inv h.clock]
  rw [← hg.tsum_eq]
  · refine tsum_congr fun v => ?_
    have hv := hgap v v.2.1
    have ht : invR ℓ v ∈ Ioc (invL ℓ v) (invR ℓ v) := ⟨hv.lt, le_rfl⟩
    have h0 : 0 < invR ℓ v := pos_of_gt hv.lt
    obtain ⟨-, h2, h3, -⟩ := h.lad.gap _ _ hv
    have e1 : S32L3.ht (st y ℓ (invR ℓ v)) = preHeight ℓ y v := by rw [ht_eq h.cad h0, oldMin_gap h hv ht]; rfl
    have e2 : Early (st y ℓ (invR ℓ v)) := (early_iff h.clock.cont h.clock.mono h0).2 (by rw [clock_inv h.clock]; exact v.2.2)
    have e3 : bk (st y ℓ (invR ℓ v)) = backExc ℓ y v := bk_gap h hv ht
    have e4 : jump (fun s => -y s) (invR ℓ v) - preHeight ℓ y v = undershoot ℓ y v := by rw [hj, preHeight, undershoot]; ring
    have e5 : preHeight ℓ y v < jump (fun s => -y s) (invR ℓ v) := by rw [hj, preHeight]; linarith
    show test G (st y ℓ (invR ℓ v), jump (fun s => -y s) (invR ℓ v)) = _
    unfold test
    simp only [e1, e2, e3, e4, e5, and_self, ite_true]
  · intro r hr
    have hr' : Early (st y ℓ r) ∧ S32L3.ht (st y ℓ r) < jump (fun s => -y s) r := by
      by_contra hn
      exact hr (ite_eq_right hn)
    have h0 : (0 : ℝ≥0) < r := hr'.1.1
    have h1 : (r : ℝ≥0) ∈ drops y := by
      have := hr'.2
      rw [ht_eq h.cad h0, hj] at this
      exact ⟨h0, by linarith⟩
    obtain ⟨a, ha⟩ := (h.lad.drop r).1 h1
    obtain ⟨h2, -, h3⟩ := (MoT.SGAP.isGap_iff h.clock (zero_mem y) _ _).1 ha
    exact ⟨⟨ℓ r, h2, (early_iff h.clock.cont h.clock.mono h0).1 hr'.1⟩, Subtype.ext h3.symm⟩

/-! ## The integral over the times -/

theorem leb_countable {S : Set ℝ≥0} (hS : S.Countable) : ∀ᵐ s ∂leb, s ∉ S := by
  unfold leb
  rw [ae_map_iff measurable_real_toNNReal.aemeasurable hS.measurableSet.compl, ae_restrict_iff' measurableSet_Ici]
  filter_upwards [(hS.image fun s : ℝ≥0 => (s : ℝ)).ae_notMem volume] with u hu hu0 hm
  exact hu ⟨_, hm, Real.coe_toNNReal u hu0⟩

theorem countable_jumps (hy : IsCadlag y) : {t | jump y t ≠ 0}.Countable := by
  refine (countable_iUnion fun n : ℕ => countable_iUnion fun m : ℕ =>
    (MoT.Pf.S27_F1.finite_jumps hy (Nat.one_div_pos_of_nat (α := ℝ) (n := n)) (m : ℝ≥0)).countable).mono fun t ht => ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.2 ht)
  obtain ⟨m, hm⟩ := exists_nat_ge t
  exact mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨m, hm, hn⟩⟩

/-- The jump measure beyond the height `a`, read from `a`. -/
theorem levyUp_beyond (p : ℝ) {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, (if a < z then f (z - a) else 0) ∂levyUp p = ∫⁻ d in Ioi (0 : ℝ), ENNReal.ofReal (cStable p * (a + d) ^ (-1 - p)) * f d := by
  have h1 : Measurable fun z : ℝ => if a < z then f (z - a) else 0 :=
    Measurable.ite measurableSet_Ioi (hf.comp (measurable_id.sub_const a)) measurable_const
  have hw : Measurable fun z : ℝ => ENNReal.ofReal (cStable p * z ^ (-1 - p)) := by fun_prop
  rw [levyUp, lintegral_withDensity_eq_lintegral_mul _ hw h1, ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi,
    ← lintegral_add_left_eq_self _ a]
  refine lintegral_congr fun d => ?_
  by_cases hd : 0 < d
  · have h2 : a + d ∈ Ioi (0 : ℝ) := add_pos ha hd
    rw [indicator_of_mem h2, indicator_of_mem (show d ∈ Ioi (0 : ℝ) from hd), Pi.mul_apply, ite_eq_left (by linarith), add_sub_cancel_left]
  · rw [indicator_of_notMem (show d ∉ Ioi (0 : ℝ) from hd)]
    by_cases h2 : a + d ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem h2, Pi.mul_apply, ite_eq_right (by linarith), mul_zero]
    · rw [indicator_of_notMem h2]

theorem measurable_st (y : ℝ≥0 → ℝ) (ℓ : ℝ≥0 → ℝ≥0) : Measurable (st y ℓ) :=
  measurable_id.prodMk ((measurable_tr _).prodMk (measurable_tr' _))

theorem time_side (h : Path1 y ℓ) (hu : ¬ BddAbove (infSet y)) (hG : Measurable G) (p : ℝ) (K : Kernel ℝ Unit) [IsMarkovKernel K] :
    ∫⁻ z : ℝ≥0 × ℝ × Unit, test G (st y ℓ z.1, z.2.1) ∂(leb.prod (levyUp p ⊗ₘ K)) =
      ∫⁻ t in Iio (invR ℓ 1), (∫⁻ d in Ioi (0 : ℝ), ENNReal.ofReal (cStable p * (aboveInf y t + d) ^ (-1 - p)) *
        G (backAt y t, aboveInf y t, d)) ∂leb := by
  have hT := measurable_test hG
  have h1 : Measurable fun z : ℝ≥0 × ℝ × Unit => test G (st y ℓ z.1, z.2.1) :=
    hT.comp (((measurable_st y ℓ).comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
  rw [lintegral_prod _ h1.aemeasurable, ← lintegral_indicator measurableSet_Iio]
  refine lintegral_congr_ae ?_
  filter_upwards [leb_countable (countable_jumps h.cad), measure_eq_zero_iff_ae_notMem.1 h.lad.null,
    leb_countable (countable_singleton (invR ℓ 1))] with t h2 h3 h4
  obtain ⟨e1, e2, h5, h0⟩ := generic h hu h3 (not_not.1 h2)
  have h6 : Measurable fun w : ℝ × Unit => test G (st y ℓ t, w.1) := h1.comp measurable_prodMk_left
  rw [Measure.lintegral_compProd h6]
  simp only [lintegral_const, measure_univ, mul_one]
  have hE : Early (st y ℓ t) ↔ t ∈ Iio (invR ℓ 1) := by
    rw [early_iff h.clock.cont h.clock.mono h0]
    constructor
    · intro hle
      refine lt_of_le_of_ne (not_lt.1 fun hlt => ?_) h4
      obtain ⟨u, hu1, hu2⟩ := exists_lt_of_csInf_lt (h.clock.top.eventually_gt_atTop 1).exists hlt
      exact absurd (lt_of_lt_of_le hu1 (h.clock.mono hu2.le)) (not_lt.2 hle)
    · exact fun hlt => not_lt.1 fun hgt => absurd (csInf_le (OrderBot.bddBelow {t | 1 < ℓ t}) hgt) (not_le.2 hlt)
  have h7 : ∀ z, test G (st y ℓ t, z) = if Early (st y ℓ t) ∧ aboveInf y t < z then G (backAt y t, aboveInf y t, z - aboveInf y t) else 0 :=
    fun z => by unfold test; simp only [e1, e2]
  simp only [h7]
  by_cases hlt : t ∈ Iio (invR ℓ 1)
  · simp only [hE.2 hlt, true_and, indicator_of_mem hlt]
    exact levyUp_beyond p h5 (f := fun d => G (backAt y t, aboveInf y t, d)) (hG.comp (by fun_prop))
  · simp only [mt hE.1 hlt, false_and, ite_false, lintegral_zero, indicator_of_notMem hlt]

end MoT.S32L3
