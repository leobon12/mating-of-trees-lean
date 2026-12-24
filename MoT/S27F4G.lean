import MoT.S27F4F
import MoT.S27F4A
import MoT.Sec27b

/-!
# 27.F4, part G: the predictable distance below the maximum; discounted sums over one path; a regular version
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev MoT.Sec27
open scoped NNReal ENNReal

namespace MoT.S27F4

variable {x : ℝ≥0 → ℝ}

/-! ## The distance below the maximum, seen strictly before the time -/

/-- For the path stopped before `t` this is `M_{t-} - x_{t-}`. -/
def bb (y : ℝ≥0 → ℝ) : ℝ := (⨆ i : ℕ × ℕ, y ((i.1 : ℝ≥0) / 2 ^ i.2)) - liminf (fun n : ℕ => y n) atTop

lemma measurable_bb : Measurable bb := by
  have h1 : Measurable fun y : ℝ≥0 → ℝ => ⨆ i : ℕ × ℕ, y ((i.1 : ℝ≥0) / 2 ^ i.2) := Measurable.iSup fun _ => measurable_pi_apply _
  have h2 : Measurable fun y : ℝ≥0 → ℝ => liminf (fun n : ℕ => y n) atTop := Measurable.liminf fun _ => measurable_pi_apply _
  exact h1.sub h2

lemma liminf_stop (x : ℝ≥0 → ℝ) (t : ℝ≥0) : liminf (fun n : ℕ => stopBefore x t n) atTop = Function.leftLim x t := by
  refine (tendsto_const_nhds.congr' ?_).liminf_eq
  obtain ⟨m, hm⟩ := exists_nat_ge t
  filter_upwards [eventually_ge_atTop m] with n hn
  have : t ≤ (n : ℝ≥0) := hm.trans (by exact_mod_cast hn)
  simp [stopBefore, this.not_gt]

lemma stop_le (hx : IsCadlag x) (t s : ℝ≥0) : stopBefore x t s ≤ runSup x t := by
  rw [stopBefore]
  split_ifs with h
  exacts [le_runSup hx h.le, leftLim_le_runSup hx t]

lemma bb_le (hx : IsCadlag x) {t : ℝ≥0} (hj : jump x t = 0) : bb (stopBefore x t) ≤ runSup x t - x t := by
  rw [bb, liminf_stop, show Function.leftLim x t = x t from (sub_eq_zero.1 hj).symm]
  exact sub_le_sub_right (ciSup_le fun i => stop_le hx t _) _

lemma le_bb (hx : IsCadlag x) {t : ℝ≥0} (ht : 0 < t) :
    Function.leftLim (runSup x) t - Function.leftLim x t ≤ bb (stopBefore x t) := by
  rw [bb, liminf_stop]
  refine sub_le_sub_right ?_ _
  have hb : BddAbove (range fun i : ℕ × ℕ => stopBefore x t ((i.1 : ℝ≥0) / 2 ^ i.2)) :=
    ⟨runSup x t, by rintro _ ⟨i, rfl⟩; exact stop_le hx t _⟩
  have := neBot ht
  refine le_of_tendsto ((runSup_mono hx).tendsto_leftLim t) ?_
  filter_upwards [self_mem_nhdsWithin] with v hv
  refine runSup_le fun r hr => ?_
  have hrt : r < t := hr.trans_lt hv
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ, H⟩ := Pf.S27_F1.near hx r hε
  obtain ⟨q, ⟨i, rfl⟩, hq1, hq2⟩ := Pf.S27_F1.exists_dyadic
    (lt_min hrt (lt_add_of_pos_right r (Real.toNNReal_pos.2 hδ)))
  dsimp only at hq1 hq2
  have h3 := NNReal.coe_lt_coe.2 hq1
  have h4 := NNReal.coe_lt_coe.2 (hq2.trans_le (min_le_right _ _))
  rw [NNReal.coe_add, Real.coe_toNNReal _ hδ.le] at h4
  have h5 := abs_lt.1 ((H _ (by rw [abs_lt]; constructor <;> linarith)).2 hq1.le)
  have h6 := le_ciSup hb i
  have h7 : stopBefore x t ((i.1 : ℝ≥0) / 2 ^ i.2) = x ((i.1 : ℝ≥0) / 2 ^ i.2) := by
    simp [stopBefore, hq2.trans_le (min_le_left _ _)]
  rw [h7] at h6
  linarith [h5.1]

/-- The size of a jump minus the predictable distance is at most the increase of the maximum. -/
lemma jump_sub_bb (hx : IsCadlag x) {r : ℝ≥0} (hr : r ∈ jumps x) : jump x r - bb (stopBefore x r) ≤ supJump x r := by
  have := le_bb hx (pos_of_mem_jumps hx hr)
  refine le_trans ?_ (le_max_left _ _)
  rw [jump]; linarith

/-! ## Sums over one path -/

/-- The increases by jumps in `(s,t]`. -/
def upBy (x : ℝ≥0 → ℝ) (s t : ℝ≥0) : ℝ≥0∞ := ∑' r : (jumps x ∩ Ioc s t : Set ℝ≥0), ENNReal.ofReal (supJump x r)

lemma upBy_le (hx : IsCadlag x) {s t : ℝ≥0} (hst : s ≤ t) : upBy x s t ≤ ENNReal.ofReal (runSup x t - runSup x s) := by
  refine ENNReal.summable.tsum_le_of_sum_le fun F => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => supJump_nonneg _ _]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := sum_supJump_le hx t (F.map (Function.Embedding.subtype _)) s hst fun r hr => by
    obtain ⟨q, _, rfl⟩ := Finset.mem_map.1 hr
    exact q.2.2
  rwa [Finset.sum_map] at h

lemma upBy_add (x : ℝ≥0 → ℝ) {s t : ℝ≥0} (hst : s ≤ t) : upBy x 0 s + upBy x s t = upBy x 0 t := by
  have h1 : jumps x ∩ Ioc 0 t = (jumps x ∩ Ioc 0 s) ∪ (jumps x ∩ Ioc s t) := by
    rw [← inter_union_distrib_left, Ioc_union_Ioc_eq_Ioc zero_le hst]
  have h2 : Disjoint (jumps x ∩ Ioc 0 s) (jumps x ∩ Ioc s t) :=
    disjoint_left.2 fun r h h' => h.2.2.not_gt h'.2.1
  simp only [upBy]
  rw [h1]
  exact (ENNReal.summable.tsum_union_disjoint (f := fun r => ENNReal.ofReal (supJump x r)) h2 ENNReal.summable).symm

lemma upBy_eq (hx : IsCadlag x) (t : ℝ≥0) :
    upBy x 0 t = ∑' r : jumps x, (Iic t).indicator (fun r => ENNReal.ofReal (supJump x r)) r := by
  rw [upBy, tsum_subtype (jumps x ∩ Ioc 0 t) fun r => ENNReal.ofReal (supJump x r),
    tsum_subtype (jumps x) ((Iic t).indicator fun r => ENNReal.ofReal (supJump x r))]
  refine tsum_congr fun r => ?_
  rw [indicator_indicator]
  congr 1
  ext q
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, pos_of_mem_jumps hx h.1, h.2⟩⟩

lemma exp_tail (r : ℝ≥0) : ENNReal.ofReal (Real.exp (-r)) ≤
    ∫⁻ t, ENNReal.ofReal (Real.exp (-t)) * (Ici r).indicator (fun _ => 1) t ∂leb := by
  rw [lintegral_exp (measurable_const.indicator measurableSet_Ici)]
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have h1 : expMeasure 1 (Ioi (r : ℝ)) = ENNReal.ofReal (Real.exp (-r)) := by
    have h2 := ofReal_cdf (expMeasure 1) r
    rw [cdf_expMeasure_eq one_pos, ite_eq_left (show (0 : ℝ) ≤ r from r.2), one_mul] at h2
    rw [← compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, ← h2, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub 1 (sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (show (0 : ℝ) ≤ r from r.2)))), sub_sub_cancel]
  rw [← h1, ← lintegral_indicator_one measurableSet_Ioi]
  refine lintegral_mono fun s => ?_
  by_cases h : s ∈ Ioi (r : ℝ)
  · have h2 : s.toNNReal ∈ Ici r := NNReal.le_toNNReal_of_coe_le (le_of_lt h)
    rw [indicator_of_mem h, indicator_of_mem h2]; rfl
  · rw [indicator_of_notMem h]; exact zero_le

/-- The discounted sum of the increases by jumps is at most the discounted integral of their running sums. -/
theorem sum_le_int (hx : IsCadlag x) : ∑' r : jumps x, ENNReal.ofReal (Real.exp (-(r : ℝ≥0))) * ENNReal.ofReal (supJump x r) ≤
    ∫⁻ t, ENNReal.ofReal (Real.exp (-t)) * upBy x 0 t ∂leb := by
  have := (countable_jumps hx).to_subtype
  have h1 : ∀ t : ℝ≥0, ENNReal.ofReal (Real.exp (-t)) * upBy x 0 t =
      ∑' r : jumps x, ENNReal.ofReal (Real.exp (-t)) * (Ici (r : ℝ≥0)).indicator (fun _ => 1) t * ENNReal.ofReal (supJump x r) := by
    intro t
    rw [upBy_eq hx, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun r => ?_
    by_cases h : (r : ℝ≥0) ≤ t
    · rw [indicator_of_mem (by exact h), indicator_of_mem (by exact h), mul_one]
    · rw [indicator_of_notMem (by exact h), indicator_of_notMem (by exact h), mul_zero, zero_mul]
  have hm : ∀ r : jumps x, Measurable fun t : ℝ≥0 =>
      ENNReal.ofReal (Real.exp (-t)) * (Ici (r : ℝ≥0)).indicator (fun _ => (1 : ℝ≥0∞)) t := fun r =>
    Measurable.mul (by fun_prop) (measurable_const.indicator measurableSet_Ici)
  simp_rw [h1]
  rw [lintegral_tsum fun r => ((hm r).mul_const _).aemeasurable]
  refine ENNReal.tsum_le_tsum fun r => ?_
  rw [lintegral_mul_const _ (hm r)]
  gcongr
  exact exp_tail r

/-- If the discounted integrals agree, the supremum moves only by jumps, at all times. -/
theorem hasSum_of_int (hx : IsCadlag x) (h0 : x 0 = 0)
    (hfin : ∫⁻ t, ENNReal.ofReal (Real.exp (-t)) * ENNReal.ofReal (runSup x t) ∂leb ≠ ⊤)
    (h : ∫⁻ t, ENNReal.ofReal (Real.exp (-t)) * ENNReal.ofReal (runSup x t) ∂leb ≤
      ∫⁻ t, ENNReal.ofReal (Real.exp (-t)) * upBy x 0 t ∂leb) (t : ℝ≥0) :
    HasSum (fun r : (jumps x ∩ Iic t : Set ℝ≥0) => supJump x r) (runSup x t) := by
  have hM0 : runSup x 0 = 0 := by
    refine le_antisymm (runSup_le fun r hr => ?_) (h0 ▸ le_runSup hx le_rfl)
    rw [nonpos_iff_eq_zero.1 hr, h0]
  have hle : ∀ s, upBy x 0 s ≤ ENNReal.ofReal (runSup x s) := fun s => by
    have := upBy_le hx (zero_le (a := s)); rwa [hM0, sub_zero] at this
  have hle' : ∀ s : ℝ≥0, ENNReal.ofReal (Real.exp (-s)) * upBy x 0 s ≤ ENNReal.ofReal (Real.exp (-s)) * ENNReal.ofReal (runSup x s) :=
    fun s => mul_le_mul_right (hle s) _
  have hae := ae_eq_of_ae_le_of_lintegral_le (ae_of_all leb hle') (ne_top_of_le_ne_top hfin (lintegral_mono hle'))
    (Measurable.mul (by fun_prop) (runSup_mono hx).measurable.ennreal_ofReal).aemeasurable h
  obtain ⟨s, hs, hts⟩ : ∃ s, upBy x 0 s = ENNReal.ofReal (runSup x s) ∧ t ≤ s := by
    by_contra hcon
    push Not at hcon
    have h1 : leb (Ioc t (t + 1)) = 0 := by
      refine measure_mono_null (fun s hs => ?_) (ae_iff.1 hae)
      intro h2
      refine (hcon s ?_).not_ge hs.1.le
      exact (ENNReal.mul_right_inj (by simpa using Real.exp_pos _) ENNReal.ofReal_ne_top).1 h2
    rw [Pf.S27_F1.leb_Ioc, add_tsub_cancel_left] at h1
    simp at h1
  have hmono := runSup_mono hx hts
  have hMt : 0 ≤ runSup x t := hM0 ▸ runSup_mono hx zero_le
  have hkey : ENNReal.ofReal (runSup x t) ≤ upBy x 0 t := by
    have h1 : ENNReal.ofReal (runSup x t) + ENNReal.ofReal (runSup x s - runSup x t) ≤
        upBy x 0 t + ENNReal.ofReal (runSup x s - runSup x t) := by
      rw [← ENNReal.ofReal_add hMt (sub_nonneg.2 hmono), add_sub_cancel, ← hs, ← upBy_add x hts]
      gcongr
      exact upBy_le hx hts
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h1
  have hset : jumps x ∩ Iic t = jumps x ∩ Ioc 0 t := by
    ext q
    exact ⟨fun h => ⟨h.1, pos_of_mem_jumps hx h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  rw [hset]
  have hs2 : ∀ F : Finset (jumps x ∩ Ioc 0 t : Set ℝ≥0), ∑ r ∈ F, supJump x r ≤ runSup x t := fun F => by
    have h := sum_supJump_le hx t (F.map (Function.Embedding.subtype _)) 0 zero_le fun r hr => by
      obtain ⟨q, _, rfl⟩ := Finset.mem_map.1 hr
      exact q.2.2
    rwa [Finset.sum_map, hM0, sub_zero] at h
  have hsum : Summable fun r : (jumps x ∩ Ioc 0 t : Set ℝ≥0) => supJump x r :=
    summable_of_sum_le (fun r => supJump_nonneg _ _) hs2
  have heq : ∑' r : (jumps x ∩ Ioc 0 t : Set ℝ≥0), supJump x r = runSup x t := by
    refine le_antisymm (hsum.tsum_le_of_sum_le hs2) ?_
    rw [← ENNReal.ofReal_le_ofReal_iff (tsum_nonneg fun r => supJump_nonneg _ _),
      ENNReal.ofReal_tsum_of_nonneg (fun r => supJump_nonneg _ _) hsum]
    exact hkey
  exact heq ▸ hsum.hasSum

/-! ## A regular version -/

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p c : ℝ} {X : ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure P] in
lemma posStable_congr (hX : IsPosStable p c X P) {Y : ℝ≥0 → Ω → ℝ} (h : ∀ᵐ ω ∂P, path X ω = path Y ω) :
    IsPosStable p c Y P := by
  have h' : ∀ t, X t =ᵐ[P] Y t := fun t => h.mono fun ω hω => congrFun hω t
  have hm : ∀ t, AEMeasurable (Y t) P := fun t => (hX.meas t).congr (h' t)
  refine ⟨⟨hm, ?_, ?_, fun s t hst => ?_, ?_⟩, fun t l hl => ?_⟩
  · filter_upwards [hX.zero, h' 0] with ω h1 h2
    rw [← h2, h1]
  · intro n t ht
    exact (hX.indep n t ht).congr fun i => (h' _).sub (h' _)
  · exact ((IdentDistrib.of_ae_eq ((hX.meas t).sub (hX.meas s)) ((h' t).sub (h' s))).symm.trans (hX.stat s t hst)).trans
      (IdentDistrib.of_ae_eq (hX.meas _) (h' _))
  · filter_upwards [h, hX.cadlag] with ω h1 h2
    rwa [← h1]
  · rw [← hX.laplace t l hl]
    refine integral_congr_ae ((h' t).mono fun ω hω => ?_)
    simp only [hω]

omit [IsProbabilityMeasure P] in
/-- A version with all paths regular and from zero. -/
lemma exists_regular (hX : IsPosStable p c X P) : ∃ Y : ℝ≥0 → Ω → ℝ, (∀ t, Measurable (Y t)) ∧ (∀ ω, IsCadlag (path Y ω)) ∧
    (∀ ω, Y 0 ω = 0) ∧ ∀ᵐ ω ∂P, path X ω = path Y ω := by
  classical
  obtain ⟨Z, hZ, hXZ⟩ := Pf.S27_F1.exists_modification hX.meas hX.cadlag
  have hgood : ∀ᵐ ω ∂P, path X ω = path Z ω ∧ IsCadlag (path Z ω) ∧ Z 0 ω = 0 := by
    filter_upwards [hXZ, hX.cadlag, hX.zero] with ω h1 h2 h3
    exact ⟨h1, h1 ▸ h2, (congrFun h1 0).symm.trans h3⟩
  set B : Set Ω := toMeasurable P {ω | ¬ (path X ω = path Z ω ∧ IsCadlag (path Z ω) ∧ Z 0 ω = 0)} with hB
  have hBm : MeasurableSet B := measurableSet_toMeasurable _ _
  have hB0 : P B = 0 := by rw [hB, measure_toMeasurable]; exact hgood
  have hB1 : ∀ ω ∉ B, path X ω = path Z ω ∧ IsCadlag (path Z ω) ∧ Z 0 ω = 0 := by
    intro ω hω
    by_contra h
    exact hω (subset_toMeasurable _ _ h)
  refine ⟨fun t ω => if ω ∈ B then 0 else Z t ω, fun t => Measurable.ite hBm measurable_const (hZ t), fun ω => ?_, fun ω => ?_, ?_⟩
  · by_cases h : ω ∈ B
    · have : path (fun t ω => if ω ∈ B then 0 else Z t ω) ω = fun _ => 0 := by funext t; simp [path, h]
      rw [this]; exact IsCadlag.const
    · have : path (fun t ω => if ω ∈ B then 0 else Z t ω) ω = path Z ω := by funext t; simp [path, h]
      rw [this]; exact (hB1 ω h).2.1
  · by_cases h : ω ∈ B
    · simp [h]
    · simp [h, (hB1 ω h).2.2]
  · filter_upwards [compl_mem_ae_iff.2 hB0] with ω h
    have h' : ω ∉ B := h
    rw [(hB1 ω h').1]
    funext t; simp [path, h']

end MoT.S27F4
