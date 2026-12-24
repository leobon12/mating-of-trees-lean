import MoT.S33P3BA
import MoT.S33P3BB

/-!
# 33.P3b, part D: a stopped path and its list

For a path `x` and a level `a > 0` which is passed exactly (`At`), the path `V = a + x` until it first hits zero has the jumps of `x` before `τ_a`
(`At.jump_V`), its code is `cA a x`, its lifetime is `τ_a`. `At.seg_eq`: the list of the jumps of `V` by decreasing size, with the marks there, is the
forward record of `[0,a]`. That almost every path of the stable process is of this kind, for fixed `a`, is `ae_at` in part E.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S33P3B

open MoT.Lev MoT.S32L6C MoT.Zip

/-! ## The passage time from countably many values -/

/-- `τ_a` from the values at the dense times. -/
def hitC (a : ℝ) (x : ℝ≥0 → ℝ) : ℝ≥0 := (⨅ n, if x (q n) < -a then (q n : ℝ≥0∞) else ⊤).toNNReal

theorem measurable_hitC : Measurable fun y : ℝ × (ℝ≥0 → ℝ) => hitC y.1 y.2 := by
  refine ENNReal.measurable_toNNReal.comp (Measurable.iInf fun n => Measurable.ite ?_ measurable_const measurable_const)
  exact measurableSet_lt ((measurable_pi_apply _).comp measurable_snd) measurable_fst.neg

theorem hitC_eq {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (a : ℝ) : hitC a x = lineTime x a := by
  have key : ∀ t, x t < -a → ∀ c, t < c → ∃ n, q n < c ∧ x (q n) < -a := fun t ht c hc => by
    have l2 : ∀ᶠ y in 𝓝[>] t, x y < -a := (hx.1 t).tendsto (Iio_mem_nhds ht)
    obtain ⟨b, hb, h2⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hc).1 l2
    obtain ⟨l, hl1, hl2⟩ := exists_q (lt_min hb hc)
    exact ⟨l, hl2.trans_le (min_le_right _ _), h2 ⟨hl1, hl2.trans_le (min_le_left _ _)⟩⟩
  unfold hitC lineTime
  rcases eq_empty_or_nonempty {t | x t < -a} with h | h
  · have : ∀ n, ¬ x (q n) < -a := fun n hn => by
      have : q n ∈ {t | x t < -a} := hn
      rw [h] at this; exact this
    simp [h, this]
  · have e : (⨅ n, if x (q n) < -a then (q n : ℝ≥0∞) else ⊤) = (sInf {t | x t < -a} : ℝ≥0) := by
      refine le_antisymm (le_of_forall_gt fun c hc => ?_) (le_iInf fun n => ?_)
      · obtain ⟨d, hd1, hd2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hc
        obtain ⟨t, ht, htd⟩ := exists_lt_of_csInf_lt h (ENNReal.coe_lt_coe.1 hd1)
        obtain ⟨n, h1, h2⟩ := key t ht d htd
        refine (iInf_le _ n).trans_lt ?_
        rw [ite_eq_left h2]
        exact (ENNReal.coe_lt_coe.2 h1).trans hd2
      · split_ifs with hn
        · exact ENNReal.coe_le_coe.2 (csInf_le (OrderBot.bddBelow _) hn)
        · exact le_top
    rw [e, ENNReal.toNNReal_coe]

/-- The code of the stopped path. -/
def cA (a : ℝ) (x : ℝ≥0 → ℝ) (n : ℕ) : ℝ := if q n < hitC a x then a + x (q n) else 0

theorem measurable_cA (a : ℝ) : Measurable (cA a) := by
  have h : Measurable (hitC a) := measurable_hitC.comp (measurable_const.prodMk measurable_id)
  exact measurable_pi_iff.2 fun n => Measurable.ite (measurableSet_lt measurable_const h) (measurable_const.add (measurable_pi_apply (q n))) measurable_const

/-! ## The stopped path -/

/-- The level `a` is passed exactly, and the path starts by going below zero. -/
structure At (x : ℝ≥0 → ℝ) (a : ℝ) : Prop where
  cadlag : IsCadlag x
  hit : sInf {t | a - -x t ≤ 0} = lineTime x a
  left : Function.leftLim x (lineTime x a) = -a
  value : x (lineTime x a) = -a
  start : lineTime x 0 = 0
  pos : 0 < lineTime x a
  inf : (jumps x ∩ Iio (lineTime x a)).Infinite
  distinct : ∀ r ∈ jumps x, ∀ r' ∈ jumps x, jump x r = jump x r' → r = r'

/-- `a + x` until it first hits zero. -/
def stopped (a : ℝ) (x : ℝ≥0 → ℝ) : ℝ≥0 → ℝ := untilZero fun t => a - -x t

variable {x : ℝ≥0 → ℝ} {a : ℝ}

namespace At

theorem V_eq (h : At x a) (s : ℝ≥0) : stopped a x s = if s < lineTime x a then a + x s else 0 := by
  rw [stopped, untilZero, h.hit, sub_neg_eq_add]

theorem left_lim (h : At x a) (s : ℝ≥0) :
    Tendsto (stopped a x) (𝓝[<] s) (𝓝 (if s ≤ lineTime x a then a + Function.leftLim x s else 0)) := by
  split_ifs with h1
  · refine ((h.cadlag.tendsto_nhdsLT_leftLim s).const_add a).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [h.V_eq, ite_eq_left ((show t < s from ht).trans_le h1)]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (not_le.1 h1)] with t ht
    rw [h.V_eq, ite_eq_right (not_lt.2 ht.1.le)]

theorem cadlag_V (h : At x a) : IsCadlag (stopped a x) where
  isRightContinuous s := by
    show Tendsto _ _ _
    rw [h.V_eq]
    by_cases h1 : s < lineTime x a
    · rw [ite_eq_left h1]
      refine ((h.cadlag.1 s).tendsto.const_add a).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT h1] with t ht
      rw [h.V_eq, ite_eq_left ht.2]
    · rw [ite_eq_right h1]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [h.V_eq, ite_eq_right (not_lt.2 ((not_lt.1 h1).trans (le_of_lt ht)))]
  tendsto_nhdsLT s := by
    rcases eq_or_ne s 0 with rfl | hs
    · exact ⟨0, by simp⟩
    · exact ⟨_, h.left_lim s⟩

theorem jump_V (h : At x a) (r : ℝ≥0) : jump (stopped a x) r = if r < lineTime x a then jump x r else 0 := by
  rcases eq_or_ne r 0 with rfl | hr
  · rw [S32L6C.jump_zero, S32L6C.jump_zero, ite_self]
  have hr' := pos_iff_ne_zero.2 hr
  have : (𝓝[<] r).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hr'⟩
  rw [jump, leftLim_eq_of_tendsto (h.left_lim r), h.V_eq]
  rcases lt_trichotomy r (lineTime x a) with h1 | h1 | h1
  · rw [ite_eq_left h1, ite_eq_left h1.le, ite_eq_left h1, jump]; ring
  · rw [h1, ite_eq_right (lt_irrefl _), ite_eq_left le_rfl, ite_eq_right (lt_irrefl _), h.left]; ring
  · rw [ite_eq_right h1.not_gt, ite_eq_right h1.not_ge, ite_eq_right h1.not_gt, sub_zero]

theorem jumps_V (h : At x a) : jumps (stopped a x) = jumps x ∩ Iio (lineTime x a) := by
  ext r
  simp only [jumps, mem_ofPred_eq, h.jump_V, mem_inter_iff, mem_Iio]
  by_cases h1 : r < lineTime x a <;> simp [h1]

theorem code_V (h : At x a) : code (stopped a x) = cA a x := by
  funext n
  rw [code, h.V_eq, cA, hitC_eq h.cadlag]

theorem life_V (h : At x a) : lifeC (cA a x) = lineTime x a := by
  have hpos : ∀ n, cA a x n ≤ 0 ↔ lineTime x a ≤ q n := fun n => by
    rw [cA, hitC_eq h.cadlag]
    split_ifs with h1
    · refine iff_of_false (fun h2 => ?_) (not_le.2 h1)
      rw [← h.hit] at h1
      exact absurd (csInf_le (OrderBot.bddBelow _) (show q n ∈ {t | a - -x t ≤ 0} by simpa using h2)) (not_le.2 h1)
    · exact iff_of_true le_rfl (not_lt.1 h1)
  have e : (⨅ n, if cA a x n ≤ 0 then (q n : ℝ≥0∞) else ⊤) = (lineTime x a : ℝ≥0) :=
    iInf_q (S := Ici (lineTime x a)) (fun _ h => h) (fun n hn => ⟨q n, (hpos n).1 hn, le_rfl⟩) fun n hn => (hpos n).2 hn.le
  rw [lifeC, e, ENNReal.toNNReal_coe]

theorem bij (h : At x a) : BijOn (rankJump (stopped a x)) univ (jumps x ∩ Iio (lineTime x a)) := by
  rw [← h.jumps_V]
  refine rank_bij h.cadlag_V (T := lineTime x a) (fun r hr => ?_) (fun r hr r' hr' he => ?_) (by rw [h.jumps_V]; exact h.inf)
  · rw [h.jumps_V] at hr; exact le_of_lt hr.2
  · rw [h.jumps_V] at hr hr'
    rw [h.jump_V, h.jump_V, ite_eq_left (show r < _ from hr.2), ite_eq_left (show r' < _ from hr'.2)] at he
    exact h.distinct r hr.1 r' hr'.1 he

theorem ranks (h : At x a) (k : ℕ) : HasRank k (cA a x) ∧ rankJump (stopped a x) k = timeC k (cA a x) ∧
    jump x (rankJump (stopped a x) k) = (sizeC k (cA a x)).toReal ∧ rankJump (stopped a x) k ∈ jumps x ∩ Iio (lineTime x a) := by
  have h1 := h.bij.1 (mem_univ k)
  obtain ⟨h2, h3⟩ := rank_main h.cadlag_V k
  rw [h.code_V, h.jump_V, ite_eq_left (show _ < _ from h1.2)] at h2 h3
  have h4 := h2.2 h1.1
  exact ⟨h4, (h3 h4).1, (h3 h4).2, h1⟩

end At

/-! ## The list of a record -/

variable {𝓓 S : Type*} [MeasurableSpace 𝓓] [MeasurableSpace S]

/-- Duration and list of a record, from the code of the path and the marks by decreasing size. -/
def sgC (φ : 𝓓 → S) (c : ℕ → ℝ) (Dk : ℕ → 𝓓) : Seg S :=
  (lifeC c, Measure.sum fun k => if HasRank k c then Measure.dirac (timeC k c, (sizeC k c).toReal, φ (Dk k)) else 0)

theorem measurable_sgC {φ : 𝓓 → S} (hφ : Measurable φ) : Measurable fun y : (ℕ → ℝ) × (ℕ → 𝓓) => sgC φ y.1 y.2 := by
  refine (measurable_lifeC.comp measurable_fst).prodMk (Measure.measurable_of_measurable_coe _ fun A hA => ?_)
  simp only [Measure.sum_apply _ hA]
  refine Measurable.tsum fun k => ?_
  have h1 : Measurable fun y : (ℕ → ℝ) × (ℕ → 𝓓) => if HasRank k y.1 then
      Measure.dirac (timeC k y.1, (sizeC k y.1).toReal, φ (y.2 k)) else 0 := by
    refine Measurable.ite (measurable_fst (measurableSet_hasRank k)) (Measure.measurable_dirac.comp ?_) measurable_const
    exact ((measurable_timeC k).comp measurable_fst).prodMk ((((measurable_sizeC k).comp measurable_fst).ennreal_toReal).prodMk
      (hφ.comp ((measurable_pi_apply k).comp measurable_snd)))
  exact (Measure.measurable_coe hA).comp h1

/-- Change of the marks in a segment. -/
def dn (φ : 𝓓 → S) (z : Seg 𝓓) : Seg S := (z.1, z.2.map (Prod.map id (Prod.map id φ)))

theorem measurable_dn {φ : 𝓓 → S} (hφ : Measurable φ) : Measurable (dn φ) :=
  measurable_fst.prodMk ((Measure.measurable_map _ (measurable_id.prodMap (measurable_id.prodMap hφ))).comp measurable_snd)

/-- The forward record of `[0,a]`: all jumps before `τ_a`. -/
theorem At.fwd (h : At x a) (D : ℝ≥0 → 𝓓) : fwdRec x D 0 a = (lineTime x a, Measure.sum fun r : (jumps x ∩ Iio (lineTime x a) : Set ℝ≥0) =>
    Measure.dirac ((r : ℝ≥0), jump x r, D r)) := by
  have e : segJumps x 0 a = jumps x ∩ Iio (lineTime x a) := by
    ext r
    simp only [segJumps, zero_add, h.start, mem_ofPred_eq, mem_Ioo, mem_inter_iff, mem_Iio]
    exact ⟨fun hr => ⟨hr.1, hr.2.2⟩, fun hr => ⟨hr.1, S32L6C.pos_of_jump (ne_of_gt hr.1), hr.2⟩⟩
  rw [fwdRec, e, segDur, zero_add, h.start, tsub_zero]
  simp only [tsub_zero]

/-- **The list of the stopped path by decreasing size is the forward record.** -/
theorem At.seg_eq (h : At x a) {φ : 𝓓 → S} (hφ : Measurable φ) (D : ℝ≥0 → 𝓓) :
    sgC φ (cA a x) (fun k => D (timeC k (cA a x))) = dn φ (fwdRec x D 0 a) := by
  rw [h.fwd, sgC, dn, h.life_V]
  refine Prod.ext rfl ?_
  have hm : Measurable (Prod.map id (Prod.map id φ) : ℝ≥0 × ℝ × 𝓓 → ℝ≥0 × ℝ × S) := measurable_id.prodMap (measurable_id.prodMap hφ)
  simp only
  rw [Measure.map_sum hm.aemeasurable]
  let e : ℕ ≃ (jumps x ∩ Iio (lineTime x a) : Set ℝ≥0) := (Equiv.Set.univ ℕ).symm.trans (h.bij.equiv _)
  refine Measure.ext fun A hA => ?_
  rw [Measure.sum_apply _ hA, Measure.sum_apply _ hA, ← e.tsum_eq]
  refine tsum_congr fun k => ?_
  obtain ⟨h1, h2, h3, -⟩ := h.ranks k
  have he : ((e k : (jumps x ∩ Iio (lineTime x a) : Set ℝ≥0)) : ℝ≥0) = rankJump (stopped a x) k := rfl
  rw [ite_eq_left h1, he, Measure.map_dirac' hm, h3, h2]
  rfl

end MoT.S33P3B
