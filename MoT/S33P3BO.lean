import MoT.S33P3BM
import MoT.S32L6CI

/-!
# 33.P3b, part O: the concatenation of the excursions as `val`

`vals_exc`: for a list of records whose paths are cadlag with good codes, the values of part A at the points `ptE (enc (v, r v))` are the numbers of points of
`concatList`, without the flags and with mapped marks. `flag_enc`: the same reading of `flagList` for the path `-x` gives the marked jumps of `x`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S33P3B

open MoT.Lev MoT.S32L6C MoT.Sk31

variable {𝓓 S : Type*} [MeasurableSpace 𝓓] [MeasurableSpace S] {φ : 𝓓 → S}

/-- Forget the flag, map the mark. -/
def unfl (φ : 𝓓 → S) (q : ℝ≥0 × ℝ × 𝓓 × Bool) : ℝ≥0 × ℝ × S := (q.1, q.2.1, φ q.2.2.1)

theorem measurable_unfl (hφ : Measurable φ) : Measurable (unfl φ) :=
  Measurable.prodMk (by fun_prop) (Measurable.prodMk (by fun_prop) (hφ.comp (by fun_prop)))

/-- The coded points as a sum. -/
theorem points_sum (hφ : Measurable φ) (J : Set ℝ≥0) (r : ℝ≥0 → Rec 𝓓) :
    ((markMeasure J r).map enc).map (ptE φ) = Measure.sum fun v : J => Measure.dirac (ptE φ (enc (v.1, r v))) := by
  rw [Measure.map_map (measurable_ptE hφ) measurable_enc, markMeasure, Measure.map_sum ((measurable_ptE hφ).comp measurable_enc).aemeasurable]
  exact congrArg _ (funext fun v => Measure.map_dirac' ((measurable_ptE hφ).comp measurable_enc) _)

omit [MeasurableSpace 𝓓] in
theorem start_time {J : Set ℝ≥0} {r : ℝ≥0 → Rec 𝓓} (hl : ∀ v ∈ J, life (r v).2.2.1 = lifeC (code (r v).2.2.1)) (v : ℝ≥0) :
    startTime J r v = (∑' w : J, if (w : ℝ≥0) < v then ((lifeC (code (r w).2.2.1) : ℝ≥0) : ℝ≥0∞) else 0).toNNReal := by
  rw [startTime, NNReal.tsum_eq_toNNReal_tsum]
  congr 1
  refine (tsum_subtype {w | w ∈ J ∧ w < v} fun w => ((life (r w).2.2.1 : ℝ≥0) : ℝ≥0∞)).trans ?_
  rw [tsum_subtype J fun w => if w < v then ((lifeC (code (r w).2.2.1) : ℝ≥0) : ℝ≥0∞) else 0]
  refine tsum_congr fun w => ?_
  by_cases h1 : w ∈ J
  · by_cases h2 : w < v
    · rw [indicator_of_mem (show w ∈ {w | w ∈ J ∧ w < v} from ⟨h1, h2⟩), indicator_of_mem h1, ite_eq_left h2, hl w h1]
    · rw [indicator_of_notMem (show w ∉ {w | w ∈ J ∧ w < v} from fun h => h2 h.2), indicator_of_mem h1, ite_eq_right h2]
  · rw [indicator_of_notMem (show w ∉ {w | w ∈ J ∧ w < v} from fun h => h1 h.1), indicator_of_notMem h1]

/-- **The concatenation as `val`.** -/
theorem vals_exc (hφ : Measurable φ) {J : Set ℝ≥0} {r : ℝ≥0 → Rec 𝓓} (h : ∀ v ∈ J, IsCadlag (r v).2.2.1 ∧ Good (code (r v).2.2.1))
    (hb : ∀ k, ((markMeasure J r).map enc).map (ptE φ) (block0 S k) ≠ ⊤) (hf : ∀ v ∈ J, LFin (ptE φ (enc (v, r v))).2.2.2.2)
    {A : Set (ℝ≥0 × ℝ × S)} (hA : MeasurableSet A) :
    val A (((markMeasure J r).map enc).map (ptE φ)) = concatList J r (unfl φ ⁻¹' A) := by
  have hl : ∀ v ∈ J, life (r v).2.2.1 = lifeC (code (r v).2.2.1) := fun v hv => life_eq (h v hv).1 (h v hv).2
  rw [points_sum hφ] at hb ⊢
  have h1 : Measurable (A.indicator (1 : ℝ≥0 × ℝ × S → ℝ≥0∞)) := measurable_one.indicator hA
  have hun : ∀ q : ℝ≥0 × ℝ × 𝓓 × Bool, (unfl φ ⁻¹' A).indicator (1 : ℝ≥0 × ℝ × 𝓓 × Bool → ℝ≥0∞) q = A.indicator 1 (unfl φ q) := fun q => rfl
  rw [val_eq (fun v : J => ptE φ (enc (v.1, r v))) hb (fun v => hf v v.2) hA (st := fun v => startTime J r v) (fun v => start_time hl v),
    concat_apply J r (measurable_unfl hφ hA)]
  congr 1
  · refine tsum_congr fun v => ?_
    rw [hun, hl v v.2]
    rfl
  · rw [sum_pairs J (fun x => 0 < jump (r x.1).2.2.1 (rankJump (r x.1).2.2.1 x.2)) fun x => (unfl φ ⁻¹' A).indicator (1 : ℝ≥0 × ℝ × 𝓓 × Bool → ℝ≥0∞)
      (startTime J r x.1 + (life (r x.1).2.2.1 - rankJump (r x.1).2.2.1 x.2), jump (r x.1).2.2.1 (rankJump (r x.1).2.2.1 x.2),
        (r x.1).2.2.2.2 x.2, false), ENNReal.tsum_comm]
    refine tsum_congr fun v => ?_
    have hm : Measurable fun q : ℝ≥0 × ℝ × S => A.indicator (1 : ℝ≥0 × ℝ × S → ℝ≥0∞)
        (startTime J r v + ((ptE φ (enc (v.1, r v))).2.2.2.1 - q.1), q.2) :=
      h1.comp ((measurable_const.add (measurable_const.sub measurable_fst)).prodMk measurable_snd)
    have e : (ptE φ (enc (v.1, r v))).2.2.2.2 = Measure.sum fun k => if HasRank k (code (r v).2.2.1) then
        Measure.dirac (timeC k (code (r v).2.2.1), (sizeC k (code (r v).2.2.1)).toReal, φ ((r v).2.2.2.2 k)) else 0 := rfl
    rw [e, lintegral_sum_measure]
    refine tsum_congr fun k => ?_
    obtain ⟨h2, h3⟩ := rank_main (h v v.2).1 k
    by_cases h4 : HasRank k (code (r v).2.2.1)
    · obtain ⟨h5, h6⟩ := h3 h4
      rw [ite_eq_left h4, ite_eq_left (h2.1 h4), lintegral_dirac' _ hm, hun, hl v v.2, h6, h5]
      rfl
    · rw [ite_eq_right h4, ite_eq_right fun h5 => h4 (h2.2 h5), lintegral_zero_measure]

/-- **The list of the falls of `-x`**, without flags, is the list of the marked jumps of `x`. -/
theorem flag_enc (hφ : Measurable φ) (x : ℝ≥0 → ℝ) (D : ℝ≥0 → 𝓓) {d : ℝ≥0 → S} (hd : ∀ v ∈ jumps x, d v = φ (D v))
    {A : Set (ℝ≥0 × ℝ × S)} (hA : MeasurableSet A) :
    flagList (fun t => -x t) D (unfl φ ⁻¹' A) = markMeasure (jumps x) (fun r => (jump x r, d r)) A := by
  have e : {t | jump (fun t => -x t) t < 0} = jumps x := by
    ext t
    simp only [mem_ofPred_eq, S33J2.jump_neg, jumps, neg_lt_zero]
  rw [flagList, markMeasure, Measure.sum_apply _ (measurable_unfl hφ hA), Measure.sum_apply _ hA]
  rw [tsum_subtype {t | jump (fun t => -x t) t < 0} fun t => Measure.dirac (t, -jump (fun t => -x t) t, D t,
      decide (t ∈ drops fun t => -x t)) (unfl φ ⁻¹' A), tsum_subtype (jumps x) fun r => Measure.dirac (r, jump x r, d r) A, e]
  refine tsum_congr fun t => ?_
  by_cases ht : t ∈ jumps x
  · rw [indicator_of_mem ht, indicator_of_mem ht, Measure.dirac_apply' _ (measurable_unfl hφ hA), Measure.dirac_apply' _ hA, hd t ht,
      S33J2.jump_neg, neg_neg]
    rfl
  · rw [indicator_of_notMem ht, indicator_of_notMem ht]

end MoT.S33P3B
