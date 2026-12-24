import MoT.Pf.S27_F1
import MoT.ZipCode

/-!
# 33.M2, part V: `compPath` of a list, and sums over the enumeration of the jumps
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S33M2

open MoT.Lev MoT.Pf.S27_F1 MoT.Zip

/-- The compensated sum of the moved list is, before `S`, the compensated sum of the jumps of the moved path. -/
theorem compPath_eq {𝓓 : Type*} [MeasurableSpace 𝓓] (p : ℝ) {x z : ℝ≥0 → ℝ} {φ : ℝ≥0 → ℝ≥0} (hi : Function.Injective φ)
    (hs : Function.Surjective φ) (hj : ∀ t, jump z (φ t) = jump x t) {J : Set ℝ≥0} (hJ : J ⊆ jumps x) {S : ℝ≥0}
    (hJS : ∀ r ∈ jumps x, φ r < S → r ∈ J) {f : ℝ≥0 → ℝ≥0} (hf : ∀ r ∈ J, f r = φ r) (D : ℝ≥0 → 𝓓) {t : ℝ≥0} (ht : t < S) :
    compPath p (Measure.sum fun r : J => Measure.dirac (f r, jump x r, D r)) t = Phi 1 p (markMeasure (jumps z) (jump z)) t := by
  unfold compPath Phi
  congr 1
  funext n
  unfold Sn
  have hA : MeasurableSet {q : ℝ≥0 × ℝ × 𝓓 | q.1 ≤ t ∧ (1 / 2 : ℝ) ^ n < q.2.1} :=
    (measurableSet_le measurable_fst measurable_const).inter (measurableSet_lt measurable_const (measurable_fst.comp measurable_snd))
  have hg : Measurable fun q : ℝ≥0 × ℝ × 𝓓 => ENNReal.ofReal q.2.1 := (measurable_fst.comp measurable_snd).ennreal_ofReal
  have hB : MeasurableSet (Iic t ×ˢ Ioi (un n) : Set (ℝ≥0 × ℝ)) := measurableSet_Iic.prod measurableSet_Ioi
  have e1 : ∫⁻ q in {q : ℝ≥0 × ℝ × 𝓓 | q.1 ≤ t ∧ (1 / 2 : ℝ) ^ n < q.2.1}, ENNReal.ofReal q.2.1
        ∂(Measure.sum fun r : J => Measure.dirac (f r, jump x r, D r)) =
      ∫⁻ y in Iic t ×ˢ Ioi (un n), ENNReal.ofReal y.2 ∂markMeasure (jumps z) (jump z) := by
    rw [← lintegral_indicator hA, ← lintegral_indicator hB, markMeasure, lintegral_sum_measure, lintegral_sum_measure]
    simp only [lintegral_dirac' _ (hg.indicator hA), lintegral_dirac' _ (measurable_size.indicator hB)]
    let g : J → jumps z := fun r => ⟨φ r, by show 0 < jump z (φ r); rw [hj]; exact hJ r.2⟩
    have hgi : Function.Injective g := fun r r' h => Subtype.ext (hi (congrArg Subtype.val h))
    rw [← hgi.tsum_eq]
    · refine tsum_congr fun r => ?_
      have e : (((g r : jumps z) : ℝ≥0), jump z (g r)) = (φ r, jump x r) := by
        show (φ r, jump z (φ r)) = _
        rw [hj]
      rw [e, hf r r.2]
      by_cases h : φ r ≤ t ∧ (1 / 2 : ℝ) ^ n < jump x r
      · rw [indicator_of_mem (show (φ r, jump x r, D r) ∈ {q : ℝ≥0 × ℝ × 𝓓 | q.1 ≤ t ∧ (1 / 2 : ℝ) ^ n < q.2.1} from h),
          indicator_of_mem (show (φ r, jump x r) ∈ Iic t ×ˢ Ioi (un n) from ⟨h.1, h.2⟩)]
      · rw [indicator_of_notMem (show (φ r, jump x r, D r) ∉ {q : ℝ≥0 × ℝ × 𝓓 | q.1 ≤ t ∧ (1 / 2 : ℝ) ^ n < q.2.1} from h),
          indicator_of_notMem (show (φ r, jump x r) ∉ Iic t ×ˢ Ioi (un n) from fun h' => h ⟨h'.1, h'.2⟩)]
    · rintro ⟨s, hsj⟩ hne
      rw [Function.mem_support] at hne
      have hmem : (s, jump z s) ∈ Iic t ×ˢ Ioi (un n) := by
        by_contra h
        exact hne (indicator_of_notMem h _)
      obtain ⟨r, rfl⟩ := hs s
      have hrj : r ∈ jumps x := by
        have : 0 < jump z (φ r) := hsj
        rwa [hj] at this
      exact ⟨⟨r, hJS r hrj (lt_of_le_of_lt hmem.1 ht)⟩, rfl⟩
  congr 1
  · rw [← e1]
    refine integral_eq_lintegral_of_nonneg_ae ?_ (measurable_fst.comp measurable_snd).aestronglyMeasurable
    refine (ae_restrict_iff' hA).2 (.of_forall fun q hq => ?_)
    exact (lt_trans (by positivity) hq.2).le
  · rw [mm, one_mul]; rfl

/-! ## The enumeration of the jumps -/

/-- Every jump has an index. -/
theorem idx_surj {x : ℝ≥0 → ℝ} (hx : IsCadlag x) {r : ℝ≥0} (hr : r ∈ jumps x) : ∃ q ∈ idx x, tm (lev q.1) q.2 x = r := by
  by_contra hne
  push Not at hne
  have h1 : markMeasure (jumps x) (jump x) ({r} ×ˢ univ) = 0 := by
    rw [← Psi_eq hx, Psi, Measure.sum_apply _ ((measurableSet_singleton r).prod MeasurableSet.univ), ENNReal.tsum_eq_zero]
    intro q
    by_cases hq : q ∈ idx x
    · rw [indicator_of_mem (show x ∈ {x | q ∈ idx x} from hq), Measure.dirac_apply' _ ((measurableSet_singleton r).prod MeasurableSet.univ)]
      exact indicator_of_notMem (fun h => hne q hq h.1) _
    · rw [indicator_of_notMem (show x ∉ {x | q ∈ idx x} from hq)]; rfl
  have h2 : (1 : ℝ≥0∞) ≤ markMeasure (jumps x) (jump x) ({r} ×ˢ univ) := by
    rw [markMeasure, Measure.sum_apply _ ((measurableSet_singleton r).prod MeasurableSet.univ)]
    refine le_trans ?_ (ENNReal.le_tsum (⟨r, hr⟩ : jumps x))
    rw [Measure.dirac_apply' _ ((measurableSet_singleton r).prod MeasurableSet.univ)]
    rw [indicator_of_mem (show (((⟨r, hr⟩ : jumps x) : ℝ≥0), jump x (⟨r, hr⟩ : jumps x)) ∈ ({r} ×ˢ univ : Set (ℝ≥0 × ℝ)) from ⟨rfl, trivial⟩)]
    exact le_rfl
  rw [h1] at h2
  exact absurd h2 (by simp)

/-- A sum over jumps, read on the enumeration. -/
theorem sum_idx {S : Type*} [MeasurableSpace S] {x : ℝ≥0 → ℝ} (hx : IsCadlag x) {J : Set ℝ≥0} (hJ : J ⊆ jumps x) (g : ℝ≥0 → Measure S) :
    (Measure.sum fun r : J => g r) = Measure.sum fun q : ℕ × ℕ => if q ∈ idx x ∧ tm (lev q.1) q.2 x ∈ J then g (tm (lev q.1) q.2 x) else 0 := by
  ext A hA
  rw [Measure.sum_apply _ hA, Measure.sum_apply _ hA]
  choose! i hi1 hi2 using fun (r : ℝ≥0) (hr : r ∈ jumps x) => idx_surj hx hr
  let f : J → ℕ × ℕ := fun r => i r
  have hf : Function.Injective f := fun r r' h => Subtype.ext (by
    rw [← hi2 r (hJ r.2), ← hi2 r' (hJ r'.2)]; exact congrArg (fun q : ℕ × ℕ => tm (lev q.1) q.2 x) h)
  rw [← hf.tsum_eq]
  · refine tsum_congr fun r => ?_
    rw [ite_eq_left ⟨hi1 r (hJ r.2), by rw [hi2 r (hJ r.2)]; exact r.2⟩, hi2 r (hJ r.2)]
  · intro q hq
    rw [Function.mem_support] at hq
    have h : q ∈ idx x ∧ tm (lev q.1) q.2 x ∈ J := by
      by_contra h
      rw [ite_eq_right h] at hq
      exact hq rfl
    exact ⟨⟨_, h.2⟩, idx_inj hx (hi1 _ (hJ h.2)) h.1 (hi2 _ (hJ h.2))⟩

end MoT.S33M2
