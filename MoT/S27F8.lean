import MoT.S04C0
import MoT.Pf.S27_F1e

/-!
# 27.F8: the clock, and the path from the ordered sizes of its jumps

Text 40-forest 446-473, formula (forestclock) and its form for the sizes in `(δ, 2δ]`.

* `S27F8.jumpClock`: proof of `S27F8.jumpClock` (`LevGood`).

The jumps are a Poisson process with tail `c_p δ^{-p} / p` (27.F1), so the clock is the strong law `S04C0.strongLaw_sets` (4.C0). The
band is a difference of two tails. For the last statement the clock is read along `δ = 2^{-k}` from the sizes and the order; this gives
the times, hence the point measure of the jumps, and the path is a Borel function of that (27.F1).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S27F8

open MoT.Lev MoT.Pf.S27_F1

universe u

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {X : ℝ≥0 → Ω → ℝ}

/-- The counts of the point measure of the jumps. -/
theorem markMeasure_count (x : ℝ≥0 → ℝ) (t : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    markMeasure (jumps x) (jump x) (Iic t ×ˢ Ioi δ) = ({r | r ≤ t ∧ δ < jump x r}.encard : ℝ≥0∞) := by
  have hA : MeasurableSet (Iic t ×ˢ Ioi δ : Set (ℝ≥0 × ℝ)) := measurableSet_Iic.prod measurableSet_Ioi
  rw [markMeasure, Measure.sum_apply _ hA, ← ENNReal.tsum_set_one,
    tsum_subtype (jumps x) (fun v => Measure.dirac (v, jump x v) (Iic t ×ˢ Ioi δ)),
    tsum_subtype {r | r ≤ t ∧ δ < jump x r} (fun _ => (1 : ℝ≥0∞))]
  refine tsum_congr fun r => ?_
  by_cases h : r ≤ t ∧ δ < jump x r
  · have h1 : r ∈ jumps x := hδ.trans h.2
    rw [indicator_of_mem h1, indicator_of_mem (show r ∈ {r | r ≤ t ∧ δ < jump x r} from h), Measure.dirac_apply' _ hA,
      indicator_of_mem (show (r, jump x r) ∈ Iic t ×ˢ Ioi δ from h), Pi.one_apply]
  · rw [indicator_of_notMem (show r ∉ {r | r ≤ t ∧ δ < jump x r} from h)]
    by_cases h1 : r ∈ jumps x
    · rw [indicator_of_mem h1, Measure.dirac_apply' _ hA,
        indicator_of_notMem (show (r, jump x r) ∉ Iic t ×ˢ Ioi δ from h)]
    · rw [indicator_of_notMem h1]

/-- The clock, uniformly on bounded intervals, together with the finiteness of the counts and the recovery of the path. -/
theorem clock (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) :
    ∀ᵐ ω ∂P, (∀ δ, 0 < δ → ∀ t : ℝ≥0, {r | r ≤ t ∧ δ < jump (path X ω) r}.Finite) ∧
      (∀ S : ℝ≥0, TendstoUniformlyOn
        (fun (δ : ℝ) (t : ℝ≥0) => p / cStable p * δ ^ p * ({r | r ≤ t ∧ δ < jump (path X ω) r}.ncard : ℝ))
        (fun t => (t : ℝ)) (𝓝[>] 0) (Iic S)) ∧
      path X ω = fun t => Phi 1 p (markMeasure (jumps (path X ω)) (jump (path X ω))) t := by
  obtain ⟨N, -, hN, hae⟩ := stable_jumps hX hp one_pos
  have hp0 : 0 < p := by linarith [hp.1]
  have hc := cStable_pos hp
  have hlaw := S04C0.strongLaw_sets (K := cStable p / p) (β := p) (A := fun δ => Ioi δ) (ν := PiSt 1 p) hN (by positivity) hp0
    (fun δ _ => measurableSet_Ioi) (fun δ δ' _ h => Ioi_subset_Ioi h) (fun δ hδ => by
      have h := tail_pow one_pos hp hδ 0 (by simpa using hp0)
      simp only [pow_zero, setLIntegral_one] at h
      rw [h]
      congr 1
      simp only [Nat.cast_zero, zero_sub, sub_zero, one_mul]
      ring)
  filter_upwards [hae, hlaw] with ω h h1
  rw [h.2.2.2] at h1
  have hfin : ∀ δ, 0 < δ → ∀ t : ℝ≥0, {r | r ≤ t ∧ δ < jump (path X ω) r}.Finite := fun δ hδ t => by
    have h2 := h1.1 δ hδ t
    rw [markMeasure_count _ t hδ] at h2
    exact encard_ne_top_iff.1 fun h3 => h2 (by rw [h3]; rfl)
  refine ⟨hfin, fun S => (h1.2 S).congr ?_, by rw [← h.2.2.2]; exact h.2.2.1⟩
  filter_upwards [self_mem_nhdsWithin] with δ hδ t _
  dsimp only
  rw [markMeasure_count _ t hδ, inv_div, ← (hfin δ hδ t).cast_ncard_eq]
  simp

/-- Uniform convergence on bounded intervals is locally uniform convergence. -/
theorem locally_of_Iic {F : ℝ → ℝ≥0 → ℝ} {l : Filter ℝ} (h : ∀ S : ℝ≥0, TendstoUniformlyOn F (fun t => (t : ℝ)) l (Iic S)) :
    TendstoLocallyUniformly F (fun t => (t : ℝ)) l := fun u hu t =>
  ⟨Iic (t + 1), Iic_mem_nhds (lt_add_of_pos_right t one_pos), h (t + 1) u hu⟩

/-- **27.F8**, formula (forestclock): `t = lim (p/c_p) δ^p #{r ≤ t : l_r > δ}`, locally uniformly. -/
theorem jumpClock (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) :
    ∀ᵐ ω ∂P, TendstoLocallyUniformly
      (fun (δ : ℝ) (t : ℝ≥0) => p / cStable p * δ ^ p * ({r | r ≤ t ∧ δ < jump (path X ω) r}.ncard : ℝ)) (fun t => (t : ℝ))
      (𝓝[>] 0) :=
  (clock hp hX).mono fun _ h => locally_of_Iic h.2.1

/-! ## The path from the ordered sizes -/

/-- The number of the jumps of size above `2^{-k}` which do not come after the jump `n`. -/
def cntB (k n : ℕ) (d : (ℕ → ℝ) × (ℕ → ℕ → Bool)) : ℝ≥0∞ := ∑' m, if (1 / 2 : ℝ) ^ k < d.1 m ∧ d.2 n m = false then 1 else 0

/-- The time of the jump `n`, read by the clock from the sizes and the order. -/
def timeB (p : ℝ) (d : (ℕ → ℝ) × (ℕ → ℕ → Bool)) (n : ℕ) : ℝ≥0 :=
  (limUnder atTop fun k : ℕ => p / cStable p * ((1 / 2 : ℝ) ^ k) ^ p * (cntB k n d).toReal).toNNReal

/-- The point measure of the jumps, from the sizes and the order. -/
def pointsB (p : ℝ) (d : (ℕ → ℝ) × (ℕ → ℕ → Bool)) : Measure (ℝ≥0 × ℝ) :=
  Measure.sum fun n => Measure.dirac (timeB p d n, d.1 n)

theorem measurable_cntB (k n : ℕ) : Measurable (cntB k n) := by
  refine Measurable.tsum fun m => Measurable.ite ?_ measurable_const measurable_const
  have h1 : Measurable fun d : (ℕ → ℝ) × (ℕ → ℕ → Bool) => d.1 m := (measurable_pi_apply m).comp measurable_fst
  have h2 : Measurable fun d : (ℕ → ℝ) × (ℕ → ℕ → Bool) => d.2 n m :=
    (measurable_pi_apply m).comp ((measurable_pi_apply n).comp measurable_snd)
  exact (measurableSet_lt measurable_const h1).inter (h2 (measurableSet_singleton false))

theorem measurable_timeB (p : ℝ) : Measurable (timeB p) :=
  measurable_pi_iff.2 fun n => (StronglyMeasurable.limUnder fun k =>
    ((measurable_cntB k n).ennreal_toReal.const_mul _).stronglyMeasurable).measurable.real_toNNReal

theorem measurable_pointsB (p : ℝ) : Measurable (pointsB p) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  simp_rw [pointsB, Measure.sum_apply _ hA]
  refine Measurable.tsum fun n => (Measure.measurable_coe hA).comp (Measure.measurable_dirac.comp ?_)
  exact ((measurable_pi_apply n).comp (measurable_timeB p)).prodMk ((measurable_pi_apply n).comp measurable_fst)

end MoT.S27F8
