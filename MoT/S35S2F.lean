import MoT.S32L6CG
import MoT.S33M1B
import MoT.LevTests
import MoT.S32L1B
import MoT.S33M1A

/-!
# Piece 35.S2, part F: before each fall the process goes below its last value (almost surely)

32.L1b (`LadderPath.start`) says this for the time interval from `0`; stationary increments give it from every rational time, so from every time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S35S2

open MoT.Lev

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {Y : ℝ≥0 → Ω → ℝ}

theorem jump_neg {y : ℝ≥0 → ℝ} (hy : IsCadlag y) (t : ℝ≥0) : jump (fun s => -y s) t = -jump y t := by
  rcases eq_or_ne t 0 with rfl | ht
  · have h : 𝓝[<] (0 : ℝ≥0) = ⊥ := by simp
    rw [jump, jump, leftLim_eq_of_eq_bot _ h, leftLim_eq_of_eq_bot _ h]; ring
  · have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 ht⟩
    rw [jump, jump, leftLim_eq_of_tendsto (hy.tendsto_nhdsLT_leftLim t).neg]; ring

omit [IsProbabilityMeasure P] in
theorem cadlag_neg (hY : IsPosStable p 1 (fun t ω => -Y t ω) P) : ∀ᵐ ω ∂P, IsCadlag (path Y ω) := by
  filter_upwards [hY.cadlag] with ω h
  have e : path Y ω = fun t => -path (fun t ω => -Y t ω) ω t := by funext t; simp [path]
  exact e ▸ h.continuous_comp continuous_neg

/-- From the time `0`. -/
theorem start (hp : 1 < p ∧ p < 2) (hY : IsPosStable p 1 (fun t ω => -Y t ω) P) :
    ∀ᵐ ω ∂P, ∀ r, jump (path Y ω) r < 0 → sInf (path Y ω '' Ico 0 r) < Function.leftLim (path Y ω) r := by
  obtain ⟨Y', m1, m2⟩ := S32L6C.exists_version (P := P) (Y := Y) (fun t => (hY.meas t).neg.congr (.of_forall fun ω => neg_neg _)) (cadlag_neg hY)
  have hY' : IsPosStable p 1 (fun t ω => -Y' t ω) P :=
    S32L6C.posStable_congr hY (by filter_upwards [m2] with ω h t; exact congrArg Neg.neg (congrFun h t).symm)
  have hinc : HasIndepIncrements Y' P := by simpa [Pi.neg_def] using hY'.indep.neg
  have h0 : ∀ᵐ ω ∂P, Y' 0 ω = 0 := by filter_upwards [hY'.zero] with ω h using neg_eq_zero.1 h
  filter_upwards [(MoT.S32L1B.n32_L1b hp hY' (isIncrFilt_augFilt m1 (S32L6C.indep_past m1 h0 hinc))).2, m2] with ω h h' r hr
  rw [← h'] at hr ⊢
  exact h.start r hr

/-- **Before each fall the path goes below its last value**, however short the time before it. -/
theorem ae_osc (hp : 1 < p ∧ p < 2) (hY : IsPosStable p 1 (fun t ω => -Y t ω) P) :
    ∀ᵐ ω ∂P, ∀ r, jump (path Y ω) r < 0 → ∀ t < r, ∃ w, t < w ∧ w < r ∧ path Y ω w < Function.leftLim (path Y ω) r := by
  have h1 : ∀ᵐ ω ∂P, ∀ q : ℚ≥0, ∀ r, jump (path (fun u ω => Y (q + u) ω - Y q ω) ω) r < 0 →
      sInf (path (fun u ω => Y (q + u) ω - Y q ω) ω '' Ico 0 r) < Function.leftLim (path (fun u ω => Y (q + u) ω - Y q ω) ω) r := by
    refine ae_all_iff.2 fun q => start hp ?_
    refine S32L6C.posStable_congr (S33M1.shift_stable hY (q : ℝ≥0)) (.of_forall fun ω t => ?_)
    ring
  filter_upwards [h1, cadlag_neg hY] with ω h hc r hr t ht
  obtain ⟨q, q1, q2⟩ := S33M1.exists_rat ht
  have hs : 0 < r - q := tsub_pos_of_lt q2
  have hadd : (q : ℝ≥0) + (r - q) = r := add_tsub_cancel_of_le q2.le
  have hl : Function.leftLim (path (fun u ω => Y (q + u) ω - Y q ω) ω) (r - q) = Function.leftLim (path Y ω) r - Y q ω := by
    have : (𝓝[<] (r - (q : ℝ≥0))).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs⟩
    refine leftLim_eq_of_tendsto ?_
    have h2 : Tendsto (fun u : ℝ≥0 => (q : ℝ≥0) + u) (𝓝[<] (r - q)) (𝓝[<] r) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := ((continuous_const_add (q : ℝ≥0)).tendsto (r - q)).mono_left (nhdsWithin_le_nhds (s := Iio (r - (q : ℝ≥0))))
        rwa [hadd] at this
      · filter_upwards [self_mem_nhdsWithin] with u hu
        have := add_lt_add_right (show u < r - q from hu) (q : ℝ≥0)
        rwa [hadd] at this
    exact ((hc.tendsto_nhdsLT_leftLim r).comp h2).sub_const _
  have hj : jump (path (fun u ω => Y (q + u) ω - Y q ω) ω) (r - q) = jump (path Y ω) r := by
    unfold jump
    rw [hl]
    show Y (q + (r - q)) ω - Y q ω - _ = _
    rw [hadd]; simp only [path]; ring
  have h3 := h q (r - q) (by rw [hj]; exact hr)
  rw [hl] at h3
  obtain ⟨_, ⟨u, hu, rfl⟩, h4⟩ := exists_lt_of_csInf_lt (Set.Nonempty.image _ (nonempty_Ico.2 hs)) h3
  refine ⟨q + u, q1.trans_le le_self_add, ?_, ?_⟩
  · have := add_lt_add_right hu.2 (q : ℝ≥0)
    rwa [hadd] at this
  · have h4 : Y (q + u) ω - Y q ω < Function.leftLim (path Y ω) r - Y q ω := h4
    show Y (q + u) ω < _
    linarith

end MoT.S35S2
