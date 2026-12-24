import MoT.SfcCone
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.CurveMeasBase
import IGBlueprint.Lib.N17_2Chart

/-!
# Common tails of walks and net lengths

A tail common to two curves stays common further along, and the net lengths of three good walks add.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.Pf.S20_N20_4

open IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.CurveMeas MoT MoT.Sfc

attribute [local instance] sphMetric

/-- The point at the fraction `s` of the way from `u` to the end. -/
def lin (u s : unitInterval) : unitInterval :=
  ⟨(u : ℝ) + (1 - u) * s, by
    have h1 := u.2.1
    have h2 := u.2.2
    have h3 := s.2.1
    have h4 := s.2.2
    constructor
    · nlinarith
    · nlinarith⟩

theorem coe_lin (u s : unitInterval) : (lin u s : ℝ) = (u : ℝ) + (1 - u) * s := rfl

theorem partOf_one (f : RawCurve) (u s : unitInterval) : partOf f u 1 s = f (lin u s) := by
  change f (aff u 1 s) = f (lin u s)
  congr 1
  exact projIcc_of_mem zero_le_one (lin u s).2

/-- Matching raw curves stay matched after corresponding points. -/
theorem raw_forward {f g : RawCurve} (h : matchCost f g = 0) (u : unitInterval) (hu : (u : ℝ) < 1)
    (hne : f u ≠ g 1) : ∃ v : unitInterval, (v : ℝ) < 1 ∧ matchCost (partOf f u 1) (partOf g v 1) = 0 := by
  have hex : ∀ n : ℕ, ∃ e : unitInterval ≃o unitInterval, mc f g e < 1 / ((n : ℝ) + 1) :=
    fun n => exists_mc_lt (by rw [h]; positivity)
  choose e he using hex
  obtain ⟨v, -, φ, hφ, hv⟩ := isCompact_univ.tendsto_subseq (x := fun n => e n u) (fun _ => mem_univ _)
  have hsmall : Tendsto (fun n => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hfv : f u = g v := by
    have h1 : Tendsto (fun n => g (e (φ n) u)) atTop (𝓝 (g v)) := (g.continuous.tendsto v).comp hv
    have h2 : Tendsto (fun n => g (e (φ n) u)) atTop (𝓝 (f u)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) hsmall
      rw [dist_comm]
      exact (dist_le_sdist _ _).trans ((le_mc f g _ u).trans (he _).le)
    exact tendsto_nhds_unique h2 h1
  have hv1 : (v : ℝ) < 1 := by
    refine lt_of_le_of_ne v.2.2 fun hh => hne ?_
    rw [hfv]
    exact congrArg g (Subtype.ext hh)
  refine ⟨v, hv1, le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (matchCost_nonneg _ _)⟩
  rw [zero_add]
  obtain ⟨δ, hδ, hg⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous g.continuous) (ε / π) (by positivity)
  obtain ⟨n, hn1, hn2⟩ : ∃ n, 1 / ((φ n : ℝ) + 1) < ε / 2 ∧ dist (e (φ n) u) v < δ :=
    ((hsmall.eventually (gt_mem_nhds (half_pos hε))).and (hv.eventually (Metric.ball_mem_nhds v hδ))).exists
  set d := e (φ n) with hd
  set w : ℝ := (d u : ℝ) with hw
  have hw1 : w < 1 := by
    have h1 : d u < d 1 := d.strictMono (show u < 1 from hu)
    have h2 : (d 1 : ℝ) ≤ 1 := (d 1).2.2
    exact lt_of_lt_of_le (show (d u : ℝ) < (d 1 : ℝ) from h1) h2
  have hwv : |w - (v : ℝ)| < δ := by rwa [Subtype.dist_eq, Real.dist_eq] at hn2
  have hge : ∀ s, w ≤ (d (lin u s) : ℝ) := by
    intro s
    refine d.monotone (show u ≤ lin u s from ?_)
    change (u : ℝ) ≤ (u : ℝ) + (1 - u) * s
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - u) s.2.1
    linarith
  have h1w : 0 < 1 - w := by linarith
  let E₀ : unitInterval → unitInterval := fun s => ⟨((d (lin u s) : ℝ) - w) / (1 - w), by
    constructor
    · exact div_nonneg (by linarith [hge s]) h1w.le
    · rw [div_le_one h1w]
      linarith [(d (lin u s)).2.2]⟩
  have hmono : StrictMono E₀ := by
    intro a b hab
    change ((d (lin u a) : ℝ) - w) / (1 - w) < ((d (lin u b) : ℝ) - w) / (1 - w)
    have h1 : lin u a < lin u b := by
      change (u : ℝ) + (1 - u) * a < (u : ℝ) + (1 - u) * b
      have := mul_lt_mul_of_pos_left (show (a : ℝ) < b from hab) (by linarith : (0 : ℝ) < 1 - u)
      linarith
    have h2 : (d (lin u a) : ℝ) < d (lin u b) := d.strictMono h1
    exact div_lt_div_of_pos_right (by linarith) h1w
  have hsurj : Function.Surjective E₀ := by
    intro t
    have hz : w + (1 - w) * t ∈ unitInterval := by
      have h1 := t.2.1
      have h2 := t.2.2
      have h3 : 0 ≤ w := (d u).2.1
      constructor
      · nlinarith
      · nlinarith
    set y := d.symm ⟨_, hz⟩ with hy
    have hdy : d y = ⟨_, hz⟩ := d.apply_symm_apply _
    have huy : u ≤ y := by
      apply d.le_iff_le.1
      rw [hdy]
      change w ≤ w + (1 - w) * t
      have := mul_nonneg h1w.le t.2.1
      linarith
    have huy' : (u : ℝ) ≤ y := huy
    have h1u : (0 : ℝ) < 1 - u := by linarith
    have hs : ((y : ℝ) - u) / (1 - u) ∈ unitInterval := by
      constructor
      · exact div_nonneg (by linarith) h1u.le
      · rw [div_le_one h1u]
        linarith [y.2.2]
    refine ⟨⟨_, hs⟩, Subtype.ext ?_⟩
    have hl : lin u ⟨_, hs⟩ = y := by
      apply Subtype.ext
      change (u : ℝ) + (1 - u) * (((y : ℝ) - u) / (1 - u)) = y
      rw [mul_div_cancel₀ _ h1u.ne']
      ring
    change ((d (lin u ⟨_, hs⟩) : ℝ) - w) / (1 - w) = t
    rw [hl, hdy]
    change (w + (1 - w) * (t : ℝ) - w) / (1 - w) = t
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ h1w.ne']
  let E := StrictMono.orderIsoOfSurjective E₀ hmono hsurj
  refine (matchCost_le_mc _ _ E).trans (mc_le _ _ _ fun s => ?_)
  rw [partOf_one, partOf_one]
  change sdist (f (lin u s)) (g (lin v (E₀ s))) ≤ ε
  have h1 : sdist (f (lin u s)) (g (d (lin u s))) ≤ ε / 2 :=
    (le_mc f g d _).trans ((he (φ n)).le.trans hn1.le)
  have h2 : dist (d (lin u s)) (lin v (E₀ s)) < δ := by
    rw [Subtype.dist_eq, Real.dist_eq, coe_lin]
    have e1 : (E₀ s : ℝ) = ((d (lin u s) : ℝ) - w) / (1 - w) := rfl
    have e2 : (d (lin u s) : ℝ) = w + (1 - w) * (E₀ s : ℝ) := by
      rw [e1, mul_div_cancel₀ _ h1w.ne']
      ring
    have e3 : w + (1 - w) * (E₀ s : ℝ) - ((v : ℝ) + (1 - v) * (E₀ s : ℝ)) = (w - v) * (1 - (E₀ s : ℝ)) := by ring
    rw [e2, e3, abs_mul]
    have h3 : |1 - (E₀ s : ℝ)| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [(E₀ s).2.1, (E₀ s).2.2]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) h3) hwv
  have h3 : sdist (g (d (lin u s))) (g (lin v (E₀ s))) ≤ ε / 2 := by
    refine (sdist_le_dist _ _).trans ?_
    have := (hg h2).le
    calc π / 2 * dist (g (d (lin u s))) (g (lin v (E₀ s))) ≤ π / 2 * (ε / π) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = ε / 2 := by field_simp
  exact (sdist_triangle _ _ _).trans (by linarith)

/-- A common tail of two curves stays common further along. -/
theorem tail_forward {a b : Curve} {p q p' : ℝ} (h : a.part p 1 = b.part q 1) (hp : p ∈ Ioo (0 : ℝ) 1)
    (hq : q ∈ Ioo (0 : ℝ) 1) (hp' : p' ∈ Ico p 1) (hne : a.run p' ≠ b.run 1) :
    ∃ q' ∈ Ico q 1, a.part p' 1 = b.part q' 1 := by
  have h1p : (0 : ℝ) < 1 - p := by linarith [hp.2]
  have hu : (p' - p) / (1 - p) ∈ unitInterval := by
    constructor
    · exact div_nonneg (by linarith [hp'.1]) h1p.le
    · rw [div_le_one h1p]
      linarith [hp'.2]
  set u : unitInterval := ⟨_, hu⟩ with hudef
  have hu1 : (u : ℝ) < 1 := by
    change (p' - p) / (1 - p) < 1
    rw [div_lt_one h1p]
    linarith [hp'.2]
  have hpI : p ∈ unitInterval := ⟨hp.1.le, hp.2.le⟩
  have hqI : q ∈ unitInterval := ⟨hq.1.le, hq.2.le⟩
  have hp'I : p' ∈ unitInterval := ⟨hp.1.le.trans hp'.1, hp'.2.le⟩
  set f := partOf a.rep p 1 with hf
  set g := partOf b.rep q 1 with hg
  have hfg : matchCost f g = 0 := by
    refine IGBlueprint.Lib.matchCost_eq_zero_of_ofRaw_eq ?_
    rw [hf, hg, ← part_eq_partOf, ← part_eq_partOf, h]
  have hfl : ∀ s : unitInterval, f s = a.rep (lin ⟨p, hpI⟩ s) := fun s => partOf_one a.rep ⟨p, hpI⟩ s
  have hgl : ∀ s : unitInterval, g s = b.rep (lin ⟨q, hqI⟩ s) := fun s => partOf_one b.rep ⟨q, hqI⟩ s
  have hpu : lin ⟨p, hpI⟩ u = ⟨p', hp'I⟩ := by
    apply Subtype.ext
    change p + (1 - p) * ((p' - p) / (1 - p)) = p'
    rw [mul_div_cancel₀ _ h1p.ne']
    ring
  have hfu : f u = a.run p' := by
    rw [hfl, hpu]
    exact (IGBlueprint.Lib.N17_2Chart.run_coe a ⟨p', hp'I⟩).symm
  have hg1 : g 1 = b.run 1 := by
    have e : lin ⟨q, hqI⟩ 1 = 1 := by
      apply Subtype.ext
      change q + (1 - q) * 1 = 1
      ring
    rw [hgl, e]
    exact (IGBlueprint.Lib.N17_2Chart.run_coe b 1).symm
  obtain ⟨v, hv1, hv⟩ := raw_forward hfg u hu1 (by rw [hfu, hg1]; exact hne)
  have h1q : (0 : ℝ) < 1 - q := by linarith [hq.2]
  set q' : ℝ := q + (1 - q) * v with hq'
  have hq'1 : q' < 1 := by
    have := mul_lt_mul_of_pos_left hv1 h1q
    rw [hq']; linarith
  have hqq' : q ≤ q' := by
    have := mul_nonneg h1q.le v.2.1
    rw [hq']; linarith
  refine ⟨q', ⟨hqq', hq'1⟩, ?_⟩
  have hq'I : q' ∈ unitInterval := ⟨hq.1.le.trans hqq', hq'1.le⟩
  have e1 : partOf f u 1 = partOf a.rep p' 1 := by
    ext1 s
    rw [partOf_one, hfl, show partOf a.rep p' 1 s = a.rep (lin ⟨p', hp'I⟩ s) from partOf_one a.rep ⟨p', hp'I⟩ s,
      ← hpu]
    congr 1
    apply Subtype.ext
    simp only [coe_lin]
    ring
  have e2 : partOf g v 1 = partOf b.rep q' 1 := by
    ext1 s
    rw [partOf_one, hgl, show partOf b.rep q' 1 s = b.rep (lin ⟨q', hq'I⟩ s) from partOf_one b.rep ⟨q', hq'I⟩ s]
    congr 1
    apply Subtype.ext
    simp only [coe_lin, hq']
    ring
  rw [part_eq_partOf, part_eq_partOf, ← e1, ← e2]
  exact Quot.sound hv

end MoT.Pf.S20_N20_4
