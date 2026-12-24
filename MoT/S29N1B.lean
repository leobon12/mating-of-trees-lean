import MoT.S29N0B

/-!
# Piece 29.N1, part B: capacity time (deterministic)

* `clock_time`: the clock of the curve and the capacity time differ by an increasing bijection, since the hulls grow strictly.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal

namespace MoT.S29N1

open MoT.Zip MoT.S29N0

variable {a : Stage} {c : Curve}

/-- The chord is not constant on an interval of capacity times. -/
theorem no_stop (h : Drives a c) {s t : ℝ≥0} (hst : s < t) : ∃ v ∈ Ioo s t, a.η v ≠ a.η s := by
  obtain ⟨v, hv, h1⟩ := visit h hst
  exact ⟨v, hv, fun e => (rest_off h s h1).2 (e ▸ ⟨s, ⟨zero_le, le_rfl⟩, rfl⟩)⟩

theorem ratio_mono {u v : ℝ} (hv : v < 1) (h : u < v) : u / (1 - u) < v / (1 - v) := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith

/-- **Curve clock and capacity time.** -/
theorem clock_time (h : Drives a c) : ∃ T : ℝ → ℝ≥0, StrictMonoOn T (Ico 0 1) ∧ T '' Ico 0 1 = univ ∧
    ∀ r ∈ Ico (0 : ℝ) 1, c.run r = pt (a.η (T r)) := by
  have hF : ContinuousOn a.fromTime unitInterval := N4_3Start.fromTime_continuousOn h.gen
  have hlt : ∀ {u : ℝ}, u < 1 → a.fromTime u = pt (a.η (u / (1 - u)).toNNReal) := fun hu => ite_eq_left hu
  have hsm : ∀ {u v : ℝ}, 0 ≤ u → v < 1 → u < v → (u / (1 - u)).toNNReal < (v / (1 - v)).toNNReal := fun {u v} hu hv huv =>
    (Real.toNNReal_lt_toNNReal_iff (div_pos (hu.trans_lt huv) (by linarith))).2 (ratio_mono hv huv)
  obtain ⟨φ, hφ⟩ := N28_4.run_param_of_noPause hF fun x y hxy hc => by
    -- a time before `1` in the interval
    obtain ⟨m, hm1, hm2⟩ := exists_between (show (x : ℝ) < y from hxy)
    have hm : m < 1 := hm2.trans_le y.2.2
    obtain ⟨v, hv, hne⟩ := no_stop h (hsm x.2.1 hm hm1)
    have hv0 : 0 ≤ (v : ℝ) := v.2
    have hw1 : (v : ℝ) / (1 + v) < 1 := by rw [div_lt_one (by positivity)]; linarith
    have hw : ((v : ℝ) / (1 + v)) / (1 - (v : ℝ) / (1 + v)) = v := by field_simp; ring
    have hlo : (x : ℝ) ≤ (v : ℝ) / (1 + v) := by
      by_contra! hlo
      have := ratio_mono (hm1.trans hm) hlo
      rw [hw] at this
      have h2 : ((x : ℝ) / (1 - x)) < v := (Real.toNNReal_lt_iff_lt_coe (div_nonneg x.2.1 (by linarith [hm1.trans hm]))).1 hv.1
      linarith
    have hhi : (v : ℝ) / (1 + v) ≤ y := by
      by_contra! hhi
      have := ratio_mono hw1 (hm2.trans hhi)
      rw [hw] at this
      have h2 : (v : ℝ) < m / (1 - m) := Real.lt_toNNReal_iff_coe_lt.1 hv.2
      linarith
    have h1 := hc ⟨(v : ℝ) / (1 + v), x.2.1.trans hlo, hw1.le⟩ ⟨hlo, hhi⟩
    rw [show ((⟨(v : ℝ) / (1 + v), x.2.1.trans hlo, hw1.le⟩ : unitInterval) : ℝ) = (v : ℝ) / (1 + v) from rfl, hlt hw1, hw, hlt (hm1.trans hm),
      Real.toNNReal_coe] at h1
    exact hne (OnePoint.coe_injective h1)
  have h1 : ∀ r : unitInterval, (r : ℝ) < 1 → ((φ r : unitInterval) : ℝ) < 1 := fun r hr => by
    have h2 : φ r < φ 1 := φ.strictMono hr
    rw [show φ 1 = 1 from OrderIso.map_top φ] at h2; exact h2
  let T : ℝ → ℝ≥0 := fun r => ((φ (projIcc 0 1 zero_le_one r) : ℝ) / (1 - φ (projIcc 0 1 zero_le_one r))).toNNReal
  have hT : ∀ r : unitInterval, T r = ((φ r : ℝ) / (1 - φ r)).toNNReal := fun r => by simp only [T, projIcc_val]
  refine ⟨T, fun r hr r' hr' hrr => ?_, eq_univ_of_forall fun q => ?_, fun r hr => ?_⟩
  · rw [hT ⟨r, hr.1, hr.2.le⟩, hT ⟨r', hr'.1, hr'.2.le⟩]
    exact hsm (φ _).2.1 (h1 _ hr'.2) (φ.strictMono hrr)
  · have hq0 : 0 ≤ (q : ℝ) := q.2
    have hw1 : (q : ℝ) / (1 + q) < 1 := by rw [div_lt_one (by positivity)]; linarith
    have hw : ((q : ℝ) / (1 + q)) / (1 - (q : ℝ) / (1 + q)) = q := by field_simp; ring
    obtain ⟨r, hr⟩ := φ.surjective ⟨(q : ℝ) / (1 + q), by positivity, hw1.le⟩
    refine ⟨r, ⟨r.2.1, lt_of_le_of_ne r.2.2 fun e => ?_⟩, ?_⟩
    · have e' : r = 1 := Subtype.ext e
      rw [e', show φ 1 = 1 from OrderIso.map_top φ] at hr
      exact hw1.ne (congrArg Subtype.val hr).symm
    · rw [hT r, hr, hw, Real.toNNReal_coe]
  · rw [hT ⟨r, hr.1, hr.2.le⟩, ← h.path]
    exact (hφ ⟨r, hr.1, hr.2.le⟩).trans (hlt (h1 _ hr.2))

end MoT.S29N1
