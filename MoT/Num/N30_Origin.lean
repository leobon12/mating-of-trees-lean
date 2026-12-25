import MoT.Num.N30_Clock
import IGBlueprint.Lib.N1_1Lift
import IGBlueprint.Lib.N36_3Origin
import IGBlueprint.Lib.N14_2Chord

/-!
# The chord does not return to its start

`ae_off`: almost surely the tip of the ordinary chord is not `0` at any positive time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.N30

open MoT.S29N0

theorem open_of_tip {a : Stage} {c : Curve} (h : Zip.Drives a c) {t : ℝ≥0} (ht : 0 < t) (h0 : a.η t = 0) : pt 0 ∈ c.openTrace := by
  have hc := Lib.N4_3Start.fromTime_continuousOn h.gen
  obtain ⟨p, hp, hpc⟩ : ∃ p : RawCurve, (∀ u : unitInterval, p u = a.fromTime u) ∧ Curve.ofRaw p = c :=
    ⟨_, fun u => Lib.N1_2.ofFun_spec hc u, h.path⟩
  have ht' : (0 : ℝ) < t := ht
  have p1 : p 1 = pole := by
    rw [hp]; show a.fromTime 1 = pole
    unfold Stage.fromTime
    rw [ite_eq_right (lt_irrefl _)]
    unfold Stage.endPoint
    simp [h.life]
  obtain ⟨u, hu⟩ : ∃ u : unitInterval, (u : ℝ) = t / (1 + t) := ⟨⟨t / (1 + t), by positivity, (div_le_one (by positivity)).2 (by linarith)⟩, rfl⟩
  have time : ∀ r : ℝ≥0, a.fromTime (r / (1 + r) : ℝ) = pt (a.η r) := fun r => by
    have hr := r.coe_nonneg
    unfold Stage.fromTime
    rw [ite_eq_left ((div_lt_one (by positivity)).2 (by linarith))]
    congr 2
    rw [show (r / (1 + r) / (1 - r / (1 + r)) : ℝ) = r by field_simp; ring, Real.toNNReal_coe]
  have pu : p u = pt 0 := by rw [hp, hu, time, h0]
  have p0 : p 0 = pt 0 := by
    have := time 0
    rw [eta_zero h] at this
    rw [hp]; simpa using this
  have hL : 0 < Curve.clock p 1 := by
    refine lt_of_le_of_ne (Lib.N4_3Rep.clock_nonneg p 1) fun e => ?_
    have := Lib.N4_3Rep.eq_of_clock_eq p (a := 0) (b := 1) zero_le_one (by rw [Lib.N4_3Rep.clock_zero, ← e])
    rw [p0, p1] at this
    exact OnePoint.coe_ne_infty _ this
  have h1 := Lib.N1_1.rep_ofRaw_Phi hL u
  rw [hpc, pu] at h1
  have n1 : Lib.N4_3Rep.Phi p u ≠ 1 := fun e => by
    have h2 := Lib.N1_1.rep_ofRaw_Phi hL 1
    rw [hpc, Lib.N4_3Rep.Phi_one p hL, p1, ← e, h1] at h2
    exact OnePoint.coe_ne_infty _ h2
  have n0 : Lib.N4_3Rep.Phi p u ≠ 0 := fun e => by
    obtain ⟨v, hv, hv'⟩ := visit h ht
    have hv0 := v.coe_nonneg
    have hvt : (v : ℝ) < t := hv.2
    obtain ⟨w, hw⟩ : ∃ w : unitInterval, (w : ℝ) = v / (1 + v) := ⟨⟨v / (1 + v), by positivity, (div_le_one (by positivity)).2 (by linarith)⟩, rfl⟩
    have h2 := Lib.N1_1.const_of_Phi_eq hL (a := 0) (b := u) u.2.1 (by rw [Lib.N4_3Rep.Phi_zero p hL, e]) (t := w)
      ⟨w.2.1, by
        show (w : ℝ) ≤ u
        rw [hw, hu, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith⟩
    rw [p0, hp, hw, time] at h2
    have h3 : a.η v = 0 := OnePoint.coe_injective h2
    have h4 : 0 < (a.η v).im := hv'.1
    rw [h3] at h4; simp at h4
  refine ⟨(Lib.N4_3Rep.Phi p u : ℝ), ⟨lt_of_le_of_ne (Lib.N4_3Rep.Phi p u).2.1 fun e => n0 (Subtype.ext e.symm),
    lt_of_le_of_ne (Lib.N4_3Rep.Phi p u).2.2 fun e => n1 (Subtype.ext e)⟩, ?_⟩
  unfold Curve.run
  rw [dite_eq_left (Lib.N4_3Rep.Phi p u).2]; exact h1

/-- The tips after time zero are off the origin. -/
theorem ae_off {K : ℝ} (hK : 0 < K) : ∀ᵐ c ∂adjLaw K 0 0, ∀ a, Zip.Drives a c → ∀ t : ℝ≥0, 0 < t → a.η t ≠ 0 := by
  rw [Lib.N14_2.zero_pair hK]
  filter_upwards [Lib.N36_3.chordal_bare_origin hK] with c hc a ha t ht h0
  exact hc.2 (open_of_tip ha ht h0)

end MoT.N30
