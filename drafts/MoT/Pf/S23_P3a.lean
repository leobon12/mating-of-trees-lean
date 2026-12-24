/- Curve facts for the Borel test: the winding and trace of a reversed curve, the reversal of a
join, and the invariance of a raw path under an increasing change of its parameter. -/
import IGBlueprint.Lib.N17_2Rev
import IGBlueprint.Lib.WindSwap
import IGBlueprint.Lib.N8_2ArcTwist
import IGBlueprint.Lib.N31_6
import IGBlueprint.Lib.N7_3FinJoin
import IGBlueprint.Lib.CurvePartClock

set_option autoImplicit false

namespace MoT.Pf.S23_P3a

open IGBlueprint IGBlueprint.Lib Set
open scoped unitInterval

/-- The finite points on a closed curve together with those it winds around. -/
def inside (J : Curve) : Set ℂ := J.finiteTrace ∪ {w | ∃ n : ℤ, n ≠ 0 ∧ J.winds w n}

theorem ofRaw_rep' (a : Curve) : Curve.ofRaw a.rep = a := N1_2.ofRaw_rep (N4_3Rep.hasRep a)

theorem conc_rev (p q : RawCurve) (h : p 1 = q 0) :
    N1_1J.conc (N17_2Rev.revRaw q, N17_2Rev.revRaw p) =
      N17_2Rev.revRaw (N1_1J.conc (p, q)) := by
  have h' : N17_2Rev.revRaw q 1 = N17_2Rev.revRaw p 0 := by
    simp only [N17_2Rev.revRaw_apply, unitInterval.symm_one, unitInterval.symm_zero]
    exact h.symm
  unfold N1_1J.conc
  rw [dite_eq_left h', dite_eq_left h]
  ext u
  show N1_1J.concF _ _ u = N1_1J.concF p q (σ u)
  unfold N1_1J.concF
  have hs : ((σ u : I) : ℝ) = 1 - (u : ℝ) := rfl
  have hu := u.2
  have key : ∀ x y : ℝ, x ∈ Icc (0 : ℝ) 1 → y = 1 - x →
      σ (projIcc 0 1 zero_le_one x) = projIcc 0 1 zero_le_one y := by
    intro x y hx hy
    have hy' : y ∈ Icc (0 : ℝ) 1 := by
      rw [hy]; exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
    rw [projIcc_of_mem _ hx, projIcc_of_mem _ hy']
    exact Subtype.ext hy.symm
  rcases lt_trichotomy (u : ℝ) (1 / 2) with hlt | heq | hgt
  · rw [ite_eq_left (le_of_lt hlt), ite_eq_right (by rw [hs]; linarith), N17_2Rev.revRaw_apply,
      key (2 * (u : ℝ)) (2 * ((σ u : I) : ℝ) - 1) ⟨by linarith [hu.1], by linarith⟩
        (by rw [hs]; ring)]
  · rw [ite_eq_left heq.le, ite_eq_left (by rw [hs]; linarith), N17_2Rev.revRaw_apply,
      show (2 : ℝ) * (u : ℝ) = 1 by linarith,
      show (2 : ℝ) * ((σ u : I) : ℝ) = 1 by rw [hs]; linarith,
      N1_1J.proj_one, unitInterval.symm_one]
    exact h.symm
  · rw [ite_eq_right (not_le.2 hgt), ite_eq_left (by rw [hs]; linarith), N17_2Rev.revRaw_apply,
      key (2 * (u : ℝ) - 1) (2 * ((σ u : I) : ℝ)) ⟨by linarith, by linarith [hu.2]⟩
        (by rw [hs]; ring)]

theorem rev_join {a b : Curve} (hab : a.finish = b.start) :
    (a.join b).rev = b.rev.join a.rev := by
  have h : a.rep 1 = b.rep 0 := by
    have e1 : a.finish = a.rep 1 := N1_2.run_eq_rep a 1
    have e2 : b.start = b.rep 0 := N1_2.run_eq_rep b 0
    rw [← e1, ← e2]; exact hab
  have h' : N17_2Rev.revRaw b.rep 1 = N17_2Rev.revRaw a.rep 0 := by
    simp only [N17_2Rev.revRaw_apply, unitInterval.symm_one, unitInterval.symm_zero]
    exact h.symm
  have e : a.join b = Curve.ofRaw (N1_1J.conc (a.rep, b.rep)) := by
    rw [← N8_2Arc.join_ofRaw _ _ h, ofRaw_rep', ofRaw_rep']
  rw [e, N17_2Rev.rev_ofRaw, ← conc_rev _ _ h, ← N8_2Arc.join_ofRaw _ _ h',
    ← N17_2Rev.rev_eq, ← N17_2Rev.rev_eq]

theorem rev_rev (a : Curve) : a.rev.rev = a := by
  rw [N17_2Rev.rev_eq a, N17_2Rev.rev_ofRaw]
  have : N17_2Rev.revRaw (N17_2Rev.revRaw a.rep) = a.rep := by
    ext u
    simp [N17_2Rev.revRaw_apply]
  rw [this]
  exact ofRaw_rep' a

theorem trace_rev (c : Curve) : c.rev.trace = c.trace := by
  have hc : c.trace = range c.rep := by
    conv_lhs => rw [← ofRaw_rep' c]
    exact N19_2.trace_ofRaw _
  rw [N17_2Rev.rev_eq, N19_2.trace_ofRaw, hc]
  ext p
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨σ u, rfl⟩
  · rintro ⟨u, rfl⟩
    exact ⟨σ u, by rw [N17_2Rev.revRaw_apply, unitInterval.symm_symm]⟩

theorem winds_rev {c : Curve} {w : ℂ} {n : ℤ} (h : c.winds w n) : c.rev.winds w (-n) := by
  rw [WindSwap.winds_iff] at h ⊢
  have h1 : WindSwap.RW (N17_2Rev.revRaw c.rep) w (-n) := by
    obtain ⟨h01, hp, a, ha, harg, hd⟩ := h
    refine ⟨?_, fun u => hp _, fun u => a (σ u), ha.comp unitInterval.continuous_symm,
      fun u => harg _, ?_⟩
    · simp only [N17_2Rev.revRaw_apply, unitInterval.symm_one, unitInterval.symm_zero]
      exact h01.symm
    · simp only [unitInterval.symm_one, unitInterval.symm_zero]
      push_cast
      linear_combination -hd
  have h2 := N17_2Rev.matchCost_rep_ofRaw (N17_2Rev.revRaw c.rep)
  rw [N17_2Rev.rev_eq]
  exact WindSwap.rw_of_matchCost (by rw [matchCost_comm]; exact h2) h1

theorem inside_rev_sub (c : Curve) : inside c ⊆ inside c.rev := by
  rintro w (hw | ⟨n, hn, hw⟩)
  · left
    show pt w ∈ c.rev.trace
    rw [trace_rev]; exact hw
  · exact Or.inr ⟨-n, neg_ne_zero.2 hn, winds_rev hw⟩

theorem inside_rev (c : Curve) : inside c.rev = inside c := by
  refine Subset.antisymm ?_ (inside_rev_sub c)
  have := inside_rev_sub c.rev
  rwa [rev_rev] at this

theorem inside_swap_sub {a b : Curve} (hab : a.finish = b.start) (hba : b.finish = a.start) :
    inside (a.join b) ⊆ inside (b.join a) := by
  rintro w (hw | ⟨n, hn, hw⟩)
  · left
    have hw' : pt w ∈ (a.join b).trace := hw
    show pt w ∈ (b.join a).trace
    rw [N7_3Fin.trace_join hab] at hw'
    rw [N7_3Fin.trace_join hba]
    exact hw'.symm
  · exact Or.inr ⟨n, hn, WindSwap.winds_join_swap hab hba hw⟩

theorem inside_swap {a b : Curve} (hab : a.finish = b.start) (hba : b.finish = a.start) :
    inside (a.join b) = inside (b.join a) :=
  Subset.antisymm (inside_swap_sub hab hba) (inside_swap_sub hba hab)

/-- An increasing change of the parameter does not change the curve a raw path represents. -/
theorem ofRaw_of_orderIso {p q : RawCurve} (φ : I ≃o I) (h : ∀ u, q (φ u) = p u) :
    Curve.ofRaw p = Curve.ofRaw q := by
  have e : p = q.comp ⟨φ, φ.continuous⟩ := by
    ext u
    exact (h u).symm
  rw [e]
  exact Quot.sound (N5_2.matchCost_comp_zero q φ.continuous φ.monotone
    (N1_2.orderIso_zero φ) (N1_2.orderIso_one φ))

end MoT.Pf.S23_P3a
