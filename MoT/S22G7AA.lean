import IGBlueprint.Lib.N76_1FinTransport
import LQGMetric.Papers.CONF.S3D112M2
import LQGMetric.Papers.CONF.S3D127A1
import MoT.S04L4B
import MoT.S22BR

/-!
# 22.G7a, part A: the law tilted by `e^{-q T_y}` (consequences of 22.G5)

`Cl v d` is the law of `R^{v,d}`. `Hi t M`: the path leaves `[-M, M]` up to the time `t`. Under the tilt by `wt q y = e^{-q T_y}` the path after `T_y`, less `y`,
has the law `Cl 2 d` (`tilt_post`), and up to `t` the path stays bounded, with `T_y ≥ t`, as a path of law `Cl 2 d'` (`tilt_pre`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.S22G7A

open S04L4

/-- The path leaves `[-M, M]` up to the time `t`. -/
def Hi (t : ℝ≥0) (M : ℝ) : Set HalfPath := {r | ∃ u, u ≤ t ∧ M < |r u|}

theorem measurableSet_Hi (t : ℝ≥0) (M : ℝ) : MeasurableSet (Hi t M) := by
  have e : Hi t M = ⋃ u, ⋃ _ : u ≤ t, {r : HalfPath | M < |r u|} := by ext r; simp [Hi]
  rw [e]
  refine (isOpen_iUnion fun u => isOpen_iUnion fun _ => ?_).measurableSet
  exact isOpen_lt continuous_const (continuous_eval_const u).abs

theorem Hi_anti (t : ℝ≥0) : Antitone (Hi t) := fun _ _ h _ ⟨u, hu, hr⟩ => ⟨u, hu, h.trans_lt hr⟩

/-- A path is bounded on `[0,t]`. -/
theorem small_Hi (μ : Measure HalfPath) [IsProbabilityMeasure μ] (t : ℝ≥0) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ M₀ : ℝ, ∀ M, M₀ ≤ M → μ (Hi t M) ≤ ε := by
  have h := tendsto_measure_iInter_atTop (μ := μ) (s := fun n : ℕ => Hi t n) (fun n => (measurableSet_Hi t n).nullMeasurableSet)
    (fun a b hab => Hi_anti t (Nat.cast_le.2 hab)) ⟨0, measure_ne_top _ _⟩
  have e : ⋂ n : ℕ, Hi t n = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun r hr => ?_
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn r.continuous.continuousOn
    obtain ⟨n, hn⟩ := exists_nat_ge C
    obtain ⟨u, hu, h1⟩ := mem_iInter.1 hr n
    exact absurd (hC u ⟨zero_le, hu⟩) (not_le.2 (hn.trans_lt h1))
  rw [e, measure_empty] at h
  obtain ⟨n, hn⟩ := (h.eventually (ge_mem_nhds hε)).exists
  exact ⟨n, fun M hM => (measure_mono (Hi_anti t hM)).trans hn⟩

/-- The weight `e^{-q T_y}`. -/
def wt (q y : ℝ) (r : HalfPath) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-q * Lev.lastVisit r y))

theorem measurable_wt (q y : ℝ) : Measurable (wt q y) :=
  ((measurable_coe_nnreal_real.comp (S04L2.measurable_lastVisit y)).const_mul (-q)).exp.ennreal_ofReal

/-- Its mean. -/
def Zt (d q y : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-((√(d ^ 2 + 4 * q) - d) / 2 * y)))

variable {d q y : ℝ}

theorem tilt (hd : 0 ≤ d) (hq : 0 < q) (hy : 0 < y) {F : ℝ≥0 × HalfPath → ℝ≥0∞} {G : HalfPath → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G) :
    ∫⁻ x, wt q y x * (F (Lev.lastVisit x y, S04L2.stopT (Lev.lastVisit x y, x)) * G (S04L2.fwdT y (Lev.lastVisit x y, x))) ∂Cl 2 d =
      Zt d q y * ((∫⁻ x, F (Lev.lastVisit x y, S04L2.stopT (Lev.lastVisit x y, x)) ∂Cl 2 (√(d ^ 2 + 4 * q))) * ∫⁻ x, G x ∂Cl 2 d) := by
  have e1 : ∀ x : HalfPath, S04L2.stopT (Lev.lastVisit x y, x) = Lev.toC fun u => x (min u (Lev.lastVisit x y)) := fun x => by
    ext u; exact (S04L2.toC_apply (f := fun u => x (min u (Lev.lastVisit x y))) (by fun_prop) u).symm
  have e2 : ∀ x : HalfPath, S04L2.fwdT y (Lev.lastVisit x y, x) = Lev.toC fun u => x (Lev.lastVisit x y + u) - y := fun x => by
    ext u; exact (S04L2.toC_apply (f := fun u => x (Lev.lastVisit x y + u) - y) (by fun_prop) u).symm
  simp only [e1, e2]
  exact (MoT.S22BR.n22_G5 hd hq hy).2 F G hF hG

theorem tilt_one (hd : 0 ≤ d) (hq : 0 < q) (hy : 0 < y) : ∫⁻ x, wt q y x ∂Cl 2 d = Zt d q y := by
  simpa using tilt hd hq hy (F := fun _ => 1) (G := fun _ => 1) measurable_const measurable_const

theorem tilt_post (hd : 0 ≤ d) (hq : 0 < q) (hy : 0 < y) {G : HalfPath → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x, wt q y x * G (S04L2.fwdT y (Lev.lastVisit x y, x)) ∂Cl 2 d = Zt d q y * ∫⁻ x, G x ∂Cl 2 d := by
  simpa using tilt hd hq hy (F := fun _ => 1) (G := G) measurable_const hG

/-- Under the tilt the last visit is late and the path is bounded near zero. -/
theorem tilt_pre (hd : 0 ≤ d) (hq : 0 < q) (hy : 0 < y) (t : ℝ≥0) {M : ℝ} (hM : M < y) :
    ∫⁻ x, wt q y x * {x : HalfPath | Lev.lastVisit x y < t ∨ x ∈ Hi t M}.indicator 1 x ∂Cl 2 d ≤ Zt d q y * Cl 2 (√(d ^ 2 + 4 * q)) (Hi t M) := by
  set S : Set (ℝ≥0 × HalfPath) := {p | p.1 < t ∨ p.2 ∈ Hi t M} with hS
  have mS : MeasurableSet S := (measurableSet_lt measurable_fst measurable_const).union (measurable_snd (measurableSet_Hi t M))
  have h := tilt hd hq hy (F := S.indicator 1) (G := fun _ => 1) (measurable_one.indicator mS) measurable_const
  simp only [mul_one, lintegral_const, measure_univ] at h
  refine (lintegral_mono fun x => ?_).trans (h.le.trans ?_)
  · refine mul_le_mul_right ?_ _
    by_cases hx' : x ∈ {x : HalfPath | Lev.lastVisit x y < t ∨ x ∈ Hi t M}
    swap
    · rw [indicator_of_notMem hx']; exact zero_le
    have hin : (Lev.lastVisit x y, S04L2.stopT (Lev.lastVisit x y, x)) ∈ S := by
      rcases lt_or_ge (Lev.lastVisit x y) t with h1 | h1
      · exact Or.inl h1
      · rcases hx' with h2 | ⟨u, hu, h2⟩
        · exact absurd h2 (not_lt.2 h1)
        · refine Or.inr ⟨u, hu, ?_⟩
          show M < |x (min u (Lev.lastVisit x y))|
          rwa [min_eq_left (hu.trans h1)]
    rw [indicator_of_mem hin, indicator_of_mem hx']; exact le_rfl
  · refine mul_le_mul_right ?_ _
    rw [← lintegral_indicator_one (measurableSet_Hi t M)]
    refine lintegral_mono_ae ?_
    filter_upwards [(S04L2.last_passage two_pos (Real.sqrt_nonneg (d ^ 2 + 4 * q)) hy).1] with x hx
    have hL : x (Lev.lastVisit x y) = y := (isClosed_eq x.continuous continuous_const).csSup_mem hx.1 hx.2
    by_cases hin : (Lev.lastVisit x y, S04L2.stopT (Lev.lastVisit x y, x)) ∈ S
    · have : x ∈ Hi t M := by
        rcases hin with h1 | ⟨u, hu, h2⟩
        · exact ⟨_, (show Lev.lastVisit x y < t from h1).le, by rw [hL]; exact hM.trans_le (le_abs_self y)⟩
        · exact ⟨min u (Lev.lastVisit x y), (min_le_left _ _).trans hu, h2⟩
      rw [indicator_of_mem hin, indicator_of_mem this]; exact le_rfl
    · rw [indicator_of_notMem hin]; exact zero_le

end MoT.S22G7A
