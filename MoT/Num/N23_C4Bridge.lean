import MoT.Num.N23_OnePt
import MoT.Num.N23_C4Def

/-! # The bound for pairs of points, carried over to the law of the chord

The two-point bound is stated for the curve driven by a Brownian motion, with the events "the distance to the curve is less than
`e`". `PairStep` is stated for the law of the chord on curves, with "at most `e`". The second is the limit of the first from
slightly larger radii; for `r < 1` the two factors are bounded and nothing is to be proved. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter Topology
open scoped NNReal ENNReal Real
open IGBlueprint QuantumZipper

namespace MoT.N23

/-- In the upper half-plane, for a disc of radius at most the height, `Hits` is a bound for the distance. -/
private lemma hits_half_iff {U : ℝ → ℝ} {z : ℂ} {e : ℝ} (he : e ≤ z.im) :
    Hits {u | 0 < u.im} id U z e ↔ infDist z (trace U '' Ici 0) < e := by
  have hsub : ball z e ⊆ {v : ℂ | 0 < v.im} := fun v hv => by
    have h2 := (Complex.abs_im_le_norm (v - z)).trans_lt (mem_ball_iff_norm.1 hv)
    rw [Complex.sub_im, abs_lt] at h2
    show 0 < v.im
    linarith [h2.1]
  have hne : (trace U '' Ici 0).Nonempty := ⟨_, mem_image_of_mem _ (mem_Ici.2 le_rfl)⟩
  rw [Hits, inter_eq_left.2 hsub, image_id, infDist_lt_iff hne]
  exact ⟨fun ⟨v, h2, h3⟩ => ⟨v, h3, by rwa [dist_comm]⟩, fun ⟨v, h3, h2⟩ => ⟨v, by rwa [mem_ball, dist_comm], h3⟩⟩

private lemma tendsto_radius (r a d : ℝ) :
    Tendsto (fun n : ℕ => if d < Real.exp (-(r - 1 / ((n : ℝ) + 1) + a)) then (1 : ℝ) else 0) atTop
      (𝓝 (if d ≤ Real.exp (-(r + a)) then 1 else 0)) := by
  by_cases h : d ≤ Real.exp (-(r + a))
  · rw [ite_eq_left h]
    refine tendsto_const_nhds.congr fun n => (ite_eq_left (h.trans_lt (Real.exp_lt_exp.2 ?_))).symm
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  · rw [ite_eq_right h]
    have hl : Tendsto (fun n : ℕ => Real.exp (-(r - 1 / ((n : ℝ) + 1) + a))) atTop (𝓝 (Real.exp (-(r - 0 + a)))) :=
      (Real.continuous_exp.tendsto _).comp ((tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat).add_const a).neg
    rw [sub_zero] at hl
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hl.eventually_lt_const (not_le.1 h)] with n hn
    exact (ite_eq_right (not_lt.2 hn.le)).symm

/-- **`PairStep`** from the two-point bound in the upper half-plane. -/
theorem pairStep_of_half {γ : ℝ} (hγ : γ ∈ Ioo 0 2)
    (hdec : ∃ C β : ℝ, 0 < C ∧ 0 < β ∧ β ≤ 1 ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (B : ℝ≥0 → Ω → ℝ), IsBrownianReal B P → ∀ z w : ℂ, 1 ≤ z.im → 1 ≤ w.im → z ≠ w → ∀ r δ : ℝ, 0 ≤ r → 0 < δ → δ ≤ 1 / 10 →
      Integrable (fun ω => hitDiff (γ ^ 2) {u | 0 < u.im} id (drive (γ ^ 2) B ω) z r δ *
        hitDiff (γ ^ 2) {u | 0 < u.im} id (drive (γ ^ 2) B ω) w r δ) P ∧
      |∫ ω, hitDiff (γ ^ 2) {u | 0 < u.im} id (drive (γ ^ 2) B ω) z r δ *
        hitDiff (γ ^ 2) {u | 0 < u.im} id (drive (γ ^ 2) B ω) w r δ ∂P| ≤
          C * Real.exp (-β * r) * max 1 (‖z - w‖ ^ (β - 2))) :
    PairStep γ := by
  have hκ : 0 < γ ^ 2 := pow_pos hγ.1 2
  have hκ4 : γ ^ 2 < 4 := by nlinarith [hγ.1, hγ.2]
  obtain ⟨C, β, hC, hβ, hβ1, H⟩ := hdec
  obtain ⟨Ω, mΩ, P, B, Y, hP, hB, hY, hlaw, htr⟩ := exists_sle_chord hκ
  have hh : 2 - dim γ = 1 - γ ^ 2 / 8 := by unfold dim; ring
  have hh0 : 0 ≤ 1 - γ ^ 2 / 8 := by linarith
  have hh1 : 1 - γ ^ 2 / 8 ≤ 1 := by linarith
  set h : ℝ := 1 - γ ^ 2 / 8 with hhdef
  set M : ℝ := Real.exp 1 * (1 + Real.exp 1) with hM
  refine ⟨max C (M ^ 2 * Real.exp β), β, hβ, fun δ hδ r hr z w hz hw hzw => ?_⟩
  have hδ1 : δ ≤ 1 := by linarith [hδ.2]
  have hmax : (1 : ℝ) ≤ max 1 (‖z - w‖ ^ (β - 2)) := le_max_left _ _
  have hmeas : ∀ u : ℂ, Measurable fun A : Curve => pointStep (dim γ) A δ r u := fun u =>
    (Measurable.ite (measurableSet_infDist_le u (Real.exp_pos _).le) measurable_const measurable_const).sub
      (Measurable.ite (measurableSet_infDist_le u (Real.exp_pos _).le) measurable_const measurable_const)
  have hm2 : Measurable fun A : Curve => pointStep (dim γ) A δ r z * pointStep (dim γ) A δ r w := (hmeas z).mul (hmeas w)
  rw [hlaw, integral_map hY hm2.aestronglyMeasurable]
  have hform : ∀ (A : Curve) (u : ℂ), pointStep (dim γ) A δ r u = Real.exp (h * r) *
      ((if infDist u A.finiteTrace ≤ Real.exp (-(r + 0)) then (1 : ℝ) else 0) -
        Real.exp (δ * h) * if infDist u A.finiteTrace ≤ Real.exp (-(r + δ)) then (1 : ℝ) else 0) := by
    intro A u
    have he : Real.exp (h * (r + δ)) = Real.exp (h * r) * Real.exp (δ * h) := by
      rw [← Real.exp_add]; ring_nf
    unfold pointStep
    rw [hh, add_zero, he]
    split_ifs <;> ring
  have hdiff : ∀ (p q : Prop) [Decidable p] [Decidable q], |(if p then (1 : ℝ) else 0) - Real.exp (δ * h) *
      (if q then (1 : ℝ) else 0)| ≤ 1 + Real.exp (δ * h) := by
    intro p q _ _
    have h1 := Real.exp_pos (δ * h)
    rw [abs_le]
    split_ifs <;> constructor <;> linarith
  rcases lt_or_ge r 1 with hr1 | hr1
  · have hbd : ∀ (A : Curve) (u : ℂ), |pointStep (dim γ) A δ r u| ≤ M := by
      intro A u
      rw [hform, abs_mul, abs_of_pos (Real.exp_pos _), hM]
      refine mul_le_mul (Real.exp_le_exp.2 ?_) ((hdiff _ _).trans (add_le_add le_rfl (Real.exp_le_exp.2 ?_)))
        (abs_nonneg _) (Real.exp_pos _).le
      · exact mul_le_one₀ hh1 hr hr1.le
      · exact mul_le_one₀ hδ1 hh0 hh1
    have h1 : ‖∫ ω, pointStep (dim γ) (Y ω) δ r z * pointStep (dim γ) (Y ω) δ r w ∂P‖ ≤ M ^ 2 := by
      refine (norm_integral_le_of_norm_le_const (C := M ^ 2) (Eventually.of_forall fun ω => ?_)).trans (by simp)
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (hbd (Y ω) z) (hbd (Y ω) w) (abs_nonneg _) ((abs_nonneg _).trans (hbd (Y ω) z))).trans_eq
        (sq M).symm
    refine (Real.le_norm_self _).trans (h1.trans ?_)
    have h2 : (1 : ℝ) ≤ Real.exp β * Real.exp (-β * r) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    calc M ^ 2 ≤ M ^ 2 * (Real.exp β * Real.exp (-β * r)) := le_mul_of_one_le_right (sq_nonneg _) h2
      _ = M ^ 2 * Real.exp β * Real.exp (-β * r) := by ring
      _ ≤ max C (M ^ 2 * Real.exp β) * Real.exp (-β * r) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
      _ ≤ _ := le_mul_of_one_le_right
          (mul_nonneg (hC.le.trans (le_max_left _ _)) (Real.exp_pos _).le) hmax
  · set s : ℕ → ℝ := fun n => r - 1 / ((n : ℝ) + 1) with hs
    have hsr : ∀ n, s n ≤ r := fun n => by
      have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
      simp only [hs]; linarith
    have hs0 : ∀ n, 0 ≤ s n := fun n => by
      have : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      simp only [hs]; linarith
    have hst : Tendsto s atTop (𝓝 r) := by
      have := (tendsto_const_nhds (x := r)).sub tendsto_one_div_add_atTop_nhds_zero_nat
      rwa [sub_zero] at this
    set F : ℕ → Ω → ℝ := fun n ω => hitDiff (γ ^ 2) {u | 0 < u.im} id (drive (γ ^ 2) B ω) z (s n) δ *
      hitDiff (γ ^ 2) {u | 0 < u.im} id (drive (γ ^ 2) B ω) w (s n) δ with hF
    have hH := fun n => H P B hB z w hz hw hzw (s n) δ (hs0 n) hδ.1 hδ.2.le
    have hhit : ∀ (ω : Ω) (u : ℂ), 1 ≤ u.im → ∀ n, hitDiff (γ ^ 2) {u | 0 < u.im} id (drive (γ ^ 2) B ω) u (s n) δ =
        Real.exp (h * s n) *
          ((if infDist u (sleTrace (γ ^ 2) B ω '' Ici 0) < Real.exp (-(s n + 0)) then (1 : ℝ) else 0) -
            Real.exp (δ * h) *
              if infDist u (sleTrace (γ ^ 2) B ω '' Ici 0) < Real.exp (-(s n + δ)) then (1 : ℝ) else 0) := by
      intro ω u hu n
      have he : ∀ a : ℝ, 0 ≤ a → Real.exp (-(s n + a)) ≤ u.im := fun a ha =>
        (Real.exp_le_one_iff.2 (by linarith [hs0 n])).trans hu
      have h1 : Real.exp (-(s n)) ≤ u.im := by simpa using he 0 le_rfl
      have h2 := he δ hδ.1.le
      rw [add_zero]
      unfold hitDiff
      rw [← hhdef]
      simp only [Set.indicator_apply, mem_setOf_eq, Pi.one_apply, hits_half_iff h1, hits_half_iff h2]
      rfl
    have hbdF : ∀ n ω, ‖F n ω‖ ≤ (Real.exp (h * r) * (1 + Real.exp (δ * h))) ^ 2 := by
      intro n ω
      have hb : ∀ u : ℂ, 1 ≤ u.im → |hitDiff (γ ^ 2) {u | 0 < u.im} id (drive (γ ^ 2) B ω) u (s n) δ| ≤
          Real.exp (h * r) * (1 + Real.exp (δ * h)) := by
        intro u hu
        rw [hhit ω u hu n, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hsr n) hh0)) (hdiff _ _) (abs_nonneg _)
          (Real.exp_pos _).le
      rw [Real.norm_eq_abs, hF, abs_mul]
      exact (mul_le_mul (hb z hz) (hb w hw) (abs_nonneg _) ((abs_nonneg _).trans (hb z hz))).trans_eq (sq _).symm
    have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => F n ω) atTop
        (𝓝 (pointStep (dim γ) (Y ω) δ r z * pointStep (dim γ) (Y ω) δ r w)) := by
      filter_upwards [htr] with ω hω
      have hb : ∀ u : ℂ, 1 ≤ u.im → Tendsto
          (fun n => hitDiff (γ ^ 2) {u | 0 < u.im} id (drive (γ ^ 2) B ω) u (s n) δ) atTop
          (𝓝 (pointStep (dim γ) (Y ω) δ r u)) := by
        intro u hu
        rw [hform, hω]
        refine Tendsto.congr (fun n => (hhit ω u hu n).symm) ?_
        refine Tendsto.mul ((Real.continuous_exp.tendsto _).comp (hst.const_mul h)) ?_
        exact (tendsto_radius r 0 _).sub ((tendsto_radius r δ _).const_mul _)
      exact (hb z hz).mul (hb w hw)
    have hint : Tendsto (fun n => ∫ ω, F n ω ∂P) atTop
        (𝓝 (∫ ω, pointStep (dim γ) (Y ω) δ r z * pointStep (dim γ) (Y ω) δ r w ∂P)) :=
      tendsto_integral_of_dominated_convergence _ (fun n => (hH n).1.aestronglyMeasurable) (integrable_const _)
        (fun n => Eventually.of_forall (hbdF n)) hlim
    have hR : Tendsto (fun n => C * Real.exp (-β * s n) * max 1 (‖z - w‖ ^ (β - 2))) atTop
        (𝓝 (C * Real.exp (-β * r) * max 1 (‖z - w‖ ^ (β - 2)))) :=
      (((Real.continuous_exp.tendsto _).comp (hst.const_mul (-β))).const_mul C).mul_const _
    have hle := le_of_tendsto_of_tendsto' hint.abs hR fun n => (hH n).2
    refine (le_abs_self _).trans (hle.trans ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
      (le_trans zero_le_one hmax)

end MoT.N23
