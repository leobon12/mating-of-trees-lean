import MoT.Pf.S02_C5
import InteractingSLE.Stochastic.BrownianSupport

/-!
# 25.3, the example: the path

No curve here, only the pair of lengths, a planar Brownian motion `Z = (L, R)` with positive correlation.

* `exists_tube`: with positive probability `Z` stays near a given continuous path (support theorem, two independent coordinates).
* `tube_anc`: near the path `(fL, fR)` each ancestor of a time in `(3, 4]` has both coordinates above an earlier value.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace MoT.Num.N25_3

open MoT.Lev MoT.Pf.S02_C0 MoT.Pf.S02_C4 MoT.Pf.S02_C5

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ}

/-! ## The tube -/

theorem exists_tube (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) {f g : ℝ≥0 → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hf0 : f 0 = 0) (hg0 : g 0 = 0) (T : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ E, MeasurableSet E ∧ 0 < P E ∧ ∀ᵐ ω ∂P, ω ∈ E → ∀ t ≤ T, |(Z t ω).1 - f t| ≤ δ ∧ |(Z t ω).2 - g t| ≤ δ := by
  obtain ⟨Z', hm, hc, -, hae⟩ := exists_cont_version hZ
  have h' := isPlanarBM_congr hZ hae
  have hs : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  set κ : ℝ := σ * √(1 - ρ ^ 2) with hκ
  have hκ0 : 0 < κ := mul_pos hσ (Real.sqrt_pos.2 hs)
  have hκ2 : κ ^ 2 = σ ^ 2 * (1 - ρ ^ 2) := by rw [hκ, mul_pow, Real.sq_sqrt hs.le]
  -- two independent Brownian motions
  let X : ℝ≥0 → Ω → ℝ := fun t ω => σ⁻¹ * cr false (Z' t ω)
  let Y : ℝ≥0 → Ω → ℝ := fun t ω => κ⁻¹ * (cr true (Z' t ω) - ρ * cr false (Z' t ω))
  have hcm : ∀ b, Measurable (cr b) := fun b => (cr b).continuous.measurable
  have hXm : ∀ t, Measurable (X t) := fun t => ((hcm _).comp (hm t)).const_mul _
  have hYm : ∀ t, Measurable (Y t) := fun t => (((hcm _).comp (hm t)).sub (((hcm _).comp (hm t)).const_mul _)).const_mul _
  have hL : ∀ (b : Bool) (t : ℝ≥0), MemLp (fun ω => cr b (Z' t ω)) 2 P := fun b t => memLp_cr h'.gauss b t
  have hD : ∀ t : ℝ≥0, MemLp (fun ω => cr true (Z' t ω) - ρ * cr false (Z' t ω)) 2 P := fun t => (hL _ t).sub ((hL _ t).const_mul ρ)
  have hcov : ∀ s t, cov[X s, Y t; P] = 0 := by
    intro s t
    show cov[fun ω => σ⁻¹ * cr false (Z' s ω), fun ω => κ⁻¹ * (cr true (Z' t ω) - ρ * cr false (Z' t ω)); P] = 0
    rw [covariance_const_mul_left, covariance_const_mul_right, covariance_fun_sub_right (hL _ s) (hL _ t) ((hL _ t).const_mul ρ),
      covariance_const_mul_right, cov_cr h', cov_cr h']
    simp only [kc]
    simp
    exact Or.inr (Or.inr (by ring))
  have hYc : ∀ s t : ℝ≥0, s ≤ t → cov[Y s, Y t; P] = s := by
    intro s t hst
    show cov[fun ω => κ⁻¹ * (cr true (Z' s ω) - ρ * cr false (Z' s ω)), fun ω => κ⁻¹ * (cr true (Z' t ω) - ρ * cr false (Z' t ω)); P] = s
    rw [covariance_const_mul_left, covariance_const_mul_right, covariance_fun_sub_right (hD s) (hL _ t) ((hL _ t).const_mul ρ),
      covariance_const_mul_right, covariance_fun_sub_left (hL _ s) ((hL _ s).const_mul ρ) (hL _ t),
      covariance_fun_sub_left (hL _ s) ((hL _ s).const_mul ρ) (hL _ t), covariance_const_mul_left, covariance_const_mul_left,
      cov_cr h', cov_cr h', cov_cr h', cov_cr h', min_eq_left (NNReal.coe_le_coe.2 hst)]
    simp only [kc]
    have := hκ0.ne'
    field_simp
    rw [hκ2]
    simp
    ring
  let S : ℝ≥0 ⊕ ℝ≥0 → Ω → ℝ := Sum.elim X Y
  have hS : IsGaussianProcess S P := h'.gauss.of_isGaussianProcess fun i => match i with
    | .inl t => ⟨{t}, σ⁻¹ • (cr false).comp (ContinuousLinearMap.proj (R := ℝ) ⟨t, by simp⟩), fun ω => rfl⟩
    | .inr t => ⟨{t}, κ⁻¹ • ((cr true).comp (ContinuousLinearMap.proj (R := ℝ) ⟨t, by simp⟩) -
        ρ • (cr false).comp (ContinuousLinearMap.proj (R := ℝ) ⟨t, by simp⟩)), fun ω => rfl⟩
  have hYg : IsGaussianProcess Y P := h'.gauss.of_isGaussianProcess fun t =>
    ⟨{t}, κ⁻¹ • ((cr true).comp (ContinuousLinearMap.proj (R := ℝ) ⟨t, by simp⟩) -
        ρ • (cr false).comp (ContinuousLinearMap.proj (R := ℝ) ⟨t, by simp⟩)), fun ω => rfl⟩
  have hXB : IsBrownianReal X P :=
    { toIsPreBrownianReal := isPreBrownianReal_coord hσ h' false
      cont := ae_of_all _ fun ω => continuous_const.mul ((cr false).continuous.comp (hc ω)) }
  have hYB : IsBrownianReal Y P :=
    { toIsPreBrownianReal := hYg.isPreBrownianReal_of_covariance (fun t => by
        show ∫ ω, κ⁻¹ * (cr true (Z' t ω) - ρ * cr false (Z' t ω)) ∂P = 0
        rw [integral_const_mul, integral_sub ((hL _ t).integrable one_le_two) (((hL _ t).const_mul ρ).integrable one_le_two),
          integral_const_mul, mean_cr h', mean_cr h']; ring) hYc
      cont := ae_of_all _ fun ω => continuous_const.mul
        (((cr true).continuous.comp (hc ω)).sub (continuous_const.mul ((cr false).continuous.comp (hc ω)))) }
  have hind : IndepFun (fun ω s => X s ω) (fun ω t => Y t ω) P :=
    hS.indepFun_of_covariance_eq_zero (fun s => (hXm s).aemeasurable) (fun s => (hYm s).aemeasurable) hcov
  -- the two tubes
  set ε : ℝ := δ / (κ + σ) with hε
  have hε0 : 0 < ε := by positivity
  let A : (ℝ≥0 → ℝ) → Set (ℝ≥0 → ℝ) := fun k => {x | ∀ q : ℚ≥0, (q : ℝ≥0) ≤ T + 1 → |x q - k q| < ε}
  have hA : ∀ k, MeasurableSet (A k) := fun k => by
    have : A k = ⋂ q : ℚ≥0, {x | (q : ℝ≥0) ≤ T + 1 → |x q - k q| < ε} := by ext; simp [A]
    rw [this]
    refine .iInter fun q => ?_
    by_cases hq : (q : ℝ≥0) ≤ T + 1
    · simp only [hq, true_imp_iff]
      exact measurableSet_lt (((measurable_pi_apply _).sub_const _).abs) measurable_const
    · simp [hq]
  let k₁ : ℝ≥0 → ℝ := fun t => σ⁻¹ * g t
  let k₂ : ℝ≥0 → ℝ := fun t => κ⁻¹ * (f t - ρ * g t)
  have p1 := InteractingSLE.BrownianSupport.measure_ratTube_pos hXB hXm (f := k₁) (by fun_prop) (by simp [k₁, hg0]) (T + 1) hε0
  have p2 := InteractingSLE.BrownianSupport.measure_ratTube_pos hYB hYm (f := k₂) (by fun_prop) (by simp [k₂, hg0, hf0]) (T + 1) hε0
  refine ⟨(fun ω s => X s ω) ⁻¹' A k₁ ∩ (fun ω s => Y s ω) ⁻¹' A k₂,
    ((Measurable.of_eval hXm) (hA _)).inter ((Measurable.of_eval hYm) (hA _)), ?_, ?_⟩
  · rw [hind.measure_inter_preimage_eq_mul _ _ (hA _) (hA _)]
    exact ENNReal.mul_pos p1.ne' p2.ne'
  -- all times
  have ext : ∀ {x k : ℝ≥0 → ℝ}, Continuous x → Continuous k → x ∈ A k → ∀ t ≤ T, |x t - k t| ≤ ε := by
    intro x k hx hk h t ht
    by_contra hcon
    have ho : IsOpen ({t | ε < |x t - k t|} ∩ Iio (T + 1)) := (isOpen_lt continuous_const (hx.sub hk).abs).inter isOpen_Iio
    obtain ⟨b, hb, hsub⟩ := exists_Ico_subset_of_mem_nhds (ho.mem_nhds ⟨not_le.1 hcon, ht.trans_lt (lt_add_one T)⟩) ⟨t + 1, lt_add_one t⟩
    obtain ⟨q', q1, q2⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 hb)
    let q : ℚ≥0 := ⟨q', by exact_mod_cast t.2.trans q1.le⟩
    have hq : ((q : ℝ≥0) : ℝ) = q' := rfl
    obtain ⟨h1, h2⟩ := hsub (show (q : ℝ≥0) ∈ Ico t b from ⟨by rw [← NNReal.coe_le_coe, hq]; exact q1.le, by rw [← NNReal.coe_lt_coe, hq]; exact q2⟩)
    exact absurd (h q (le_of_lt h2)) (not_lt.2 (le_of_lt h1))
  filter_upwards [hae] with ω hω hE t ht
  have e1 := ext (x := fun s => X s ω)
    (continuous_const.mul ((cr false).continuous.comp (hc ω))) (by fun_prop) hE.1 t ht
  have e2 := ext (x := fun s => Y s ω) (continuous_const.mul
        (((cr true).continuous.comp (hc ω)).sub (continuous_const.mul ((cr false).continuous.comp (hc ω))))) (by fun_prop) hE.2 t ht
  have hR : (Z t ω).2 - g t = σ * (X t ω - k₁ t) := by
    rw [← hω]; show _ = σ * (σ⁻¹ * (Z' t ω).2 - σ⁻¹ * g t); have := hσ.ne'; field_simp
  have hLL : (Z t ω).1 - f t = κ * (Y t ω - k₂ t) + ρ * (σ * (X t ω - k₁ t)) := by
    rw [← hR, ← hω]; show _ = κ * (κ⁻¹ * ((Z' t ω).1 - ρ * (Z' t ω).2) - κ⁻¹ * (f t - ρ * g t)) + _; have := hκ0.ne'; field_simp; ring
  have hsum : κ * ε + σ * ε = δ := by rw [hε]; field_simp
  have a1 : |σ * (X t ω - k₁ t)| ≤ σ * ε := by rw [abs_mul, abs_of_pos hσ]; exact mul_le_mul_of_nonneg_left e1 hσ.le
  have a2 : |κ * (Y t ω - k₂ t)| ≤ κ * ε := by rw [abs_mul, abs_of_pos hκ0]; exact mul_le_mul_of_nonneg_left e2 hκ0.le
  have a3 : |ρ * (σ * (X t ω - k₁ t))| ≤ σ * ε := by
    rw [abs_mul, abs_of_pos hρ.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hρ.2.le).trans a1
  refine ⟨?_, ?_⟩
  · rw [hLL]; exact (abs_add_le _ _).trans (by linarith)
  · rw [hR]; exact a1.trans (by nlinarith [mul_pos hκ0 hε0])

/-! ## The target path -/

/-- `L`: from `0` to `-3` at time 1, `10` at time 2, `0` at time 3, `10` at time 4. -/
def fL (t : ℝ≥0) : ℝ := -15 + 7 / 2 * t + 8 * |(t : ℝ) - 1| - 23 / 2 * |(t : ℝ) - 2| + 10 * |(t : ℝ) - 3|

/-- `R`: from `0` to `10` at time 1, `-3` at time 2, `0` at time 3, `10` at time 4. -/
def fR (t : ℝ≥0) : ℝ := -15 + 10 * t - 23 / 2 * |(t : ℝ) - 1| + 8 * |(t : ℝ) - 2| + 7 / 2 * |(t : ℝ) - 3|

theorem fL_cont : Continuous fL := by unfold fL; fun_prop
theorem fR_cont : Continuous fR := by unfold fR; fun_prop
theorem fL_zero : fL 0 = 0 := by simp only [fL]; norm_num
theorem fR_zero : fR 0 = 0 := by simp only [fR]; norm_num

theorem f_one {t : ℝ≥0} (h : (t : ℝ) ≤ 1) : fL t = -3 * t ∧ fR t = 10 * t := by
  simp only [fL, fR, abs_of_nonpos (show (t : ℝ) - 1 ≤ 0 by linarith), abs_of_nonpos (show (t : ℝ) - 2 ≤ 0 by linarith),
    abs_of_nonpos (show (t : ℝ) - 3 ≤ 0 by linarith)]
  constructor <;> ring

theorem f_two {t : ℝ≥0} (h0 : 1 ≤ (t : ℝ)) (h : (t : ℝ) ≤ 2) : fL t = -3 + 13 * (t - 1) ∧ fR t = 10 - 13 * (t - 1) := by
  simp only [fL, fR, abs_of_nonneg (show 0 ≤ (t : ℝ) - 1 by linarith), abs_of_nonpos (show (t : ℝ) - 2 ≤ 0 by linarith),
    abs_of_nonpos (show (t : ℝ) - 3 ≤ 0 by linarith)]
  constructor <;> ring

theorem f_three {t : ℝ≥0} (h0 : 2 ≤ (t : ℝ)) (h : (t : ℝ) ≤ 3) : fL t = 10 * (3 - t) ∧ fR t = -3 * (3 - t) := by
  simp only [fL, fR, abs_of_nonneg (show 0 ≤ (t : ℝ) - 1 by linarith), abs_of_nonneg (show 0 ≤ (t : ℝ) - 2 by linarith),
    abs_of_nonpos (show (t : ℝ) - 3 ≤ 0 by linarith)]
  constructor <;> ring

theorem f_four {t : ℝ≥0} (h0 : 3 ≤ (t : ℝ)) : fL t = 10 * (t - 3) ∧ fR t = 10 * (t - 3) := by
  simp only [fL, fR, abs_of_nonneg (show 0 ≤ (t : ℝ) - 1 by linarith), abs_of_nonneg (show 0 ≤ (t : ℝ) - 2 by linarith),
    abs_of_nonneg (show 0 ≤ (t : ℝ) - 3 by linarith)]
  constructor <;> ring

/-- In the tube, an ancestor of a time in `(3, 4]` has in each coordinate a value above an earlier one. -/
theorem tube_anc {z : ℝ≥0 → ℝ × ℝ} (H : ∀ t ≤ 4, |(z t).1 - fL t| ≤ 1 / 10 ∧ |(z t).2 - fR t| ≤ 1 / 10) {a q : ℝ≥0} (hq3 : 3 < q) (hq4 : q ≤ 4)
    (h : IsAnc z a q) : (∃ r < a, (z r).1 < (z a).1) ∧ ∃ r < a, (z r).2 < (z a).2 := by
  have H' : ∀ t : ℝ≥0, t ≤ 4 → ((z t).1 ≤ fL t + 1 / 10 ∧ fL t - 1 / 10 ≤ (z t).1) ∧ (z t).2 ≤ fR t + 1 / 10 ∧ fR t - 1 / 10 ≤ (z t).2 := fun t ht => by
    have h1 := abs_le.1 (H t ht).1
    have h2 := abs_le.1 (H t ht).2
    exact ⟨⟨by linarith [h1.2], by linarith [h1.1]⟩, by linarith [h2.2], by linarith [h2.1]⟩
  have n1 : ((1 : ℝ≥0) : ℝ) = 1 := rfl
  have n2 : ((2 : ℝ≥0) : ℝ) = 2 := rfl
  have n3 : ((3 : ℝ≥0) : ℝ) = 3 := rfl
  have h1 := H' 1 (by rw [← NNReal.coe_le_coe]; norm_num)
  have h2 := H' 2 (by rw [← NNReal.coe_le_coe]; norm_num)
  have h3 := H' 3 (by rw [← NNReal.coe_le_coe]; norm_num)
  rw [(f_one n1.le).1, (f_one n1.le).2, n1] at h1
  rw [(f_three n2.ge (by rw [n2]; norm_num)).1, (f_three n2.ge (by rw [n2]; norm_num)).2, n2] at h2
  rw [(f_four n3.ge).1, (f_four n3.ge).2, n3] at h3
  have ha := H' a (h.1.le.trans hq4)
  have ha0 : (0 : ℝ) ≤ a := a.2
  have k3 : (a : ℝ) < 3 → (z a).1 < (z 3).1 := fun hlt => (h.2 3 ⟨NNReal.coe_lt_coe.1 (by rwa [n3]), hq3.le⟩).1
  have k2 : (a : ℝ) < 2 → (z a).2 < (z 2).2 := fun hlt => (h.2 2 ⟨NNReal.coe_lt_coe.1 (by rwa [n2]), le_trans (by rw [← NNReal.coe_le_coe]; norm_num) hq3.le⟩).2
  have ha2 : 2 < (a : ℝ) := by
    by_contra hcon
    have hcon := not_lt.1 hcon
    have l3 := k3 (by linarith)
    rcases le_total (a : ℝ) 1 with c | c
    · have l2 := k2 (by linarith)
      rw [(f_one c).1, (f_one c).2] at ha
      linarith [ha.2.2, h2.2.1]
    · rw [(f_two c hcon).1, (f_two c hcon).2] at ha
      rcases hcon.eq_or_lt with e | e
      · rw [e] at ha; linarith [ha.1.2, h3.1.1]
      · have l2 := k2 e
        linarith [ha.1.2, h3.1.1, ha.2.2, h2.2.1]
  have hv : -1 < (z a).1 ∧ -1 < (z a).2 := by
    rcases le_total (a : ℝ) 3 with c | c
    · rw [(f_three ha2.le c).1, (f_three ha2.le c).2] at ha
      rcases c.eq_or_lt with e | e
      · rw [e] at ha; exact ⟨by linarith [ha.1.2], by linarith [ha.2.2]⟩
      · have l3 := k3 e
        exact ⟨by linarith [ha.1.2], by linarith [ha.1.2, ha.2.2, h3.1.1]⟩
    · rw [(f_four c).1, (f_four c).2] at ha
      exact ⟨by linarith [ha.1.2], by linarith [ha.2.2]⟩
  exact ⟨⟨1, NNReal.coe_lt_coe.1 (by rw [n1]; linarith), by linarith [h1.1.1, hv.1]⟩,
    ⟨2, NNReal.coe_lt_coe.1 (by rwa [n2]), by linarith [h2.2.1, hv.2]⟩⟩

end MoT.Num.N25_3
