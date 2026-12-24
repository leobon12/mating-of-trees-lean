import MoT.S27F4H

/-!
# 27.F4: almost every stable path is good

* `S27F4.ae_isGoodPath` = `S27F4.ae_isGoodPath`;
* `S27F4.f4_sup_by_jumps` = `S27F4.f4_sup_by_jumps`.
Also `ae_vertical`: (vertical) for all times.

Used from 27.F2: `S27F2.f2_compensation_path`, `S27F2.f2_strict`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev MoT.Sec27
open scoped NNReal ENNReal

namespace MoT.S27F4

open scoped Real Classical in
/-- **Inside 27.F4**: the running supremum moves only by jumps, for all `t` at once. -/
theorem f4_sup_by_jumps : ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {X : ℝ≥0 → Ω → ℝ} (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P),
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      HasSum (fun r : (jumps (path X ω) ∩ Iic t : Set ℝ≥0) =>
        Max.max (path X ω r - Function.leftLim (runSup (path X ω)) r) 0) (runSup (path X ω) t) := by
  intro Ω mΩ P _ p X hp hX
  exact sup_by_jumps hp hX

universe u

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {X : ℝ≥0 → Ω → ℝ}

/-- **(vertical)** for all times. -/
theorem ae_vertical (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) :
    ∀ᵐ ω ∂P, ∀ t, HasSum (fun r : jumps (path X ω) => height (path X ω) r t) (path X ω t - infOn (path X ω) 0 t) := by
  obtain ⟨Y, hm, hc, h0, hXY⟩ := exists_regular hX
  have hY := posStable_congr hX hXY
  obtain ⟨_, _, _, hj⟩ := Pf.S27_F1.stable_jumps hY hp one_pos
  have h1 : ∀ᵐ ω ∂P, ∀ i : ℕ × ℕ, HasSum (fun r : jumps (path Y ω) => height (path Y ω) r ((i.1 : ℝ≥0) / 2 ^ i.2))
      (path Y ω ((i.1 : ℝ≥0) / 2 ^ i.2) - infOn (path Y ω) 0 ((i.1 : ℝ≥0) / 2 ^ i.2)) := by
    refine ae_all_iff.2 fun i => ?_
    filter_upwards [sup_by_jumps hp (isPosStable_rev hp hY h0 ((i.1 : ℝ≥0) / 2 ^ i.2)), hj] with ω h2 h3
    exact vertical_of_rev (hc ω) (h0 ω) (h3.2.1 _) (h2 _).tsum_eq.ge
  filter_upwards [h1, hXY] with ω h2 h3
  rw [h3]
  refine vertical_of_dense (hc ω) fun t u htu => ?_
  obtain ⟨q, ⟨i, rfl⟩, hq⟩ := Pf.S27_F1.exists_dyadic htu
  exact ⟨_, hq, h2 i⟩

theorem ae_good_one (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) : ∀ᵐ ω ∂P, IsGoodPath (path X ω) := by
  obtain ⟨_, _, _, hj⟩ := Pf.S27_F1.stable_jumps hX hp one_pos
  filter_upwards [hj, hX.zero, MoT.Pf.S27_F3.f3_unbounded hp hX, MoT.Pf.S27_F3.f3_fall hp hX, MoT.S27F2.f2_strict hp hX, ae_vertical hp hX] with ω h1 h2 h3 h4 h5 h6
  exact ⟨h1.1, h2, h1.2.1, h3.2, h4, h5, h6⟩

/-- Good paths stay good under multiplication by a positive number. -/
theorem good_scale {x : ℝ≥0 → ℝ} (h : IsGoodPath x) {b : ℝ} (hb : 0 < b) : IsGoodPath fun t => b * x t := by
  have hc : IsCadlag fun t => b * x t := h.cadlag.continuous_comp (continuous_const.mul continuous_id)
  have hl : ∀ t, Function.leftLim (fun t => b * x t) t = b * Function.leftLim x t := by
    intro t
    rcases eq_or_ne t 0 with rfl | ht
    · rw [leftLim_zero, leftLim_zero]
    · have := neBot (pos_iff_ne_zero.2 ht)
      exact leftLim_eq_of_tendsto ((Pf.S27_F1.tendsto_left h.cadlag t).const_mul b)
  have hj : ∀ t, jump (fun t => b * x t) t = b * jump x t := fun t => by rw [jump, hl, jump]; ring
  have hJ : jumps (fun t => b * x t) = jumps x := by
    ext t
    change 0 < jump (fun t => b * x t) t ↔ 0 < jump x t
    rw [hj, mul_pos_iff_of_pos_left hb]
  have hs : ∀ A : Set ℝ≥0, sInf ((fun t => b * x t) '' A) = b * sInf (x '' A) := fun A => by
    rw [← smul_eq_mul, ← Real.sInf_smul_of_nonneg hb.le, ← image_smul, image_image]
    rfl
  have hh : ∀ r t, height (fun t => b * x t) r t = b * height x r t := by
    intro r t
    rw [height, height, infOn, infOn, hs, hl, ← mul_sub]
    split_ifs
    · rw [mul_zero]
    · rw [mul_max_of_nonneg _ _ hb.le, mul_zero]
  refine ⟨hc, by simp [h.zero], fun t => by rw [hj]; exact mul_nonneg hb.le (h.up t), ?_, ?_, ?_, ?_⟩
  · rintro ⟨m, hm⟩
    refine h.unbdd ⟨m / b, ?_⟩
    rintro _ ⟨t, rfl⟩
    rw [div_le_iff₀ hb, mul_comm]
    exact hm ⟨t, rfl⟩
  · rw [hJ]
    intro r hr ε hε
    rw [infOn, hs]
    exact mul_lt_mul_of_pos_left (h.fall r hr ε hε) hb
  · rw [hJ]
    intro r hr a ha
    rw [hs, hl]
    exact mul_lt_mul_of_pos_left (h.strict r hr a ha) hb
  · intro t
    rw [hJ, infOn, hs, ← mul_sub]
    simp_rw [hh]
    exact (h.vertical t).mul_left b

open scoped Real Classical in
/-- **27.F4.** Almost every path of the spectrally positive stable process is good. -/
theorem ae_isGoodPath : ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p c : ℝ} {X : ℝ≥0 → Ω → ℝ} (hp : 1 < p ∧ p < 2) (hc : 0 < c)
    (hX : IsPosStable p c X P), ∀ᵐ ω ∂P, IsGoodPath (path X ω) := by
  intro Ω mΩ P _ p c X hp hc hX
  set a : ℝ := c ^ (-(1 / p)) with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos hc _
  have hp0 : p ≠ 0 := by linarith [hp.1]
  have hap : c * a ^ p = 1 := by
    rw [ha, ← Real.rpow_mul hc.le, show -(1 / p) * p = -1 by field_simp, Real.rpow_neg_one, mul_inv_cancel₀ hc.ne']
  have hY : IsPosStable p 1 (fun t ω => a * X t ω) P := by
    refine ⟨⟨fun t => (hX.meas t).const_mul a, ?_, ?_, ?_, ?_⟩, ?_⟩
    · filter_upwards [hX.zero] with ω h
      rw [h, mul_zero]
    · intro n t ht
      refine ((hX.indep n t ht).comp (fun _ y => a * y) fun _ => by fun_prop).congr fun i => ae_of_all _ fun ω => ?_
      simp only [Function.comp, mul_sub]
    · intro s t hst
      have := (hX.stat s t hst).comp (u := fun y : ℝ => a * y) (by fun_prop)
      simpa only [Function.comp_def, mul_sub] using this
    · filter_upwards [hX.cadlag] with ω h
      exact h.continuous_comp (continuous_const.mul continuous_id)
    · intro t l hl
      have h1 := hX.laplace t (l * a) (by positivity)
      rw [Real.mul_rpow hl ha0.le] at h1
      rw [show 1 * (t : ℝ) * l ^ p = c * t * (l ^ p * a ^ p) by rw [show c * t * (l ^ p * a ^ p) = (c * a ^ p) * t * l ^ p by ring, hap],
        ← h1]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp only
      congr 1; ring
  filter_upwards [ae_good_one hp hY] with ω h
  have h2 := good_scale h (inv_pos.2 ha0)
  have h3 : (fun t => a⁻¹ * path (fun t ω => a * X t ω) ω t) = path X ω := by
    funext t; simp [path, ha0.ne']
  rwa [h3] at h2

end MoT.S27F4
