import MoT.S02CLE
import MoT.S02CLF

/-!
# 2.coneLim, part G: the runs started late stay near the vertex for a short time

`free_far`: under `freeM θ s`, with the weight `h` at age `a`, the runs which pass the distance `ε` before age `a` have mass at most
`(1 - (1+a+s)^{-1-p})/c_ε`, which is small when `a + s` is small.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev InteractingSLE
open scoped NNReal ENNReal Real

namespace MoT.S02CL

open MoT.S24N5A MoT.S02C10B MoT.Sec2C8b MoT.Pf.S02_C2i MoT.Pf.S02_C8bc

variable {θ : ℝ}

/-! ## Passage from the mesh to all times -/

/-- The path is far from the vertex at a time before `a`. -/
def farC (ε : ℝ) (a : ℝ≥0) : Set PathC := {x | ∃ u ≤ a, ε < ‖x u‖}

lemma mesh_mul (a : ℝ≥0) (k : ℕ) : ((2 ^ k : ℕ) : ℝ≥0) * (a / 2 ^ k) = a := by
  push_cast
  exact mul_div_cancel₀ _ (by positivity)

lemma farAt_mono (ε : ℝ) (a : ℝ≥0) : Monotone fun k : ℕ => farAt ε (a / 2 ^ k) (2 ^ k) := by
  refine monotone_nat_of_le_succ fun k x => ?_
  rintro ⟨j, hj, h⟩
  refine ⟨2 * j, by rw [pow_succ]; omega, ?_⟩
  have e : ((2 * j : ℕ) : ℝ≥0) * (a / 2 ^ (k + 1)) = j * (a / 2 ^ k) := by
    push_cast
    rw [pow_succ]
    field_simp
  rwa [e]

lemma farC_eq (ε : ℝ) (a : ℝ≥0) : farC ε a = ⋃ k : ℕ, farAt ε (a / 2 ^ k) (2 ^ k) := by
  ext x
  rw [mem_iUnion]
  constructor
  · rintro ⟨u, hu, h⟩
    -- a mesh point near `u`
    have ho : IsOpen {v : ℝ≥0 | ε < ‖x v‖} := isOpen_lt continuous_const x.continuous.norm
    have hf : ∀ k : ℕ, ∃ j : ℕ, j ≤ 2 ^ k ∧ dist ((j : ℝ≥0) * (a / 2 ^ k)) u ≤ a / 2 ^ k := fun k => by
      rcases eq_or_ne a 0 with rfl | ha
      · exact ⟨0, zero_le, by simp [le_zero_iff.1 hu]⟩
      have hb : (0 : ℝ) < a / 2 ^ k := by have := pos_iff_ne_zero.2 ha; positivity
      have h2 : (0 : ℝ) < 2 ^ k := by positivity
      refine ⟨⌊(u : ℝ) / (a / 2 ^ k)⌋₊, ?_, ?_⟩
      · refine Nat.floor_le_of_le ?_
        rw [div_le_iff₀ hb]
        push_cast
        rw [mul_div_cancel₀ _ h2.ne']
        exact_mod_cast hu
      · have h3 := Nat.floor_le (div_nonneg u.coe_nonneg hb.le)
        have h4 := Nat.lt_floor_add_one ((u : ℝ) / (a / 2 ^ k))
        rw [le_div_iff₀ hb] at h3
        rw [div_lt_iff₀ hb] at h4
        have e : ((((⌊(u : ℝ) / (a / 2 ^ k)⌋₊ : ℕ) : ℝ≥0) * (a / 2 ^ k) : ℝ≥0) : ℝ) = (⌊(u : ℝ) / (a / 2 ^ k)⌋₊ : ℝ) * (a / 2 ^ k) := by push_cast; rfl
        rw [NNReal.dist_eq, e, abs_le]
        generalize (⌊(u : ℝ) / (a / 2 ^ k)⌋₊ : ℝ) = m at h3 h4 ⊢
        generalize (a : ℝ) / 2 ^ k = b at hb h3 h4 ⊢
        constructor <;> nlinarith
    choose j hj hd using hf
    have ht : Tendsto (fun k => ((j k : ℕ) : ℝ≥0) * (a / 2 ^ k)) atTop (𝓝 u) := by
      refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) hd ?_)
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul (a : ℝ)
      rw [mul_zero] at this
      refine this.congr fun k => ?_
      rw [one_div, inv_pow, div_eq_mul_inv]
    obtain ⟨k, hk⟩ := (ht.eventually (ho.mem_nhds h)).exists
    exact ⟨k, j k, hj k, hk⟩
  · rintro ⟨k, j, hj, h⟩
    refine ⟨_, ?_, h⟩
    calc (j : ℝ≥0) * (a / 2 ^ k) ≤ ((2 ^ k : ℕ) : ℝ≥0) * (a / 2 ^ k) := mul_le_mul_left (Nat.cast_le.2 hj) _
      _ = a := mesh_mul a k

lemma measurableSet_farC (ε : ℝ) (a : ℝ≥0) : MeasurableSet (farC ε a) := by
  rw [farC_eq]
  exact MeasurableSet.iUnion fun k => measurableSet_farAt _ _ _

/-- **The maximal inequality**. -/
theorem doob (hθ : θ ∈ Ioo 0 π) {ε : ℝ} (hε : 0 < ε) {a : ℝ≥0} (ha : 0 < a) (ha1 : a ≤ 1) {y : ℂ} (hy : y ∈ Lev.sector θ) :
    killedInt θ a y (fun x => (farC ε a).indicator 1 x * hh θ (x a)) * cc ε ≤ Vf θ a y := by
  have h1 : ∀ k : ℕ, killedInt θ a y (fun x => (farAt ε (a / 2 ^ k) (2 ^ k)).indicator 1 x * hh θ (x a)) * cc ε ≤ Vf θ a y := fun k => by
    have e := mesh_mul a k
    have e' : ((2 ^ k : ℕ) : ℝ) * ((a / 2 ^ k : ℝ≥0) : ℝ) = a := by exact_mod_cast congrArg NNReal.toReal e
    have h := doob_mesh hθ hε (b := a / 2 ^ k) (by positivity) (n := 2 ^ k) (by positivity) (by rw [e']; exact_mod_cast ha1) hy
    rwa [farPart, e, e'] at h
  have hc : cc ε ≠ 0 := (cc_pos hε).ne'
  rw [← ENNReal.le_div_iff_mul_le (Or.inl hc) (Or.inl (cc_ne_top ε))]
  have mh : Measurable fun x : PathC => hh θ (x a) := (measurable_hh θ).comp (measurable_evalC a)
  have e2 : ∀ x : PathC, (farC ε a).indicator (1 : PathC → ℝ≥0∞) x * hh θ (x a) =
      ⨆ k : ℕ, (farAt ε (a / 2 ^ k) (2 ^ k)).indicator 1 x * hh θ (x a) := fun x => by
    rw [← ENNReal.iSup_mul, farC_eq, indicator_iUnion_apply (by rfl)]
  have e3 : killedInt θ a y (fun x => (farC ε a).indicator 1 x * hh θ (x a)) =
      ⨆ k : ℕ, killedInt θ a y (fun x => (farAt ε (a / 2 ^ k) (2 ^ k)).indicator 1 x * hh θ (x a)) := by
    simp only [killedInt_eq]
    rw [← lintegral_iSup]
    · refine lintegral_congr fun w => ?_
      by_cases hw : stp a (y, w) ∈ alive θ a
      · simp only [indicator_of_mem hw, e2]
      · simp only [indicator_of_notMem hw, iSup_const]
    · exact fun k => (((measurable_one.indicator (measurableSet_farAt _ _ _)).mul mh).indicator (measurableSet_alive hθ a)).comp
        ((measurable_stp a).comp (measurable_const.prodMk measurable_id))
    · refine fun k l hkl w => indicator_le_indicator (mul_le_mul_left ?_ _)
      exact indicator_le_indicator_of_subset (farAt_mono ε a hkl) (fun _ => zero_le) _
  rw [e3]
  exact iSup_le fun k => (ENNReal.le_div_iff_mul_le (Or.inl hc) (Or.inl (cc_ne_top ε))).2 (h1 k)

/-! ## Integration against the entrance density -/

lemma entrance_nonneg (hθ : θ ∈ Ioo 0 π) {t : ℝ} (ht : 0 < t) {y : ℂ} (hy : y ∈ Lev.sector θ) : 0 ≤ entrance (π / θ) t y := by
  have h1 := Pf.S02_C3.harm_pos hθ hy
  have h2 := Pf.S02_C1.expo_pos hθ
  have h3 := Real.Gamma_pos_of_pos (by linarith : 0 < π / θ + 1)
  unfold entrance bConst
  positivity

lemma lint_ent_harm (hθ : θ ∈ Ioo 0 π) {t : ℝ} (ht : 0 < t) :
    ∫⁻ y in Lev.sector θ, ENNReal.ofReal (entrance (π / θ) t y * harm (π / θ) y) = 1 := by
  have h := Pf.S02_C3.integral_entrance_harm hθ ht
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.of_integral_ne_zero (by rw [h]; exact one_ne_zero)), h, ENNReal.ofReal_one]
  filter_upwards [ae_restrict_mem (isOpen_sec hθ).measurableSet] with y hy
  exact mul_nonneg (entrance_nonneg hθ ht hy) (Pf.S02_C3.harm_pos hθ hy).le

/-- The mass which is not near the vertex. -/
def small (θ a : ℝ) : ℝ := 1 - (1 + a) ^ (-1 - π / θ)

lemma ent_Tf (θ : ℝ) {s a : ℝ} (hs : 0 < s) (ha : 0 ≤ a) (y : ℂ) : entrance (π / θ) s y * Tf θ a y =
    (1 + (a + s)) ^ (-1 - π / θ) * (entrance (π / θ) (s * (1 + a) / (1 + (a + s))) y * harm (π / θ) y) := by
  have h1 : 0 < 1 + a := by linarith
  have h2 : 0 < 1 + (a + s) := by linarith
  have e0 : -1 - π / θ = -(π / θ) - 1 := by ring
  have e1 : (1 + (a + s)) ^ (-(π / θ) - 1) * (s * (1 + a) / (1 + (a + s))) ^ (-(π / θ) - 1) = s ^ (-(π / θ) - 1) * (1 + a) ^ (-(π / θ) - 1) := by
    rw [← Real.mul_rpow h2.le (by positivity), mul_div_cancel₀ _ h2.ne', Real.mul_rpow hs.le h1.le]
  have e2 : Real.exp (-‖y‖ ^ 2 / (2 * (s * (1 + a) / (1 + (a + s))))) = Real.exp (-‖y‖ ^ 2 / (2 * s)) * Real.exp (-‖y‖ ^ 2 / (2 * (1 + a))) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [entrance, entrance, Tf, e2, e0]
  linear_combination (-(bConst (π / θ) * harm (π / θ) y ^ 2 * Real.exp (-‖y‖ ^ 2 / (2 * s)) * Real.exp (-‖y‖ ^ 2 / (2 * (1 + a))))) * e1

lemma lint_ent_Vf (hθ : θ ∈ Ioo 0 π) {s : ℝ≥0} (hs : 0 < s) {a : ℝ} (ha : 0 ≤ a) :
    ∫⁻ y in Lev.sector θ, fe θ s y * Vf θ a y = ENNReal.ofReal (small θ (a + s)) := by
  have hs' : (0 : ℝ) < s := hs
  have hS := (isOpen_sec hθ).measurableSet
  have h2 : 0 < 1 + (a + s) := by linarith
  set C : ℝ := (1 + (a + s)) ^ (-1 - π / θ)
  have hC : 0 ≤ C := by positivity
  have hs2 : 0 < s * (1 + a) / (1 + (a + s)) := by positivity
  have hT : ∫⁻ y in Lev.sector θ, fe θ s y * ENNReal.ofReal (Tf θ a y) = ENNReal.ofReal C := by
    rw [← mul_one (ENNReal.ofReal C), ← lint_ent_harm hθ hs2, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun hS fun y hy => ?_
    rw [← ENNReal.ofReal_mul (entrance_nonneg hθ hs' hy), ent_Tf θ hs' ha, ENNReal.ofReal_mul hC]
  have h1 : (∫⁻ y in Lev.sector θ, fe θ s y * Vf θ a y) + ENNReal.ofReal C = 1 := by
    rw [← hT, ← lint_ent_harm hθ hs']
    refine (lintegral_add_right _ ((measurable_fe θ s).mul (measurable_Tf θ a).ennreal_ofReal)).symm.trans ?_
    refine setLIntegral_congr_fun hS fun y hy => ?_
    change fe θ s y * Vf θ a y + fe θ s y * ENNReal.ofReal (Tf θ a y) = _
    rw [← mul_add, Vf_add hθ ha hy, ENNReal.ofReal_mul (entrance_nonneg hθ hs' hy)]
  rw [small, ENNReal.ofReal_sub _ hC, ENNReal.ofReal_one, ← h1, ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]

/-- The runs which live longer than `a`, with a function of the path up to age `a`. -/
theorem free_past (hθ : θ ∈ Ioo 0 π) (s a : ℝ≥0) {G : PathC → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ q, {q : Run | a < q.2}.indicator (fun q => G (window (fun u => q.1 u) 0 a)) q ∂freeM θ s =
      ∫⁻ y in Lev.sector θ, fe θ s y * killedInt θ a y G := by
  refine (lint_free hθ s ((hG.comp (measurable_window a)).indicator (measurableSet_long a))).trans ?_
  refine setLIntegral_congr_fun (isOpen_sec hθ).measurableSet fun y hy => congrArg _ ?_
  rw [killedInt_eq]
  refine lintegral_congr_ae ((ae_exits hθ hy).mono fun w hw => ?_)
  by_cases h : stp a (y, w) ∈ alive θ a
  · have h1 : exitRun θ y w ∈ {q : Run | a < q.2} := (lt_exitAge_iff hθ hw a).2 h
    simp only [indicator_of_mem h1, indicator_of_mem h]
    exact congrArg G (window_run h1)
  · have h1 : exitRun θ y w ∉ {q : Run | a < q.2} := fun h1 => h ((lt_exitAge_iff hθ hw a).1 h1)
    simp only [indicator_of_notMem h1, indicator_of_notMem h]

/-- **The runs from a small age which are far early** have small mass with weight `h`. -/
theorem free_far (hθ : θ ∈ Ioo 0 π) {ε : ℝ} (hε : 0 < ε) {s a : ℝ≥0} (hs : 0 < s) (ha : 0 < a) (ha1 : a ≤ 1) :
    (∫⁻ q, {q : Run | a < q.2 ∧ q.1 ∈ farC ε a}.indicator (fun q => hh θ (q.1 a)) q ∂freeM θ s) * cc ε ≤ ENNReal.ofReal (small θ (a + s)) := by
  have hG : Measurable fun x : PathC => (farC ε a).indicator (1 : PathC → ℝ≥0∞) x * hh θ (x a) :=
    (measurable_one.indicator (measurableSet_farC ε a)).mul ((measurable_hh θ).comp (measurable_evalC a))
  have e : ∀ q : Run, {q : Run | a < q.2 ∧ q.1 ∈ farC ε a}.indicator (fun q => hh θ (q.1 a)) q =
      {q : Run | a < q.2}.indicator (fun q => (farC ε a).indicator (1 : PathC → ℝ≥0∞) (window (fun u => q.1 u) 0 a) *
        hh θ (window (fun u => q.1 u) 0 a a)) q := fun q => by
    have h1 : window (fun u => q.1 u) 0 a ∈ farC ε a ↔ q.1 ∈ farC ε a := exists_congr fun u => and_congr_right fun hu => by
      rw [window_apply, min_eq_left hu]
    by_cases h2 : a < q.2
    · by_cases h3 : q.1 ∈ farC ε a
      · rw [indicator_of_mem (show q ∈ {q : Run | a < q.2 ∧ q.1 ∈ farC ε a} from ⟨h2, h3⟩), indicator_of_mem (show q ∈ {q : Run | a < q.2} from h2),
          indicator_of_mem (h1.2 h3), Pi.one_apply, one_mul, window_apply, min_self]
      · rw [indicator_of_notMem fun h : q ∈ {q : Run | a < q.2 ∧ q.1 ∈ farC ε a} => h3 h.2,
          indicator_of_mem (show q ∈ {q : Run | a < q.2} from h2), indicator_of_notMem fun h => h3 (h1.1 h), zero_mul]
    · rw [indicator_of_notMem fun h : q ∈ {q : Run | a < q.2 ∧ q.1 ∈ farC ε a} => h2 h.1,
        indicator_of_notMem fun h : q ∈ {q : Run | a < q.2} => h2 h]
  rw [lintegral_congr e, free_past hθ s a hG, ← lintegral_mul_const' _ _ (cc_ne_top ε), ← lint_ent_Vf hθ hs a.coe_nonneg]
  refine setLIntegral_mono' (isOpen_sec hθ).measurableSet fun y hy => ?_
  rw [mul_assoc]
  exact mul_le_mul_right (doob hθ hε ha ha1 hy) _

lemma tendsto_small (θ : ℝ) : Tendsto (small θ) (𝓝 0) (𝓝 0) := by
  have h : ContinuousAt (small θ) 0 := by
    refine continuousAt_const.sub (ContinuousAt.rpow_const (by fun_prop) (Or.inl (by norm_num)))
  have e : small θ 0 = 0 := by simp [small]
  simpa only [e] using h.tendsto

end MoT.S02CL
