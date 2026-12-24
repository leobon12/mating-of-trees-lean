import QuantumZipper.Proofs.Section5.TVLocal
import Mathlib
import QuantumZipper.Proofs.Probability.BMExistence

/-!
# 24.N6b2, part A: the probability part

One probability space, numbers `y ≤ Y` with `E (Y - y) < ∞`, and `R^a P(Y > R) → C > 0` with `0 < a < 1`.
* `ratio_tendsto`: `P(Y > R, y ≤ R) / P(Y > R) → 0`.
* `tv_nested`: total variation of two conditional laws, the events nested.
* `close_abs`: the condition `Y > R` may be changed to `y > R`.
* `indep_tendsto`, `transfer`: what is independent of `y` keeps its law under `y > R`; pass to `Y > R`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.S24N6D

open QuantumZipper.TV (tvDist le_tvDist le_tvDist' tvDist_comm)

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem cond_app {A : Set Ω} (hA : NullMeasurableSet A μ) (S : Set Ω) : cond μ A S = (μ A)⁻¹ * μ (S ∩ A) := by
  rw [ProbabilityTheory.cond, Measure.smul_apply, Measure.restrict_apply₀' hA, smul_eq_mul]

/-- Total variation of the conditional laws of two nested events. -/
theorem tv_nested {A B : Set Ω} (hA : NullMeasurableSet A μ) (hB : NullMeasurableSet B μ) (hAB : ∀ᵐ x ∂μ, x ∈ A → x ∈ B) (h0 : μ A ≠ 0) :
    tvDist (cond μ A) (cond μ B) ≤ μ (B \ A) / μ B := by
  have hle : μ A ≤ μ B := measure_mono_ae hAB
  have hB0 : μ B ≠ 0 := fun h => h0 (le_antisymm (hle.trans h.le) bot_le)
  have := cond_isProbabilityMeasure (μ := μ) h0
  have := cond_isProbabilityMeasure (μ := μ) hB0
  have key : ∀ S : Set Ω, cond μ B S - cond μ A S ≤ μ (B \ A) / μ B := by
    intro S
    rw [tsub_le_iff_right, cond_app hB, cond_app hA]
    calc (μ B)⁻¹ * μ (S ∩ B) ≤ (μ B)⁻¹ * (μ (B \ A) + μ (S ∩ A)) := by
          gcongr
          refine (measure_mono fun x hx => ?_).trans (measure_union_le _ _)
          by_cases h : x ∈ A
          · exact .inr ⟨hx.1, h⟩
          · exact .inl ⟨hx.2, h⟩
      _ = μ (B \ A) / μ B + (μ B)⁻¹ * μ (S ∩ A) := by rw [mul_add, ENNReal.div_eq_inv_mul]
      _ ≤ _ := by gcongr
  refine iSup₂_le fun S hS => sup_le ?_ (key S)
  refine le_trans ?_ (key Sᶜ)
  rw [prob_compl_eq_one_sub hS, prob_compl_eq_one_sub hS, tsub_le_iff_right]
  have h1 : cond μ A S ≤ 1 := prob_le_one
  have h2 : cond μ B S ≤ 1 := prob_le_one
  have e : 1 - cond μ B S + cond μ B S = 1 := tsub_add_cancel_of_le h2
  have e' : 1 - cond μ A S + cond μ A S = 1 := tsub_add_cancel_of_le h1
  have hf : 1 - cond μ A S ≠ ⊤ := by finiteness
  refine (ENNReal.add_le_add_iff_left hf).1 ?_
  calc 1 - cond μ A S + cond μ A S = 1 - cond μ B S + cond μ B S := by rw [e, e']
    _ ≤ (1 - cond μ B S - (1 - cond μ A S) + (1 - cond μ A S)) + cond μ B S := by gcongr; exact le_tsub_add
    _ = _ := by ring

section Tail

variable {y Y : Ω → ℝ} {a C : ℝ}

theorem ratio_tendsto (hy : AEMeasurable y μ) (hY : AEMeasurable Y μ) (hm : ∫⁻ x, ENNReal.ofReal (Y x - y x) ∂μ < ⊤) (ha : 0 < a ∧ a < 1) (hC : 0 < C)
    (ht : Tendsto (fun R : ℝ => R ^ a * (μ {x | R < Y x}).toReal) atTop (𝓝 C)) :
    Tendsto (fun R : ℝ => μ.real ({x | R < Y x} \ {x | R < y x}) / μ.real {x | R < Y x}) atTop (𝓝 0) := by
  set b : ℝ → ℝ := fun R => μ.real {x | R < Y x} with hb
  set f : ℝ → ℝ := fun R => R ^ a * b R with hf
  have htf : Tendsto f atTop (𝓝 C) := ht
  set m := (∫⁻ x, ENNReal.ofReal (Y x - y x) ∂μ).toReal with hmd
  have hmY : ∀ R, NullMeasurableSet {x | R < Y x} μ := fun R => hY.nullMeasurableSet_preimage measurableSet_Ioi
  -- Markov
  have mk : ∀ c : ℝ, 0 < c → μ.real {x | c < Y x - y x} ≤ m / c := by
    intro c hc
    have h1 := meas_ge_le_lintegral_div (μ := μ) (f := fun x => ENNReal.ofReal (Y x - y x)) (hY.sub hy).ennreal_ofReal
      (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top
    have h2 := (measure_mono (μ := μ) (fun x (hx : c < Y x - y x) => ENNReal.ofReal_le_ofReal hx.le)).trans h1
    have h3 := ENNReal.toReal_mono (ENNReal.div_ne_top hm.ne (ENNReal.ofReal_pos.2 hc).ne') h2
    rwa [ENNReal.toReal_div, ENNReal.toReal_ofReal hc.le] at h3
  have bd : ∀ ε : ℝ, 0 < ε → ∀ R : ℝ, 0 < R → μ.real ({x | R < Y x} \ {x | R < y x}) ≤ b R - b ((1 + ε) * R) + m / (ε * R) := by
    intro ε hε R hR
    have hs : {x | (1 + ε) * R < Y x} ⊆ {x | R < Y x} := fun x hx => by
      have hx : (1 + ε) * R < Y x := hx
      show R < Y x
      nlinarith
    have h1 : μ.real ({x | R < Y x} \ {x | (1 + ε) * R < Y x}) = b R - b ((1 + ε) * R) := by
      rw [measureReal_def, measure_sdiff hs (hmY _) (measure_ne_top _ _), ENNReal.toReal_sub_of_le (measure_mono hs) (measure_ne_top _ _)]
      rfl
    rw [← h1]
    refine (measureReal_mono fun x hx => ?_).trans ((measureReal_union_le _ _).trans (add_le_add_right (mk (ε * R) (by positivity)) _))
    have h2 : R < Y x := hx.1
    have h3 : ¬ R < y x := hx.2
    by_cases h : (1 + ε) * R < Y x
    · refine .inr ?_
      show ε * R < Y x - y x
      nlinarith
    · exact .inl ⟨h2, h⟩
  have hpos : ∀ᶠ R in atTop, 0 < R ∧ 0 < f R := (eventually_gt_atTop 0).and (htf.eventually (lt_mem_nhds hC))
  -- the bound divided by `b`
  have lim : ∀ ε : ℝ, 0 < ε → Tendsto (fun R => 1 - (1 + ε) ^ (-a) * (f ((1 + ε) * R) / f R) + m / ε * (R ^ (a - 1) / f R)) atTop
      (𝓝 (1 - (1 + ε) ^ (-a))) := by
    intro ε hε
    have h1 : Tendsto (fun R => f ((1 + ε) * R) / f R) atTop (𝓝 1) := by
      have := (htf.comp (tendsto_id.const_mul_atTop (by positivity : 0 < 1 + ε))).div htf hC.ne'
      rwa [div_self hC.ne'] at this
    have h2 : Tendsto (fun R : ℝ => R ^ (a - 1) / f R) atTop (𝓝 0) := by
      have := (tendsto_rpow_neg_atTop (y := 1 - a) (by linarith [ha.2])).div htf hC.ne'
      rw [zero_div] at this
      refine this.congr fun R => ?_
      rw [Pi.div_apply, neg_sub]
    have := ((h1.const_mul ((1 + ε) ^ (-a))).const_sub 1).add (h2.const_mul (m / ε))
    simpa using this
  refine tendsto_order.2 ⟨fun c hc => .of_forall fun R => hc.trans_le (by positivity), fun δ hδ => ?_⟩
  have hcont : Tendsto (fun ε : ℝ => 1 - (1 + ε) ^ (-a)) (𝓝[>] 0) (𝓝 0) := by
    have : ContinuousAt (fun ε : ℝ => 1 - (1 + ε) ^ (-a)) 0 :=
      continuousAt_const.sub ((continuousAt_const.add continuousAt_id).rpow_const (.inl (by norm_num)))
    have h := this.tendsto
    simp only [add_zero, Real.one_rpow, sub_self] at h
    exact h.mono_left nhdsWithin_le_nhds
  obtain ⟨ε, hε, hε0⟩ := ((hcont.eventually (gt_mem_nhds hδ)).and self_mem_nhdsWithin).exists
  have hε0 : 0 < ε := hε0
  filter_upwards [hpos, (lim ε hε0).eventually (gt_mem_nhds hε)] with R ⟨hR, hfR⟩ hl
  refine lt_of_le_of_lt ?_ hl
  have hRa : 0 < R ^ a := Real.rpow_pos_of_pos hR a
  have hbR : 0 < b R := (mul_pos_iff_of_pos_left hRa).1 hfR
  refine (div_le_div_of_nonneg_right (bd ε hε0 R hR) hbR.le).trans (le_of_eq ?_)
  have h1ε : (0 : ℝ) < 1 + ε := by positivity
  have hea : 0 < (1 + ε) ^ a := Real.rpow_pos_of_pos h1ε a
  have e1 : (1 + ε) ^ (-a) * (f ((1 + ε) * R) / f R) = b ((1 + ε) * R) / b R := by
    simp only [hf]
    rw [Real.rpow_neg h1ε.le, Real.mul_rpow h1ε.le hR.le]
    field_simp
  have e2 : m / ε * (R ^ (a - 1) / f R) = m / (ε * R) / b R := by
    simp only [hf]
    rw [Real.rpow_sub_one hR.ne']
    field_simp
  rw [e1, e2, add_div, sub_div, div_self hbR.ne']

/-- The condition `Y > R` may be changed to `y > R`. -/
theorem close_abs (hy : AEMeasurable y μ) (hY : AEMeasurable Y μ) (hle : ∀ᵐ x ∂μ, y x ≤ Y x) (hm : ∫⁻ x, ENNReal.ofReal (Y x - y x) ∂μ < ⊤)
    (ha : 0 < a ∧ a < 1) (hC : 0 < C) (ht : Tendsto (fun R : ℝ => R ^ a * (μ {x | R < Y x}).toReal) atTop (𝓝 C)) :
    Tendsto (fun R : ℝ => tvDist (cond μ {x | R < y x}) (cond μ {x | R < Y x})) atTop (𝓝 0) := by
  have hr := ratio_tendsto hy hY hm ha hC ht
  have hr' := ENNReal.tendsto_ofReal hr
  rw [ENNReal.ofReal_zero] at hr'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr' (.of_forall fun _ => bot_le) ?_
  filter_upwards [hr.eventually (gt_mem_nhds one_pos), ht.eventually (lt_mem_nhds hC), eventually_gt_atTop 0] with R h1 h2 hR
  have hB : 0 < μ.real {x | R < Y x} := (mul_pos_iff_of_pos_left (Real.rpow_pos_of_pos hR a)).1 h2
  have hBn : μ {x | R < Y x} ≠ 0 := fun h => by simp [measureReal_def, h] at hB
  have hA0 : μ {x | R < y x} ≠ 0 := by
    intro h
    rw [div_lt_one hB, measureReal_def, measureReal_def, measure_sdiff_null h] at h1
    exact lt_irrefl _ h1
  refine (tv_nested (hy.nullMeasurableSet_preimage measurableSet_Ioi) (hY.nullMeasurableSet_preimage measurableSet_Ioi) ?_ hA0).trans (le_of_eq ?_)
  · exact hle.mono fun x hx (h : R < y x) => h.trans_le hx
  · rw [ENNReal.ofReal_div_of_pos hB, ofReal_measureReal, ofReal_measureReal]
    rfl

/-- What is independent of `y` keeps its law under `y > R`, so a number independent of `y` is small on a growing scale. -/
theorem indep_tendsto {V : Ω → ℝ} (hy : AEMeasurable y μ) (hV : AEMeasurable V μ) (hi : IndepFun y V μ) {g : ℝ → ℝ} (hg : Tendsto g atTop atTop) :
    Tendsto (fun R : ℝ => cond μ {x | R < y x} {x | g R < V x}) atTop (𝓝 0) := by
  have h0 : Tendsto (fun c : ℝ => μ {x | c < V x}) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := μ) (s := fun c : ℝ => {x | c < V x})
      (fun c => hV.nullMeasurableSet_preimage measurableSet_Ioi) (fun c d hcd x (hx : d < V x) => lt_of_le_of_lt hcd hx) ⟨0, measure_ne_top _ _⟩
    have e : ⋂ c : ℝ, {x | c < V x} = ∅ := eq_empty_of_forall_notMem fun x hx => by
      have h1 : V x < V x := mem_iInter.1 hx (V x)
      exact lt_irrefl _ h1
    rwa [e, measure_empty] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h0.comp hg) (fun _ => bot_le) fun R => ?_
  show cond μ {x | R < y x} {x | g R < V x} ≤ μ {x | g R < V x}
  have h1 := hi.measure_inter_preimage_eq_mul (Ioi R) (Ioi (g R)) measurableSet_Ioi measurableSet_Ioi
  have h1 : μ ({x | R < y x} ∩ {x | g R < V x}) = μ {x | R < y x} * μ {x | g R < V x} := h1
  have hn : NullMeasurableSet {x | R < y x} μ := hy.nullMeasurableSet_preimage measurableSet_Ioi
  rw [cond_app hn, inter_comm]
  refine (mul_le_mul_right h1.le _).trans ?_
  rw [← mul_assoc]
  exact mul_le_of_le_one_left' (ENNReal.inv_mul_le_one _)

omit [IsProbabilityMeasure μ] in
/-- Pass from one condition to the other. -/
theorem transfer {A B S : ℝ → Set Ω} (hS : ∀ R, NullMeasurableSet (S R) μ) (ht : Tendsto (fun R => tvDist (cond μ (A R)) (cond μ (B R))) atTop (𝓝 0))
    (hA : Tendsto (fun R => cond μ (A R) (S R)) atTop (𝓝 0)) : Tendsto (fun R => cond μ (B R) (S R)) atTop (𝓝 0) := by
  have h := hA.add ht
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le) fun R => ?_
  obtain ⟨S', hS', he⟩ := hS R
  have e : ∀ E : Set Ω, cond μ E (S R) = cond μ E S' := fun E => measure_congr (cond_absolutelyContinuous.ae_eq he)
  show cond μ (B R) (S R) ≤ cond μ (A R) (S R) + _
  rw [e, e, add_comm]
  exact tsub_le_iff_right.1 (le_tvDist' hS')

end Tail

end MoT.S24N6D
