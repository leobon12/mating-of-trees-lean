import MoT.Pf.S02_B3b
import MoT.Pf.S22_C2a

/-!
# 22.C2: the closed range of a stable subordinator meets `[1,1+ε]`

`P(closed range ∩ [1,1+ε] ≠ ∅)` is of order `ε^{1-β}`.

The next point `D(t)` of the closed range after `t` has, by scaling, the law of `t D(1)`. With the Laplace transform of `D`
at an independent exponential time (2.B3, `next_exp_thm`) this gives `E[1/(1+sD(1))] = 1 - (s/(s+1))^β`, and the bounds
follow from the moments of `1/D(1)` (`S22_C2a`). A general process with `IsStableSub β c₀` has the law of the Poisson sum
after a change of the label clock.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter MoT.Lev MoT.Pf.S02_B3 MoT.Pf.S02_B3b
open scoped NNReal ENNReal Topology

namespace MoT.Pf.S22_C2

/-! ## The closed range on countably many coordinates -/

/-- The paths whose closed range meets `[a,b]`, read on the dyadic times. -/
def meets (a b : ℝ) : Set (ℝ≥0 → ℝ) :=
  {x | ∀ n : ℕ, ∃ p : ℕ × ℕ, x (dd p) ∈ Ioo (a - 1 / (n + 1)) (b + 1 / (n + 1))}

lemma measurableSet_meets (a b : ℝ) : MeasurableSet (meets a b) := by
  have : meets a b = ⋂ n : ℕ, ⋃ p : ℕ × ℕ,
      (fun x : ℝ≥0 → ℝ => x (dd p)) ⁻¹' Ioo (a - 1 / (n + 1)) (b + 1 / (n + 1)) := by
    ext x; simp [meets]
  rw [this]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun p => measurableSet_Ioo.preimage (measurable_pi_apply _)

lemma closure_dyadic {x : ℝ≥0 → ℝ} (hx : ∀ v, ContinuousWithinAt x (Ici v) v) :
    closure (range x) = closure (range fun p => x (dd p)) := by
  refine le_antisymm (closure_minimal ?_ isClosed_closure) (closure_mono (range_comp_subset_range dd x))
  rintro _ ⟨v, rfl⟩
  have h : Tendsto (fun n => up n v) atTop (𝓝[Ici v] v) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_of_between (fun n => (lt_up n v).le) (fun n => up_le n v),
      Eventually.of_forall fun n => (lt_up n v).le⟩
  refine mem_closure_of_tendsto ((hx v).tendsto.comp h) (Eventually.of_forall fun n => ?_)
  exact ⟨(⌊v * 2 ^ n⌋₊ + 1, n), by simp only [Function.comp_apply, up_eq]⟩

lemma mem_meets_iff {x : ℝ≥0 → ℝ} (hx : ∀ v, ContinuousWithinAt x (Ici v) v) (a b : ℝ) :
    x ∈ meets a b ↔ (closure (range x) ∩ Icc a b).Nonempty := by
  constructor
  · intro h
    choose p hp using h
    have le1 : ∀ n : ℕ, (1 : ℝ) / (n + 1) ≤ 1 := fun n => by
      rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
    obtain ⟨y, -, φ, hφ, hlim⟩ := (isCompact_Icc (a := a - 1) (b := b + 1)).tendsto_subseq
      (x := fun n => x (dd (p n))) fun n => ⟨by linarith [(hp n).1, le1 n], by linarith [(hp n).2, le1 n]⟩
    have h0 : Tendsto (fun k => (1 : ℝ) / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    refine ⟨y, mem_closure_of_tendsto hlim (Eventually.of_forall fun k => ⟨_, rfl⟩), ?_, ?_⟩
    · have := (tendsto_const_nhds (x := a)).sub h0
      rw [sub_zero] at this
      exact le_of_tendsto_of_tendsto' this hlim fun k => (hp (φ k)).1.le
    · have := (tendsto_const_nhds (x := b)).add h0
      rw [add_zero] at this
      exact le_of_tendsto_of_tendsto' hlim this fun k => (hp (φ k)).2.le
  · rintro ⟨y, hy, hay, hyb⟩ n
    rw [closure_dyadic hx] at hy
    have hn : (0 : ℝ) < 1 / (n + 1) := by positivity
    obtain ⟨z, hz, p, rfl⟩ := mem_closure_iff_nhds.1 hy _
      (Ioo_mem_nhds (show a - 1 / (n + 1) < y by linarith) (show y < b + 1 / (n + 1) by linarith))
    exact ⟨p, hz⟩

lemma meets_coe {x : ℝ≥0 → ℝ≥0} (a b : ℝ≥0) :
    (closure (range fun v => (x v : ℝ)) ∩ Icc (a : ℝ) b).Nonempty ↔ (closure (range x) ∩ Icc a b).Nonempty := by
  have e : closure (range fun v => (x v : ℝ)) = NNReal.toReal '' closure (range x) := by
    rw [← NNReal.isometry_coe.isClosedEmbedding.closure_image_eq, ← range_comp]
    rfl
  rw [e]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, h1, h2⟩
    exact ⟨y, hy, NNReal.coe_le_coe.1 h1, NNReal.coe_le_coe.1 h2⟩
  · rintro ⟨y, hy, h1, h2⟩
    exact ⟨y, ⟨y, hy, rfl⟩, NNReal.coe_le_coe.2 h1, NNReal.coe_le_coe.2 h2⟩

/-! ## Scaling -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {β : ℝ} {T : ℝ≥0 → Ω → ℝ≥0}

lemma rc_scaled {x : ℝ≥0 → ℝ≥0} (hx : Path x) (k t : ℝ≥0) (v : ℝ≥0) :
    ContinuousWithinAt (fun v => (x (k * v) : ℝ) / t) (Ici v) v := by
  have h1 : ContinuousWithinAt (fun v => x (k * v)) (Ici v) v :=
    (hx.rc (k * v)).comp (f := fun v => k * v) (by fun_prop) fun w hw => mul_le_mul_right (show v ≤ w from hw) k
  exact (NNReal.continuous_coe.continuousAt.comp_continuousWithinAt h1).div_const _

lemma range_scaled (x : ℝ≥0 → ℝ) {k : ℝ≥0} (hk : 0 < k) {t : ℝ} (ht : 0 < t) :
    closure (range fun v => x (k * v) / t) = (fun y => y * t⁻¹) '' closure (range x) := by
  have e : (range fun v => x (k * v) / t) = (fun y => y * t⁻¹) '' range x := by
    ext y
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨x (k * v), ⟨_, rfl⟩, (div_eq_mul_inv _ _).symm⟩
    · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
      refine ⟨w / k, ?_⟩
      change x (k * (w / k)) / t = x w * t⁻¹
      rw [mul_div_cancel₀ w hk.ne', div_eq_mul_inv]
  rw [e]
  exact ((Homeomorph.mulRight₀ t⁻¹ (inv_ne_zero ht.ne')).image_closure (range x)).symm

/-- The next point is at most `b` iff the closed range meets `[t,b]`. -/
lemma next_le_iff {x : ℝ≥0 → ℝ≥0} (hx : Path x) (t b : ℝ≥0) :
    next (closure (range x)) t ≤ b ↔ (closure (range x) ∩ Icc t b).Nonempty := by
  obtain ⟨v, hv⟩ := (hx.unbdd.eventually_ge_atTop t).exists
  have hmem : next (closure (range x)) t ∈ closure (range x) ∩ Ici t :=
    (isClosed_closure.inter isClosed_Ici).csInf_mem ⟨x v, subset_closure ⟨v, rfl⟩, hv⟩ (OrderBot.bddBelow _)
  refine ⟨fun h => ⟨_, hmem.1, hmem.2, h⟩, ?_⟩
  rintro ⟨y, hy, hty, hyb⟩
  have m : y ∈ closure (range x) ∩ Ici t := ⟨hy, hty⟩
  exact (csInf_le (OrderBot.bddBelow _) m).trans hyb

lemma le_next {x : ℝ≥0 → ℝ≥0} (hx : Path x) (t : ℝ≥0) : t ≤ next (closure (range x)) t := by
  obtain ⟨v, hv⟩ := (hx.unbdd.eventually_ge_atTop t).exists
  exact le_csInf ⟨x v, subset_closure ⟨v, rfl⟩, hv⟩ fun y hy => hy.2

/-- `D(t)/t` has the law of `D(1)`. -/
lemma next_scale (h : Sub β P T) (hβ : β ∈ Ioo (0 : ℝ) 1) {t : ℝ≥0} (ht : 0 < t) :
    IdentDistrib (fun ω => next (closure (range fun v => T v ω)) t / t)
      (fun ω => next (closure (range fun v => T v ω)) 1) P P := by
  have m1 : AEMeasurable (fun ω => next (closure (range fun v => T v ω)) t / t) P :=
    (next_thm h hβ t).1.div_const _
  have m2 := (next_thm h hβ 1).1
  refine ⟨m1, m2, ?_⟩
  have := (Measure.isProbabilityMeasure_map_iff (μ := P) m1).2 inferInstance
  have := (Measure.isProbabilityMeasure_map_iff (μ := P) m2).2 inferInstance
  refine Measure.ext_of_Iic _ _ fun u => ?_
  rw [Measure.map_apply_of_aemeasurable m1 measurableSet_Iic, Measure.map_apply_of_aemeasurable m2 measurableSet_Iic]
  have e1 : (fun ω => next (closure (range fun v => T v ω)) t / t) ⁻¹' Iic u
      = {ω | next (closure (range fun v => T v ω)) t ≤ t * u} := by
    ext ω
    simp only [mem_preimage, mem_Iic, mem_ofPred_eq, div_le_iff₀ ht, mul_comm u]
  rw [e1]
  rcases lt_or_ge u 1 with hu | hu
  · have z : ∀ (s b : ℝ≥0), b < s → P {ω | next (closure (range fun v => T v ω)) s ≤ b} = 0 := by
      intro s b hbs
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [ae_path h] with ω hω
      exact fun hc => (hbs.trans_le (le_next hω s)).not_ge hc
    rw [z t (t * u) (mul_lt_of_lt_one_right ht hu)]
    exact (z 1 u hu).symm
  have hk : (0 : ℝ≥0) < t ^ β := NNReal.rpow_pos ht
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have law := (law_scale h ht).measure_mem_eq (measurableSet_meets 1 u)
  have a : {ω | next (closure (range fun v => T v ω)) t ≤ t * u}
      =ᵐ[P] (fun ω v => (T (t ^ β * v) ω : ℝ) / t) ⁻¹' meets 1 u := by
    filter_upwards [ae_path h] with ω hω
    refine propext ?_
    change next (closure (range fun v => T v ω)) t ≤ t * u ↔ (fun v => (T (t ^ β * v) ω : ℝ) / t) ∈ meets 1 u
    rw [next_le_iff hω, mem_meets_iff (rc_scaled hω _ _),
      range_scaled (fun v => (T v ω : ℝ)) hk ht', ← meets_coe]
    constructor
    · rintro ⟨y, hy, h1, h2⟩
      refine ⟨y * (t : ℝ)⁻¹, ⟨y, hy, rfl⟩, ?_, ?_⟩
      · rwa [← div_eq_mul_inv, le_div_iff₀ ht', one_mul]
      · rw [← div_eq_mul_inv, div_le_iff₀ ht', mul_comm]
        exact_mod_cast h2
    · rintro ⟨_, ⟨y, hy, rfl⟩, h1, h2⟩
      simp only [← div_eq_mul_inv] at h1 h2
      rw [le_div_iff₀ ht', one_mul] at h1
      rw [div_le_iff₀ ht', mul_comm] at h2
      exact ⟨y, hy, h1, by exact_mod_cast h2⟩
  have b : {ω | next (closure (range fun v => T v ω)) 1 ≤ u}
      =ᵐ[P] (fun ω v => (T v ω : ℝ)) ⁻¹' meets 1 u := by
    filter_upwards [ae_path h] with ω hω
    refine propext ?_
    change next (closure (range fun v => T v ω)) 1 ≤ u ↔ (fun v => (T v ω : ℝ)) ∈ meets 1 u
    have rc : ∀ v, ContinuousWithinAt (fun v => (T v ω : ℝ)) (Ici v) v := fun v =>
      NNReal.continuous_coe.continuousAt.comp_continuousWithinAt (hω.rc v)
    rw [next_le_iff hω, mem_meets_iff rc, ← meets_coe, NNReal.coe_one]
  rw [measure_congr a, law, ← measure_congr b]
  rfl

/-! ## The exponential time -/

lemma exp_laplace {a : ℝ} (ha : 0 ≤ a) : ∫ t, Real.exp (-(a * t)) ∂expMeasure 1 = (1 + a)⁻¹ := by
  have e : expMeasure 1 = volume.withDensity (exponentialPDF 1) := rfl
  have m : Measurable (exponentialPDF 1) := (measurable_exponentialPDFReal 1).ennreal_ofReal
  rw [e, integral_withDensity_eq_integral_toReal_smul m (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have e2 : (fun t => (exponentialPDF 1 t).toReal • Real.exp (-(a * t)))
      = (Ici 0).indicator fun t => Real.exp (-(1 + a) * t) := by
    funext t
    rw [exponentialPDF_eq, smul_eq_mul]
    by_cases ht : 0 ≤ t
    · rw [indicator_of_mem (show t ∈ Ici (0 : ℝ) from ht), ite_eq_left ht,
        ENNReal.toReal_ofReal (by positivity), one_mul, one_mul, ← Real.exp_add]
      congr 1; ring
    · rw [indicator_of_notMem (show t ∉ Ici (0 : ℝ) from ht), ite_eq_right ht, ENNReal.ofReal_zero, ENNReal.toReal_zero,
        zero_mul]
  rw [e2, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    integral_exp_mul_Ioi (by linarith), mul_zero, Real.exp_zero, neg_div_neg_eq, one_div]

lemma exp_pos_ae : ∀ᵐ t ∂expMeasure 1, 0 < t := by
  have e : expMeasure 1 = volume.withDensity (exponentialPDF 1) := rfl
  have m : Measurable (exponentialPDF 1) := (measurable_exponentialPDFReal 1).ennreal_ofReal
  rw [e, ae_withDensity_iff m]
  filter_upwards [volume.ae_ne (0 : ℝ)] with t ht h
  rcases lt_or_gt_of_ne ht with h0 | h0
  · rw [exponentialPDF_eq, ite_eq_right h0.not_ge, ENNReal.ofReal_zero] at h
    exact absurd rfl h
  · exact h0

/-! ## The bounds -/

theorem core (h : Sub β P T) (hβ : β ∈ Ioo (0 : ℝ) 1) (ε : ℝ≥0) (hε : 0 < ε) (hε2 : (ε : ℝ) < 1 / 2) :
    β ^ 2 / 1024 * (ε : ℝ) ^ (1 - β) ≤ P.real {ω | (closure (range fun v => T v ω) ∩ Icc 1 (1 + ε)).Nonempty} ∧
      P.real {ω | (closure (range fun v => T v ω) ∩ Icc 1 (1 + ε)).Nonempty} ≤ 5 * (ε : ℝ) ^ (1 - β) := by
  have m1 := (next_thm h hβ 1).1
  set D : Ω → ℝ := fun ω => max 1 (m1.mk _ ω : ℝ) with hD
  have mD : Measurable D := measurable_const.max m1.measurable_mk.coe_nnreal_real
  have D1 : ∀ ω, 1 ≤ D ω := fun ω => le_max_left _ _
  have De : ∀ᵐ ω ∂P, D ω = (next (closure (range fun v => T v ω)) 1 : ℝ) := by
    filter_upwards [m1.ae_eq_mk, ae_path h] with ω h1 h2
    simp only [hD, ← h1]
    exact max_eq_right (by exact_mod_cast le_next h2 1)
  have lap : ∀ s : ℝ, 0 < s → ∫ ω, (1 + s * D ω)⁻¹ ∂P = 1 - (s / (s + 1)) ^ β := by
    intro s hs
    have := isProbabilityMeasure_expMeasure one_pos
    have D0 : ∀ ω, 0 ≤ D ω := fun ω => zero_le_one.trans (D1 ω)
    rw [← next_exp_thm h hβ hs one_pos]
    have inner : ∀ᵐ t ∂expMeasure 1, ∫ ω, Real.exp (-s * next (closure (range fun v => T v ω)) t.toNNReal) ∂P
        = ∫ ω, Real.exp (-(s * t.toNNReal * D ω)) ∂P := by
      filter_upwards [exp_pos_ae] with t ht
      have ht' : 0 < t.toNNReal := Real.toNNReal_pos.2 ht
      have m : Measurable fun y : ℝ≥0 => Real.exp (-(s * t.toNNReal * y)) := by fun_prop
      have := ((next_scale h hβ ht').comp m).integral_eq
      simp only [Function.comp_def] at this
      have e1 : ∀ ω, Real.exp (-s * next (closure (range fun v => T v ω)) t.toNNReal)
          = Real.exp (-(s * t.toNNReal * ((next (closure (range fun v => T v ω)) t.toNNReal / t.toNNReal : ℝ≥0) : ℝ))) := by
        intro ω
        have : (t.toNNReal : ℝ) ≠ 0 := by exact_mod_cast ht'.ne'
        rw [NNReal.coe_div]
        congr 1; field_simp
      rw [integral_congr_ae (ae_of_all _ e1), this]
      refine integral_congr_ae (De.mono fun ω hω => ?_)
      simp only [hω]
    have i : Integrable (Function.uncurry fun (t : ℝ) (ω : Ω) => Real.exp (-(s * t.toNNReal * D ω)))
        ((expMeasure 1).prod P) := by
      refine Integrable.of_bound ?_ 1 (ae_of_all _ fun p => ?_)
      · exact (Real.measurable_exp.comp (((measurable_fst.real_toNNReal.coe_nnreal_real.const_mul s).mul
          (mD.comp measurable_snd)).neg)).aestronglyMeasurable
      · rw [Function.uncurry, Real.norm_eq_abs, Real.abs_exp, Real.exp_le_one_iff, neg_nonpos]
        exact mul_nonneg (mul_nonneg hs.le (NNReal.coe_nonneg _)) (D0 _)
    rw [integral_congr_ae inner, integral_integral_swap i]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only
    rw [← exp_laplace (mul_nonneg hs.le (D0 ω))]
    refine integral_congr_ae ?_
    filter_upwards [exp_pos_ae] with t ht
    rw [Real.coe_toNNReal t ht.le]
    congr 1; ring
  have es : {ω | (closure (range fun v => T v ω) ∩ Icc 1 (1 + ε)).Nonempty} =ᵐ[P] {ω | D ω ≤ 1 + (ε : ℝ)} := by
    filter_upwards [De, ae_path h] with ω h1 h2
    refine propext ?_
    rw [h1, ← next_le_iff h2]
    exact_mod_cast Iff.rfl
  rw [measureReal_congr es]
  exact bounds hβ mD D1 lap (by exact_mod_cast hε) hε2

/-! ## The two statements -/

lemma small_lt_five {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1) : β ^ 2 / 1024 < 5 := by
  have : β ^ 2 ≤ 1 := pow_le_one₀ hβ.1.le hβ.2.le
  linarith

universe u

theorem overshoot_sum {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1) :
    ∃ c C : ℝ, 0 < c ∧ c < C ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Measure (ℝ≥0 × ℝ≥0)), IsPoisson N (stableInt β) P → ∀ ε : ℝ≥0, 0 < ε → (ε : ℝ) < 1 / 2 →
        c * (ε : ℝ) ^ (1 - β) ≤ P.real {ω | (subRange (N ω) ∩ Icc 1 (1 + ε)).Nonempty} ∧
          P.real {ω | (subRange (N ω) ∩ Icc 1 (1 + ε)).Nonempty} ≤ C * (ε : ℝ) ^ (1 - β) := by
  have h0 := hβ.1
  refine ⟨β ^ 2 / 1024, 5, by positivity, small_lt_five hβ, ?_⟩
  intro Ω _ P _ N hN ε hε hε2
  obtain ⟨T, hT, he⟩ := bridge hβ hN
  have es : {ω | (subRange (N ω) ∩ Icc 1 (1 + ε)).Nonempty}
      =ᵐ[P] {ω | (closure (range fun v => T v ω) ∩ Icc 1 (1 + ε)).Nonempty} := by
    filter_upwards [he] with ω h
    refine propext ?_
    rw [subRange, h]
  rw [measureReal_congr es]
  exact core hT hβ ε hε hε2

theorem overshoot {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1) :
    ∃ c C : ℝ, 0 < c ∧ c < C ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (c₀ : ℝ) (T : ℝ≥0 → Ω → ℝ), 0 < c₀ → IsStableSub β c₀ T P → ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
        c * ε ^ (1 - β) ≤ P.real {ω | (closure (range fun v => T v ω) ∩ Icc 1 (1 + ε)).Nonempty} ∧
          P.real {ω | (closure (range fun v => T v ω) ∩ Icc 1 (1 + ε)).Nonempty} ≤ C * ε ^ (1 - β) := by
  have h0 := hβ.1
  refine ⟨β ^ 2 / 1024, 5, by positivity, small_lt_five hβ, ?_⟩
  intro Ω _ P _ c₀ T hc₀ hT ε hε hε2
  set k : ℝ≥0 := c₀.toNNReal with hk
  have hk0 : 0 < k := Real.toNNReal_pos.2 hc₀
  have hkc : (k : ℝ) = c₀ := Real.coe_toNNReal _ hc₀.le
  obtain ⟨Ω', _, P', N', _, -, hN'⟩ := MoT.Pf.S02_B3.exists_subordinator β
  obtain ⟨T', hT', -⟩ := bridge hβ hN'
  -- measurable versions of `T` in the normalised clock
  set Y : ℝ≥0 → Ω → ℝ := fun v => (hT.meas (v / k)).mk _ with hY
  have mY : ∀ v, Measurable (Y v) := fun v => (hT.meas (v / k)).measurable_mk
  have eY : ∀ v, (fun ω => T (v / k) ω) =ᵐ[P] Y v := fun v => (hT.meas (v / k)).ae_eq_mk
  have eI : ∀ a b, (fun ω => T (b / k) ω - T (a / k) ω) =ᵐ[P] fun ω => Y b ω - Y a ω := fun a b => by
    filter_upwards [eY a, eY b] with ω h1 h2
    rw [h1, h2]
  have nonneg : ∀ᵐ ω ∂P, ∀ v, 0 ≤ T v ω := by
    filter_upwards [hT.mono, hT.zero] with ω h1 h2 v
    exact h2 ▸ h1 (show (0 : ℝ≥0) ≤ v from zero_le)
  have law : IdentDistrib (fun ω v => Y v ω) (fun ω v => (T' v ω : ℝ)) P P' := by
    refine MoT.Pf.S02_B3bL.identDistrib_of_increments (X := Y) (Y := fun v ω => (T' v ω : ℝ)) mY
      (meas_real hT') ?_ hT'.stable.indep ?_ hT'.stable.zero fun a b hab => ?_
    · intro n t ht
      have := hT.indep n (fun i => t i / k) (fun i j hij => div_le_div_of_nonneg_right (ht hij) zero_le)
      exact this.congr fun i => eI _ _
    · filter_upwards [hT.zero, eY 0] with ω h1 h2
      rw [← h2, zero_div, h1]
    · set w : ℝ≥0 := (b - a) / k with hw
      have hab' : a / k ≤ b / k := div_le_div_of_nonneg_right hab zero_le
      have st := hT.stat (a / k) (b / k) hab'
      rw [← NNReal.sub_div, ← hw] at st
      have id1 : IdentDistrib (fun ω => Y b ω - Y a ω) (fun ω => T w ω) P P :=
        (IdentDistrib.of_ae_eq st.aemeasurable_fst (eI a b)).symm.trans st
      have m2 : Measurable fun ω => T' b ω - T' a ω := (hT'.meas _).sub (hT'.meas _)
      have m1 : AEMeasurable (fun ω => (T w ω).toNNReal) P := (hT.meas w).real_toNNReal
      have e2 : ∀ᵐ ω ∂P', ((T' b ω - T' a ω : ℝ≥0) : ℝ) = (T' b ω : ℝ) - T' a ω := by
        filter_upwards [hT'.good] with ω hω
        rw [NNReal.coe_sub (hω.1.monotone hab)]
      have eq : P.map (fun ω => (T w ω).toNNReal) = P'.map (fun ω => T' b ω - T' a ω) := by
        have := (Measure.isProbabilityMeasure_map_iff (μ := P) m1).2 inferInstance
        have := (Measure.isProbabilityMeasure_map_iff (μ := P') m2.aemeasurable).2 inferInstance
        refine MoT.Pf.S02_Lap.ext_of_laplace fun s hs => ?_
        have hm : Measurable fun x : ℝ≥0 => Real.exp (-(s * x)) := by fun_prop
        rw [integral_map m1 hm.aestronglyMeasurable, integral_map m2.aemeasurable hm.aestronglyMeasurable]
        have l1 : ∫ ω, Real.exp (-(s * ((T w ω).toNNReal : ℝ))) ∂P = ∫ ω, Real.exp (-s * T w ω) ∂P := by
          refine integral_congr_ae (nonneg.mono fun ω h => ?_)
          simp only [Real.coe_toNNReal _ (h w), neg_mul]
        have l2 : ∫ ω, Real.exp (-(s * ((T' b ω - T' a ω : ℝ≥0) : ℝ))) ∂P'
            = ∫ ω, Real.exp (-(s * ((T' b ω : ℝ) - T' a ω))) ∂P' :=
          integral_congr_ae (e2.mono fun ω h => by simp only [h])
        rw [l1, l2, hT.laplace w s hs.le, stat_lap hT' hab hs.le, hw, NNReal.coe_div, hkc,
          mul_div_cancel₀ _ hc₀.ne']
      have id2 : IdentDistrib (fun ω => (T w ω).toNNReal) (fun ω => T' b ω - T' a ω) P P' :=
        ⟨m1, m2.aemeasurable, eq⟩
      have id3 := id2.comp measurable_coe_nnreal_real
      have e1 : (fun ω => ((T w ω).toNNReal : ℝ)) =ᵐ[P] fun ω => T w ω :=
        nonneg.mono fun ω h => Real.coe_toNNReal _ (h w)
      exact id1.trans ((IdentDistrib.of_ae_eq id3.aemeasurable_fst e1).symm.trans
        (id3.trans (IdentDistrib.of_ae_eq id3.aemeasurable_snd e2)))
  have es : {ω | (closure (range fun v => T v ω) ∩ Icc 1 (1 + ε)).Nonempty}
      =ᵐ[P] (fun ω v => Y v ω) ⁻¹' meets 1 (1 + ε) := by
    have eD : ∀ᵐ ω ∂P, ∀ p, T (dd p / k) ω = Y (dd p) ω := ae_all_iff.2 fun p => eY (dd p)
    filter_upwards [hT.cadlag, eD] with ω h1 h2
    refine propext ?_
    change (closure (range fun v => T v ω) ∩ Icc 1 (1 + ε)).Nonempty ↔ (fun v => Y v ω) ∈ meets 1 (1 + ε)
    have rc : ∀ v, ContinuousWithinAt (fun v => T (v / k) ω) (Ici v) v := fun v =>
      (continuousWithinAt_Ioi_iff_Ici.1 (h1.isRightContinuous (v / k))).comp (f := fun v => v / k)
        (by fun_prop) fun w hw => div_le_div_of_nonneg_right (show v ≤ w from hw) zero_le
    have er : (range fun v => T (v / k) ω) = range fun v => T v ω :=
      (show Function.Surjective fun v : ℝ≥0 => v / k from fun w => ⟨w * k, mul_div_cancel_right₀ w hk0.ne'⟩).range_comp
        fun v => T v ω
    have ee : (fun v => T (v / k) ω) ∈ meets 1 (1 + ε) ↔ (fun v => Y v ω) ∈ meets 1 (1 + ε) := by
      simp only [meets, mem_ofPred_eq, h2]
    rw [← ee, mem_meets_iff rc, er]
  have eT : {ω' | (closure (range fun v => T' v ω') ∩ Icc 1 (1 + ε.toNNReal)).Nonempty}
      =ᵐ[P'] (fun ω v => (T' v ω : ℝ)) ⁻¹' meets 1 (1 + ε) := by
    filter_upwards [ae_path hT'] with ω hω
    refine propext ?_
    change (closure (range fun v => T' v ω) ∩ Icc 1 (1 + ε.toNNReal)).Nonempty
      ↔ (fun v => (T' v ω : ℝ)) ∈ meets 1 (1 + ε)
    have rc : ∀ v, ContinuousWithinAt (fun v => (T' v ω : ℝ)) (Ici v) v := fun v =>
      NNReal.continuous_coe.continuousAt.comp_continuousWithinAt (hω.rc v)
    rw [mem_meets_iff rc, ← meets_coe, NNReal.coe_add, NNReal.coe_one, Real.coe_toNNReal _ hε.le]
  have eq : P.real {ω | (closure (range fun v => T v ω) ∩ Icc 1 (1 + ε)).Nonempty}
      = P'.real {ω' | (closure (range fun v => T' v ω') ∩ Icc 1 (1 + ε.toNNReal)).Nonempty} := by
    rw [measureReal_congr es, measureReal_congr eT]
    exact congrArg ENNReal.toReal (law.measure_mem_eq (measurableSet_meets _ _))
  rw [eq]
  have := core hT' hβ ε.toNNReal (Real.toNNReal_pos.2 hε) (by rwa [Real.coe_toNNReal _ hε.le])
  rwa [Real.coe_toNNReal _ hε.le] at this

end MoT.Pf.S22_C2
