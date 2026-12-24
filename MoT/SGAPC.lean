import MoT.SGAP
import MoT.SGAPA
import MoT.SGAPB

/-!
# The two descriptions of a stable process are the same

`SGAP.isAsymStable_iff`: a Lévy process is stable of index `p ∈ (1,2)` with only upward jumps and not zero, iff `E e^{-qX_t} = e^{c t q^p}`
for some `c > 0`. The way from the words to the exponent: along the grid of mesh `2^{-m}` the walk with the steps cut at `-1` agrees
with `X` for large `m`; it goes below `-a` with small probability, so `E e^{-lX_1} ≤ 3` for one `l > 0` (`walk_bound`, Fatou).
By scaling and independence `t ↦ E e^{-t^{1/p} X_1}` is multiplicative, so it is `e^{ct}`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace MoT.SGAP

open MoT.Lev

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ}

/-- The grid of mesh `2^{-m}`. -/
def grid (m i : ℕ) : ℝ≥0 := (i : ℝ≥0) / 2 ^ m

lemma grid_mono (m : ℕ) : Monotone (grid m) := fun i j h => by unfold grid; gcongr

lemma grid_step (m i : ℕ) : grid m (i + 1) - grid m i = 1 / 2 ^ m := by
  rw [grid, grid, ← tsub_div]; push_cast; rw [add_tsub_cancel_left]

lemma grid_le {m i : ℕ} (h : i ≤ 2 ^ m) : grid m i ≤ 1 := by
  rw [grid, div_le_one (by positivity)]; exact_mod_cast h

lemma grid_end (m : ℕ) : grid m (2 ^ m) = 1 := by
  rw [grid]; push_cast; exact div_self (by positivity)

/-- The steps along the grid, cut at `-1`. -/
def stp (X : ℝ≥0 → Ω → ℝ) (m i : ℕ) (ω : Ω) : ℝ := max (X (grid m (i + 1)) ω - X (grid m i) ω) (-1)

/-- One step along the grid is less than `-1`. -/
def bad (X : ℝ≥0 → Ω → ℝ) (m : ℕ) : Set Ω := ⋃ i ∈ Finset.range (2 ^ m), {ω | X (grid m (i + 1)) ω - X (grid m i) ω < -1}

/-- The path is at most `-B` at a point of a grid. -/
def low (X : ℝ≥0 → Ω → ℝ) (B : ℕ) : Set Ω := ⋃ m : ℕ, ⋃ i ∈ Finset.range (2 ^ m + 1), {ω | X (grid m i) ω ≤ -(B : ℝ)}

omit mΩ in
lemma sum_stp {m : ℕ} {ω : Ω} (h : ω ∉ bad X m) {k : ℕ} (hk : k ≤ 2 ^ m) :
    ∑ i ∈ Finset.range k, stp X m i ω = X (grid m k) ω - X (grid m 0) ω := by
  rw [← Finset.sum_range_sub (fun i => X (grid m i) ω) k]
  refine Finset.sum_congr rfl fun i hi => max_eq_left (not_lt.1 fun hlt => h ?_)
  exact mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 ((Finset.mem_range.1 hi).trans_le hk))) hlt

lemma measurable_stp (hXm : ∀ t, Measurable (X t)) (m i : ℕ) : Measurable (stp X m i) :=
  ((hXm _).sub (hXm _)).max measurable_const

omit [IsProbabilityMeasure P] in
lemma map_stp (hX : IsLevy X P) (m i : ℕ) : P.map (stp X m i) = P.map fun ω => max (X (1 / 2 ^ m) ω) (-1) := by
  have h := (hX.stat _ _ (grid_mono m i.le_succ)).comp (u := fun z : ℝ => max z (-1)) (measurable_id.max measurable_const)
  rw [Nat.succ_eq_add_one, grid_step] at h
  exact h.map_eq

omit [IsProbabilityMeasure P] in
lemma indep_stp (hX : IsLevy X P) (m : ℕ) : iIndepFun (stp X m) P :=
  (hX.indep.nat (grid_mono m)).comp (fun _ z => max z (-1)) fun _ => measurable_id.max measurable_const

omit [IsProbabilityMeasure P] in
lemma ae_not_bad (hc : ∀ᵐ ω ∂P, IsCadlag (path X ω)) (hj : ∀ᵐ ω ∂P, ∀ t, 0 ≤ jump (path X ω) t) :
    ∀ᵐ ω ∂P, ∀ᶠ m in atTop, ω ∉ bad X m := by
  filter_upwards [hc, hj] with ω h1 h2
  obtain ⟨δ, hδ, H⟩ := exists_mesh h1 h2 1
  have h3 : Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ m) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  filter_upwards [h3.eventually_lt_const hδ] with m hm hb
  simp only [bad, mem_iUnion, Finset.mem_range, exists_prop] at hb
  obtain ⟨i, hi, hlt⟩ := hb
  have hle := grid_mono m i.le_succ
  refine absurd (H (grid m i) (grid m (i + 1)) (grid_le hi.le) hle ?_) (not_lt.2 (le_of_lt hlt))
  rw [← NNReal.coe_sub hle, grid_step]
  simpa using hm

/-- **One exponential moment.** -/
theorem exists_moment (hX : IsLevy X P) (hj : ∀ᵐ ω ∂P, ∀ t, 0 ≤ jump (path X ω) t) (hXm : ∀ t, Measurable (X t)) :
    ∃ l : ℝ, 0 < l ∧ ∫⁻ ω, ENNReal.ofReal (Real.exp (-(l * X 1 ω))) ∂P ≤ 3 := by
  have hbm : ∀ m, MeasurableSet (bad X m) := fun m =>
    Finset.measurableSet_biUnion _ fun i _ => measurableSet_lt ((hXm _).sub (hXm _)) measurable_const
  have hlm : ∀ B, MeasurableSet (low X B) := fun B =>
    .iUnion fun m => Finset.measurableSet_biUnion _ fun i _ => measurableSet_le (hXm _) measurable_const
  have hnb := ae_not_bad hX.cadlag hj
  have h1 : Tendsto (fun m => P (bad X m)) atTop (𝓝 0) := by
    rw [← measure_empty (μ := P)]
    refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop .empty hbm (hnb.mono fun ω h => ?_)
    exact h.mono fun m hm => ⟨fun h => absurd h hm, fun h => h.elim⟩
  have h2 : Tendsto (fun B => P (low X B)) atTop (𝓝 0) := by
    rw [← measure_empty (μ := P)]
    refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop .empty hlm (hX.cadlag.mono fun ω h => ?_)
    obtain ⟨B₀, hB₀⟩ := exists_lower h 1
    filter_upwards [eventually_ge_atTop B₀] with B hB
    refine ⟨fun hω => ?_, fun h => h.elim⟩
    simp only [low, mem_iUnion, Finset.mem_range, exists_prop] at hω
    obtain ⟨m, i, hi, hle⟩ := hω
    have h3 : -(B₀ : ℝ) < X (grid m i) ω := hB₀ _ (grid_le (Nat.lt_succ_iff.1 hi))
    have h4 : (B₀ : ℝ) ≤ B := by exact_mod_cast hB
    have h5 : X (grid m i) ω ≤ -(B : ℝ) := hle
    linarith
  have h6 : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 6) := ENNReal.ofReal_pos.2 (by norm_num)
  obtain ⟨B, hB⟩ := (h2.eventually_le_const h6).exists
  have hB1 : (0 : ℝ) < (B : ℝ) + 1 := by positivity
  set l : ℝ := Real.log (3 / 2) / (B + 1) with hl
  have hl0 : 0 < l := div_pos (Real.log_pos (by norm_num)) hB1
  have hla : Real.exp (l * (B + 1)) = 3 / 2 := by rw [hl, div_mul_cancel₀ _ hB1.ne', Real.exp_log (by norm_num)]
  refine ⟨l, hl0, ?_⟩
  set F : ℕ → Ω → ℝ≥0∞ := fun m ω => ∏ i ∈ Finset.range (2 ^ m), ENNReal.ofReal (Real.exp (-(l * stp X m i ω))) with hF
  have hFm : ∀ m, Measurable (F m) := fun m =>
    Finset.measurable_prod _ fun i _ => ((measurable_stp hXm m i).const_mul l).neg.exp.ennreal_ofReal
  have hF3 : ∀ᶠ m in atTop, ∫⁻ ω, F m ω ∂P ≤ 3 := by
    filter_upwards [h1.eventually_le_const h6] with m hm
    set μ : Measure ℝ := P.map fun ω => max (X (1 / 2 ^ m) ω) (-1) with hμ
    have hmm : Measurable fun ω => max (X (1 / 2 ^ m) ω) (-1) := (hXm _).max measurable_const
    have : IsProbabilityMeasure μ := ⟨by rw [hμ, Measure.map_apply hmm .univ, preimage_univ, measure_univ]⟩
    have hμ1 : ∀ᵐ z ∂μ, -1 ≤ z := by
      rw [hμ, ae_map_iff hmm.aemeasurable measurableSet_Ici]
      exact Eventually.of_forall fun ω => le_max_right _ _
    have he : ∀ i, ∫⁻ ω, ENNReal.ofReal (Real.exp (-(l * stp X m i ω))) ∂P = lap μ l := fun i => by
      rw [lap, hμ, ← map_stp hX m i, lintegral_map (by fun_prop) (measurable_stp hXm m i)]
    have hprod : ∫⁻ ω, F m ω ∂P = lap μ l ^ (2 ^ m) := by
      have h := lintegral_prod_eq_prod_lintegral_of_indepFun (Finset.range (2 ^ m))
        (fun i ω => ENNReal.ofReal (Real.exp (-(l * stp X m i ω))))
        ((indep_stp hX m).comp (fun _ z => ENNReal.ofReal (Real.exp (-(l * z)))) fun _ => by fun_prop)
        fun i => ((measurable_stp hXm m i).const_mul l).neg.exp.ennreal_ofReal
      rw [hF, h, Finset.prod_congr rfl fun i _ => he i, Finset.prod_const, Finset.card_range]
    rw [hprod]
    refine walk_bound B.cast_nonneg hl0.le hla hμ1 (2 ^ m) ?_
    have hlaw : P.map (fun ω (i : Fin (2 ^ m)) => stp X m i ω) = Measure.pi fun _ : Fin (2 ^ m) => μ := by
      have h := (indep_stp hX m).precomp (g := fun i : Fin (2 ^ m) => (i : ℕ)) Fin.val_injective
      rw [iIndepFun.map_fun_eq_pi_map (f := fun (i : Fin (2 ^ m)) ω => stp X m i ω)
        (fun i => (measurable_stp hXm m i).aemeasurable) h]
      exact congrArg _ (funext fun i => map_stp hX m i)
    have hHm : MeasurableSet {v : Fin (2 ^ m) → ℝ | Hit B (2 ^ m) v 0} :=
      (measurable_id.prodMk measurable_const) (measurableSet_hit (B : ℝ) (2 ^ m))
    have hsm : Measurable fun ω (i : Fin (2 ^ m)) => stp X m i ω := measurable_pi_iff.2 fun i => measurable_stp hXm m i
    rw [← hlaw, Measure.map_apply hsm hHm]
    calc _ ≤ P (low X B ∪ bad X m) := by
          refine measure_mono_ae ?_
          filter_upwards [hX.zero] with ω h0 hω
          by_contra hn
          have hn1 : ω ∉ low X B := fun h => hn (Or.inl h)
          have hn2 : ω ∉ bad X m := fun h => hn (Or.inr h)
          have hω' : Hit B (2 ^ m) (fun i => stp X m (0 + i) ω) 0 := by simp only [zero_add]; exact hω
          obtain ⟨k, hk, hs⟩ := exists_of_hit (fun i => stp X m i ω) (2 ^ m) 0 0 hω'
          simp only [zero_add] at hs
          have hg0 : grid m 0 = 0 := by simp [grid]
          rw [sum_stp hn2 hk, hg0, h0, sub_zero] at hs
          exact hn1 (mem_iUnion.2 ⟨m, mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_iff.2 hk))) hs⟩)
      _ ≤ ENNReal.ofReal (1 / 6) + ENNReal.ofReal (1 / 6) := (measure_union_le _ _).trans (add_le_add hB hm)
      _ = _ := by rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (-(l * X 1 ω))) ∂P = ∫⁻ ω, liminf (fun m => F m ω) atTop ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [hnb, hX.zero] with ω h h0
        refine (Tendsto.liminf_eq (tendsto_const_nhds.congr' ?_)).symm
        filter_upwards [h] with m hm
        have hg0 : grid m 0 = 0 := by simp [grid]
        have hs := sum_stp hm le_rfl
        rw [grid_end, hg0, h0, sub_zero] at hs
        rw [hF]
        simp only
        rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le, ← Real.exp_sum, Finset.sum_neg_distrib,
          ← Finset.mul_sum, hs]
    _ ≤ liminf (fun m => ∫⁻ ω, F m ω ∂P) atTop := lintegral_liminf_le hFm
    _ ≤ liminf (fun _ : ℕ => (3 : ℝ≥0∞)) atTop := liminf_le_liminf hF3
    _ = 3 := liminf_const 3

/-- `E e^{-lX_1}`. -/
def phi (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (l : ℝ) : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal (Real.exp (-(l * X 1 ω))) ∂P

variable {p : ℝ}

omit [IsProbabilityMeasure P] in
lemma phi_scale (hp : 0 < p) (hX : IsStable p X P) (t : ℝ≥0) (l : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-(l * X t ω))) ∂P = phi X P (l * (t : ℝ) ^ (1 / p)) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [phi, NNReal.coe_zero, Real.zero_rpow (one_div_pos.2 hp).ne']
    refine lintegral_congr_ae (hX.zero.mono fun ω h => ?_)
    simp [h]
  have ht' : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
  have hm : Measurable fun z : ℝ => ENNReal.ofReal (Real.exp (-(l * (t : ℝ) ^ (1 / p) * z))) := by fun_prop
  have h := ((hX.scale t (pos_iff_ne_zero.2 ht)).comp hm).lintegral_eq
  rw [phi]
  refine Eq.trans (lintegral_congr fun ω => ?_) h
  simp only [Function.comp_apply]
  have e : (t : ℝ) ^ (1 / p) * (t : ℝ) ^ (-1 / p) = 1 := by
    rw [← Real.rpow_add ht', show 1 / p + -1 / p = 0 by ring, Real.rpow_zero]
  rw [show l * (t : ℝ) ^ (1 / p) * ((t : ℝ) ^ (-1 / p) * X t ω) = l * ((t : ℝ) ^ (1 / p) * (t : ℝ) ^ (-1 / p)) * X t ω by ring, e, mul_one]

omit [IsProbabilityMeasure P] in
lemma phi_mul (hp : 0 < p) (hX : IsStable p X P) (s t : ℝ≥0) :
    phi X P (((s + t : ℝ≥0) : ℝ) ^ (1 / p)) = phi X P ((s : ℝ) ^ (1 / p)) * phi X P ((t : ℝ) ^ (1 / p)) := by
  have h : ∀ u : ℝ≥0, phi X P ((u : ℝ) ^ (1 / p)) = ∫⁻ ω, ENNReal.ofReal (Real.exp (-(1 * X u ω))) ∂P := fun u => by
    rw [phi_scale hp hX u 1, one_mul]
  have hm : Measurable fun z : ℝ => ENNReal.ofReal (Real.exp (-(1 * z))) := by fun_prop
  have hst := hX.stat s (s + t) le_self_add
  rw [add_tsub_cancel_left] at hst
  have hi := (hX.indep.indepFun_eval_sub zero_le (le_self_add : s ≤ s + t) hX.zero).comp hm hm
  have h2 : ∫⁻ ω, ENNReal.ofReal (Real.exp (-(1 * X t ω))) ∂P = ∫⁻ ω, ENNReal.ofReal (Real.exp (-(1 * (X (s + t) ω - X s ω)))) ∂P :=
    (hst.comp hm).lintegral_eq.symm
  rw [h, h, h, h2]
  refine Eq.trans ?_ (lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'' (hm.comp_aemeasurable (hX.meas s))
    (hm.comp_aemeasurable hst.aemeasurable_fst) hi)
  refine lintegral_congr fun ω => ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2; ring

/-- **From the words of the paper to the Laplace exponent.** -/
theorem exists_isPosStable (hp : 1 < p ∧ p < 2) (hX : IsAsymStable p X P) : ∃ c : ℝ, 0 < c ∧ IsPosStable p c X P := by
  have hp0 : 0 < p := by linarith [hp.1]
  obtain ⟨l, hl, hl3⟩ : ∃ l : ℝ, 0 < l ∧ phi X P l ≤ 3 := by
    obtain ⟨Y, hYm, hXY⟩ := Pf.S27_F1.exists_modification hX.meas hX.cadlag
    have ht : ∀ t, X t =ᵐ[P] Y t := fun t => hXY.mono fun ω h => congrFun h t
    have hY : IsLevy Y P :=
      { meas := fun t => (hYm t).aemeasurable
        zero := by filter_upwards [ht 0, hX.zero] with ω h h0; rw [← h, h0]
        indep := fun n t htm => (hX.indep n t htm).congr fun i => (ht _).sub (ht _)
        stat := fun s t hst => ((IdentDistrib.of_ae_eq ((hX.meas t).sub (hX.meas s)) ((ht t).sub (ht s))).symm.trans
          (hX.stat s t hst)).trans (IdentDistrib.of_ae_eq (hX.meas _) (ht _))
        cadlag := by filter_upwards [hXY, hX.cadlag] with ω h h1; rwa [← h] }
    obtain ⟨l, hl, h⟩ := exists_moment hY (by filter_upwards [hXY, hX.jumps] with ω h h1; rwa [← h]) hYm
    refine ⟨l, hl, le_of_eq_of_le (lintegral_congr_ae ((ht 1).mono fun ω h => ?_)) h⟩
    simp only [h]
  have hroot : ∀ l : ℝ, 0 ≤ l → (l ^ p) ^ (1 / p) = l := fun l hl => by
    rw [← Real.rpow_mul hl, mul_one_div_cancel hp0.ne', Real.rpow_one]
  obtain ⟨c, hc⟩ := exists_exponent (g := fun t => phi X P ((t : ℝ) ^ (1 / p))) (phi_mul hp0 hX.toIsStable)
    (fun t h => by
      have hm : AEMeasurable (fun ω => ENNReal.ofReal (Real.exp (-((t : ℝ) ^ (1 / p) * X 1 ω)))) P :=
        ((hX.meas 1).const_mul _).neg.exp.ennreal_ofReal
      have h1 := (lintegral_eq_zero_iff' hm).1 h
      obtain ⟨ω, hω⟩ := h1.exists
      exact absurd hω (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne')
    (t₀ := (l ^ p).toNNReal) (Real.toNNReal_pos.2 (Real.rpow_pos_of_pos hl p))
    (by
      rw [Real.coe_toNNReal _ (Real.rpow_nonneg hl.le p), hroot l hl.le]
      exact ne_top_of_le_ne_top (by norm_num) hl3)
    (fun t ht => by
      simp only [NNReal.coe_one, Real.one_rpow]
      have h1 : (t : ℝ) ^ (1 / p) ≤ 1 := Real.rpow_le_one t.coe_nonneg (by exact_mod_cast ht) (one_div_pos.2 hp0).le
      have h0 : 0 ≤ (t : ℝ) ^ (1 / p) := Real.rpow_nonneg t.coe_nonneg _
      calc phi X P ((t : ℝ) ^ (1 / p)) ≤ ∫⁻ ω, (1 + ENNReal.ofReal (Real.exp (-(1 * X 1 ω)))) ∂P := by
            refine lintegral_mono fun ω => ?_
            rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (Real.exp_pos _).le]
            refine ENNReal.ofReal_le_ofReal ?_
            rcases le_total 0 (X 1 ω) with hx | hx
            · exact (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg h0 hx))).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
            · exact (Real.exp_le_exp.2 (by nlinarith)).trans (le_add_of_nonneg_left zero_le_one)
        _ = 1 + phi X P 1 := by rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]; rfl)
  have hL : ∀ (t : ℝ≥0) (l : ℝ), 0 ≤ l → ∫ ω, Real.exp (-l * X t ω) ∂P = Real.exp (c * t * l ^ p) := fun t l hl => by
    have h1 := hc ((l ^ p).toNNReal * t)
    simp only [NNReal.coe_mul, Real.coe_toNNReal _ (Real.rpow_nonneg hl p)] at h1
    rw [Real.mul_rpow (Real.rpow_nonneg hl p) t.coe_nonneg, hroot l hl, ← phi_scale hp0 hX.toIsStable] at h1
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => (Real.exp_pos _).le)
      ((hX.meas t).const_mul _).exp.aestronglyMeasurable]
    simp only [neg_mul]
    rw [h1, ENNReal.toReal_ofReal (Real.exp_pos _).le]
    congr 1; ring
  refine ⟨c, exponent_pos (Y := X 1) hp.1 (fun l hl => ?_) hX.nontriv, hX.toIsLevy, hL⟩
  have := hL 1 l hl
  rwa [NNReal.coe_one, mul_one] at this

open scoped Real Classical in
/-- **The words of the paper (scaling, jumps of one sign, not zero) and the Laplace exponent say the same**, `1 < p < 2`. -/
theorem isAsymStable_iff : ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {p : ℝ} (hp : 1 < p ∧ p < 2) {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P],
    IsAsymStable p X P ↔ ∃ c : ℝ, 0 < c ∧ IsPosStable p c X P := fun hp =>
  ⟨fun h => exists_isPosStable hp h, fun ⟨_, hc, h⟩ => isAsymStable_of_isPosStable hp hc h⟩

end MoT.SGAP
