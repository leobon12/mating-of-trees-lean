import MoT.Pf.S01_E2
import MoT.Pf.S17_N17Wc

/-!
# Node 17.N17.W, the norm of three-dimensional Brownian motion from a point

For `v ≠ 0` and `r = |v|`, the law of `t ↦ |v + w_{t ∧ ℓ}|` is that of `r + β_{· ∧ ℓ}`, where the law of `β` is Brownian motion with
the density `(r + β_ℓ)/r` on the event that `r + β` stays nonnegative on `[0, ℓ]`. The inequality `≤` comes from the finitely many
times of `MoT.Pf.S01_E2.walk_bound`; the total mass of the right side is at most one, by a random walk argument.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real symmDiff Classical

namespace MoT.Pf.S17_N17W

open MoT.Pf.S01_E2 (walk_bound law_incr law_incr3 psum_incr psum steps incr nrm aemeasurable_incr measurable_nrm psum_apply
  psum_last measurable_psum)

/-! ### The canonical Brownian motions -/

/-- Three independent Brownian motions. -/
abbrev W3 : Measure (Fin 3 → HalfPath) := Measure.pi fun _ => wiener

theorem bm1 : IsPreBrownianReal (fun t (b : HalfPath) => b t) wiener := isWiener_wiener.toIsPreBrownianReal

theorem bm3 (i : Fin 3) : IsPreBrownianReal (fun t (w : Fin 3 → HalfPath) => w i t) W3 := by
  refine ⟨fun I => ?_⟩
  exact (bm1.hasLaw I).comp ((measurePreserving_eval (fun _ : Fin 3 => wiener) i).hasLaw)

theorem indep3 : iIndepFun (fun i (w : Fin 3 → HalfPath) t => w i t) W3 := by
  have := iIndepFun_pi (μ := fun _ : Fin 3 => wiener) (X := fun _ (b : HalfPath) (t : ℝ≥0) => b t)
    (fun _ => (measurable_pi_iff.2 meas_eval).aemeasurable)
  exact this

theorem meas_nrm_path (v : Fin 3 → ℝ) (t : ℝ≥0) : Measurable fun w : Fin 3 → HalfPath => nrm fun i => v i + w i t :=
  measurable_nrm.comp (measurable_pi_iff.2 fun i => ((meas_eval t).comp (measurable_pi_apply i)).const_add _)

/-! ### Finitely many times -/

/-- The inequality at finitely many times, the last of which is `ℓ`. -/
theorem fin_bound (v : Fin 3 → ℝ) (hv : v ≠ 0) (ℓ : ℝ≥0) (K : Finset ℝ≥0) (hℓ : ℓ ∈ K) (hK : ∀ k ∈ K, k ≤ ℓ)
    (F : (K → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ w, F (fun k => nrm fun i => v i + w i k) ∂W3 ≤
      ∫⁻ b, F (fun k => nrm v + b k) * (if ∀ k ∈ K, 0 ≤ nrm v + b k then ENNReal.ofReal ((nrm v + b ℓ) / nrm v) else 0)
        ∂wiener := by
  classical
  set x := nrm v with hxdef
  have hx : 0 < x := by rw [hxdef, nrm, norm_pos_iff, Ne, WithLp.toLp_eq_zero]; exact hv
  obtain ⟨n, hn⟩ : ∃ n, K.card = n + 1 := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero_of_mem hℓ)
  set e : Fin (n + 1) ≃o K := K.orderIsoOfFin hn with he
  set t : Fin (n + 1) → ℝ≥0 := fun i => (e i : ℝ≥0) with ht
  have htm : Monotone t := fun i j hij => e.monotone hij
  have hlast : t (Fin.last n) = ℓ := by
    refine le_antisymm (hK _ (e (Fin.last n)).2) ?_
    have h1 := e.monotone (Fin.le_last (e.symm ⟨ℓ, hℓ⟩))
    rw [e.apply_symm_apply] at h1
    exact h1
  set f : (Fin (n + 1) → ℝ) → ℝ≥0∞ := fun r => F (fun k => r (e.symm k)) * (if ∀ i, 0 ≤ r i then 1 else 0) with hf
  have mf : Measurable f := by
    refine (hF.comp (measurable_pi_iff.2 fun k => measurable_pi_apply _)).mul (Measurable.ite ?_ measurable_const
      measurable_const)
    rw [show {r : Fin (n + 1) → ℝ | ∀ i, 0 ≤ r i} = ⋂ i, {r | 0 ≤ r i} by ext r; simp]
    exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)
  have key := walk_bound (n + 1) v hv (steps t) f mf
  rw [← law_incr3 bm3 indep3 htm, ← law_incr bm1 htm, ← hxdef] at key
  have mI : AEMeasurable (fun (w : Fin 3 → HalfPath) i j => incr (fun s (w : Fin 3 → HalfPath) => w j s) t w i) W3 :=
    .of_eval fun i => .of_eval fun j => (aemeasurable_incr (bm3 j) t).eval i
  have mI1 := aemeasurable_incr bm1 t
  have mL : Measurable fun z : Fin (n + 1) → Fin 3 → ℝ => f fun i => nrm (v + psum (n + 1) z i) :=
    mf.comp (measurable_pi_iff.2 fun i => measurable_nrm.comp
      (((measurable_pi_apply i).comp (measurable_psum (n + 1))).const_add v))
  have mR : Measurable fun z : Fin (n + 1) → ℝ =>
      f (fun i => x + psum (n + 1) z i) * ENNReal.ofReal (x + ∑ i, z i) :=
    (mf.comp (measurable_pi_iff.2 fun i =>
      ((measurable_pi_apply i).comp (measurable_psum (n + 1))).const_add x)).mul
      (Measurable.ennreal_ofReal (by fun_prop))
  rw [lintegral_map' mL.aemeasurable mI, lintegral_map' mR.aemeasurable mI1] at key
  have h0W : ∀ᵐ w ∂W3, ∀ j, w j 0 = 0 := ae_all_iff.2 fun j => (bm3 j).eval_zero_ae_eq_zero
  have L : ∫⁻ w, F (fun k => nrm fun i => v i + w i k) ∂W3
      = ∫⁻ w, f (fun i => nrm (v + psum (n + 1) (fun i j => incr (fun s (w : Fin 3 → HalfPath) => w j s) t w i) i)) ∂W3 := by
    refine lintegral_congr_ae ?_
    filter_upwards [h0W] with w h0
    have e1 : (fun i => nrm (v + psum (n + 1) (fun i j => incr (fun s (w : Fin 3 → HalfPath) => w j s) t w i) i))
        = fun i => nrm fun j => v j + w j (t i) := by
      funext i
      refine congrArg nrm (funext fun j => ?_)
      rw [Pi.add_apply, psum_apply, psum_incr (B := fun s (w : Fin 3 → HalfPath) => w j s) t (h0 j)]
    rw [e1]
    have e2 : (fun k : K => nrm fun j => v j + w j (t (e.symm k))) = fun k : K => nrm fun j => v j + w j k := by
      funext k
      simp only [ht, e.apply_symm_apply]
    have e3 : ∀ i, 0 ≤ nrm fun j => v j + w j (t i) := fun i => norm_nonneg _
    simp only [hf, e2, e3, implies_true, if_true, mul_one]
  rw [L]
  refine key.trans (le_of_eq ?_)
  rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hx).ne')]
  refine lintegral_congr_ae ?_
  filter_upwards [bm1.eval_zero_ae_eq_zero] with b h0
  have e1 : (fun i => x + psum (n + 1) (incr (fun s (b : HalfPath) => b s) t b) i) = fun i => x + b (t i) := by
    funext i
    rw [psum_incr (B := fun s (b : HalfPath) => b s) t h0]
  have e2 : x + ∑ i, incr (fun s (b : HalfPath) => b s) t b i = x + b ℓ := by
    rw [← psum_last, psum_incr (B := fun s (b : HalfPath) => b s) t h0]
    simp only [hlast]
  have e3 : (fun k : K => x + b (t (e.symm k))) = fun k : K => x + b k := by
    funext k
    simp only [ht, e.apply_symm_apply]
  have e4 : (∀ i, 0 ≤ x + b (t i)) ↔ ∀ k ∈ K, 0 ≤ x + b k := by
    constructor
    · intro h k hk
      have := h (e.symm ⟨k, hk⟩)
      simpa only [ht, e.apply_symm_apply] using this
    · intro h i
      exact h _ (e i).2
  rw [e1, e2]
  simp only [hf, e3, e4]
  rw [ENNReal.ofReal_div_of_pos hx]
  split_ifs
  · rw [mul_one, ENNReal.div_eq_inv_mul]; ring
  · simp

/-! ### The total mass of the right side -/

/-- The density of the norm process. -/
def dens (r : ℝ) (ℓ : ℝ≥0) (b : HalfPath) : ℝ≥0∞ :=
  if ∀ s ≤ ℓ, 0 ≤ r + b s then ENNReal.ofReal ((r + b ℓ) / r) else 0

theorem meas_dens (r : ℝ) (ℓ : ℝ≥0) : Measurable (dens r ℓ) := by
  refine Measurable.ite ?_ ((((meas_eval ℓ).const_add r).div_const r).ennreal_ofReal) measurable_const
  have : {b : HalfPath | ∀ s ≤ ℓ, 0 ≤ r + b s} = ⋂ s ∈ Iic ℓ, {b : HalfPath | 0 ≤ r + b s} := by
    ext b; simp
  rw [this]
  exact (isClosed_biInter fun s _ =>
    isClosed_le continuous_const (continuous_const.add (ContinuousEvalConst.continuous_eval_const s))).measurableSet

/-- A random walk which stays nonnegative: the expectation of its end, on this event. -/
theorem walk_mass (r : ℝ) (hr : 0 < r) (ℓ : ℝ≥0) (n : ℕ) (hn : 0 < n) (ε : ℝ) (hε : 0 < ε) :
    ∫ b, (if ∀ k ≤ n, 0 ≤ r + b (k * (ℓ / n)) then r + b ℓ else 0) ∂wiener ≤
      r + ε + (∑ k ∈ Finset.range n, ∫ b, (b ((k + 1 : ℕ) * (ℓ / n)) - b (k * (ℓ / n))) ^ 4 ∂wiener) / ε ^ 3 := by
  classical
  set d : ℝ≥0 := ℓ / n with hd
  set s : ℕ → ℝ≥0 := fun k => k * d with hs
  have hsn : s n = ℓ := by
    simp only [hs, hd]
    rw [mul_div_cancel₀]
    exact_mod_cast hn.ne'
  have hsm : Monotone s := fun a b hab => mul_le_mul_of_nonneg_right (by exact_mod_cast hab) zero_le
  have hi : ∀ t : ℝ≥0, Integrable (fun b : HalfPath => b t) wiener := fun t => bm1.integrable_eval t
  set S : ℕ → HalfPath → ℝ := fun k b => r + b (s k) with hS
  have mS : ∀ k, Measurable (S k) := fun k => (meas_eval _).const_add r
  -- the first time below zero
  set T : ℕ → Set HalfPath := fun k => {b | S k b < 0 ∧ ∀ j < k, 0 ≤ S j b} with hT
  have mT : ∀ k, MeasurableSet (T k) := by
    intro k
    have : T k = {b | S k b < 0} ∩ ⋂ j ∈ Iio k, {b | 0 ≤ S j b} := by
      ext b; simp [hT]
    rw [this]
    exact (measurableSet_lt (mS k) measurable_const).inter
      (MeasurableSet.biInter (Set.to_countable _) fun j _ => measurableSet_le measurable_const (mS j))
  set N : Set HalfPath := {b | ∀ k ≤ n, 0 ≤ S k b} with hN
  have mN : MeasurableSet N := by
    have : N = ⋂ k ∈ Iic n, {b | 0 ≤ S k b} := by ext b; simp [hN]
    rw [this]
    exact MeasurableSet.biInter (Set.to_countable _) fun j _ => measurableSet_le measurable_const (mS j)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (n + 1))) T := by
    intro j _ k _ hjk
    rw [Function.onFun, Set.disjoint_left]
    intro b hj hk
    rcases lt_or_gt_of_ne hjk with h | h
    · exact (hk.2 j h).not_gt hj.1
    · exact (hj.2 k h).not_gt hk.1
  have hcompl : Nᶜ = ⋃ k ∈ Finset.range (n + 1), T k := by
    ext b
    simp only [hN, mem_compl_iff, mem_setOf_eq, not_forall, mem_iUnion, Finset.mem_range, exists_prop, not_le]
    constructor
    · intro h
      have hex : ∃ k, k ≤ n ∧ S k b < 0 := h
      refine ⟨Nat.find hex, Nat.lt_succ_of_le (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun j hj => ?_⟩
      have := Nat.find_min hex hj
      rw [not_and, not_lt] at this
      exact this (hj.le.trans (Nat.find_spec hex).1)
    · rintro ⟨k, hk, h, -⟩
      exact ⟨k, Nat.le_of_lt_succ hk, h⟩
  have hSi : ∀ k, Integrable (S k) wiener := fun k => (integrable_const r).add (hi _)
  -- the increment after time `s k` is independent of the past
  have hfut : ∀ k ≤ n, ∫ b in T k, (S n b - S k b) ∂wiener = 0 := by
    intro k hk
    have hind := bm1.indepFun_shift (s k)
    set X : HalfPath → ℝ := fun b => b (s k + (s n - s k)) - b (s k) with hX
    have hXe : ∀ b, S n b - S k b = X b := by
      intro b
      simp only [hS, hX]
      rw [add_tsub_cancel_of_le (hsm hk)]
      ring
    set Y : HalfPath → ℝ := (T k).indicator fun _ => 1 with hY
    have hXY : IndepFun X Y wiener := by
      set φ : (Iic (s k) → ℝ) → ℝ := fun p =>
        if (r + p ⟨s k, self_mem_Iic⟩ < 0 ∧ ∀ j, ∀ hj : j < k, 0 ≤ r + p ⟨s j, hsm hj.le⟩) then 1 else 0 with hφ
      have mφ : Measurable φ := by
        refine Measurable.ite ?_ measurable_const measurable_const
        have : {p : Iic (s k) → ℝ | r + p ⟨s k, self_mem_Iic⟩ < 0 ∧ ∀ j, ∀ hj : j < k, 0 ≤ r + p ⟨s j, hsm hj.le⟩}
            = {p | r + p ⟨s k, self_mem_Iic⟩ < 0} ∩ ⋂ j, ⋂ (hj : j < k), {p | 0 ≤ r + p ⟨s j, hsm hj.le⟩} := by
          ext p; simp
        rw [this]
        have me : ∀ u : Iic (s k), Measurable fun p : Iic (s k) → ℝ => r + p u := fun u =>
          measurable_const.add (measurable_pi_apply u)
        exact (measurableSet_lt (me _) measurable_const).inter
          (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => measurableSet_le measurable_const (me _))
      have := hind.comp (measurable_pi_apply (s n - s k)) mφ
      have eY : Y = φ ∘ fun (b : HalfPath) (u : Iic (s k)) => b u := by
        funext b
        simp only [hY, Set.indicator_apply, hT, hφ, mem_setOf_eq, Function.comp_apply, hS]
      rw [eY]
      exact this
    have mX : AEStronglyMeasurable X wiener := ((meas_eval _).sub (meas_eval _)).aestronglyMeasurable
    have mY : AEStronglyMeasurable Y wiener := (measurable_const.indicator (mT k)).aestronglyMeasurable
    have h0 : ∫ b, X b ∂wiener = 0 := by
      simp only [hX]
      rw [integral_sub (hi _) (hi _), cent, cent, sub_zero]
    have h1 := hXY.integral_mul_eq_mul_integral mX mY
    rw [h0, zero_mul] at h1
    rw [← integral_indicator (mT k)]
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun b => ?_)) h1
    simp only [Pi.mul_apply, hY, Set.indicator_apply, hXe]
    split_ifs <;> simp
  set Δ : ℕ → HalfPath → ℝ := fun k b => b (s (k + 1)) - b (s k) with hΔ
  have mΔ : ∀ k, Measurable (Δ k) := fun k => (meas_eval _).sub (meas_eval _)
  have hΔ4 : ∀ k, Integrable (fun b => Δ k b ^ 4) wiener := by
    intro k
    have h := (bm1.hasLaw_sub (s (k + 1)) (s k))
    have h4 : MemLp (Δ k) 4 wiener := by
      have hm : MemLp id 4 (Measure.map (Δ k) wiener) := by
        have e : Measure.map (Δ k) wiener = gaussianReal 0 (nndist (s (k + 1) : ℝ) (s k : ℝ)) := h.map_eq
        rw [e]
        exact memLp_id_gaussianReal' 4 (by simp)
      exact (memLp_map_measure_iff hm.1 (mΔ k).aemeasurable).1 hm
    have := h4.integrable_norm_pow (p := 4) (by norm_num)
    refine this.congr (Eventually.of_forall fun b => ?_)
    show ‖Δ k b‖ ^ 4 = Δ k b ^ 4
    rw [Real.norm_eq_abs, Even.pow_abs (by decide)]
  -- below zero the walk is not less than minus the last step
  have h0 : ∀ᵐ b ∂wiener, b 0 = 0 := bm1.eval_zero_ae_eq_zero
  have hbelow : ∀ k ∈ Finset.range n, ∀ᵐ b ∂wiener, b ∈ T (k + 1) → -(S (k + 1) b) ≤ |Δ k b| := by
    intro k _
    refine Eventually.of_forall fun b hb => ?_
    have h1 : 0 ≤ S k b := hb.2 k (Nat.lt_succ_self k)
    have h2 : S (k + 1) b - S k b = Δ k b := by simp only [hS, hΔ]; ring
    have h3 := neg_le_abs (Δ k b)
    linarith
  have hT0 : ∀ᵐ b ∂wiener, b ∉ T 0 := by
    filter_upwards [h0] with b hb h
    have h1 := h.1
    simp only [hS, hs, Nat.cast_zero, zero_mul, hb, add_zero] at h1
    exact hr.not_gt h1
  -- sum over the first time below zero
  have hsum : -(ε + (∑ k ∈ Finset.range n, ∫ b, Δ k b ^ 4 ∂wiener) / ε ^ 3) ≤ ∫ b in Nᶜ, S n b ∂wiener := by
    rw [hcompl, integral_biUnion_finset _ (fun k _ => mT k) hdisj (fun k _ => (hSi n).integrableOn),
      Finset.sum_range_succ']
    have e0 : ∫ b in T 0, S n b ∂wiener = 0 := by
      have : wiener (T 0) = 0 := measure_eq_zero_iff_ae_notMem.2 hT0
      exact setIntegral_measure_zero _ this
    rw [e0, add_zero]
    have hstep : ∀ k ∈ Finset.range n, -(ε * wiener.real (T (k + 1)) + (∫ b, Δ k b ^ 4 ∂wiener) / ε ^ 3)
        ≤ ∫ b in T (k + 1), S n b ∂wiener := by
      intro k hk
      have hkn : k + 1 ≤ n := Finset.mem_range.1 hk
      have e : ∫ b in T (k + 1), S n b ∂wiener = ∫ b in T (k + 1), S (k + 1) b ∂wiener := by
        have := hfut (k + 1) hkn
        rw [integral_sub (hSi n).integrableOn (hSi (k + 1)).integrableOn] at this
        linarith
      rw [e]
      have hg : Integrable (fun b => ε + Δ k b ^ 4 / ε ^ 3) (wiener.restrict (T (k + 1))) :=
        (integrable_const ε).add ((hΔ4 k).div_const _).integrableOn
      have h1 : ∫ b in T (k + 1), -(S (k + 1) b) ∂wiener ≤ ∫ b in T (k + 1), (ε + Δ k b ^ 4 / ε ^ 3) ∂wiener := by
        refine integral_mono_ae (hSi (k + 1)).integrableOn.neg hg ?_
        refine (ae_restrict_iff' (mT (k + 1))).2 ?_
        filter_upwards [hbelow k hk] with b hb hbT
        refine (hb hbT).trans ?_
        rcases le_or_gt |Δ k b| ε with h | h
        · refine h.trans (le_add_of_nonneg_right (div_nonneg ?_ (pow_nonneg hε.le _)))
          exact (show Even 4 by decide).pow_nonneg _
        · have h4 : |Δ k b| ≤ Δ k b ^ 4 / ε ^ 3 := by
            rw [le_div_iff₀ (pow_pos hε 3), ← Even.pow_abs (show Even 4 by decide),
              show |Δ k b| ^ 4 = |Δ k b| * |Δ k b| ^ 3 by ring]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le h.le 3) (abs_nonneg _)
          exact h4.trans (le_add_of_nonneg_left hε.le)
      rw [integral_neg, integral_add (integrable_const ε) ((hΔ4 k).div_const _).integrableOn, setIntegral_const,
        smul_eq_mul, mul_comm] at h1
      have h2 : ∫ b in T (k + 1), Δ k b ^ 4 / ε ^ 3 ∂wiener ≤ (∫ b, Δ k b ^ 4 ∂wiener) / ε ^ 3 := by
        rw [integral_div]
        exact div_le_div_of_nonneg_right (setIntegral_le_integral (hΔ4 k)
          (Eventually.of_forall fun b => (show Even 4 by decide).pow_nonneg _)) (pow_nonneg hε.le _)
      linarith
    refine le_trans ?_ (Finset.sum_le_sum hstep)
    rw [Finset.sum_neg_distrib, neg_le_neg_iff, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_div]
    refine add_le_add ?_ le_rfl
    refine mul_le_of_le_one_right hε.le ?_
    have hd' : Set.PairwiseDisjoint (↑(Finset.range n)) fun k => T (k + 1) := by
      intro j hj k hk hjk
      exact hdisj (by simpa using hj) (by simpa using hk) (by simpa using hjk)
    rw [← measureReal_biUnion_finset hd' (fun k _ => mT _)]
    exact measureReal_le_one
  -- the whole expectation is `r`
  have htot : ∫ b, S n b ∂wiener = r := by
    simp only [hS]
    rw [integral_add (integrable_const r) (hi _), cent, add_zero, integral_const, probReal_univ, one_smul]
  have hsplit := integral_add_compl mN (hSi n)
  have eN : ∫ b, (if ∀ k ≤ n, 0 ≤ r + b (k * (ℓ / n)) then r + b ℓ else 0) ∂wiener = ∫ b in N, S n b ∂wiener := by
    rw [← integral_indicator mN]
    refine integral_congr_ae (Eventually.of_forall fun b => ?_)
    simp only [Set.indicator_apply, hN, hS, mem_setOf_eq, hsn]
    simp only [hs, hd]
  rw [eN]
  have : ∑ k ∈ Finset.range n, ∫ b, (b ((k + 1 : ℕ) * (ℓ / n)) - b (k * (ℓ / n))) ^ 4 ∂wiener
      = ∑ k ∈ Finset.range n, ∫ b, Δ k b ^ 4 ∂wiener := rfl
  rw [this]
  linarith

/-- The fourth moments of the increments over a fine grid are small. -/
theorem fourth_sum (ℓ : ℝ≥0) : ∃ C : ℝ, ∀ n : ℕ, 0 < n →
    ∑ k ∈ Finset.range n, ∫ b, (b ((k + 1 : ℕ) * (ℓ / n)) - b (k * (ℓ / n))) ^ 4 ∂wiener ≤ C / n := by
  set C : ℝ := ∫ x, x ^ 4 ∂gaussianReal 0 1 with hC
  refine ⟨(ℓ : ℝ) ^ 2 * C, fun n hn => ?_⟩
  set d : ℝ≥0 := ℓ / n with hd
  have h1 : ∀ k : ℕ, ∫ b, (b ((k + 1 : ℕ) * d) - b (k * d)) ^ 4 ∂wiener = (d : ℝ) ^ 2 * C := by
    intro k
    have h := (bm1.hasLaw_sub ((k + 1 : ℕ) * d) (k * d))
    have hv : nndist (((k + 1 : ℕ) * d : ℝ≥0) : ℝ) ((k * d : ℝ≥0) : ℝ) = d := by
      ext
      rw [coe_nndist, Real.dist_eq]
      push_cast
      rw [show ((k : ℝ) + 1) * d - k * d = d by ring]
      exact abs_of_nonneg d.coe_nonneg
    have hlaw : (gaussianReal 0 1).map (fun x => Real.sqrt d * x) = gaussianReal 0 d := by
      rw [gaussianReal_map_const_mul]
      congr 1
      · simp
      · ext; simp [Real.sq_sqrt d.coe_nonneg]
    have e1 : ∫ b, (b ((k + 1 : ℕ) * d) - b (k * d)) ^ 4 ∂wiener = ∫ x, x ^ 4 ∂gaussianReal 0 d := by
      have e : Measure.map (fun b : HalfPath => b ((k + 1 : ℕ) * d) - b (k * d)) wiener = gaussianReal 0 d :=
        h.map_eq.trans (congrArg _ hv)
      have m : Measurable fun b : HalfPath => b ((k + 1 : ℕ) * d) - b (k * d) := (meas_eval _).sub (meas_eval _)
      rw [← e, integral_map m.aemeasurable (continuous_pow 4).aestronglyMeasurable]
    rw [e1, ← hlaw, integral_map (measurable_const_mul _).aemeasurable (continuous_pow 4).aestronglyMeasurable, hC,
      ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show (Real.sqrt d * x) ^ 4 = (d : ℝ) ^ 2 * x ^ 4
    rw [mul_pow, show Real.sqrt d ^ 4 = (Real.sqrt d ^ 2) ^ 2 by ring, Real.sq_sqrt d.coe_nonneg]
  rw [Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  refine le_of_eq ?_
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [hd, NNReal.coe_div, NNReal.coe_natCast]
  field_simp

/-- The total mass of the density is at most one. -/
theorem lintegral_dens_le (r : ℝ) (hr : 0 < r) (ℓ : ℝ≥0) : ∫⁻ b, dens r ℓ b ∂wiener ≤ 1 := by
  classical
  have hi : Integrable (fun b : HalfPath => r + b ℓ) wiener := (integrable_const r).add (bm1.integrable_eval ℓ)
  set g : HalfPath → ℝ := fun b => if ∀ s ≤ ℓ, 0 ≤ r + b s then r + b ℓ else 0 with hg
  have g0 : ∀ b, 0 ≤ g b := fun b => by
    simp only [hg]; split_ifs with h
    · exact h ℓ le_rfl
    · exact le_rfl
  have mS : MeasurableSet {b : HalfPath | ∀ s ≤ ℓ, 0 ≤ r + b s} := by
    have : {b : HalfPath | ∀ s ≤ ℓ, 0 ≤ r + b s} = ⋂ s ∈ Iic ℓ, {b : HalfPath | 0 ≤ r + b s} := by
      ext b; simp
    rw [this]
    exact (isClosed_biInter fun s _ =>
      isClosed_le continuous_const (continuous_const.add (ContinuousEvalConst.continuous_eval_const s))).measurableSet
  have gi : Integrable g wiener := by
    have : g = {b : HalfPath | ∀ s ≤ ℓ, 0 ≤ r + b s}.indicator fun b => r + b ℓ := by
      funext b; simp only [hg, Set.indicator_apply, mem_setOf_eq]
    rw [this]
    exact hi.indicator mS
  have hle : ∫ b, g b ∂wiener ≤ r := by
    obtain ⟨C, hC⟩ := fourth_sum ℓ
    refine le_of_forall_pos_le_add fun η hη => ?_
    set ε : ℝ := η / 2 with hε
    have hε0 : 0 < ε := by positivity
    have hlim : Tendsto (fun n : ℕ => C / n / ε ^ 3) atTop (𝓝 0) := by
      have := (tendsto_const_div_atTop_nhds_zero_nat C).div_const (ε ^ 3)
      rwa [zero_div] at this
    obtain ⟨n, hn1, hn0⟩ := ((hlim.eventually_le_const hε0).and (eventually_gt_atTop 0)).exists
    have h1 := walk_mass r hr ℓ n hn0 ε hε0
    have h2 : ∫ b, g b ∂wiener ≤ ∫ b, (if ∀ k ≤ n, 0 ≤ r + b (k * (ℓ / n)) then r + b ℓ else 0) ∂wiener := by
      have mG : MeasurableSet {b : HalfPath | ∀ k ≤ n, 0 ≤ r + b (k * (ℓ / n))} := by
        have : {b : HalfPath | ∀ k ≤ n, 0 ≤ r + b (k * (ℓ / n))}
            = ⋂ k ∈ Iic n, {b : HalfPath | 0 ≤ r + b (k * (ℓ / n))} := by ext b; simp
        rw [this]
        exact MeasurableSet.biInter (Set.to_countable _) fun k _ =>
          measurableSet_le measurable_const ((meas_eval _).const_add r)
      refine integral_mono gi ?_ fun b => ?_
      · have : (fun b : HalfPath => if ∀ k ≤ n, 0 ≤ r + b (k * (ℓ / n)) then r + b ℓ else 0)
            = {b : HalfPath | ∀ k ≤ n, 0 ≤ r + b (k * (ℓ / n))}.indicator fun b => r + b ℓ := by
          funext b; simp only [Set.indicator_apply, mem_setOf_eq]
        rw [this]
        exact hi.indicator mG
      · have hpt : ∀ k ≤ n, (k : ℝ≥0) * (ℓ / n) ≤ ℓ := by
          intro k hk
          rw [mul_div_assoc', div_le_iff₀ (by exact_mod_cast hn0), mul_comm ℓ]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) zero_le
        have hn_end : (n : ℝ≥0) * (ℓ / n) = ℓ := by
          rw [mul_div_cancel₀]; exact_mod_cast hn0.ne'
        simp only [hg]
        by_cases h : ∀ s ≤ ℓ, 0 ≤ r + b s
        · rw [if_pos h, if_pos fun k hk => h _ (hpt k hk)]
        · rw [if_neg h]
          split_ifs with h'
          · have := h' n le_rfl
            rwa [hn_end] at this
          · exact le_rfl
    have h3 : (∑ k ∈ Finset.range n, ∫ b, (b ((k + 1 : ℕ) * (ℓ / n)) - b (k * (ℓ / n))) ^ 4 ∂wiener) / ε ^ 3
        ≤ C / n / ε ^ 3 := div_le_div_of_nonneg_right (hC n hn0) (pow_nonneg hε0.le _)
    have hηε : η = ε + ε := by rw [hε]; ring
    linarith
  have e : ∀ b, dens r ℓ b = ENNReal.ofReal (g b / r) := by
    intro b
    simp only [dens, hg]
    split_ifs
    · rfl
    · simp
  simp_rw [e]
  rw [← ofReal_integral_eq_lintegral_ofReal (gi.div_const r) (Eventually.of_forall fun b => div_nonneg (g0 b) hr.le),
    integral_div]
  exact ENNReal.ofReal_le_one.2 ((div_le_one hr).2 hle)

end MoT.Pf.S17_N17W
