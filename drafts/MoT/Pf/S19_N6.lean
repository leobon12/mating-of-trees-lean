import MoT.Pf.S19_N6a
import MoT.SfcLength
import QuantumZipper.Proofs.Probability.KolmN
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# N19.6: Gaussian law and continuous version of stationary, independent, scale invariant increments
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal

namespace MoT

/-- The hypotheses of N19.6 on the two-time increments `D s t` (from `s` to `t`). -/
structure StatIncr {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (D : ℝ → ℝ → Ω → ℝ × ℝ) : Prop where
  prob : IsProbabilityMeasure P
  meas : ∀ s t, AEMeasurable (D s t) P
  add : ∀ s t u, ∀ᵐ x ∂P, D s u x = D s t x + D t u x
  stat : ∀ s t, s ≤ t → IdentDistrib (D s t) (D 0 (t - s)) P P
  indep : HasIndepIncrements (D 0) P
  scale : ∀ c : ℝ, 0 < c → IdentDistrib (D 0 (c ^ 2)) (fun x => c • D 0 1 x) P P

namespace Pf.S19_N6

section
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : ℝ → ℝ → Ω → ℝ × ℝ}

theorem ae_zero (hD : StatIncr P D) : ∀ᵐ x ∂P, D 0 0 x = 0 := by
  filter_upwards [hD.add 0 0 0] with x hx
  exact left_eq_add.mp hx

theorem ae_diff (hD : StatIncr P D) (s t : ℝ) : ∀ᵐ x ∂P, D 0 t x - D 0 s x = D s t x := by
  filter_upwards [hD.add 0 s t] with x hx
  rw [hx, add_sub_cancel_left]

/-- Every linear image of the increment from `0` is centred Gaussian with variance linear in time. -/
theorem gauss_line (hD : StatIncr P D) (L : ℝ × ℝ →L[ℝ] ℝ) :
    MemLp (fun x => L (D 0 1 x)) 2 P ∧
      ∀ t, 0 ≤ t → P.map (fun x => L (D 0 t x)) = gaussianReal 0 (t * ∫ x, L (D 0 1 x) ^ 2 ∂P).toNNReal := by
  have := hD.prob
  set W : ℝ → Ω → ℝ := fun t x => L (D 0 t x) with hW
  have hm : ∀ t, AEMeasurable (W t) P := fun t => L.measurable.comp_aemeasurable (hD.meas 0 t)
  set μ : Measure ℝ := P.map (W 1) with hμ
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff (hm 1)).2 inferInstance
  have hsc : ∀ t, 0 ≤ t → P.map (W t) = μ.map (√t * ·) := by
    intro t ht
    rcases ht.eq_or_lt with rfl | ht
    · have h0 : W 0 =ᵐ[P] fun _ => 0 := by
        filter_upwards [ae_zero hD] with x hx
        simp [hW, hx]
      rw [Measure.map_congr h0]
      simp [Real.sqrt_zero, zero_mul, Measure.map_const, measure_univ]
    · have h1 := ((hD.scale (√t) (Real.sqrt_pos.2 ht)).comp L.measurable).map_eq
      rw [Real.sq_sqrt ht.le] at h1
      have e : (⇑L ∘ fun x => √t • D 0 1 x) = (√t * ·) ∘ W 1 := by
        funext x
        simp [hW, map_smul]
      rw [e, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hm 1)] at h1
      exact h1
  have hcf : ∀ t, 0 ≤ t → charFun (P.map (W t)) 1 = charFun μ (√t) := by
    intro t ht
    rw [hsc t ht, charFun_map_mul, mul_one]
  have hmul : ∀ s t, 0 ≤ s → 0 ≤ t → charFun μ (√(s + t)) = charFun μ (√s) * charFun μ (√t) := by
    intro s t hs ht
    have hτ : Monotone (![0, s, s + t] : Fin 3 → ℝ) := by
      rw [Fin.monotone_iff_le_succ]
      intro i
      fin_cases i
      · exact hs
      · exact le_add_of_nonneg_right ht
    have h2 := ((hD.indep 2 _ hτ).indepFun (i := 0) (j := 1) (by decide)).comp L.measurable L.measurable
    set V : Ω → ℝ := fun x => L (D 0 (s + t) x - D 0 s x) with hV
    have hVm : AEMeasurable V P := L.measurable.comp_aemeasurable ((hD.meas 0 _).sub (hD.meas 0 s))
    have h3 : IndepFun (W s) V P := by
      refine h2.congr ?_ (EventuallyEq.of_eq rfl)
      filter_upwards [ae_zero hD] with x hx
      show L (D 0 s x - D 0 0 x) = L (D 0 s x)
      rw [hx, sub_zero]
    have hVlaw : P.map V = P.map (W t) := by
      have h4 : V =ᵐ[P] fun x => L (D s (s + t) x) := by
        filter_upwards [ae_diff hD s (s + t)] with x hx
        rw [hV]
        exact congrArg L hx
      have h5 := ((hD.stat s (s + t) (le_add_of_nonneg_right ht)).comp L.measurable).map_eq
      rw [add_sub_cancel_left] at h5
      exact (Measure.map_congr h4).trans h5
    have h6 : W (s + t) = fun x => W s x + V x := by
      funext x
      simp [hW, hV, map_sub]
    rw [← hcf _ (add_nonneg hs ht), ← hcf s hs, ← hcf t ht, ← hVlaw, h6,
      h3.charFun_map_fun_add_eq_mul (hm s) hVm, Pi.mul_apply]
  obtain ⟨h2, -, hg⟩ := eq_gaussianReal_of_charFun_mul μ hmul
  have hint : ∫ y, y ^ 2 ∂μ = ∫ x, L (D 0 1 x) ^ 2 ∂P := integral_map (hm 1) (by fun_prop)
  refine ⟨(memLp_map_measure_iff (by fun_prop) (hm 1)).1 h2, fun t ht => ?_⟩
  change P.map (W t) = _
  rw [hsc t ht]
  conv_lhs => rw [hg]
  rw [gaussianReal_map_const_mul, mul_zero, hint, Real.toNNReal_mul ht]
  congr 2
  apply NNReal.eq
  change √t ^ 2 = _
  rw [Real.sq_sqrt ht, Real.coe_toNNReal _ ht]

/-- A continuous version of one coordinate, by Kolmogorov's criterion with fourth moments. -/
theorem version_line (hD : StatIncr P D) (L : ℝ × ℝ →L[ℝ] ℝ) :
    ∃ y : ℝ → Ω → ℝ, (∀ x, Continuous fun t => y t x) ∧ ∀ t, y t =ᵐ[P] fun x => L (D 0 t x) := by
  have := hD.prob
  have hm : ∀ t, AEMeasurable (fun x => L (D 0 t x)) P := fun t => L.measurable.comp_aemeasurable (hD.meas 0 t)
  set v : ℝ := ∫ x, L (D 0 1 x) ^ 2 ∂P with hv
  have hv0 : 0 ≤ v := integral_nonneg fun x => sq_nonneg _
  set μ : Measure ℝ := gaussianReal 0 v.toNNReal with hμ
  have h4 : Integrable (fun y : ℝ => |y| ^ 4) μ := by
    have h := IsGaussian.memLp_id μ 4 (by simp)
    simpa using h.integrable_norm_pow (p := 4) (by norm_num)
  set K : ℝ := ∫ y, |y| ^ 4 ∂μ with hK
  have hK0 : 0 ≤ K := integral_nonneg fun y => by positivity
  have hmom : ∀ s t : ℝ, s ≤ t →
      ∫⁻ x, ENNReal.ofReal (|L (D 0 t x) - L (D 0 s x)| ^ 4) ∂P = ENNReal.ofReal (K * (t - s) ^ 2) := by
    intro s t hst
    have h1 : (fun x => L (D 0 t x) - L (D 0 s x)) =ᵐ[P] fun x => L (D s t x) := by
      filter_upwards [ae_diff hD s t] with x hx
      rw [← map_sub, hx]
    have h2 : P.map (fun x => L (D s t x)) = μ.map (√(t - s) * ·) := by
      have h5 := ((hD.stat s t hst).comp L.measurable).map_eq
      refine h5.trans (((gauss_line hD L).2 (t - s) (sub_nonneg.2 hst)).trans ?_)
      rw [hμ, gaussianReal_map_const_mul, mul_zero, ← hv, Real.toNNReal_mul (sub_nonneg.2 hst)]
      congr 2
      apply NNReal.eq
      change _ = √(t - s) ^ 2
      rw [Real.sq_sqrt (sub_nonneg.2 hst), Real.coe_toNNReal _ (sub_nonneg.2 hst)]
    have hf : Measurable fun y : ℝ => ENNReal.ofReal (|y| ^ 4) := by fun_prop
    have h6 : ∫⁻ x, ENNReal.ofReal (|L (D s t x)| ^ 4) ∂P =
        ∫⁻ y, ENNReal.ofReal (|y| ^ 4) ∂(P.map fun x => L (D s t x)) :=
      (lintegral_map' hf.aemeasurable (L.measurable.comp_aemeasurable (hD.meas s t))).symm
    calc ∫⁻ x, ENNReal.ofReal (|L (D 0 t x) - L (D 0 s x)| ^ 4) ∂P
        = ∫⁻ x, ENNReal.ofReal (|L (D s t x)| ^ 4) ∂P :=
          lintegral_congr_ae (h1.fun_comp fun y => ENNReal.ofReal (|y| ^ 4))
      _ = ∫⁻ y, ENNReal.ofReal (|√(t - s) * y| ^ 4) ∂μ := by
          rw [h6, h2, lintegral_map hf (by fun_prop)]
      _ = ∫⁻ y, ENNReal.ofReal ((t - s) ^ 2) * ENNReal.ofReal (|y| ^ 4) ∂μ := by
          refine lintegral_congr fun y => ?_
          rw [← ENNReal.ofReal_mul (sq_nonneg _), abs_mul, mul_pow, abs_of_nonneg (Real.sqrt_nonneg _),
            show √(t - s) ^ 4 = (√(t - s) ^ 2) ^ 2 by ring, Real.sq_sqrt (sub_nonneg.2 hst)]
      _ = ENNReal.ofReal (K * (t - s) ^ 2) := by
          rw [lintegral_const_mul _ hf,
            ← ofReal_integral_eq_lintegral_ofReal h4 (ae_of_all _ fun y => by positivity), ← hK,
            mul_comm K, ENNReal.ofReal_mul (sq_nonneg _)]
  have hbox : ∀ R : ℕ, ∃ C, 0 ≤ C ∧ QuantumZipper.KolmG.MomentBoundG
      (fun (q : Fin 1 → ℝ) x => L (D 0 (q 0) x)) P 4 2 C R := by
    refine fun R => ⟨K, hK0, fun q _ q' _ => ?_⟩
    have hle : ∀ s t : ℝ, |t - s| ≤ ‖q - q'‖ →
        ENNReal.ofReal (K * (t - s) ^ 2) ≤ ENNReal.ofReal (K * ‖q - q'‖ ^ (2 : ℝ)) := by
      intro s t h
      rw [Real.rpow_two, ← sq_abs (t - s)]
      gcongr
    have hn : |q 0 - q' 0| ≤ ‖q - q'‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (q - q') 0
    rcases le_total (q' 0) (q 0) with h | h
    · exact (hmom _ _ h).trans_le (hle _ _ hn)
    · have e : ∀ x, |L (D 0 (q 0) x) - L (D 0 (q' 0) x)| = |L (D 0 (q' 0) x) - L (D 0 (q 0) x)| :=
        fun x => abs_sub_comm _ _
      simp only [e]
      exact (hmom _ _ h).trans_le (hle _ _ (by rwa [abs_sub_comm]))
  obtain ⟨Y, hc, he, -⟩ := QuantumZipper.KolmN.exists_continuous_modification_N
    (Z := fun (q : Fin 1 → ℝ) x => L (D 0 (q 0) x)) (P := P) (fun q => hm (q 0)) (p := 4) (by norm_num)
    (a := 2) (by norm_num) hbox
  exact ⟨fun t => Y fun _ => t, fun x => (hc x).comp (continuous_pi fun _ => continuous_id), fun t => he _⟩

/-- The continuous version, measurable at every time and zero at time zero for every sample. -/
theorem version (hD : StatIncr P D) : ∃ Y : ℝ → Ω → ℝ × ℝ, (∀ x, Continuous fun t => Y t x) ∧
    (∀ x, Y 0 x = 0) ∧ (∀ t, Measurable (Y t)) ∧ ∀ t, Y t =ᵐ[P] D 0 t := by
  obtain ⟨y₁, hc₁, he₁⟩ := version_line hD (ContinuousLinearMap.fst ℝ ℝ ℝ)
  obtain ⟨y₂, hc₂, he₂⟩ := version_line hD (ContinuousLinearMap.snd ℝ ℝ ℝ)
  set Z : ℝ → Ω → ℝ × ℝ := fun t x => (y₁ t x - y₁ 0 x, y₂ t x - y₂ 0 x) with hZ
  have hZc : ∀ x, Continuous fun t => Z t x := fun x =>
    ((hc₁ x).sub continuous_const).prodMk ((hc₂ x).sub continuous_const)
  have hZe : ∀ t, Z t =ᵐ[P] D 0 t := by
    intro t
    filter_upwards [he₁ t, he₂ t, he₁ 0, he₂ 0, ae_zero hD] with x h1 h2 h3 h4 h5
    apply Prod.ext <;> simp [hZ, h1, h2, h3, h4, h5]
  have hae : ∀ᵐ x ∂P, ∀ q : ℚ, Z q x = (hD.meas 0 q).mk _ x :=
    ae_all_iff.2 fun q => (hZe q).trans (hD.meas 0 q).ae_eq_mk
  set N : Set Ω := toMeasurable P {x | ¬ ∀ q : ℚ, Z q x = (hD.meas 0 q).mk _ x} with hN
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : P N = 0 := by rw [hN, measure_toMeasurable]; exact ae_iff.1 hae
  set Y : ℝ → Ω → ℝ × ℝ := fun t => Nᶜ.indicator (Z t) with hY
  have hYc : ∀ x, Continuous fun t => Y t x := by
    intro x
    by_cases hx : x ∈ Nᶜ
    · simpa only [hY, indicator_of_mem hx] using hZc x
    · simp only [hY, indicator_of_notMem hx]
      exact continuous_const
  have hYq : ∀ q : ℚ, Measurable (Y q) := by
    intro q
    have e : Y q = Nᶜ.indicator ((hD.meas 0 q).mk _) := by
      funext x
      by_cases hx : x ∈ Nᶜ
      · have h1 : ∀ q : ℚ, Z q x = (hD.meas 0 q).mk _ x := by
          by_contra h
          exact hx (subset_toMeasurable _ _ h)
        simp only [hY, indicator_of_mem hx, h1 q]
      · simp only [hY, indicator_of_notMem hx]
    rw [e]
    exact (hD.meas 0 q).measurable_mk.indicator hNm.compl
  refine ⟨Y, hYc, fun x => ?_, fun t => ?_, fun t => ?_⟩
  · have : Z 0 x = 0 := by simp [hZ]
    simp [hY, this]
  · obtain ⟨u, hu⟩ := mem_closure_iff_seq_limit.1 (Rat.denseRange_cast (𝕜 := ℝ) t)
    choose q hq using hu.1
    refine measurable_of_tendsto_metrizable (fun n => hYq (q n)) (tendsto_pi_nhds.2 fun x => ?_)
    refine (((hYc x).tendsto t).comp hu.2).congr fun n => ?_
    rw [Function.comp_apply, ← hq n]
  · refine EventuallyEq.trans ?_ (hZe t)
    filter_upwards [compl_mem_ae_iff.2 hN0] with x hx
    simp only [hY, indicator_of_mem hx]

theorem sum_increments {n : ℕ} (f : Fin (n + 1) → ℝ × ℝ) (j : Fin (n + 1)) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.castSucc < j), (f i.succ - f i.castSucc) = f j - f 0 := by
  induction j using Fin.induction with
  | zero =>
    rw [sub_self]
    exact Finset.sum_eq_zero fun i hi => absurd (Finset.mem_filter.1 hi).2 (Fin.not_lt_zero _)
  | succ j ih =>
    have e : Finset.univ.filter (fun i : Fin n => i.castSucc < j.succ) =
        insert j (Finset.univ.filter (fun i : Fin n => i.castSucc < j.castSucc)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.castSucc_lt_succ_iff, Fin.castSucc_lt_castSucc_iff]
      exact le_iff_eq_or_lt
    rw [e, Finset.sum_insert (by simp), ih, sub_add_sub_cancel]

/-- Independent Gaussian increments and the value `0` at time `0` make a Gaussian process on the whole line. -/
theorem isGaussianProcess_of_increments {Y : ℝ → Ω → ℝ × ℝ} (h0 : ∀ x, Y 0 x = 0)
    (indep : HasIndepIncrements Y P) (incr : ∀ s t, s ≤ t → HasGaussianLaw (fun x => Y t x - Y s x) P) :
    IsGaussianProcess Y P := by
  refine ⟨fun I => ?_⟩
  set J : Finset ℝ := insert 0 I with hJ
  obtain ⟨n, hn⟩ : ∃ n, J.card = n + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero_of_mem (Finset.mem_insert_self 0 I))
  set e : Fin (n + 1) ↪o ℝ := J.orderEmbOfFin hn with he
  have hidx : ∀ s ∈ J, ∃ j, e j = s := by
    intro s hs
    have : s ∈ Set.range e := by rw [he, Finset.range_orderEmbOfFin]; exact hs
    exact this
  obtain ⟨k, hk⟩ := hidx 0 (Finset.mem_insert_self 0 I)
  have hidx' : ∀ s : I, ∃ j, e j = s := fun s => hidx s (Finset.mem_insert_of_mem s.2)
  choose idx hidxe using hidx'
  have hV := (indep n e e.monotone).hasGaussianLaw fun i =>
    incr _ _ (e.monotone (Fin.castSucc_lt_succ (i := i)).le)
  set L : (Fin n → ℝ × ℝ) →L[ℝ] (I → ℝ × ℝ) := ContinuousLinearMap.pi fun s =>
    (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.castSucc < idx s), ContinuousLinearMap.proj i) -
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.castSucc < k), ContinuousLinearMap.proj i with hL
  refine (hV.map L).congr (ae_of_all _ fun x => funext fun s => ?_)
  have h1 := sum_increments (fun j => Y (e j) x) (idx s)
  have h2 := sum_increments (fun j => Y (e j) x) k
  have hLv : ∀ v : Fin n → ℝ × ℝ, L v s = (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.castSucc < idx s), v i) -
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.castSucc < k), v i := by
    intro v
    simp [hL]
  show L (fun i => Y (e i.succ) x - Y (e i.castSucc) x) s = Y s x
  rw [hLv, h1, h2, sub_sub_sub_cancel_right, hidxe, hk, h0, sub_zero]

end

/-- **N19.6.** `Σ = ((v₁, c), (c, v₂))` is the second moment matrix of `D 0 1`, so it depends on the law of `D 0 1` only. -/
theorem n19_6 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (D : ℝ → ℝ → Ω → ℝ × ℝ) (hD : StatIncr P D) :
    ∃ (Y : ℝ → Ω → ℝ × ℝ) (v₁ v₂ c : ℝ),
      MemLp (D 0 1) 2 P ∧
      v₁ = ∫ x, (D 0 1 x).1 ^ 2 ∂P ∧ v₂ = ∫ x, (D 0 1 x).2 ^ 2 ∂P ∧ c = ∫ x, (D 0 1 x).1 * (D 0 1 x).2 ∂P ∧
      (∀ a b : ℝ, 0 ≤ a ^ 2 * v₁ + 2 * a * b * c + b ^ 2 * v₂) ∧
      (∀ x, Continuous fun t => Y t x) ∧ (∀ x, Y 0 x = 0) ∧ (∀ t, AEMeasurable (Y t) P) ∧
      (∀ t, Y t =ᵐ[P] D 0 t) ∧ (∀ s t, ∀ᵐ x ∂P, D s t x = Y t x - Y s x) ∧
      HasIndepIncrements Y P ∧ IsGaussianProcess Y P ∧
      (∀ s t, s ≤ t → ∀ a b : ℝ, P.map (fun x => a * (Y t x - Y s x).1 + b * (Y t x - Y s x).2) =
        gaussianReal 0 ((t - s) * (a ^ 2 * v₁ + 2 * a * b * c + b ^ 2 * v₂)).toNNReal) ∧
      (AEMeasurable (fun p : Ω × ℝ => D 0 p.2 p.1) (P.prod volume) → ∀ᵐ x ∂P, ∀ᵐ t, Y t x = D 0 t x) := by
  have := hD.prob
  have h1 : MemLp (fun x => (D 0 1 x).1) 2 P := (gauss_line hD (ContinuousLinearMap.fst ℝ ℝ ℝ)).1
  have h2 : MemLp (fun x => (D 0 1 x).2) 2 P := (gauss_line hD (ContinuousLinearMap.snd ℝ ℝ ℝ)).1
  have hX : MemLp (D 0 1) 2 P := by
    have h := ((ContinuousLinearMap.inl ℝ ℝ ℝ).comp_memLp' h1).add ((ContinuousLinearMap.inr ℝ ℝ ℝ).comp_memLp' h2)
    refine h.ae_eq (ae_of_all _ fun x => ?_)
    simp
  set v₁ := ∫ x, (D 0 1 x).1 ^ 2 ∂P with hv₁
  set v₂ := ∫ x, (D 0 1 x).2 ^ 2 ∂P with hv₂
  set c := ∫ x, (D 0 1 x).1 * (D 0 1 x).2 ∂P with hc
  have hQ : ∀ a b : ℝ, ∫ x, (a * (D 0 1 x).1 + b * (D 0 1 x).2) ^ 2 ∂P =
      a ^ 2 * v₁ + 2 * a * b * c + b ^ 2 * v₂ := by
    intro a b
    have i1 : Integrable (fun x => a ^ 2 * (D 0 1 x).1 ^ 2) P := h1.integrable_sq.const_mul _
    have i2 : Integrable (fun x => 2 * a * b * ((D 0 1 x).1 * (D 0 1 x).2)) P :=
      (h1.integrable_mul h2).const_mul _
    have i3 : Integrable (fun x => b ^ 2 * (D 0 1 x).2 ^ 2) P := h2.integrable_sq.const_mul _
    have e : (fun x => (a * (D 0 1 x).1 + b * (D 0 1 x).2) ^ 2) = fun x =>
        a ^ 2 * (D 0 1 x).1 ^ 2 + 2 * a * b * ((D 0 1 x).1 * (D 0 1 x).2) + b ^ 2 * (D 0 1 x).2 ^ 2 := by
      funext x
      ring
    have i12 : Integrable (fun x => a ^ 2 * (D 0 1 x).1 ^ 2 + 2 * a * b * ((D 0 1 x).1 * (D 0 1 x).2)) P :=
      i1.add i2
    rw [e, integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul, integral_const_mul]
  obtain ⟨Y, hYc, hY0, hYm, hYe⟩ := version hD
  have hYD : ∀ s t, ∀ᵐ x ∂P, D s t x = Y t x - Y s x := by
    intro s t
    filter_upwards [hYe s, hYe t, ae_diff hD s t] with x hs ht h
    rw [hs, ht, h]
  have hind : HasIndepIncrements Y P := by
    intro n t ht
    refine (hD.indep n t ht).congr fun i => ?_
    filter_upwards [hYe (t i.succ), hYe (t i.castSucc)] with x ha hb
    rw [ha, hb]
  have hlaw : ∀ s t, s ≤ t → ∀ L : ℝ × ℝ →L[ℝ] ℝ, P.map (fun x => L (Y t x - Y s x)) =
      gaussianReal 0 ((t - s) * ∫ x, L (D 0 1 x) ^ 2 ∂P).toNNReal := by
    intro s t hst L
    have h3 : (fun x => L (Y t x - Y s x)) =ᵐ[P] fun x => L (D s t x) := by
      filter_upwards [hYD s t] with x hx
      rw [hx]
    have h4 := ((hD.stat s t hst).comp L.measurable).map_eq
    exact (Measure.map_congr h3).trans (h4.trans ((gauss_line hD L).2 (t - s) (sub_nonneg.2 hst)))
  have hgauss : IsGaussianProcess Y P := by
    refine isGaussianProcess_of_increments hY0 hind fun s t hst =>
      { aemeasurable := ((hYm t).sub (hYm s)).aemeasurable, isGaussian_map := ?_ }
    refine isGaussian_of_map_eq_gaussianReal fun L => ?_
    have hΔ : AEMeasurable (fun x => Y t x - Y s x) P := ((hYm t).sub (hYm s)).aemeasurable
    rw [AEMeasurable.map_map_of_aemeasurable L.measurable.aemeasurable hΔ]
    exact ⟨0, _, hlaw s t hst L⟩
  refine ⟨Y, v₁, v₂, c, hX, rfl, rfl, rfl, fun a b => ?_, hYc, hY0, fun t => (hYm t).aemeasurable, hYe, hYD,
    hind, hgauss, fun s t hst a b => ?_, fun hmD => ?_⟩
  · rw [← hQ a b]
    exact integral_nonneg fun x => sq_nonneg _
  · have h := hlaw s t hst (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ)
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul, hQ] at h
    exact h
  · have hYj : Measurable (fun q : ℝ × Ω => Y q.1 q.2) :=
      (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable (u := Y) hYc fun t =>
        (hYm t).stronglyMeasurable).measurable
    have hswap : MeasurePreserving Prod.swap (volume.prod P) (P.prod (volume : Measure ℝ)) :=
      Measure.measurePreserving_swap
    have hswap' : MeasurePreserving Prod.swap (P.prod (volume : Measure ℝ)) (volume.prod P) :=
      Measure.measurePreserving_swap
    set G := hmD.mk _ with hG
    have hGm : Measurable G := hmD.measurable_mk
    have h3 : ∀ᵐ t : ℝ, ∀ᵐ x ∂P, D 0 t x = G (x, t) :=
      Measure.ae_ae_of_ae_prod (hswap.quasiMeasurePreserving.ae hmD.ae_eq_mk)
    have h4 : ∀ᵐ t : ℝ, ∀ᵐ x ∂P, Y t x = G (x, t) := by
      filter_upwards [h3] with t ht
      filter_upwards [ht, hYe t] with x ha hb
      rw [hb, ha]
    have h5 : ∀ᵐ q ∂(volume : Measure ℝ).prod P, Y q.1 q.2 = G q.swap :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hYj (hGm.comp measurable_swap))).2 h4
    have h6 : ∀ᵐ p ∂P.prod (volume : Measure ℝ), Y p.2 p.1 = D 0 p.2 p.1 := by
      filter_upwards [hswap'.quasiMeasurePreserving.ae h5, hmD.ae_eq_mk] with p ha hb
      rw [hb]
      exact ha
    exact Measure.ae_ae_of_ae_prod h6

/-- The bridge to `thm19_3`: equal variances and a nondegenerate `Σ` give `Sfc.BrownianPair`, with `σ = √v`, `r = c / v`. -/
theorem brownianPair_of_cov {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ℝ → Ω → ℝ × ℝ) (v c : ℝ)
    (meas : ∀ t, AEMeasurable (Y t) P) (zero : ∀ᵐ x ∂P, Y 0 x = 0) (cont : ∀ᵐ x ∂P, Continuous fun t => Y t x)
    (indep : HasIndepIncrements Y P)
    (law : ∀ s t, s ≤ t → ∀ a b : ℝ, P.map (fun x => a * (Y t x - Y s x).1 + b * (Y t x - Y s x).2) =
      gaussianReal 0 ((t - s) * (a ^ 2 * v + 2 * a * b * c + b ^ 2 * v)).toNNReal)
    (nondeg : ∀ a b : ℝ, (a, b) ≠ (0, 0) → 0 < a ^ 2 * v + 2 * a * b * c + b ^ 2 * v) :
    0 < √v ∧ c / v ∈ Ioo (-1 : ℝ) 1 ∧ Sfc.BrownianPair (√v) (c / v) Y P := by
  have hv : 0 < v := by
    have := nondeg 1 0 (by simp)
    linarith
  have h1 : 0 < v * ((v - c) * (v + c)) := by
    have := nondeg c (-v) (by simp [hv.ne'])
    linear_combination this
  have h2 : 0 < (v - c) * (v + c) := pos_of_mul_pos_right h1 hv.le
  have h3 : -v < c ∧ c < v := by
    constructor <;> nlinarith
  refine ⟨Real.sqrt_pos.2 hv, ⟨?_, ?_⟩, ⟨inferInstance, meas, zero, cont, indep, fun s t hst a b => ?_⟩⟩
  · rw [lt_div_iff₀ hv]
    linarith [h3.1]
  · rw [div_lt_one hv]
    exact h3.2
  · have e : √v ^ 2 * (a ^ 2 + 2 * (c / v) * a * b + b ^ 2) = a ^ 2 * v + 2 * a * b * c + b ^ 2 * v := by
      rw [Real.sq_sqrt hv.le]
      field_simp
    rw [e]
    exact law s t hst a b

/-- The shape `thm19_3` needs: with `D s t` = the two increments of length, the version of `n19_6` is an `IsPair`, so it is
`lengthPair` (`Sfc.isPair_unique`). The hypothesis is the last clause of `n19_6`, read pointwise in `x`. -/
theorem isPair_of_version (γ : ℝ) (h : IGBlueprint.PlaneField) (η : IGBlueprint.Contour) (z : ℝ → ℝ × ℝ) (hz : Continuous z)
    (hae : ∀ᵐ t, z t = (Sfc.increment γ h η .left 0 t, Sfc.increment γ h η .right 0 t)) :
    Sfc.IsPair γ h η z := by
  refine ⟨hz, ?_⟩
  filter_upwards [hae] with t ht
  intro i
  rw [ht]
  cases i <;> rfl

end Pf.S19_N6
end MoT
