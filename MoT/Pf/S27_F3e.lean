import MoT.Pf.S27_F3c

/-!
# 27.F3 (d): both signs at time zero, unboundedness and the passages below the levels
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MeasurableSpace
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S27_F3

open MoT.Lev MoT.Sec27 MoT.Pf.S27_F1

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {X : ℝ≥0 → Ω → ℝ}

/-! ## The one dimensional laws -/

lemma pos_one_neg (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) : P {ω | X 1 ω < 0} ≠ 0 := by
  intro h0
  have hae : ∀ᵐ ω ∂P, 0 ≤ X 1 ω := by
    refine ae_iff.2 ?_
    simpa only [not_le] using h0
  have h1 := hX.laplace 1 1 zero_le_one
  have h2 : ∫ ω, Real.exp (-1 * X 1 ω) ∂P ≤ ∫ _, (1 : ℝ) ∂P := by
    refine integral_mono_ae (integrable_laplace hX 1 1 zero_le_one) (integrable_const _) ?_
    filter_upwards [hae] with ω h
    exact Real.exp_le_one_iff.2 (by linarith)
  rw [h1] at h2
  simp only [NNReal.coe_one, one_mul, mul_one, Real.one_rpow, integral_const, probReal_univ, smul_eq_mul] at h2
  exact absurd h2 (not_le.2 (Real.one_lt_exp_iff.2 one_pos))

lemma pos_one_pos (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) : P {ω | 0 < X 1 ω} ≠ 0 := by
  intro h0
  have hae : ∀ᵐ ω ∂P, X 1 ω ≤ 0 := by
    refine ae_iff.2 ?_
    simpa only [not_le] using h0
  have hm : AEMeasurable (X 1) P := hX.meas 1
  have hint : ∀ l : ℝ, 0 ≤ l → Integrable (fun ω => Real.exp (-l * X 1 ω)) P := integrable_laplace hX 1
  have hX1 : Integrable (fun ω => -X 1 ω) P := by
    refine Integrable.mono' (hint 1 zero_le_one) hm.neg.aestronglyMeasurable ?_
    filter_upwards [hae] with ω h
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith), neg_one_mul]
    exact le_trans (by linarith) (Real.add_one_le_exp _)
  have hb : ∀ l : ℝ, 0 < l → ∫ ω, -X 1 ω ∂P ≤ l ^ (p - 1) := by
    intro l hl
    have hlap : ∫ ω, Real.exp (-l * X 1 ω) ∂P = Real.exp (l ^ p) := by
      rw [hX.laplace 1 l hl.le, NNReal.coe_one, one_mul, one_mul]
    have hi : Integrable (fun ω => l * -X 1 ω) P := hX1.const_mul l
    have he : Integrable (fun ω => Real.exp (l * -X 1 ω)) P := by
      refine (hint l hl.le).congr (Eventually.of_forall fun ω => ?_)
      show Real.exp (-l * X 1 ω) = Real.exp (l * -X 1 ω)
      congr 1
      ring
    have hj := convexOn_exp.map_integral_le (μ := P) Real.continuous_exp.continuousOn isClosed_univ
      (Eventually.of_forall fun ω => mem_univ _) hi he
    rw [integral_const_mul] at hj
    have e : ∫ ω, Real.exp (l * -X 1 ω) ∂P = Real.exp (l ^ p) := by
      rw [← hlap]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      show Real.exp (l * -X 1 ω) = Real.exp (-l * X 1 ω)
      congr 1
      ring
    rw [e, Real.exp_le_exp] at hj
    rw [Real.rpow_sub_one hl.ne', le_div_iff₀ hl, mul_comm]
    exact hj
  have h0' : ∫ ω, -X 1 ω ∂P ≤ 0 := by
    have ht : Tendsto (fun l : ℝ => l ^ (p - 1)) (𝓝[>] 0) (𝓝 0) := by
      have h := (Real.continuousAt_rpow_const 0 (p - 1) (Or.inr (by linarith [hp.1]))).tendsto
      rw [Real.zero_rpow (by linarith [hp.1])] at h
      exact h.mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto ht (eventually_mem_nhdsWithin.mono fun l hl => hb l hl)
  have hz : (fun ω => -X 1 ω) =ᵐ[P] 0 := by
    have hnn : 0 ≤ᵐ[P] fun ω => -X 1 ω := hae.mono fun ω h => neg_nonneg.2 h
    exact (integral_eq_zero_iff_of_nonneg_ae hnn hX1).1 (le_antisymm h0' (integral_nonneg_of_ae hnn))
  have h1 := hX.laplace 1 1 zero_le_one
  have h2 : ∫ ω, Real.exp (-1 * X 1 ω) ∂P = ∫ _, (1 : ℝ) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hz] with ω h
    have : X 1 ω = 0 := neg_eq_zero.1 h
    simp [this]
  rw [h1] at h2
  simp only [NNReal.coe_one, one_mul, mul_one, Real.one_rpow, integral_const, probReal_univ, smul_eq_mul] at h2
  exact absurd h2 (Real.one_lt_exp_iff.2 one_pos).ne'

/-- Scaling: `X_t` has the law of `t^{1/p} X_1`. -/
lemma ident_scale (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (t : ℝ≥0) :
    IdentDistrib (X t) (fun ω => (t : ℝ) ^ (1 / p) * X 1 ω) P P := by
  have hs : 0 ≤ (t : ℝ) ^ (1 / p) := Real.rpow_nonneg t.2 _
  have e : ∀ l : ℝ, (fun ω => Real.exp (-l * ((t : ℝ) ^ (1 / p) * X 1 ω))) =
      fun ω => Real.exp (-(l * (t : ℝ) ^ (1 / p)) * X 1 ω) := fun l => funext fun ω => by
    congr 1
    ring
  refine identDistrib_of_laplace (hX.meas t) ((hX.meas 1).const_mul _) (integrable_laplace hX t) (fun l hl => ?_)
    fun l hl => ?_
  · rw [e]
    exact integrable_laplace hX 1 _ (mul_nonneg hl hs)
  · rw [e, hX.laplace t l hl, hX.laplace 1 _ (mul_nonneg hl hs), Real.mul_rpow hl hs, ← Real.rpow_mul t.coe_nonneg,
      one_div_mul_cancel (by linarith [hp.1]), Real.rpow_one]
    congr 1
    push_cast
    ring

lemma measure_scale (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) {t : ℝ≥0} (ht : 0 < t) {U : Set ℝ}
    (hU : MeasurableSet U) : P {ω | (t : ℝ) ^ (-(1 / p)) * X t ω ∈ U} = P {ω | X 1 ω ∈ U} := by
  have hm : Measurable fun x : ℝ => (t : ℝ) ^ (-(1 / p)) * x := measurable_const.mul measurable_id
  have h := ((ident_scale hp hX t).comp hm).measure_mem_eq hU
  refine h.trans (congrArg P (Set.ext fun ω => ?_))
  have ht' : (0 : ℝ) < t := ht
  show (t : ℝ) ^ (-(1 / p)) * ((t : ℝ) ^ (1 / p) * X 1 ω) ∈ U ↔ X 1 ω ∈ U
  rw [← mul_assoc, ← Real.rpow_add ht', neg_add_cancel, Real.rpow_zero, one_mul]

/-! ## The zero-one law -/

lemma zero_one_tail {β : Type*} [MeasurableSpace β] {M : ℕ → Ω → β} (hM : ∀ k, Measurable (M k))
    (hi : iIndepFun M P) (B : Set Ω) (Bn : ℕ → Set Ω)
    (hBn : ∀ N, MeasurableSet[⨆ k ≥ N, MeasurableSpace.comap (M k) inferInstance] (Bn N)) (he : ∀ N, Bn N =ᵐ[P] B) :
    P B = 0 ∨ P B = 1 := by
  set B' : Set Ω := ⋂ j : ℕ, ⋃ N ≥ j, Bn N with hB'
  have hae : B' =ᵐ[P] B := by
    have : ∀ᵐ ω ∂P, ∀ N, (ω ∈ Bn N ↔ ω ∈ B) := ae_all_iff.2 fun N => (he N).mem_iff
    filter_upwards [this] with ω h
    refine propext ?_
    show ω ∈ B' ↔ ω ∈ B
    simp only [hB', mem_iInter, mem_iUnion, h]
    exact ⟨fun h' => by obtain ⟨_, _, h''⟩ := h' 0; exact h'', fun h' j => ⟨j, le_rfl, h'⟩⟩
  have htail : MeasurableSet[limsup (fun k => MeasurableSpace.comap (M k) inferInstance) atTop] B' := by
    rw [limsup_eq_iInf_iSup_of_nat, measurableSet_iInf]
    intro n
    have e : B' = ⋂ j : ℕ, ⋃ N ≥ j + n, Bn N := by
      ext ω
      simp only [hB', mem_iInter, mem_iUnion]
      refine ⟨fun h j => h (j + n), fun h j => ?_⟩
      obtain ⟨N, hN, h'⟩ := h j
      exact ⟨N, le_trans (Nat.le_add_right j n) hN, h'⟩
    rw [e]
    refine MeasurableSet.iInter fun j => MeasurableSet.iUnion fun N => MeasurableSet.iUnion fun hN => ?_
    have hle : (⨆ k ≥ N, MeasurableSpace.comap (M k) inferInstance) ≤
        ⨆ k ≥ n, MeasurableSpace.comap (M k) inferInstance :=
      biSup_mono fun k hk => le_trans (le_trans (Nat.le_add_left n j) hN) hk
    exact hle _ (hBn N)
  rw [← measure_congr hae]
  exact measure_zero_or_one_of_measurableSet_limsup_atTop (fun k => (hM k).comap_le) hi htail

/-- The probability that infinitely many of the events occur is at least the common lower bound of their
probabilities. -/
lemma le_measure_frequently {E : ℕ → Set Ω} (hE : ∀ n, NullMeasurableSet (E n) P) {a : ℝ≥0∞} (ha : ∀ n, a ≤ P (E n)) :
    a ≤ P (⋂ j : ℕ, ⋃ n ≥ j, E n) := by
  have hanti : Antitone fun j : ℕ => ⋃ n ≥ j, E n := fun i j h =>
    iUnion₂_subset fun n hn => subset_iUnion₂ (s := fun n _ => E n) n (le_trans h hn)
  have ht := tendsto_measure_iInter_atTop (μ := P)
    (fun j => NullMeasurableSet.iUnion fun n => NullMeasurableSet.iUnion fun _ => hE n) hanti ⟨0, measure_ne_top _ _⟩
  exact ge_of_tendsto' ht fun j => (ha j).trans (measure_mono (subset_iUnion₂ (s := fun n _ => E n) j le_rfl))

/-! ## The paths of the point measure -/

/-- The measurable function of the points which is used for the increment from `s` to `t`. -/
def incr (p : ℝ) (ν : Measure (ℝ≥0 × ℝ)) (s t : ℝ≥0) : ℝ := limUnder atTop fun m => Sn 1 p ν m t - Sn 1 p ν m s

lemma measurable_incr (p : ℝ) (s t : ℝ≥0) : Measurable fun ν => incr p ν s t :=
  (StronglyMeasurable.limUnder fun m => ((measurable_Sn 1 p m t).sub (measurable_Sn 1 p m s)).stronglyMeasurable).measurable

lemma Sn_restrict_Iic (p : ℝ) (ν : Measure (ℝ≥0 × ℝ)) (m : ℕ) (t : ℝ≥0) :
    Sn 1 p (ν.restrict (Iic t ×ˢ univ)) m t = Sn 1 p ν m t := by
  have h : (Iic t ×ˢ Ioi (un m)) ∩ (Iic t ×ˢ univ) = (Iic t ×ˢ Ioi (un m) : Set (ℝ≥0 × ℝ)) :=
    inter_eq_left.2 (prod_mono Subset.rfl (subset_univ _))
  unfold Sn
  rw [Measure.restrict_restrict (measurableSet_Iic.prod measurableSet_Ioi), h]

/-- The increment from `s` to `t` depends only on the points after `s`. -/
lemma incr_restrict_Ioi {p : ℝ} {ν : Measure (ℝ≥0 × ℝ)}
    (hfin : ∀ m t, ∫⁻ x in Iic t ×ˢ Ioi (un m), ENNReal.ofReal x.2 ∂ν ≠ ⊤) {s t : ℝ≥0} (hst : s ≤ t) (m : ℕ) :
    Sn 1 p (ν.restrict (Ioi s ×ˢ univ)) m t - Sn 1 p (ν.restrict (Ioi s ×ˢ univ)) m s =
      Sn 1 p ν m t - Sn 1 p ν m s := by
  have h1 : (Iic s ×ˢ Ioi (un m)) ∩ (Ioi s ×ˢ univ) = (∅ : Set (ℝ≥0 × ℝ)) := by
    rw [prod_inter_prod, Iic_inter_Ioi, Ioc_self, empty_prod]
  have h2 : (Iic t ×ˢ Ioi (un m)) ∩ (Ioi s ×ˢ univ) = (Ioc s t ×ˢ Ioi (un m) : Set (ℝ≥0 × ℝ)) := by
    rw [prod_inter_prod, inter_comm (Iic t), Ioi_inter_Iic, inter_univ]
  have h3 : (Iic t ×ˢ Ioi (un m) : Set (ℝ≥0 × ℝ)) = Iic s ×ˢ Ioi (un m) ∪ Ioc s t ×ˢ Ioi (un m) := by
    rw [← union_prod, Iic_union_Ioc_eq_Iic hst]
  have hd : Disjoint (Iic s ×ˢ Ioi (un m) : Set (ℝ≥0 × ℝ)) (Ioc s t ×ˢ Ioi (un m)) :=
    Disjoint.set_prod_left (Iic_disjoint_Ioc le_rfl) _ _
  have hsum : ∫⁻ x in Iic t ×ˢ Ioi (un m), ENNReal.ofReal x.2 ∂ν =
      (∫⁻ x in Iic s ×ˢ Ioi (un m), ENNReal.ofReal x.2 ∂ν) + ∫⁻ x in Ioc s t ×ˢ Ioi (un m), ENNReal.ofReal x.2 ∂ν := by
    rw [h3, lintegral_union (measurableSet_Ioc.prod measurableSet_Ioi) hd]
  have hfin2 : ∫⁻ x in Ioc s t ×ˢ Ioi (un m), ENNReal.ofReal x.2 ∂ν ≠ ⊤ := by
    have h := hfin m t
    rw [hsum] at h
    exact (ENNReal.add_ne_top.1 h).2
  have e1 : ∫⁻ x in Iic t ×ˢ Ioi (un m), ENNReal.ofReal x.2 ∂ν.restrict (Ioi s ×ˢ univ) =
      ∫⁻ x in Ioc s t ×ˢ Ioi (un m), ENNReal.ofReal x.2 ∂ν := by
    rw [Measure.restrict_restrict (measurableSet_Iic.prod measurableSet_Ioi), h2]
  have e2 : ∫⁻ x in Iic s ×ˢ Ioi (un m), ENNReal.ofReal x.2 ∂ν.restrict (Ioi s ×ˢ univ) = 0 := by
    rw [Measure.restrict_restrict (measurableSet_Iic.prod measurableSet_Ioi), h1, Measure.restrict_empty,
      lintegral_zero_measure]
  unfold Sn
  rw [e1, e2, hsum, ENNReal.toReal_add (hfin m s) hfin2, ENNReal.toReal_zero]
  ring

/-- A regular path together with the point measure of its jumps. -/
structure Reg (p : ℝ) (x : ℝ≥0 → ℝ) (ν : Measure (ℝ≥0 × ℝ)) : Prop extends Good p x ν where
  zero : x 0 = 0
  atom : ν ({0} ×ˢ univ) = 0

lemma exists_reg (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) :
    ∃ N : Ω → Measure (ℝ≥0 × ℝ), Measurable N ∧ IsPoisson N (IntSt 1 p) P ∧ ∀ᵐ ω ∂P, Reg p (path X ω) (N ω) := by
  obtain ⟨N, hNm, hN, hae⟩ := stable_jumps hX hp one_pos
  have hfin := ae_fin hN hNm one_pos hp
  refine ⟨N, hNm, hN, ?_⟩
  have huni := ae_uniform hN hNm one_pos hp
  filter_upwards [hae, hfin, huni, hX.zero] with ω h h1 h2 h0
  refine ⟨⟨h.1, h.2.1, fun t => ?_, h1.1⟩, h0, ?_⟩
  · rw [show path X ω t = Phi 1 p (N ω) t from congrFun h.2.2.1 t]
    exact (h2 t).tendsto_at (mem_Iic.2 le_rfl)
  · rw [h.2.2.2, markMeasure_apply _ _ ((measurableSet_singleton _).prod .univ), ENNReal.tsum_eq_zero]
    intro v
    refine indicator_apply_eq_zero.2 fun hv => indicator_of_notMem (fun h' => ?_) _
    have hv0 : v = 0 := h'.1
    rw [hv0] at hv
    exact absurd (show 0 < jump (path X ω) 0 from hv) (by rw [jump_zero]; exact lt_irrefl _)

/-- The points in slabs of time are independent. -/
lemma indep_slabs {N : Ω → Measure (ℝ≥0 × ℝ)} (hN : IsPoisson N (IntSt 1 p) P) (hNm : Measurable N) {I : ℕ → Set ℝ≥0} (hI : ∀ k, MeasurableSet (I k))
    (hd : Pairwise (Function.onFun Disjoint I)) : iIndepFun (fun k ω => (N ω).restrict (I k ×ˢ univ)) P :=
  MoT.POIA.iIndepFun_restrict hN hNm.aemeasurable (fun k => (hI k).prod .univ)
    fun a b hab => Disjoint.set_prod_left (hd hab) _ _

/-! ## Both signs at time zero -/

lemma sum_slabs {t : ℕ → ℝ≥0} (ht : Antitone t) (hd : Pairwise (Function.onFun Disjoint fun k => Ioc (t (k + 1)) (t k)))
    (hpos : ∀ n, 0 < t n) (hlim : Tendsto t atTop (𝓝 0)) (ν : Measure (ℝ≥0 × ℝ)) (h0 : ν ({0} ×ˢ univ) = 0) (n : ℕ) :
    Measure.sum (fun k => ν.restrict (Ioc (t (k + n + 1)) (t (k + n)) ×ˢ univ)) = ν.restrict (Iic (t n) ×ˢ univ) := by
  have hU : ⋃ k, Ioc (t (k + n + 1)) (t (k + n)) = Ioc 0 (t n) := by
    ext v
    simp only [mem_iUnion, mem_Ioc]
    constructor
    · rintro ⟨k, h1, h2⟩
      exact ⟨zero_le.trans_lt h1, h2.trans (ht (Nat.le_add_left n k))⟩
    · rintro ⟨h1, h2⟩
      have hex : ∃ j, t (j + n) < v := by
        have := (hlim.comp (tendsto_add_atTop_nat n)).eventually_lt_const h1
        exact this.exists
      have hj := Nat.find_spec hex
      have hj0 : Nat.find hex ≠ 0 := by
        intro h
        rw [h, Nat.zero_add] at hj
        exact absurd h2 (not_le.2 hj)
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hj0
      have hk' : ¬ t (k + n) < v := Nat.find_min hex (by omega)
      rw [hk, Nat.succ_add] at hj
      exact ⟨k, hj, not_lt.1 hk'⟩
  rw [← Measure.restrict_iUnion (fun a b hab => Disjoint.set_prod_left (hd fun h => hab (Nat.add_right_cancel h)) _ _)
    (fun k => measurableSet_Ioc.prod .univ), ← iUnion_prod_const, hU]
  refine Measure.restrict_congr_set ?_
  have e : (Iic (t n) ×ˢ univ : Set (ℝ≥0 × ℝ)) = Ioc 0 (t n) ×ˢ univ ∪ {0} ×ˢ univ := by
    rw [← union_prod, union_singleton, Ioc_insert_left zero_le, ← bot_eq_zero'', Icc_bot]
  rw [e]
  exact (union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.2 h0)).symm

lemma ae_frequently_small (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) {U : Set ℝ} (hU : MeasurableSet U)
    (hcone : ∀ a : ℝ, 0 < a → ∀ x, a * x ∈ U ↔ x ∈ U) (hpos : P {ω | X 1 ω ∈ U} ≠ 0) :
    ∀ᵐ ω ∂P, ∀ j : ℕ, ∃ n ≥ j, X ((1 / 2) ^ n) ω ∈ U := by
  obtain ⟨N, hNm, hN, hae⟩ := exists_reg hp hX
  set t : ℕ → ℝ≥0 := fun n => (1 / 2) ^ n with ht
  have htpos : ∀ n, 0 < t n := fun n => by positivity
  have htanti : Antitone t := fun a b h => pow_le_pow_of_le_one zero_le (by norm_num) h
  have htlim : Tendsto t atTop (𝓝 0) := NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  have hd : Pairwise (Function.onFun Disjoint fun k => Ioc (t (k + 1)) (t k)) :=
    htanti.pairwise_disjoint_on_Ioc_succ
  set M : ℕ → Ω → Measure (ℝ≥0 × ℝ) := fun k ω => (N ω).restrict (Ioc (t (k + 1)) (t k) ×ˢ univ) with hM
  have hMm : ∀ k, Measurable (M k) := fun k => (measurable_restrict' (measurableSet_Ioc.prod .univ)).comp hNm
  have hMi : iIndepFun M P := indep_slabs hN hNm (fun k => measurableSet_Ioc) hd
  set E : ℕ → Set Ω := fun n => {ω | Phi 1 p (Measure.sum fun k => M (k + n) ω) (t n) ∈ U} with hE
  have hEX : ∀ n, E n =ᵐ[P] {ω | X (t n) ω ∈ U} := by
    intro n
    filter_upwards [hae] with ω h
    refine propext ?_
    have e : Phi 1 p (Measure.sum fun k => M (k + n) ω) (t n) = X (t n) ω := by
      rw [sum_slabs htanti hd htpos htlim (N ω) h.atom n]
      unfold Phi
      simp only [Sn_restrict_Iic]
      exact (h.sum (t n)).limUnder_eq
    show Phi 1 p (Measure.sum fun k => M (k + n) ω) (t n) ∈ U ↔ X (t n) ω ∈ U
    rw [e]
  have hEm : ∀ n j, j ≤ n → MeasurableSet[⨆ k ≥ j, MeasurableSpace.comap (M k) inferInstance] (E n) := by
    intro n j hjn
    have hsum : Measurable[⨆ k ≥ j, MeasurableSpace.comap (M k) inferInstance]
        fun ω => Measure.sum fun k => M (k + n) ω := by
      refine @Measure.measurable_of_measurable_coe _ _ _ (⨆ k ≥ j, MeasurableSpace.comap (M k) inferInstance) _
        fun A hA => ?_
      simp only [Measure.sum_apply _ hA]
      refine Measurable.ennreal_tsum fun k => ?_
      have h1 : Measurable[MeasurableSpace.comap (M (k + n)) inferInstance] fun ω => M (k + n) ω A :=
        (Measure.measurable_coe hA).comp (comap_measurable (M (k + n)))
      exact h1.mono (le_iSup₂ (f := fun k (_ : k ≥ j) => MeasurableSpace.comap (M k) inferInstance) (k + n)
        (le_trans hjn (Nat.le_add_left n k))) le_rfl
    exact ((measurable_Phi 1 p (t n)).comp hsum) hU
  set B : Set Ω := ⋂ j : ℕ, ⋃ n ≥ j, E n with hB
  have h01 : P B = 0 ∨ P B = 1 := by
    refine zero_one_tail hMm hMi B (fun _ => B) (fun j => ?_) fun _ => ae_eq_refl _
    have e : B = ⋂ i : ℕ, ⋃ n ≥ i + j, E n := by
      ext ω
      simp only [hB, mem_iInter, mem_iUnion]
      refine ⟨fun h i => h (i + j), fun h i => ?_⟩
      obtain ⟨n, hn, h'⟩ := h i
      exact ⟨n, le_trans (Nat.le_add_right i j) hn, h'⟩
    rw [e]
    exact MeasurableSet.iInter fun i => MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun hn =>
      hEm n j (le_trans (Nat.le_add_left j i) hn)
  have hEm' : ∀ n, NullMeasurableSet (E n) P := fun n =>
    (show MeasurableSet (E n) from (iSup₂_le fun k _ => (hMm k).comap_le) _ (hEm n 0 n.zero_le)).nullMeasurableSet
  have hge : P {ω | X 1 ω ∈ U} ≤ P B := by
    refine le_measure_frequently hEm' fun n => le_of_eq ?_
    rw [measure_congr (hEX n), ← measure_scale hp hX (htpos n) hU]
    refine congrArg P (Set.ext fun ω => ?_)
    exact hcone _ (Real.rpow_pos_of_pos (NNReal.coe_pos.2 (htpos n)) _) _
  have h1 : P B = 1 := h01.resolve_left fun h => hpos (le_antisymm (h ▸ hge) zero_le)
  have hBm : NullMeasurableSet B P :=
    MeasurableSet.nullMeasurableSet (MeasurableSet.iInter fun i => MeasurableSet.iUnion fun n =>
      MeasurableSet.iUnion fun _ => (iSup₂_le fun k _ => (hMm k).comap_le) _ (hEm n 0 n.zero_le))
  have hBae : ∀ᵐ ω ∂P, ω ∈ B := (mem_ae_iff_prob_eq_one₀ hBm).2 h1
  filter_upwards [hBae, ae_all_iff.2 fun n => (hEX n).mem_iff] with ω h h' j
  simp only [hB, mem_iInter, mem_iUnion] at h
  obtain ⟨n, hn, hn'⟩ := h j
  exact ⟨n, hn, (h' n).1 hn'⟩

/-- **F3, both signs immediately.** -/
theorem f3_both_signs (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ≥0, 0 < ε → (∃ t ≤ ε, X t ω < 0) ∧ ∃ t ≤ ε, 0 < X t ω := by
  have h1 := ae_frequently_small hp hX (U := Iio 0) measurableSet_Iio
    (fun a ha x => by simp only [mem_Iio]; exact ⟨fun h => neg_of_mul_neg_right h ha.le, mul_neg_of_pos_of_neg ha⟩)
    (pos_one_neg hp hX)
  have h2 := ae_frequently_small hp hX (U := Ioi 0) measurableSet_Ioi
    (fun a ha x => by simp only [mem_Ioi]; exact mul_pos_iff_of_pos_left ha) (pos_one_pos hp hX)
  filter_upwards [h1, h2] with ω h1 h2 ε hε
  have htlim : Tendsto (fun n : ℕ => (1 / 2 : ℝ≥0) ^ n) atTop (𝓝 0) :=
    NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  obtain ⟨j, hj⟩ := eventually_atTop.1 (htlim.eventually_le_const hε)
  obtain ⟨n, hn, h⟩ := h1 j
  obtain ⟨m, hm, h'⟩ := h2 j
  exact ⟨⟨_, hj n hn, h⟩, _, hj m hm, h'⟩

/-! ## Unboundedness -/

/-- The sequence `X_n / n^{1/p}` comes back to a fixed positive distance on either side. -/
lemma ae_frequently_large (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (σ c : ℝ) (hc : 0 < c)
    (hpos : P {ω | c < σ * X 1 ω} ≠ 0) :
    ∀ᵐ ω ∂P, ∀ q : ℝ, q < c → ∀ j : ℕ, ∃ n ≥ j, q < σ * (((n + 1 : ℕ) : ℝ) ^ (-(1 / p)) * X (n + 1 : ℕ) ω) := by
  obtain ⟨N, hNm, hN, hae⟩ := exists_reg hp hX
  set I : ℕ → Set ℝ≥0 := fun k => Ioc (k : ℝ≥0) ((k + 1 : ℕ) : ℝ≥0) with hI
  have hmono : Monotone fun k : ℕ => (k : ℝ≥0) := Nat.mono_cast
  have hd : Pairwise (Function.onFun Disjoint I) := hmono.pairwise_disjoint_on_Ioc_succ
  set M : ℕ → Ω → Measure (ℝ≥0 × ℝ) := fun k ω => (N ω).restrict (I k ×ˢ univ) with hM
  have hMm : ∀ k, Measurable (M k) := fun k => (measurable_restrict' (measurableSet_Ioc.prod .univ)).comp hNm
  have hMi : iIndepFun M P := indep_slabs hN hNm (fun k => measurableSet_Ioc) hd
  set w : ℕ → ℝ := fun n => ((n + 1 : ℕ) : ℝ) ^ (-(1 / p)) with hw
  have hwlim : Tendsto w atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by have := hp.1; positivity : (0 : ℝ) < 1 / p)).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  -- the sequence built from the points after the time `J`
  set W : ℕ → ℕ → Ω → ℝ := fun J n ω =>
    σ * (w n * incr p (Measure.sum fun k => M (k + J) ω) J (n + 1 : ℕ)) with hW
  have hWm : ∀ J n, Measurable[⨆ k ≥ J, MeasurableSpace.comap (M k) inferInstance] (W J n) := by
    intro J n
    have hsum : Measurable[⨆ k ≥ J, MeasurableSpace.comap (M k) inferInstance]
        fun ω => Measure.sum fun k => M (k + J) ω := by
      refine @Measure.measurable_of_measurable_coe _ _ _ (⨆ k ≥ J, MeasurableSpace.comap (M k) inferInstance) _
        fun A hA => ?_
      simp only [Measure.sum_apply _ hA]
      refine Measurable.ennreal_tsum fun k => ?_
      have h1 : Measurable[MeasurableSpace.comap (M (k + J)) inferInstance] fun ω => M (k + J) ω A :=
        (Measure.measurable_coe hA).comp (comap_measurable (M (k + J)))
      exact h1.mono (le_iSup₂ (f := fun k (_ : k ≥ J) => MeasurableSpace.comap (M k) inferInstance) (k + J)
        (Nat.le_add_left J k)) le_rfl
    exact (((measurable_incr p _ _).comp hsum).const_mul (w n)).const_mul σ
  have hslab : ∀ (ν : Measure (ℝ≥0 × ℝ)) (J : ℕ),
      Measure.sum (fun k => ν.restrict (I (k + J) ×ˢ univ)) = ν.restrict (Ioi (J : ℝ≥0) ×ˢ univ) := by
    intro ν J
    have hU : ⋃ k, I (k + J) = Ioi (J : ℝ≥0) := by
      ext v
      simp only [hI, mem_iUnion, mem_Ioc, mem_Ioi]
      constructor
      · rintro ⟨k, h1, -⟩
        exact lt_of_le_of_lt (Nat.cast_le.2 (Nat.le_add_left J k)) h1
      · intro h
        have hv : J < ⌈v⌉₊ := Nat.lt_ceil.2 h
        refine ⟨⌈v⌉₊ - 1 - J, ?_⟩
        rw [show ⌈v⌉₊ - 1 - J + J = ⌈v⌉₊ - 1 by omega, show ⌈v⌉₊ - 1 + 1 = ⌈v⌉₊ by omega]
        exact ⟨Nat.lt_ceil.1 (by omega), Nat.le_ceil v⟩
    rw [← Measure.restrict_iUnion (fun a b hab => Disjoint.set_prod_left (hd fun h => hab (Nat.add_right_cancel h)) _ _)
      (fun k => measurableSet_Ioc.prod .univ), ← iUnion_prod_const, hU]
  have hWX : ∀ J : ℕ, ∀ᵐ ω ∂P, ∀ n, J ≤ n →
      W J n ω = σ * (w n * X (n + 1 : ℕ) ω) - σ * (w n * X J ω) := by
    intro J
    filter_upwards [hae] with ω h n hn
    have hJn : (J : ℝ≥0) ≤ (n + 1 : ℕ) := Nat.cast_le.2 (hn.trans n.le_succ)
    have e : incr p (Measure.sum fun k => M (k + J) ω) J (n + 1 : ℕ) = X (n + 1 : ℕ) ω - X J ω := by
      rw [hslab]
      unfold incr
      simp only [incr_restrict_Ioi h.fin hJn]
      exact ((h.sum _).sub (h.sum _)).limUnder_eq
    simp only [hW, e]
    ring
  set E : (ℕ → Ω → ℝ) → Set Ω := fun Y => {ω | ∀ q : ℚ, (q : ℝ) < c → ∀ j : ℕ, ∃ n ≥ j, (q : ℝ) < Y n ω} with hE
  set Y : ℕ → Ω → ℝ := fun n ω => σ * (w n * X (n + 1 : ℕ) ω) with hY
  have hEm : ∀ (m : MeasurableSpace Ω) (Z : ℕ → Ω → ℝ) (j₀ : ℕ), (∀ n ≥ j₀, Measurable[m] (Z n)) →
      MeasurableSet[m] (E Z) := by
    intro m Z j₀ hZ
    have e : E Z = ⋂ q : ℚ, ⋂ (_ : (q : ℝ) < c), ⋂ j : ℕ, ⋃ n ≥ max j j₀, {ω | (q : ℝ) < Z n ω} := by
      ext ω
      simp only [hE, mem_ofPred_eq, mem_iInter, mem_iUnion]
      refine forall₂_congr fun q _ => ⟨fun h j => ?_, fun h j => ?_⟩
      · obtain ⟨n, hn, h'⟩ := h (max j j₀)
        exact ⟨n, hn, h'⟩
      · obtain ⟨n, hn, h'⟩ := h j
        exact ⟨n, le_trans (le_max_left _ _) hn, h'⟩
    rw [e]
    refine MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun j =>
      MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun hn => ?_
    exact measurableSet_lt measurable_const (hZ n (le_trans (le_max_right _ _) hn))
  have hEae : ∀ J : ℕ, E (W J) =ᵐ[P] E Y := by
    intro J
    filter_upwards [hWX J] with ω h
    refine propext ?_
    have hlim : Tendsto (fun n => σ * (w n * X J ω)) atTop (𝓝 0) := by
      simpa using (hwlim.mul_const (X J ω)).const_mul σ
    have key : ∀ (Z Z' : ℕ → ℝ), Tendsto (fun n => Z n - Z' n) atTop (𝓝 0) →
        (∀ q : ℚ, (q : ℝ) < c → ∀ j : ℕ, ∃ n ≥ j, (q : ℝ) < Z n) →
        ∀ q : ℚ, (q : ℝ) < c → ∀ j : ℕ, ∃ n ≥ j, (q : ℝ) < Z' n := by
      intro Z Z' hz h q hq j
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hq
      obtain ⟨j1, hj1⟩ := eventually_atTop.1 (hz.eventually_lt_const (sub_pos.2 hr1))
      obtain ⟨n, hn, h'⟩ := h r hr2 (max j j1)
      refine ⟨n, le_trans (le_max_left _ _) hn, ?_⟩
      have := hj1 n (le_trans (le_max_right _ _) hn)
      linarith
    show (∀ q : ℚ, (q : ℝ) < c → ∀ j : ℕ, ∃ n ≥ j, (q : ℝ) < W J n ω) ↔
      ∀ q : ℚ, (q : ℝ) < c → ∀ j : ℕ, ∃ n ≥ j, (q : ℝ) < Y n ω
    have hdiff : Tendsto (fun n => Y n ω - W J n ω) atTop (𝓝 0) := by
      refine hlim.congr' ?_
      filter_upwards [eventually_ge_atTop J] with n hn
      rw [h n hn]
      simp only [hY]
      ring
    refine ⟨key _ _ ?_, key _ _ hdiff⟩
    simpa using hdiff.neg
  have h01 : P (E Y) = 0 ∨ P (E Y) = 1 :=
    zero_one_tail hMm hMi (E Y) (fun J => E (W J)) (fun J => hEm _ (W J) 0 fun n _ => hWm J n) hEae
  have hYm : ∀ n, AEMeasurable (Y n) P := fun n => ((hX.meas _).const_mul (w n)).const_mul σ
  have hge : P {ω | c < σ * X 1 ω} ≤ P (E Y) := by
    refine le_trans (le_measure_frequently (E := fun n => {ω | c < Y n ω})
      (fun n => nullMeasurableSet_lt aemeasurable_const (hYm n)) fun n => le_of_eq ?_) (measure_mono fun ω hω => ?_)
    · have h := measure_scale hp hX (t := ((n + 1 : ℕ) : ℝ≥0)) (by positivity)
        (U := {x | c < σ * x}) (measurableSet_lt measurable_const (measurable_const.mul measurable_id))
      exact h.symm
    · intro q hq j
      simp only [mem_iInter, mem_iUnion] at hω
      obtain ⟨n, hn, h⟩ := hω j
      exact ⟨n, hn, hq.trans h⟩
  have h1 : P (E Y) = 1 := h01.resolve_left fun h => hpos (le_antisymm (h ▸ hge) zero_le)
  have hnull : NullMeasurableSet (E Y) P :=
    (hEm _ (W 0) 0 fun n _ => (hWm 0 n).mono (iSup₂_le fun k _ => (hMm k).comap_le) le_rfl).nullMeasurableSet.congr
      (hEae 0)
  have hBae : ∀ᵐ ω ∂P, ω ∈ E Y := (mem_ae_iff_prob_eq_one₀ hnull).2 h1
  filter_upwards [hBae] with ω h q hq j
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hq
  obtain ⟨n, hn, h'⟩ := h r hr2 j
  exact ⟨n, hn, hr1.trans h'⟩

/-- **F3, the path is unbounded above and below.** -/
theorem f3_unbounded (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) :
    ∀ᵐ ω ∂P, ¬ BddAbove (range (path X ω)) ∧ ¬ BddBelow (range (path X ω)) := by
  have hc : ∀ σ : ℝ, P {ω | 0 < σ * X 1 ω} ≠ 0 → ∃ c : ℝ, 0 < c ∧ P {ω | c < σ * X 1 ω} ≠ 0 := by
    intro σ h
    have e : {ω | 0 < σ * X 1 ω} = ⋃ m : ℕ, {ω | 1 / ((m : ℝ) + 1) < σ * X 1 ω} := by
      ext ω
      simp only [mem_ofPred_eq, mem_iUnion]
      exact ⟨fun h => exists_nat_one_div_lt h, fun ⟨m, hm⟩ => lt_trans Nat.one_div_pos_of_nat hm⟩
    rw [e] at h
    obtain ⟨m, hm⟩ := exists_measure_pos_of_not_measure_iUnion_null h
    exact ⟨_, Nat.one_div_pos_of_nat, hm.ne'⟩
  obtain ⟨a, ha, ha'⟩ := hc 1 (by simpa only [one_mul] using pos_one_pos hp hX)
  obtain ⟨b, hb, hb'⟩ := hc (-1) (by simpa only [neg_one_mul, neg_pos] using pos_one_neg hp hX)
  filter_upwards [ae_frequently_large hp hX 1 a ha ha', ae_frequently_large hp hX (-1) b hb hb'] with ω h1 h2
  have key : ∀ (σ c : ℝ), 0 < c →
      (∀ q : ℝ, q < c → ∀ j : ℕ, ∃ n ≥ j, q < σ * (((n + 1 : ℕ) : ℝ) ^ (-(1 / p)) * X (n + 1 : ℕ) ω)) →
      ∀ C : ℝ, ∃ t, C < σ * X t ω := by
    intro σ c hc h C
    have hpos : (0 : ℝ) < 1 / p := by have := hp.1; positivity
    have hlim : Tendsto (fun n : ℕ => c / 2 * ((n + 1 : ℕ) : ℝ) ^ (1 / p)) atTop atTop :=
      ((tendsto_rpow_atTop hpos).comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).const_mul_atTop (half_pos hc)
    obtain ⟨j, hj⟩ := eventually_atTop.1 (hlim.eventually_gt_atTop C)
    obtain ⟨n, hn, h'⟩ := h (c / 2) (half_lt_self hc) j
    refine ⟨(n + 1 : ℕ), (hj n hn).trans ?_⟩
    have hn0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hr : 0 < ((n + 1 : ℕ) : ℝ) ^ (1 / p) := Real.rpow_pos_of_pos hn0 _
    have e : ((n + 1 : ℕ) : ℝ) ^ (-(1 / p)) * ((n + 1 : ℕ) : ℝ) ^ (1 / p) = 1 := by
      rw [← Real.rpow_add hn0, neg_add_cancel, Real.rpow_zero]
    refine (mul_lt_mul_of_pos_right h' hr).trans_eq ?_
    linear_combination (σ * X (n + 1 : ℕ) ω) * e
  constructor
  · rintro ⟨C, hC⟩
    obtain ⟨t, ht⟩ := key 1 a ha h1 C
    rw [one_mul] at ht
    exact absurd (hC (mem_range_self t)) (not_le.2 ht)
  · rintro ⟨C, hC⟩
    obtain ⟨t, ht⟩ := key (-1) b hb h2 (-C)
    have := hC (mem_range_self (f := path X ω) t)
    simp only [path] at this
    linarith

/-! ## The passages -/

/-- A right continuous path without negative jumps, unbounded below, passes continuously below every level. -/
lemma passage {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (hnd : ∀ s, 0 ≤ jump x s) (h0 : x 0 = 0)
    (hsign : ∀ ε : ℝ≥0, 0 < ε → ∃ t ≤ ε, x t < 0) (hb : ¬ BddBelow (range x)) {y : ℝ} (hy : 0 ≤ y) :
    {t | x t < -y}.Nonempty ∧ x (lineTime x y) = -y ∧ Function.leftLim x (lineTime x y) = -y := by
  have hne : {t | x t < -y}.Nonempty := by
    obtain ⟨_, ⟨t, rfl⟩, ht⟩ := not_bddBelow_iff.1 hb (-y)
    exact ⟨t, ht⟩
  refine ⟨hne, ?_⟩
  set τ := lineTime x y with hτ
  rcases hy.eq_or_lt with rfl | hy'
  · have h : τ = 0 := by
      refine le_antisymm ?_ zero_le
      refine le_of_forall_gt_imp_ge_of_dense fun ε hε => ?_
      obtain ⟨t, ht, ht'⟩ := hsign ε hε
      exact (csInf_le (OrderBot.bddBelow _) (show t ∈ {t | x t < -(0 : ℝ)} by simpa using ht')).trans ht
    have hl : Function.leftLim x 0 = x 0 :=
      leftLim_eq_of_eq_bot x (by rw [← bot_eq_zero', Iio_bot, nhdsWithin_empty])
    rw [h, hl, h0, neg_zero]
    exact ⟨rfl, rfl⟩
  have hbelow : ∀ t < τ, -y ≤ x t := fun t ht => by
    by_contra h
    exact absurd (csInf_le (OrderBot.bddBelow _) (show t ∈ {t | x t < -y} from not_le.1 h)) (not_le.2 ht)
  have hτ0 : 0 < τ := by
    have h := (hx.isRightContinuous 0).tendsto
    rw [h0] at h
    obtain ⟨u, hu, hsub⟩ := (nhdsGT_basis (0 : ℝ≥0)).mem_iff.1 (h.eventually_const_lt (neg_lt_zero.2 hy'))
    refine hu.trans_le (le_csInf hne fun t ht => ?_)
    by_contra hcon
    rcases eq_or_ne t 0 with rfl | ht0
    · have h' : x 0 < -y := ht
      rw [h0] at h'
      linarith
    exact lt_asymm (show x t < -y from ht) (hsub ⟨pos_iff_ne_zero.2 ht0, not_le.1 hcon⟩)
  have hat : x τ ≤ -y := by
    by_contra h
    rw [not_le] at h
    have h' := (hx.isRightContinuous τ).tendsto.eventually_const_lt h
    obtain ⟨u, hu, hsub⟩ := (nhdsGT_basis τ).mem_iff.1 h'
    have : u ≤ τ := by
      refine le_csInf hne fun t ht => ?_
      by_contra hcon
      rw [not_le] at hcon
      rcases lt_trichotomy t τ with h1 | h1 | h1
      · exact absurd (hbelow t h1) (not_le.2 ht)
      · subst h1
        exact lt_asymm h ht
      · exact lt_asymm (show x t < -y from ht) (hsub ⟨h1, hcon⟩)
    exact absurd this (not_le.2 hu)
  have hleft : -y ≤ Function.leftLim x τ := by
    obtain ⟨l, hl⟩ := hx.tendsto_nhdsLT τ
    have : (𝓝[<] τ).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hτ0⟩
    rw [leftLim_eq_of_tendsto hl]
    exact ge_of_tendsto hl (eventually_mem_nhdsWithin.mono fun t ht => hbelow t ht)
  have hj : Function.leftLim x τ ≤ x τ := sub_nonneg.1 (hnd τ)
  exact ⟨le_antisymm hat (hleft.trans hj), le_antisymm (hj.trans hat) hleft⟩

/-- **F3, the passages below the levels.** -/
theorem f3_passages (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) :
    ∀ᵐ ω ∂P, ∀ y : ℝ, 0 ≤ y → {t | path X ω t < -y}.Nonempty ∧
      path X ω (lineTime (path X ω) y) = -y ∧ Function.leftLim (path X ω) (lineTime (path X ω) y) = -y := by
  filter_upwards [hX.cadlag, f1_no_negative_jumps hp hX, hX.zero, f3_both_signs hp hX, f3_unbounded hp hX]
    with ω h1 h2 h3 h4 h5 y hy
  exact passage h1 h2 h3 (fun ε hε => (h4 ε hε).1) h5.2 hy

end MoT.Pf.S27_F3
