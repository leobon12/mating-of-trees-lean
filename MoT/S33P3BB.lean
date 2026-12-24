import MoT.Pf.S27_F1
import MoT.S32L6CD

/-!
# 33.P3b, part B: the jumps by decreasing size

`ae_distinct`: almost surely the jumps of the stable process have different sizes. `ae_infinite`: there are infinitely many in every interval `[0,t]`.
`rank_bij`: for a path with these properties and with bounded jump times `rankJump` lists all jumps, each once.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S33P3B

open MoT.Lev MoT.POIA MoT.S32L6C MoT.Pf.S27_F1

/-! ## The list by decreasing size -/

section Rank
variable {V : ℝ≥0 → ℝ}

/-- The larger jumps. -/
def larger (V : ℝ≥0 → ℝ) (r : ℝ≥0) : Set ℝ≥0 := {r' | r' ∈ jumps V ∧ jump V r < jump V r'}

theorem rank_bij (hV : IsCadlag V) {T : ℝ≥0} (hT : ∀ r ∈ jumps V, r ≤ T) (hd : ∀ r ∈ jumps V, ∀ r' ∈ jumps V, jump V r = jump V r' → r = r')
    (hi : (jumps V).Infinite) : BijOn (rankJump V) univ (jumps V) := by
  have hf : ∀ r ∈ jumps V, (larger V r).Finite := fun r hr =>
    (finite_jumps hV hr T).subset fun s hs => ⟨hT s hs.1, hs.2.trans_le (le_abs_self _)⟩
  have hss : ∀ r ∈ jumps V, ∀ r' ∈ jumps V, jump V r < jump V r' → (larger V r').ncard < (larger V r).ncard := fun r hr r' hr' h =>
    ncard_lt_ncard ⟨fun s hs => ⟨hs.1, h.trans hs.2⟩, fun hsub => lt_irrefl _ (hsub ⟨hr', h⟩ : r' ∈ larger V r').2⟩ (hf r hr)
  have hinj : InjOn (fun r => (larger V r).ncard) (jumps V) := fun r hr r' hr' h => by
    rcases lt_trichotomy (jump V r) (jump V r') with h1 | h1 | h1
    · exact absurd h (hss r hr r' hr' h1).ne'
    · exact hd r hr r' hr' h1
    · exact absurd h (hss r' hr' r hr h1).ne
  have hrank : ∀ r ∈ jumps V, rankJump V (larger V r).ncard = r := fun r hr => by
    have : rankSet V (larger V r).ncard = {r} := by
      ext s
      refine ⟨fun hs => hinj hs.1 hr hs.2.2, ?_⟩
      rintro rfl
      exact ⟨hr, hf s hr, rfl⟩
    rw [rankJump_eq, this, csInf_singleton]
  -- every rank occurs
  have hdown : ∀ k, (∃ r ∈ jumps V, (larger V r).ncard = k + 1) → ∃ r ∈ jumps V, (larger V r).ncard = k := by
    rintro k ⟨r, hr, hk⟩
    obtain ⟨s, hs, hmin⟩ := (hf r hr).exists_minimalFor (jump V) (larger V r) (nonempty_of_ncard_ne_zero (by omega))
    refine ⟨s, hs.1, ?_⟩
    have e : larger V r = insert s (larger V s) := by
      ext t
      constructor
      · intro ht
        rcases lt_trichotomy (jump V s) (jump V t) with h1 | h1 | h1
        · exact Or.inr ⟨ht.1, h1⟩
        · exact Or.inl (hd t ht.1 s hs.1 h1.symm)
        · exact absurd (hmin ht h1.le) (not_le.2 h1)
      · rintro (rfl | ht)
        · exact hs
        · exact ⟨ht.1, hs.2.trans ht.2⟩
    rw [e, ncard_insert_of_notMem (fun h => lt_irrefl _ h.2) (hf s hs.1)] at hk
    omega
  have hall : ∀ k, ∃ r ∈ jumps V, (larger V r).ncard = k := by
    intro k
    have hle : ∀ j m, (∃ r ∈ jumps V, (larger V r).ncard = m + j) → ∃ r ∈ jumps V, (larger V r).ncard = m := by
      intro j
      induction j with
      | zero => exact fun m h => h
      | succ j ih => exact fun m h => ih m (hdown _ (by simpa only [add_assoc] using h))
    obtain ⟨n, ⟨r, hr, hn⟩, hkn⟩ := (hi.image hinj).exists_gt k
    exact hle (n - k) k ⟨r, hr, by simp only at hn; omega⟩
  refine ⟨fun k _ => ?_, fun k _ k' _ h => ?_, fun r hr => ⟨_, trivial, hrank r hr⟩⟩
  · obtain ⟨r, hr, rfl⟩ := hall k
    rw [hrank r hr]; exact hr
  · obtain ⟨r, hr, rfl⟩ := hall k
    obtain ⟨r', hr', rfl⟩ := hall k'
    rw [hrank r hr, hrank r' hr'] at h
    rw [h]

end Rank

/-! ## The stable process -/

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {X : ℝ≥0 → Ω → ℝ}

theorem PiSt_top (hp : 1 < p ∧ p < 2) : PiSt 1 p (Ioi 0) = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
  have hc := cStable_pos hp
  have h : Tendsto (fun u : ℝ => 1 * cStable p * u ^ (((0 : ℕ) : ℝ) - p) / (p - (0 : ℕ))) (𝓝[>] 0) atTop := by
    have h1 := (tendsto_rpow_neg_nhdsGT_zero (y := -p) (by linarith [hp.1]))
    have h2 := (h1.const_mul_atTop (show 0 < 1 * cStable p by linarith)).atTop_div_const (show 0 < p - ((0 : ℕ) : ℝ) by push_cast; linarith [hp.1])
    refine h2.congr fun u => ?_
    rw [Nat.cast_zero, zero_sub]
  obtain ⟨u, h1, h2⟩ := ((h.eventually_ge_atTop (r : ℝ)).and self_mem_nhdsWithin).exists
  have hu : 0 < u := h2
  have h3 := tail_pow (c := 1) one_pos hp hu 0 (by push_cast; linarith [hp.1])
  simp only [pow_zero, lintegral_one, Measure.restrict_apply_univ] at h3
  calc (r : ℝ≥0∞) = ENNReal.ofReal r := (ENNReal.ofReal_coe_nnreal).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal h1
    _ = PiSt 1 p (Ioi u) := h3.symm
    _ ≤ _ := measure_mono (Ioi_subset_Ioi hu.le)

/-- Infinitely many jumps in every interval `[0,t]`. -/
theorem ae_infinite (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → (jumps (path X ω) ∩ Iic t).Infinite := by
  obtain ⟨N, hNm, hN, hae⟩ := stable_jumps hX hp one_pos
  have h1 : ∀ n : ℕ, ∀ᵐ ω ∂P, N ω (Iic (1 / ((n : ℝ≥0) + 1)) ×ˢ Ioi 0) = ⊤ := fun n => by
    have hA : MeasurableSet (Iic (1 / ((n : ℝ≥0) + 1)) ×ˢ Ioi (0 : ℝ)) := measurableSet_Iic.prod measurableSet_Ioi
    have hf : Measurable ((Iic (1 / ((n : ℝ≥0) + 1)) ×ˢ Ioi (0 : ℝ)).indicator (1 : ℝ≥0 × ℝ → ℝ≥0∞)) := measurable_one.indicator hA
    have h2 := laplace hN hf
    have h3 : ∫⁻ x, (1 - nexp ((Iic (1 / ((n : ℝ≥0) + 1)) ×ˢ Ioi (0 : ℝ)).indicator (1 : ℝ≥0 × ℝ → ℝ≥0∞) x)) ∂IntSt 1 p = ⊤ := by
      have e : (fun x => 1 - nexp ((Iic (1 / ((n : ℝ≥0) + 1)) ×ˢ Ioi (0 : ℝ)).indicator (1 : ℝ≥0 × ℝ → ℝ≥0∞) x)) =
          (Iic (1 / ((n : ℝ≥0) + 1)) ×ˢ Ioi (0 : ℝ)).indicator fun _ => 1 - nexp 1 := by
        funext x
        by_cases hx : x ∈ Iic (1 / ((n : ℝ≥0) + 1)) ×ˢ Ioi (0 : ℝ)
        · rw [indicator_of_mem hx, indicator_of_mem hx, Pi.one_apply]
        · rw [indicator_of_notMem hx, indicator_of_notMem hx, nexp_zero, tsub_self]
      rw [e, lintegral_indicator_const hA, IntSt, Measure.prod_prod, PiSt_top hp, leb_Iic]
      have h4 : (1 - nexp 1 : ℝ≥0∞) ≠ 0 := by
        have := nexp_strictAnti (show (0 : ℝ≥0∞) < 1 from one_pos)
        rw [nexp_zero] at this
        exact (tsub_pos_of_lt this).ne'
      have h5 : ((1 / ((n : ℝ≥0) + 1) : ℝ≥0) : ℝ≥0∞) ≠ 0 := by
        have : (0 : ℝ≥0) < 1 / ((n : ℝ≥0) + 1) := by positivity
        exact_mod_cast this.ne'
      rw [ENNReal.mul_top h5, ENNReal.mul_top h4]
    rw [h3, nexp_top] at h2
    have h2 := (lintegral_eq_zero_iff' (measurable_nexp.comp_aemeasurable (aemeasurable_lintegral hN hf))).1 h2
    filter_upwards [h2] with ω h
    have h' := nexp_eq_zero.1 h
    exact (lintegral_indicator_one hA).symm.trans h'
  filter_upwards [ae_all_iff.2 h1, hae] with ω h2 h3 t ht hfin
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (K := ℝ) (NNReal.coe_pos.2 ht)
  have hn' : (1 / ((n : ℝ≥0) + 1) : ℝ≥0) ≤ t := by
    rw [← NNReal.coe_le_coe]; push_cast; exact hn.le
  have hA : MeasurableSet (Iic (1 / ((n : ℝ≥0) + 1)) ×ˢ Ioi (0 : ℝ)) := measurableSet_Iic.prod measurableSet_Ioi
  have h4 := h2 n
  rw [h3.2.2.2, markMeasure, Measure.sum_apply _ hA,
    tsum_subtype (jumps (path X ω)) (fun v => Measure.dirac (v, jump (path X ω) v) (Iic (1 / ((n : ℝ≥0) + 1)) ×ˢ Ioi (0 : ℝ)))] at h4
  have h5 : ∑' v, (jumps (path X ω)).indicator (fun v => Measure.dirac (v, jump (path X ω) v) (Iic (1 / ((n : ℝ≥0) + 1)) ×ˢ Ioi (0 : ℝ))) v =
      ∑ v ∈ hfin.toFinset, (jumps (path X ω)).indicator (fun v => Measure.dirac (v, jump (path X ω) v) (Iic (1 / ((n : ℝ≥0) + 1)) ×ˢ Ioi (0 : ℝ))) v :=
    tsum_eq_sum fun v hv => by
      by_cases hj : v ∈ jumps (path X ω)
      · rw [indicator_of_mem hj, Measure.dirac_apply' _ hA]
        refine indicator_of_notMem (fun h => hv ?_) _
        exact hfin.mem_toFinset.2 ⟨hj, (show v ≤ _ from h.1).trans hn'⟩
      · exact indicator_of_notMem hj _
  rw [h5] at h4
  refine absurd h4 (ENNReal.sum_lt_top.2 fun v _ => ?_).ne
  unfold indicator
  split_ifs
  · exact measure_lt_top _ _
  · exact ENNReal.zero_lt_top

/-- The jumps have different sizes. -/
theorem ae_distinct (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) :
    ∀ᵐ ω ∂P, ∀ r ∈ jumps (path X ω), ∀ r' ∈ jumps (path X ω), jump (path X ω) r = jump (path X ω) r' → r = r' := by
  obtain ⟨N, hNm, hN, hae⟩ := stable_jumps hX hp one_pos
  -- the points in a box with a size in the same dyadic cell
  let B : ℕ → ℕ → ℤ → Set (ℝ≥0 × ℝ) := fun T m j => Iic (T : ℝ≥0) ×ˢ (Ioi (1 / ((T : ℝ) + 1)) ∩ {z : ℝ | ⌊z * 2 ^ m⌋ = j})
  have hfl : ∀ m : ℕ, Measurable fun z : ℝ => ⌊z * 2 ^ m⌋ := fun m => Int.measurable_floor.comp (measurable_id.mul_const _)
  have hB : ∀ T m j, MeasurableSet (B T m j) := fun T m j =>
    measurableSet_Iic.prod (measurableSet_Ioi.inter (hfl m (measurableSet_singleton j)))
  let F : ℕ → ℝ≥0 × ℝ → Measure (ℝ≥0 × ℝ) → ℝ≥0∞ := fun T x n => ⨅ m : ℕ, (n (B T m ⌊x.2 * 2 ^ m⌋) - 1)
  have hF : ∀ T, Measurable (Function.uncurry (F T)) := fun T => by
    refine Measurable.iInf fun m => Measurable.sub ?_ measurable_const
    have h1 : Measurable fun y : ℤ × Measure (ℝ≥0 × ℝ) => y.2 (B T m y.1) :=
      measurable_from_prod_countable_right fun j => Measure.measurable_coe (hB T m j)
    exact h1.comp (((hfl m).comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
  have key : ∀ T : ℕ, ∀ᵐ ω ∂P, ∫⁻ x in Iic (T : ℝ≥0) ×ˢ Ioi (1 / ((T : ℝ) + 1)), F T x (N ω) ∂N ω = 0 := fun T => by
    have hBT : MeasurableSet (Iic (T : ℝ≥0) ×ˢ Ioi (1 / ((T : ℝ) + 1))) := measurableSet_Iic.prod measurableSet_Ioi
    let G : ℝ≥0 × ℝ → Measure (ℝ≥0 × ℝ) → ℝ≥0∞ := fun x n => (Iic (T : ℝ≥0) ×ˢ Ioi (1 / ((T : ℝ) + 1))).indicator (fun x => F T x n) x
    have hG : Measurable (Function.uncurry G) := by
      have : Function.uncurry G = (Prod.fst ⁻¹' (Iic (T : ℝ≥0) ×ˢ Ioi (1 / ((T : ℝ) + 1)))).indicator (Function.uncurry (F T)) := by
        funext y; rfl
      rw [this]; exact (hF T).indicator (measurable_fst hBT)
    have h1 := mecke hN hNm.aemeasurable hG
    have h2 : ∫⁻ x, ∫⁻ ω, G x (N ω + Measure.dirac x) ∂P ∂IntSt 1 p = 0 := by
      refine lintegral_eq_zero_of_ae_eq_zero (.of_forall fun x => ?_)
      by_cases hx : x ∈ Iic (T : ℝ≥0) ×ˢ Ioi (1 / ((T : ℝ) + 1))
      · have hT0 : 0 < 1 / ((T : ℝ) + 1) := by positivity
        have h3 : ∀ m : ℕ, ∫⁻ ω, G x (N ω + Measure.dirac x) ∂P ≤ IntSt 1 p (B T m ⌊x.2 * 2 ^ m⌋) := fun m => by
          have h4 := lintegral_lintegral hN (measurable_one.indicator (hB T m ⌊x.2 * 2 ^ m⌋) : Measurable ((B T m ⌊x.2 * 2 ^ m⌋).indicator (1 : ℝ≥0 × ℝ → ℝ≥0∞)))
          rw [lintegral_indicator_one (hB _ _ _)] at h4
          rw [← h4]
          refine lintegral_mono fun ω => ?_
          show (Iic (T : ℝ≥0) ×ˢ Ioi (1 / ((T : ℝ) + 1))).indicator (fun x' => F T x' (N ω + Measure.dirac x)) x ≤ _
          rw [indicator_of_mem hx, lintegral_indicator_one (hB _ _ _)]
          refine (iInf_le _ m).trans ?_
          have hxB : x ∈ B T m ⌊x.2 * 2 ^ m⌋ := ⟨hx.1, hx.2, rfl⟩
          rw [Measure.add_apply, Measure.dirac_apply' _ (hB _ _ _), indicator_of_mem hxB, Pi.one_apply]
          exact (ENNReal.add_sub_cancel_right ENNReal.one_ne_top).le
        have h5 : Tendsto (fun m : ℕ => IntSt 1 p (Iic (T : ℝ≥0) ×ˢ (Ioi (1 / ((T : ℝ) + 1)) ∩ Icc (x.2 - 1 / 2 ^ m) (x.2 + 1 / 2 ^ m)))) atTop
            (𝓝 (IntSt 1 p (⋂ m : ℕ, Iic (T : ℝ≥0) ×ˢ (Ioi (1 / ((T : ℝ) + 1)) ∩ Icc (x.2 - 1 / 2 ^ m) (x.2 + 1 / 2 ^ m))))) := by
          refine tendsto_measure_iInter_atTop (fun m => (measurableSet_Iic.prod (measurableSet_Ioi.inter measurableSet_Icc)).nullMeasurableSet)
            (fun m m' h => prod_mono le_rfl (inter_subset_inter_right _ ?_)) ⟨0, ?_⟩
          · have : (1 : ℝ) / 2 ^ m' ≤ 1 / 2 ^ m := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)
            exact Icc_subset_Icc (by linarith) (by linarith)
          · refine ((measure_mono (prod_mono le_rfl inter_subset_left)).trans_lt ?_).ne
            rw [IntSt, Measure.prod_prod, leb_Iic]
            exact ENNReal.mul_lt_top ENNReal.coe_lt_top (PiSt_Ioi one_pos hp hT0).1.lt_top
        have h6 : IntSt 1 p (⋂ m : ℕ, Iic (T : ℝ≥0) ×ˢ (Ioi (1 / ((T : ℝ) + 1)) ∩ Icc (x.2 - 1 / 2 ^ m) (x.2 + 1 / 2 ^ m))) = 0 := by
          refine measure_mono_null (t := univ ×ˢ {x.2}) (fun y hy => ⟨trivial, ?_⟩) ?_
          · have h7 : ∀ m : ℕ, |y.2 - x.2| ≤ (1 / 2) ^ m := fun m => by
              have := (mem_iInter.1 hy m).2.2
              rw [one_div_pow, abs_le]; constructor <;> linarith [this.1, this.2]
            have h8 := ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)) h7
            exact sub_eq_zero.1 (abs_nonpos_iff.1 h8)
          · rw [IntSt, Measure.prod_prod]
            have : PiSt 1 p {x.2} = 0 := withDensity_absolutelyContinuous _ _ (Measure.restrict_le_self.absolutelyContinuous (by simp))
            rw [this, mul_zero]
        rw [h6] at h5
        refine le_antisymm (ge_of_tendsto' h5 fun m => (h3 m).trans (measure_mono (prod_mono le_rfl ?_))) zero_le
        rintro z ⟨hz1, hz2⟩
        refine ⟨hz1, ?_⟩
        have hz2 : ⌊z * 2 ^ m⌋ = ⌊x.2 * 2 ^ m⌋ := hz2
        have h9 := Int.abs_sub_lt_one_of_floor_eq_floor hz2
        have h10 : (0 : ℝ) < 2 ^ m := by positivity
        rw [← sub_mul, abs_mul, abs_of_pos h10, ← lt_div_iff₀ h10, abs_lt] at h9
        constructor <;> linarith [h9.1, h9.2]
      · refine lintegral_eq_zero_of_ae_eq_zero (.of_forall fun ω => ?_)
        exact indicator_of_notMem hx _
    rw [h2, lintegral_eq_zero_iff'] at h1
    · filter_upwards [h1] with ω h
      rw [← lintegral_indicator hBT]
      exact h
    · have h := Measurable.lintegral_kernel_prod_right' (κ := (nrm _ hBT).comap N hNm)
        (f := fun y : Ω × ℝ≥0 × ℝ => F T y.2 (N y.1)) ((hF T).comp (measurable_snd.prodMk (hNm.comp measurable_fst)))
      have h' : Measurable fun ω => N ω (Iic (T : ℝ≥0) ×ˢ Ioi (1 / ((T : ℝ) + 1))) * ∫⁻ x, F T x (N ω) ∂nrm _ hBT (N ω) :=
        ((Measure.measurable_coe hBT).comp hNm).mul h
      have hfin : IntSt 1 p (Iic (T : ℝ≥0) ×ˢ Ioi (1 / ((T : ℝ) + 1))) ≠ ⊤ := by
        rw [IntSt, Measure.prod_prod, leb_Iic]
        exact (ENNReal.mul_lt_top ENNReal.coe_lt_top (PiSt_Ioi one_pos hp (by positivity)).1.lt_top).ne
      refine ⟨_, h', ?_⟩
      filter_upwards [ae_natCast hN hBT hfin] with ω ⟨k, hk⟩
      rw [lintegral_nrm hBT (by rw [hk]; exact ENNReal.natCast_ne_top k), ← lintegral_indicator hBT]
  filter_upwards [ae_all_iff.2 key, hae] with ω h1 h2 r hr r' hr' he
  by_contra hne
  have hr0 : 0 < jump (path X ω) r := hr
  obtain ⟨T1, hT1⟩ := exists_nat_ge (max r r')
  obtain ⟨T2, hT2⟩ := exists_nat_one_div_lt hr0
  set T := max T1 T2 with hT
  have hrT : r ≤ T := (le_max_left _ _).trans (hT1.trans (by exact_mod_cast le_max_left T1 T2))
  have hrT' : r' ≤ T := (le_max_right _ _).trans (hT1.trans (by exact_mod_cast le_max_left T1 T2))
  have hsz : 1 / ((T : ℝ) + 1) < jump (path X ω) r := by
    refine lt_of_le_of_lt ?_ hT2
    have : (T2 : ℝ) ≤ (T : ℕ) := by exact_mod_cast le_max_right T1 T2
    gcongr
  have hle : ∀ (A : Set (ℝ≥0 × ℝ)), MeasurableSet A → (r, jump (path X ω) r) ∈ A → (r', jump (path X ω) r') ∈ A → 2 ≤ N ω A := fun A hA h3 h4 => by
    rw [h2.2.2.2, markMeasure, Measure.sum_apply _ hA]
    have h5 := ENNReal.sum_le_tsum (f := fun v : jumps (path X ω) => Measure.dirac ((v : ℝ≥0), jump (path X ω) v) A) {⟨r, hr⟩, ⟨r', hr'⟩}
    rw [Finset.sum_pair (fun h => hne (congrArg Subtype.val h)), Measure.dirac_apply' _ hA, Measure.dirac_apply' _ hA, indicator_of_mem h3,
      indicator_of_mem h4] at h5
    simpa [one_add_one_eq_two] using h5
  have h3 := h1 T
  have h4 : 1 ≤ ∫⁻ x in Iic (T : ℝ≥0) ×ˢ Ioi (1 / ((T : ℝ) + 1)), F T x (N ω) ∂N ω := by
    have hBT : MeasurableSet (Iic (T : ℝ≥0) ×ˢ Ioi (1 / ((T : ℝ) + 1))) := measurableSet_Iic.prod measurableSet_Ioi
    have hm : Measurable fun x => F T x (N ω) := (hF T).comp (measurable_id.prodMk measurable_const)
    rw [← lintegral_indicator hBT, h2.2.2.2, markMeasure, lintegral_sum_measure]
    refine le_trans ?_ (ENNReal.le_tsum (⟨r, hr⟩ : jumps (path X ω)))
    rw [← markMeasure, ← h2.2.2.2, lintegral_dirac' _ (hm.indicator hBT), indicator_of_mem
      (show (r, jump (path X ω) r) ∈ Iic (T : ℝ≥0) ×ˢ Ioi (1 / ((T : ℝ) + 1)) from ⟨hrT, hsz⟩)]
    refine le_iInf fun m => ?_
    have h5 := hle (B T m ⌊jump (path X ω) r * 2 ^ m⌋) (hB _ _ _) ⟨hrT, hsz, rfl⟩ ⟨hrT', he ▸ hsz, by show ⌊_⌋ = _; rw [he]⟩
    calc (1 : ℝ≥0∞) = 2 - 1 := by rw [← one_add_one_eq_two, ENNReal.add_sub_cancel_right ENNReal.one_ne_top]
      _ ≤ _ := tsub_le_tsub_right h5 _
  rw [h3] at h4
  exact absurd h4 (by simp)

end MoT.S33P3B
