import MoT.S32LMA
import MoT.S32L6CF
import MoT.S32L6CJ

/-!
# 32.L6a, 32.L6b, part B: almost every path of `Y` is a `JumpPath`

The jumps of `-Y` are Poisson with intensity `dt c_p z^{-1-p} dz` (27.F1). The size measure is infinite, so there are jumps in every interval;
it has no atoms, so the sizes are different (Mecke's formula).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S32LM

open MoT.Lev MoT.Sk31 MoT.S32L6C MoT.Pf.S27_F1

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ}

theorem PiSt_top (hp : 1 < p ∧ p < 2) : PiSt 1 p (Ioi 0) = ⊤ := by
  have hC : 0 < cStable p / p := div_pos (cStable_pos hp) (by linarith [hp.1])
  have h1 : Tendsto (fun u : ℝ => ENNReal.ofReal (cStable p / p * u ^ (-p))) (𝓝[>] 0) (𝓝 ⊤) :=
    ENNReal.tendsto_ofReal_nhds_top.2 ((tendsto_rpow_neg_nhdsGT_zero (by linarith [hp.1])).const_mul_atTop hC)
  have h2 : Tendsto (fun u : ℝ => PiSt 1 p (Ioi u)) (𝓝[>] 0) (𝓝 ⊤) := by
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have h := tail_pow (c := 1) one_pos hp hu 0 (by push_cast; linarith [hp.1])
    simp only [pow_zero, lintegral_const, one_mul, Measure.restrict_apply MeasurableSet.univ, univ_inter] at h
    rw [h]
    congr 1
    push_cast
    rw [zero_sub, sub_zero]; ring
  refine top_le_iff.1 (le_of_tendsto h2 ?_)
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact measure_mono (Ioi_subset_Ioi (le_of_lt hu))

theorem leb_Ioo_pos {a b : ℝ≥0} (h : a < b) : leb (Ioo a b) ≠ 0 := by
  obtain ⟨c, h1, h2⟩ := exists_between h
  refine (lt_of_lt_of_le ?_ (measure_mono (fun x hx => ⟨hx.1, hx.2.trans_lt h2⟩ : Ioc a c ⊆ Ioo a b))).ne'
  rw [leb_Ioc]
  exact ENNReal.coe_pos.2 (tsub_pos_of_lt h1)

omit [IsProbabilityMeasure P] in
/-- There are points in every time interval. -/
theorem ae_dense (hp : 1 < p ∧ p < 2) {N : Ω → Measure (ℝ≥0 × ℝ)} (hN : IsPoisson N (IntSt 1 p) P) {a b : ℝ≥0} (h : a < b) :
    ∀ᵐ ω ∂P, N ω (Ioo a b ×ˢ Ioi 0) ≠ 0 := by
  have h1 := POIA.void hN (measurableSet_Ioo.prod measurableSet_Ioi : MeasurableSet (Ioo a b ×ˢ Ioi (0 : ℝ)))
  rw [IntSt, Measure.prod_prod, PiSt_top hp, ENNReal.mul_top (leb_Ioo_pos h), POIA.nexp_top] at h1
  exact measure_eq_zero_iff_ae_notMem.1 h1

theorem PiSt_singleton (z : ℝ) : PiSt 1 p {z} = 0 :=
  withDensity_absolutelyContinuous _ _ (by simp)

omit [IsProbabilityMeasure P] in
/-- The points of a Poisson process on (time, size) without atoms in the size have different sizes. -/
theorem ae_sizes {N : Ω → Measure (ℝ≥0 × ℝ)} (hNm : Measurable N) (hN : IsPoisson N (IntSt 1 p) P) :
    ∀ᵐ ω ∂P, ∫⁻ x, N ω {s | s.2 = x.2 ∧ s.1 ≠ x.1} ∂N ω = 0 := by
  let M := IntSt 1 p
  let B : ℕ → Set (ℝ≥0 × ℝ) := disjointed (spanningSets M)
  have hB : ∀ i, MeasurableSet (B i) := MeasurableSet.disjointed (measurableSet_spanningSets _)
  have hBd : Pairwise (Function.onFun Disjoint B) := disjoint_disjointed _
  have hBU : ⋃ i, B i = univ := by rw [iUnion_disjointed, iUnion_spanningSets]
  have hBf : ∀ i, M (B i) ≠ ⊤ := fun i => ((measure_mono (disjointed_subset _ i)).trans_lt (measure_spanningSets_lt_top _ i)).ne
  have fin : ∀ᵐ ω ∂P, ∀ i, N ω (B i) ≠ ⊤ := ae_all_iff.2 fun i => by
    filter_upwards [POIA.ae_natCast hN (hB i) (hBf i)] with ω ⟨k, hk⟩
    rw [hk]; exact ENNReal.natCast_ne_top k
  have hs : MeasurableSet {z : (ℝ≥0 × ℝ) × (ℝ≥0 × ℝ) | z.2.2 = z.1.2 ∧ z.2.1 ≠ z.1.1} :=
    (measurableSet_eq_fun (by fun_prop) (by fun_prop)).inter (measurableSet_eq_fun (by fun_prop) (by fun_prop)).compl
  have hs' : ∀ x : ℝ≥0 × ℝ, MeasurableSet {s : ℝ≥0 × ℝ | s.2 = x.2 ∧ s.1 ≠ x.1} := fun x => measurable_prodMk_left hs
  let F : ℝ≥0 × ℝ → Measure (ℝ≥0 × ℝ) → ℝ≥0∞ := fun x n => integ hB n fun s => if s.2 = x.2 ∧ s.1 ≠ x.1 then 1 else 0
  have hF : Measurable (Function.uncurry F) := by
    refine measurable_integ hB measurable_snd (F := fun z : ((ℝ≥0 × ℝ) × Measure (ℝ≥0 × ℝ)) × (ℝ≥0 × ℝ) =>
      if z.2.2 = z.1.1.2 ∧ z.2.1 ≠ z.1.1.1 then 1 else 0) ?_
    exact Measurable.ite (((measurable_fst.comp measurable_fst).prodMk measurable_snd :
      Measurable fun z : ((ℝ≥0 × ℝ) × Measure (ℝ≥0 × ℝ)) × (ℝ≥0 × ℝ) => (z.1.1, z.2)) hs) measurable_const measurable_const
  have hFe : ∀ x n, (∀ i, n (B i) ≠ ⊤) → F x n = n {s | s.2 = x.2 ∧ s.1 ≠ x.1} := fun x n hn => by
    have e := integ_eq hB hBd hBU hn fun s => if s.2 = x.2 ∧ s.1 ≠ x.1 then 1 else 0
    refine e.trans ?_
    rw [← lintegral_indicator_one (hs' x)]
    exact lintegral_congr fun s => by simp [indicator]
  have key := POIA.mecke hN hNm.aemeasurable hF
  have zero : ∀ x, ∫⁻ ω, F x (N ω + Measure.dirac x) ∂P = 0 := fun x => by
    have h1 : ∫⁻ ω, N ω {s | s.2 = x.2 ∧ s.1 ≠ x.1} ∂P = 0 := by
      have h2 := POIA.lintegral_lintegral hN (measurable_one.indicator (hs' x))
      simp only [lintegral_indicator_one (hs' x)] at h2
      rw [h2]
      refine measure_mono_null (t := univ ×ˢ {x.2}) (fun s hs => ⟨mem_univ _, hs.1⟩) ?_
      rw [IntSt, Measure.prod_prod, PiSt_singleton, mul_zero]
    rw [← h1]
    refine lintegral_congr_ae ?_
    filter_upwards [fin] with ω hω
    rw [hFe, Measure.add_apply, Measure.dirac_apply' _ (hs' x), indicator_of_notMem (fun h => h.2 rfl), add_zero]
    intro i
    rw [Measure.add_apply]
    exact ENNReal.add_ne_top.2 ⟨hω i, measure_ne_top _ _⟩
  simp only [zero, lintegral_zero] at key
  have key' : ∫⁻ ω, integ hB (N ω) (fun x => F x (N ω)) ∂P = 0 := by
    rw [← key]
    refine lintegral_congr_ae ?_
    filter_upwards [fin] with ω hω
    exact integ_eq hB hBd hBU hω _
  have hm : Measurable fun ω => integ hB (N ω) (fun x => F x (N ω)) :=
    measurable_integ hB hNm (F := fun z : Ω × (ℝ≥0 × ℝ) => F z.2 (N z.1))
      (hF.comp (measurable_snd.prodMk (hNm.comp measurable_fst)))
  filter_upwards [(lintegral_eq_zero_iff hm).1 key', fin] with ω h1 h2
  have h3 : integ hB (N ω) (fun x => F x (N ω)) = 0 := h1
  rw [integ_eq hB hBd hBU h2] at h3
  simpa only [hFe _ _ h2] using h3

variable {Y : ℝ≥0 → Ω → ℝ}

/-- **Almost every path of `Y`** is right continuous with left limits and has only downward jumps, of different sizes, in every interval. -/
theorem ae_jumpPath (hp : 1 < p ∧ p < 2) (hY : IsPosStable p 1 (fun t ω => -Y t ω) P) : ∀ᵐ ω ∂P, JumpPath (path Y ω) := by
  obtain ⟨N, hNm, hN, h⟩ := stable_jumps hY hp one_pos
  have hd : ∀ᵐ ω ∂P, ∀ i j, q i < q j → N ω (Ioo (q i) (q j) ×ˢ Ioi 0) ≠ 0 := ae_all_iff.2 fun i => ae_all_iff.2 fun j => by
    by_cases hij : q i < q j
    · filter_upwards [ae_dense hp hN hij] with ω h _ using h
    · exact .of_forall fun ω h => absurd h hij
  filter_upwards [h, hd, ae_sizes hNm hN] with ω ⟨h1, h2, _, h4⟩ h5 h6
  set x := path (fun t ω => -Y t ω) ω with hx
  have e : (Neg.neg ∘ x) = path Y ω := funext fun t => neg_neg (Y t ω)
  have hc : IsCadlag (path Y ω) := e ▸ h1.continuous_comp continuous_neg
  have hj : ∀ t, jump x t = -jump (path Y ω) t := fun t => jump_neg hc t
  have at_pt : ∀ {u : ℝ≥0 × ℝ → ℝ≥0∞} (t : ℝ≥0), 0 < jump x t → u (t, jump x t) ≤ ∫⁻ s, u s ∂N ω := fun {u} t ht => by
    rw [h4, markMeasure, lintegral_sum_measure]
    refine le_trans ?_ (ENNReal.le_tsum (⟨t, ht⟩ : jumps x))
    rw [lintegral_dirac]
  refine ⟨hc, fun t => ?_, fun s t hs hst => ?_, fun a b hab => ?_⟩
  · have := h2 t
    rw [hj] at this; linarith
  · by_contra hne
    have hs' : 0 < jump x s := by rw [hj]; linarith
    have ht' : jump x t = jump x s := by rw [hj, hj, hst]
    have a1 := at_pt (u := fun x => N ω {s | s.2 = x.2 ∧ s.1 ≠ x.1}) s hs'
    rw [h6] at a1
    have hm : MeasurableSet {r : ℝ≥0 × ℝ | r.2 = jump x s ∧ r.1 ≠ s} :=
      (measurableSet_eq_fun measurable_snd measurable_const).inter (measurableSet_eq_fun measurable_fst measurable_const).compl
    have a2 := at_pt (u := {r : ℝ≥0 × ℝ | r.2 = jump x s ∧ r.1 ≠ s}.indicator 1) t (ht' ▸ hs')
    rw [lintegral_indicator_one hm, indicator_of_mem (show (t, jump x t) ∈ {r : ℝ≥0 × ℝ | r.2 = jump x s ∧ r.1 ≠ s} from
      ⟨ht', fun e => hne e.symm⟩)] at a2
    exact absurd (a2.trans a1) (by simp)
  · obtain ⟨i, hi, hi'⟩ := exists_q hab
    obtain ⟨j, hj', hj''⟩ := exists_q hi'
    have h7 := h5 i j hj'
    rw [h4, markMeasure, Measure.sum_apply _ (measurableSet_Ioo.prod measurableSet_Ioi), Ne, ENNReal.tsum_eq_zero, not_forall] at h7
    obtain ⟨t, ht⟩ := h7
    rw [Measure.dirac_apply' _ (measurableSet_Ioo.prod measurableSet_Ioi)] at ht
    have hmem := mem_of_indicator_ne_zero ht
    refine ⟨t, ⟨hi.trans hmem.1.1, hmem.1.2.trans hj''⟩, ?_⟩
    have h8 : 0 < jump x t := hmem.2
    rw [hj] at h8; linarith

end MoT.S32LM
