import MoT.Pf.S02_B1b
import MoT.Pf.S27_F1a
import MoT.Pf.S27_F1c

/-!
# The jumps of the compensated sum

The jumps of the process built from a Poisson point measure with stable intensity are exactly the points of the measure.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev MoT.POIA
open scoped NNReal ENNReal

namespace MoT.Pf.S27_F1

/-- Jumps pass to uniform limits. -/
lemma tendsto_jump {F : ℕ → ℝ≥0 → ℝ} {f : ℝ≥0 → ℝ} (hF : ∀ n, IsCadlag (F n)) (hf : IsCadlag f) (s : ℝ≥0)
    (hu : TendstoUniformlyOn F f atTop (Iic s)) : Tendsto (fun n => jump (F n) s) atTop (𝓝 (jump f s)) := by
  have hs : Tendsto (fun n => F n s) atTop (𝓝 (f s)) := hu.tendsto_at (mem_Iic.2 le_rfl)
  rcases eq_or_ne (𝓝[<] s) ⊥ with h0 | h0
  · have : ∀ g : ℝ≥0 → ℝ, jump g s = 0 := fun g => by
      rw [jump, leftLim_eq_of_eq_bot g h0, sub_self]
    simp [this]
  have : (𝓝[<] s).NeBot := ⟨h0⟩
  have hlim : ∀ g : ℝ≥0 → ℝ, IsCadlag g → Tendsto g (𝓝[<] s) (𝓝 (Function.leftLim g s)) := fun g hg => by
    obtain ⟨l, hl⟩ := hg.tendsto_nhdsLT s
    rwa [leftLim_eq_of_tendsto hl]
  refine hs.sub (Metric.tendsto_atTop.2 fun ε hε => ?_)
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hu (ε / 2) (by positivity))
  refine ⟨n0, fun n hn => lt_of_le_of_lt (b := ε / 2) ?_ (by linarith)⟩
  refine le_of_tendsto ((hlim _ (hF n)).dist (hlim _ hf)) (eventually_nhdsWithin_of_forall fun t ht => ?_)
  rw [dist_comm]
  exact (hn0 n hn t (mem_Iic.2 (le_of_lt (α := ℝ≥0) ht))).le

variable {c p : ℝ}

/-- The jump of the `n`-th compensated sum is the total size of the large points at that time. -/
lemma jump_Sn {ν : Measure (ℝ≥0 × ℝ)} (hfin : ∀ (n : ℕ) (t : ℝ≥0), ∫⁻ x in Iic t ×ˢ Ioi (un n), ENNReal.ofReal x.2 ∂ν ≠ ⊤)
    (h0 : ∀ n : ℕ, ν (({0} : Set ℝ≥0) ×ˢ Ioi (un n)) = 0) (n : ℕ) (s : ℝ≥0) :
    jump (fun t => Sn c p ν n t) s = (lab ν n {s}).toReal := by
  have hF : ∀ t, lab ν n (Iic t) ≠ ⊤ := fun t => by
    rw [lab_apply ν n measurableSet_Iic]; exact hfin n t
  rcases eq_or_ne s 0 with rfl | hs
  · have hb : 𝓝[<] (0 : ℝ≥0) = ⊥ := by
      have : Iio (0 : ℝ≥0) = ∅ := by
        ext x; simp
      rw [this, nhdsWithin_empty]
    have hz : lab ν n {0} = 0 := by
      rw [lab_apply ν n (measurableSet_singleton _)]
      exact setLIntegral_measure_zero _ _ (h0 n)
    rw [jump, leftLim_eq_of_eq_bot _ hb, sub_self, hz, ENNReal.toReal_zero]
  have hne : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 hs⟩
  have hsplit : lab ν n (Iic s) = lab ν n (Iio s) + lab ν n {s} := by
    rw [← measure_union (by simp) (measurableSet_singleton _), Iio_union_right]
  have hIio : lab ν n (Iio s) ≠ ⊤ := ne_top_of_le_ne_top (hF s) (measure_mono Iio_subset_Iic_self)
  have hs1 : lab ν n {s} ≠ ⊤ := ne_top_of_le_ne_top (hF s) (measure_mono (singleton_subset_iff.2 (mem_Iic.2 le_rfl)))
  have hmono : Monotone fun t => (lab ν n (Iic t)).toReal := fun a b hab =>
    ENNReal.toReal_mono (hF b) (measure_mono (Iic_subset_Iic.2 hab))
  have hL : Function.leftLim (fun t => (lab ν n (Iic t)).toReal) s = (lab ν n (Iio s)).toReal := by
    obtain ⟨u, hu1, hu2, hu3⟩ := exists_seq_strictMono_tendsto' (pos_iff_ne_zero.2 hs)
    have h1 : Tendsto (fun k => (lab ν n (Iic (u k))).toReal) atTop (𝓝 (Function.leftLim (fun t => (lab ν n (Iic t)).toReal) s)) :=
      (hmono.tendsto_leftLim s).comp (tendsto_nhdsWithin_iff.2 ⟨hu3, Eventually.of_forall fun k => (hu2 k).2⟩)
    have h2 : ⋃ k, Iic (u k) = Iio s := by
      ext x
      simp only [mem_iUnion, mem_Iic, mem_Iio]
      refine ⟨fun ⟨k, hk⟩ => hk.trans_lt (hu2 k).2, fun hx => ?_⟩
      obtain ⟨k, hk⟩ := (hu3.eventually (eventually_gt_nhds hx)).exists
      exact ⟨k, hk.le⟩
    have h3 := tendsto_measure_iUnion_atTop (μ := lab ν n) (s := fun k => Iic (u k))
      (fun _ _ h => Iic_subset_Iic.2 (hu1.monotone h))
    rw [h2] at h3
    exact tendsto_nhds_unique h1 ((ENNReal.tendsto_toReal hIio).comp h3)
  have hlin : Continuous fun t : ℝ≥0 => (t : ℝ) * mm c p n := by fun_prop
  have hLS : Function.leftLim (fun t => Sn c p ν n t) s = (lab ν n (Iio s)).toReal - s * mm c p n := by
    refine leftLim_eq_of_tendsto ?_
    rw [Sn_lab]
    have h1 := (hmono.tendsto_leftLim s).sub (hlin.continuousWithinAt (s := Iio s) (x := s))
    rwa [hL] at h1
  rw [jump, hLS, show Sn c p ν n s = (lab ν n (Iic s)).toReal - s * mm c p n from congrFun (Sn_lab ν n) s, hsplit,
    ENNReal.toReal_add hIio hs1]
  ring

/-- A point measure whose large points have distinct times is recovered from the sizes of the jumps of the sums. -/
lemma atoms_of {ν : Measure (ℝ≥0 × ℝ)} {J : ℕ → Set ℝ≥0} {m : ℕ → ℝ≥0 → ℝ} (hJ : ∀ n, (J n).Countable)
    (hrep : ∀ n, ν.restrict (univ ×ˢ Ioi (un n)) = markMeasure (J n) (m n)) (hneg : ν (univ ×ˢ Iic 0) = 0)
    {x : ℝ≥0 → ℝ} (hx : ∀ s, Tendsto (fun n => (lab ν n {s}).toReal) atTop (𝓝 (jump x s))) :
    (∀ s, 0 ≤ jump x s) ∧ ν = markMeasure (jumps x) (jump x) := by
  classical
  have hcover : (⋃ n, univ ×ˢ Ioi (un n) : Set (ℝ≥0 × ℝ)) ∪ univ ×ˢ Iic 0 = univ := by
    refine eq_univ_of_forall fun q => ?_
    rcases le_or_gt q.2 0 with h | h
    · exact Or.inr ⟨mem_univ _, h⟩
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one h (by norm_num : (1 / 2 : ℝ) < 1)
    exact Or.inl (mem_iUnion.2 ⟨n, mem_univ _, hn⟩)
  have hzero : ∀ B : Set (ℝ≥0 × ℝ), (∀ n, ν.restrict (univ ×ˢ Ioi (un n)) B = 0) → MeasurableSet B → ν B = 0 := by
    intro B hB hBm
    refine measure_mono_null (t := (⋃ n, B ∩ univ ×ˢ Ioi (un n)) ∪ univ ×ˢ Iic 0) (fun q hq => ?_)
      (measure_union_null (measure_iUnion_null fun n => ?_) hneg)
    · rcases (hcover ▸ mem_univ q : q ∈ (⋃ n, univ ×ˢ Ioi (un n) : Set (ℝ≥0 × ℝ)) ∪ univ ×ˢ Iic 0) with h | h
      · obtain ⟨n, hn⟩ := mem_iUnion.1 h
        exact Or.inl (mem_iUnion.2 ⟨n, hq, hn⟩)
      · exact Or.inr h
    · rw [← Measure.restrict_apply hBm]; exact hB n
  -- the points of the `n`-th restriction at a given time
  have hat : ∀ n s, (ν.restrict (univ ×ˢ Ioi (un n))).restrict ({s} ×ˢ univ)
      = if s ∈ J n then Measure.dirac (s, m n s) else 0 := by
    intro n s
    rw [hrep n]
    refine Measure.ext fun B hB => ?_
    have hBs : MeasurableSet (B ∩ {s} ×ˢ univ) := hB.inter ((measurableSet_singleton s).prod .univ)
    rw [Measure.restrict_apply hB, markMeasure, Measure.sum_apply _ hBs]
    split_ifs with h
    · rw [tsum_eq_single (⟨s, h⟩ : J n)]
      · rw [Measure.dirac_apply' _ hBs, Measure.dirac_apply' _ hB]
        by_cases hm : (s, m n s) ∈ B
        · rw [indicator_of_mem (show (s, m n s) ∈ B ∩ {s} ×ˢ univ from ⟨hm, rfl, mem_univ _⟩), indicator_of_mem hm]
        · rw [indicator_of_notMem (fun h' => hm h'.1), indicator_of_notMem hm]
      · intro v hv
        rw [Measure.dirac_apply' _ hBs, indicator_of_notMem]
        exact fun h' => hv (Subtype.ext h'.2.1)
    · refine ENNReal.tsum_eq_zero.2 fun v => ?_
      rw [Measure.dirac_apply' _ hBs, indicator_of_notMem]
      exact fun h' => h (mem_singleton_iff.1 h'.2.1 ▸ v.2)
  have hpos : ∀ n, ∀ s ∈ J n, un n < m n s := by
    intro n s hs
    by_contra h
    have h1 : markMeasure (J n) (m n) (univ ×ˢ Ioi (un n))ᶜ = 0 := by
      rw [← hrep n, Measure.restrict_apply (MeasurableSet.univ.prod measurableSet_Ioi).compl, compl_inter_self,
        measure_empty]
    rw [markMeasure, Measure.sum_apply _ (MeasurableSet.univ.prod measurableSet_Ioi).compl, ENNReal.tsum_eq_zero] at h1
    have h2 := h1 ⟨s, hs⟩
    rw [Measure.dirac_apply' _ (MeasurableSet.univ.prod measurableSet_Ioi).compl, indicator_of_mem] at h2
    · exact one_ne_zero h2
    · exact fun h' => h h'.2
  have hlab : ∀ n s, lab ν n {s} = if s ∈ J n then ENNReal.ofReal (m n s) else 0 := by
    intro n s
    have h1 : ({s} : Set ℝ≥0) ×ˢ Ioi (un n) = ({s} ×ˢ univ) ∩ (univ ×ˢ Ioi (un n)) := by
      rw [prod_inter_prod, inter_univ, univ_inter]
    rw [lab_apply ν n (measurableSet_singleton _), h1,
      ← Measure.restrict_restrict ((measurableSet_singleton s).prod .univ), hat n s]
    split_ifs with h
    · rw [lintegral_dirac' _ measurable_size]
    · exact lintegral_zero_measure _
  have hmono : ∀ n n', n ≤ n' → ∀ s ∈ J n, s ∈ J n' ∧ m n' s = m n s := by
    intro n n' hnn s hs
    have hsub : (univ ×ˢ Ioi (un n) : Set (ℝ≥0 × ℝ)) ⊆ univ ×ˢ Ioi (un n') :=
      prod_mono le_rfl (Ioi_subset_Ioi (un_anti hnn))
    have h1 : (ν.restrict (univ ×ˢ Ioi (un n))).restrict ({s} ×ˢ univ)
        ≤ (ν.restrict (univ ×ˢ Ioi (un n'))).restrict ({s} ×ˢ univ) :=
      Measure.restrict_mono le_rfl (Measure.restrict_mono hsub le_rfl)
    rw [hat n s, hat n' s, if_pos hs] at h1
    have h2 := h1 {(s, m n s)}
    rw [Measure.dirac_apply_of_mem (mem_singleton _)] at h2
    split_ifs at h2 with h
    · refine ⟨h, ?_⟩
      rw [Measure.dirac_apply' _ (measurableSet_singleton _)] at h2
      by_contra hne
      rw [indicator_of_notMem (fun e => hne (Prod.mk.inj (mem_singleton_iff.1 e)).2)] at h2
      exact one_ne_zero (nonpos_iff_eq_zero.1 h2)
    · exact absurd (nonpos_iff_eq_zero.1 h2) one_ne_zero
  have hval : ∀ n, ∀ s ∈ J n, jump x s = m n s := by
    intro n s hs
    refine tendsto_nhds_unique (hx s) (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop n] with n' hn'
    obtain ⟨h1, h2⟩ := hmono n n' hn' s hs
    rw [hlab, if_pos h1, h2, ENNReal.toReal_ofReal ((un_pos n).trans (hpos n s hs)).le]
  have hnone : ∀ s, (∀ n, s ∉ J n) → jump x s = 0 := by
    intro s hs
    refine tendsto_nhds_unique (hx s) (tendsto_const_nhds.congr fun n => ?_)
    rw [hlab, if_neg (hs n), ENNReal.toReal_zero]
  have hmem : ∀ s, (∃ n, s ∈ J n) ↔ s ∈ jumps x := by
    intro s
    refine ⟨fun ⟨n, hn⟩ => ?_, fun h => ?_⟩
    · show 0 < jump x s
      rw [hval n s hn]; exact (un_pos n).trans (hpos n s hn)
    · by_contra h'
      exact (ne_of_gt (show 0 < jump x s from h)) (hnone s (not_exists.1 h'))
  have hc : (jumps x).Countable := (countable_iUnion hJ).mono fun s hs => mem_iUnion.2 ((hmem s).2 hs)
  refine ⟨fun s => ?_, ?_⟩
  · by_cases h : ∃ n, s ∈ J n
    · exact le_of_lt ((hmem s).1 h)
    · exact (hnone s (not_exists.1 h)).ge
  have hsingle : ∀ s ∈ jumps x, ν.restrict ({s} ×ˢ univ) = Measure.dirac (s, jump x s) := by
    intro s hs
    obtain ⟨n0, hn0⟩ := (hmem s).2 hs
    refine Measure.ext fun B hB => ?_
    have h1 : ν.restrict ({s} ×ˢ univ) (univ ×ˢ Iic 0) = 0 := nonpos_iff_eq_zero.1 ((Measure.restrict_apply_le _ _).trans hneg.le)
    have h2 : Tendsto (fun n => (ν.restrict ({s} ×ˢ univ)) (B ∩ univ ×ˢ Ioi (un n))) atTop
        (𝓝 ((ν.restrict ({s} ×ˢ univ)) (⋃ n, B ∩ univ ×ˢ Ioi (un n)))) :=
      tendsto_measure_iUnion_atTop fun a b hab =>
        inter_subset_inter_right _ (prod_mono le_rfl (Ioi_subset_Ioi (un_anti hab)))
    have h3 : (ν.restrict ({s} ×ˢ univ)) (⋃ n, B ∩ univ ×ˢ Ioi (un n)) = (ν.restrict ({s} ×ˢ univ)) B := by
      refine le_antisymm (measure_mono (iUnion_subset fun n => inter_subset_left)) ?_
      have : B ⊆ (⋃ n, B ∩ univ ×ˢ Ioi (un n)) ∪ univ ×ˢ Iic 0 := fun q hq => by
        rcases (hcover ▸ mem_univ q : q ∈ (⋃ n, univ ×ˢ Ioi (un n) : Set (ℝ≥0 × ℝ)) ∪ univ ×ˢ Iic 0) with h | h
        · obtain ⟨n, hn⟩ := mem_iUnion.1 h
          exact Or.inl (mem_iUnion.2 ⟨n, hq, hn⟩)
        · exact Or.inr h
      refine (measure_mono this).trans ((measure_union_le _ _).trans ?_)
      rw [h1, add_zero]
    have h4 : ∀ᶠ n in atTop, (ν.restrict ({s} ×ˢ univ)) (B ∩ univ ×ˢ Ioi (un n)) = Measure.dirac (s, jump x s) B := by
      filter_upwards [eventually_ge_atTop n0] with n hn
      obtain ⟨hn1, hn2⟩ := hmono n0 n hn s hn0
      have hA : MeasurableSet (univ ×ˢ Ioi (un n) : Set (ℝ≥0 × ℝ)) := MeasurableSet.univ.prod measurableSet_Ioi
      rw [← Measure.restrict_apply' hA, Measure.restrict_restrict hA, inter_comm,
        ← Measure.restrict_restrict ((measurableSet_singleton s).prod .univ), hat n s, if_pos hn1, hn2, hval n0 s hn0]
    rw [h3] at h2
    exact tendsto_nhds_unique h2 (tendsto_const_nhds.congr' (h4.mono fun _ h => h.symm))
  have hout : ν (jumps x ×ˢ univ)ᶜ = 0 := by
    have hm : MeasurableSet (jumps x ×ˢ (univ : Set ℝ)) := hc.measurableSet.prod .univ
    refine hzero _ (fun n => ?_) hm.compl
    rw [hrep n, markMeasure, Measure.sum_apply _ hm.compl]
    refine ENNReal.tsum_eq_zero.2 fun v => ?_
    rw [Measure.dirac_apply' _ hm.compl, indicator_of_notMem]
    exact fun h => h ⟨(hmem _).1 ⟨n, v.2⟩, mem_univ _⟩
  have hU : (jumps x ×ˢ (univ : Set ℝ)) = ⋃ s ∈ jumps x, {s} ×ˢ univ := by
    ext ⟨a, b⟩
    simp
  calc ν = ν.restrict (jumps x ×ˢ univ) := by
        refine (Measure.restrict_eq_self_of_ae_mem ?_).symm
        rw [ae_iff]
        exact hout
    _ = Measure.sum fun s : jumps x => ν.restrict ({(s : ℝ≥0)} ×ˢ univ) := by
        rw [hU]
        refine Measure.restrict_biUnion hc (fun a _ b _ hab => ?_) fun s => (measurableSet_singleton s).prod .univ
        exact Disjoint.set_prod_left (disjoint_singleton.2 hab) _ _
    _ = markMeasure (jumps x) (jump x) := by
        rw [markMeasure]
        exact congrArg _ (funext fun s => hsingle s s.2)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Measure (ℝ≥0 × ℝ)}

/-- The points of size larger than a level have distinct times. -/
lemma ae_marks (hN : IsPoisson N (IntSt c p) P) (hc : 0 < c) (hp : 1 < p ∧ p < 2) (n : ℕ) :
    ∀ᵐ ω ∂P, ∃ (J : Set ℝ≥0) (m : ℝ≥0 → ℝ), J.Countable ∧ (N ω).restrict (univ ×ˢ Ioi (un n)) = markMeasure J m := by
  set a : ℝ≥0∞ := PiSt c p (Ioi (un n)) with ha
  have ha' : a = ENNReal.ofReal (c * cStable p * un n ^ (((0 : ℕ) : ℝ) - p) / (p - (0 : ℕ))) := by
    rw [ha, ← tail_pow hc hp (un_pos n) 0 (by push_cast; linarith [hp.1])]
    simp
  have hatop : a ≠ ⊤ := ha' ▸ ENNReal.ofReal_ne_top
  have ha0 : a ≠ 0 := by
    rw [ha']
    refine (ENNReal.ofReal_pos.2 (div_pos (mul_pos (mul_pos hc (cStable_pos hp)) (Real.rpow_pos_of_pos (un_pos n) _)) ?_)).ne'
    push_cast; linarith [hp.1]
  have hfin : IsFiniteMeasure ((PiSt c p).restrict (Ioi (un n))) := ⟨by rw [Measure.restrict_apply_univ, ← ha]; exact hatop.lt_top⟩
  set ν0 : Measure ℝ := a⁻¹ • (PiSt c p).restrict (Ioi (un n)) with hν0
  have hprob : IsProbabilityMeasure ν0 := ⟨by
    rw [hν0, Measure.smul_apply, Measure.restrict_apply_univ, ← ha, smul_eq_mul, ENNReal.inv_mul_cancel ha0 hatop]⟩
  set μ : Measure ℝ≥0 := a.toNNReal • leb with hμ
  have hns : NullSingletonClass μ := ⟨fun t => by
    have h1 : leb {t} = 0 := by
      rw [leb_apply (measurableSet_singleton _)]
      refine measure_mono_null (t := {(t : ℝ)}) (fun x hx => ?_) Real.volume_singleton
      obtain ⟨h1, h2⟩ := hx
      rw [mem_preimage, mem_singleton_iff] at h1
      rw [mem_singleton_iff, ← h1, Real.coe_toNNReal x h2]
    rw [hμ, Measure.smul_apply, h1, smul_zero]⟩
  have hA : MeasurableSet (univ ×ˢ Ioi (un n) : Set (ℝ≥0 × ℝ)) := MeasurableSet.univ.prod measurableSet_Ioi
  have hint : (IntSt c p).restrict (univ ×ˢ Ioi (un n)) = μ ⊗ₘ Kernel.const ℝ≥0 ν0 := by
    have h1 : (PiSt c p).restrict (Ioi (un n)) = a.toNNReal • ν0 := by
      rw [hν0, ENNReal.smul_def, ENNReal.coe_toNNReal hatop, smul_smul, ENNReal.mul_inv_cancel ha0 hatop, one_smul]
    rw [IntSt, ← Measure.prod_restrict, Measure.restrict_univ, h1, Measure.compProd_const, hμ,
      Measure.prod_smul_right, Measure.prod_smul_left]
  have h := MoT.POIA.isPoisson_restrict hN hA
  rw [hint] at h
  obtain ⟨J, m, -, -, hJ, -⟩ := MoT.Pf.S02_B1b.labels h
  filter_upwards [hJ] with ω hω
  exact ⟨J ω, fun v => m v ω, hω.1, hω.2⟩

/-- **The jumps of the compensated sum are the points of the Poisson measure.** -/
theorem ae_atoms (hN : IsPoisson N (IntSt c p) P) (hNm : Measurable N) (hc : 0 < c) (hp : 1 < p ∧ p < 2) :
    ∀ᵐ ω ∂P, (∀ s, 0 ≤ jump (fun t => Phi c p (N ω) t) s) ∧
      N ω = markMeasure (jumps fun t => Phi c p (N ω) t) (jump fun t => Phi c p (N ω) t) := by
  have hA : MeasurableSet (univ ×ˢ Iic 0 : Set (ℝ≥0 × ℝ)) := MeasurableSet.univ.prod measurableSet_Iic
  have hM : IntSt c p (univ ×ˢ Iic 0) = 0 := by
    have h1 : PiSt c p (Iic 0) = 0 := by
      rw [PiSt, withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioi,
        Ioc_self, Measure.restrict_empty, lintegral_zero_measure]
    rw [IntSt, Measure.prod_prod, h1, mul_zero]
  have hneg : ∀ᵐ ω ∂P, N ω (univ ×ˢ Iic 0) = 0 := by
    have h1 := MoT.POIA.mean_set hN hA (by rw [hM]; exact ENNReal.zero_ne_top)
    rw [hM] at h1
    exact (lintegral_eq_zero_iff' ((Measure.measurable_coe hA).comp hNm).aemeasurable).1 h1
  have hm : ∀ᵐ ω ∂P, ∀ n, ∃ (J : Set ℝ≥0) (m : ℝ≥0 → ℝ), J.Countable ∧
      (N ω).restrict (univ ×ˢ Ioi (un n)) = markMeasure J m := ae_all_iff.2 (ae_marks hN hc hp)
  filter_upwards [hneg, hm, ae_uniform hN hNm hc hp, ae_fin hN hNm hc hp, cadlag_Phi hN hNm hc hp] with ω h1 h2 hu hfin hcad
  choose J m hJ hrep using h2
  refine atoms_of hJ hrep h1 fun s => ?_
  refine (tendsto_jump (cadlag_Sn hfin.1) hcad s (hu s)).congr fun n => ?_
  exact jump_Sn hfin.1 hfin.2 n s

end MoT.Pf.S27_F1
