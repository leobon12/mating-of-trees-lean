import MoT.Num.N14_Weyl

/-! # The counting limit under a constant shift of the length, and its locality (for 14.1 and `N14_R`) -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.N14

/-- A constant factor on the length rescales the level of the count. -/
theorem countMeas_shift {γ w ε X : ℝ} {E : Set ℝ} {h h' : HField} (hγ : 0 < γ) (hε : 0 < ε)
    (hq : qLen γ h' = ENNReal.ofReal (Real.exp (γ / 2 * X)) • qLen γ h) :
    countMeas γ w E h' ε =
      ENNReal.ofReal (Real.exp (cExp γ w * X)) • countMeas γ w E h (ε * Real.exp (-(γ / 2 * X))) := by
  have hE0 : ENNReal.ofReal (Real.exp (γ / 2 * X)) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have hsplit : ENNReal.ofReal ε =
      ENNReal.ofReal (Real.exp (γ / 2 * X)) * ENNReal.ofReal (ε * Real.exp (-(γ / 2 * X))) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      mul_one]
  have hset : bigGaps γ E h' ε = bigGaps γ E h (ε * Real.exp (-(γ / 2 * X))) := by
    ext g
    refine and_congr_right fun _ => ?_
    rw [hq, Measure.smul_apply, smul_eq_mul, hsplit]
    exact ENNReal.mul_lt_mul_iff_right hE0 ENNReal.ofReal_ne_top
  have hac : γ / 2 * aExp γ w = cExp γ w := by unfold aExp cExp; field_simp
  have hconst : countConst γ w ε =
      Real.exp (cExp γ w * X) * countConst γ w (ε * Real.exp (-(γ / 2 * X))) := by
    have he : Real.exp (cExp γ w * X) * Real.exp (-(γ / 2 * X) * aExp γ w) = 1 := by
      rw [← Real.exp_add, ← hac]
      convert Real.exp_zero using 2
      ring
    unfold countConst
    rw [Real.mul_rpow hε.le (Real.exp_pos _).le, ← Real.exp_mul]
    linear_combination (-(ε ^ aExp γ w / bankK γ w)) * he
  ext s hs
  rw [countMeas_apply _ _ _ _ _ hs, Measure.smul_apply, countMeas_apply _ _ _ _ _ hs, hset, hconst,
    ENNReal.ofReal_mul (Real.exp_pos _).le, smul_eq_mul, mul_assoc]

/-- The limit of the counts under a constant factor `e^{γX/2}` on the length. -/
theorem IsCountLimit.shift {γ w X : ℝ} {J E : Set ℝ} {h h' : HField} {m : Measure ℝ} (hγ : 0 < γ)
    (hq : qLen γ h' = ENNReal.ofReal (Real.exp (γ / 2 * X)) • qLen γ h) (hm : IsCountLimit γ w J E h m) :
    IsCountLimit γ w J E h' (ENNReal.ofReal (Real.exp (cExp γ w * X)) • m) := by
  refine ⟨by rw [Measure.smul_apply, hm.supp, smul_zero], fun K hK hKJ => ⟨?_, fun ε hε => ?_⟩,
    fun φ hφ hc hs => ?_⟩
  · rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hm.fin K hK hKJ).1
  · rw [countMeas_shift hγ hε hq, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((hm.fin K hK hKJ).2 _ (mul_pos hε (Real.exp_pos _)))
  · have hk : Tendsto (fun ε : ℝ => ε * Real.exp (-(γ / 2 * X))) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun ε : ℝ => ε * Real.exp (-(γ / 2 * X))) (𝓝 0) (𝓝 (0 * Real.exp (-(γ / 2 * X)))) :=
          (continuous_id.mul continuous_const).tendsto 0
        rw [zero_mul] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        exact mul_pos hε (Real.exp_pos _)
    rw [integral_smul_measure, ENNReal.toReal_ofReal (Real.exp_pos _).le]
    refine (((hm.lim φ hφ hc hs).comp hk).const_smul (Real.exp (cExp γ w * X))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [Function.comp_apply, countMeas_shift hγ hε hq, integral_smul_measure,
      ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- `mLim` under a constant factor on the length. -/
theorem mLim_shift {γ w X : ℝ} {J E : Set ℝ} {h h' : HField} (hγ : 0 < γ) (hJ : IsOpen J) (hne : Jᶜ.Nonempty)
    (hq : qLen γ h' = ENNReal.ofReal (Real.exp (γ / 2 * X)) • qLen γ h) :
    mLim γ w J E h' = ENNReal.ofReal (Real.exp (cExp γ w * X)) • mLim γ w J E h := by
  have hq' : qLen γ h = ENNReal.ofReal (Real.exp (γ / 2 * -X)) • qLen γ h' := by
    rw [hq, smul_smul, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, mul_neg, neg_add_cancel,
      Real.exp_zero, ENNReal.ofReal_one, one_smul]
  by_cases H : ∃ m, IsCountLimit γ w J E h m
  · obtain ⟨m, hm⟩ := H
    rw [(hm.shift hγ hq).mLim_eq hJ hne, hm.mLim_eq hJ hne]
  · have H' : ¬∃ m, IsCountLimit γ w J E h' m := fun ⟨m, hm⟩ => H ⟨_, hm.shift hγ hq'⟩
    rw [mLim, dif_neg H', mLim, dif_neg H, smul_zero]

/-- A finite set of big gaps starting in `s` gives a finite count. -/
theorem countMeas_lt_of_finite {γ w ε : ℝ} {E : Set ℝ} {h : HField} {s : Set ℝ} (hs : MeasurableSet s)
    (hf : {g | g ∈ bigGaps γ E h ε ∧ g.1 ∈ s}.Finite) : countMeas γ w E h ε s < ⊤ := by
  rw [countMeas_apply _ _ _ _ _ hs]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  rw [tsum_subtype (bigGaps γ E h ε) (fun g => s.indicator (1 : ℝ → ℝ≥0∞) g.1),
    tsum_eq_sum (s := hf.toFinset)]
  · refine ENNReal.sum_lt_top.2 fun g _ => ?_
    simp only [indicator_apply, Pi.one_apply]
    split_ifs <;> simp
  · intro g hg
    by_cases hm : g ∈ bigGaps γ E h ε
    · rw [indicator_of_mem hm, indicator_of_notMem]
      exact fun hgs => hg (hf.mem_toFinset.2 ⟨hm, hgs⟩)
    · exact indicator_of_notMem hm _

/-- At most one gap starts below `x` and ends beyond it. -/
theorem long_gap_unique (E : Set ℝ) (x : ℝ) :
    {g : ℝ × ℝ | RealGap E g.1 g.2 ∧ g.1 < x ∧ x < g.2}.Subsingleton := by
  intro g hg g' hg'
  rcases lt_trichotomy g.1 g'.1 with h | h | h
  · exact absurd (hg.1.right_le hg'.1 h) (not_le.2 (hg'.2.1.trans hg.2.2))
  · exact Prod.ext h ((h ▸ hg.1).right_unique hg'.1)
  · exact absurd (hg'.1.right_le hg.1 h) (not_le.2 (hg.2.1.trans hg'.2.2))

/-- The limit of the counts on `(0,r)` depends only on the length on `(0,r)`. -/
theorem IsCountLimit.local {γ w r : ℝ} {E : Set ℝ} {h h' : HField} {m : Measure ℝ} (ha : 0 < aExp γ w)
    (hq : (qLen γ h').restrict (Ioo 0 r) = (qLen γ h).restrict (Ioo 0 r))
    (hm : IsCountLimit γ w (Ioo 0 r) E h m) : IsCountLimit γ w (Ioo 0 r) E h' m := by
  -- a compact set of `(0,r)` lies below a point of `(0,r)`
  have hbound : ∀ K : Set ℝ, IsCompact K → K ⊆ Ioo 0 r → K.Nonempty → ∃ x1 < r, ∀ y ∈ K, y < x1 := by
    intro K hK hKJ hne
    obtain ⟨y, hy, hmax⟩ := hK.exists_isGreatest hne
    obtain ⟨x1, h1, h2⟩ := exists_between (show y < r from (hKJ hy).2)
    exact ⟨x1, h2, fun z hz => lt_of_le_of_lt (hmax hz) h1⟩
  -- the short gaps are the same for both fields
  have hshort : ∀ x1 < r, ∀ ε : ℝ, ∀ g : ℝ × ℝ, g.2 ≤ x1 →
      (g ∈ bigGaps γ E h' ε ↔ g ∈ bigGaps γ E h ε) := by
    intro x1 hx1 ε g hg
    refine and_congr_right fun hgap => ?_
    have hsub : Ioo g.1 g.2 ⊆ Ioo 0 r := fun z hz =>
      ⟨lt_of_le_of_lt hgap.1 hz.1, hz.2.trans (lt_of_le_of_lt hg hx1)⟩
    have := congrArg (fun μ : Measure ℝ => μ (Ioo g.1 g.2)) hq
    simp only [Measure.restrict_eq_self _ hsub] at this
    rw [this]
  -- finiteness for `h'`
  have hfin : 0 < bankK γ w → ∀ K, IsCompact K → K ⊆ Ioo 0 r → ∀ ε : ℝ, 0 < ε →
      {g | g ∈ bigGaps γ E h' ε ∧ g.1 ∈ K}.Finite := by
    intro hk K hK hKJ ε hε
    rcases K.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨x1, hx1, hKx⟩ := hbound K hK hKJ hne
    have hc : 0 < countConst γ w ε := div_pos (Real.rpow_pos_of_pos hε _) hk
    have h1 := finite_of_countMeas_lt hK.measurableSet hc ((hm.fin K hK hKJ).2 ε hε)
    have h2 : {g : ℝ × ℝ | RealGap E g.1 g.2 ∧ g.1 < x1 ∧ x1 < g.2}.Finite := (long_gap_unique E x1).finite
    refine (h1.union h2).subset fun g hg => ?_
    rcases le_or_gt g.2 x1 with h3 | h3
    · exact Or.inl ⟨(hshort x1 hx1 ε g h3).1 hg.1, hg.2⟩
    · exact Or.inr ⟨hg.1.1, hKx _ hg.2, h3⟩
  have hzero : bankK γ w = 0 → ∀ (k : HField) (ε : ℝ), countMeas γ w E k ε = 0 := by
    intro hk k ε
    simp [countMeas, hk]
  refine ⟨hm.supp, fun K hK hKJ => ⟨(hm.fin K hK hKJ).1, fun ε hε => ?_⟩, fun φ hφ hc hs => ?_⟩
  · rcases (bankK_nonneg γ w).eq_or_lt with hk | hk
    · rw [hzero hk.symm]; simp
    · exact countMeas_lt_of_finite hK.measurableSet (hfin hk K hK hKJ ε hε)
  rcases (bankK_nonneg γ w).eq_or_lt with hk | hk
  · exact (hm.lim φ hφ hc hs).congr fun ε => by rw [hzero hk.symm, hzero hk.symm]
  rcases (tsupport φ).eq_empty_or_nonempty with he | hne
  · have h0 : ∀ x, φ x = 0 := fun x => image_eq_zero_of_notMem_tsupport (by simp [he])
    simpa only [h0, integral_zero] using hm.lim φ hφ hc hs
  obtain ⟨x1, hx1, hKx⟩ := hbound _ hc hs hne
  obtain ⟨M, hM⟩ := hφ.bounded_above_of_compact_support hc
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0)
  have hdiff : Tendsto (fun ε => (∫ x, φ x ∂countMeas γ w E h' ε) - ∫ x, φ x ∂countMeas γ w E h ε)
      (𝓝[>] 0) (𝓝 0) := by
    have hsmall : Tendsto (fun ε => countConst γ w ε * (2 * M)) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun ε : ℝ => ε ^ aExp γ w) (𝓝 0) (𝓝 ((0 : ℝ) ^ aExp γ w)) :=
        (Real.continuousAt_rpow_const 0 _ (Or.inr ha.le))
      rw [Real.zero_rpow ha.ne'] at h1
      have h2 := ((h1.div_const (bankK γ w)).mul_const (2 * M)).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa [countConst] using h2
    refine squeeze_zero_norm' ?_ hsmall
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hc0 : 0 < countConst γ w ε := div_pos (Real.rpow_pos_of_pos hε _) hk
    have f1 := (finite_of_countMeas_lt hc.measurableSet hc0 ((hm.fin _ hc hs).2 ε hε))
    have f2 := hfin hk _ hc hs ε hε
    have hrep : ∀ (k : HField) (f : {g | g ∈ bigGaps γ E k ε ∧ g.1 ∈ tsupport φ}.Finite),
        ∫ x, φ x ∂countMeas γ w E k ε = countConst γ w ε * ∑ g ∈ f.toFinset, φ g.1 := by
      intro k f
      refine integral_countMeas hε.le φ _ (fun g hg => (f.mem_toFinset.1 hg).1) (fun g hg h0 => ?_) hφ.measurable
      exact f.mem_toFinset.2 ⟨hg, subset_tsupport φ h0⟩
    rw [hrep h' f2, hrep h f1, ← mul_sub, norm_mul, Real.norm_of_nonneg hc0.le]
    refine mul_le_mul_of_nonneg_left ?_ hc0.le
    rw [← Finset.sum_sdiff_sub_sum_sdiff, two_mul]
    -- each difference has at most one point
    have hone : ∀ S : Finset (ℝ × ℝ), (∀ g ∈ S, RealGap E g.1 g.2 ∧ g.1 < x1 ∧ x1 < g.2) →
        ‖∑ g ∈ S, φ g.1‖ ≤ M := by
      intro S hS
      have hcard : S.card ≤ 1 := Finset.card_le_one.2 fun a ha' b hb => long_gap_unique E x1 (hS a ha') (hS b hb)
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ M fun g _ => hM _).trans ?_)
      rw [nsmul_eq_mul]
      exact mul_le_of_le_one_left hM0 (by exact_mod_cast hcard)
    refine (norm_sub_le _ _).trans (add_le_add (hone _ fun g hg => ?_) (hone _ fun g hg => ?_))
    · rw [Finset.mem_sdiff, f2.mem_toFinset, f1.mem_toFinset] at hg
      refine ⟨hg.1.1.1, hKx _ hg.1.2, lt_of_not_ge fun h3 => hg.2 ?_⟩
      exact ⟨(hshort x1 hx1 ε g h3).1 hg.1.1, hg.1.2⟩
    · rw [Finset.mem_sdiff, f1.mem_toFinset, f2.mem_toFinset] at hg
      refine ⟨hg.1.1.1, hKx _ hg.1.2, lt_of_not_ge fun h3 => hg.2 ?_⟩
      exact ⟨(hshort x1 hx1 ε g h3).2 hg.1.1, hg.1.2⟩
  have := hdiff.add (hm.lim φ hφ hc hs)
  simpa using this

/-- `mLim` on `(0,r)` depends only on the length on `(0,r)`. -/
theorem mLim_local {γ w r : ℝ} {E : Set ℝ} {h h' : HField} (ha : 0 < aExp γ w)
    (hq : (qLen γ h').restrict (Ioo 0 r) = (qLen γ h).restrict (Ioo 0 r)) :
    mLim γ w (Ioo 0 r) E h' = mLim γ w (Ioo 0 r) E h := by
  have hne : (Ioo 0 r : Set ℝ)ᶜ.Nonempty := ⟨0, fun h0 => lt_irrefl _ h0.1⟩
  by_cases H : ∃ m, IsCountLimit γ w (Ioo 0 r) E h m
  · obtain ⟨m, hm⟩ := H
    rw [(hm.local ha hq).mLim_eq isOpen_Ioo hne, hm.mLim_eq isOpen_Ioo hne]
  · have H' : ¬∃ m, IsCountLimit γ w (Ioo 0 r) E h' m := fun ⟨m, hm⟩ => H ⟨_, hm.local ha hq.symm⟩
    rw [mLim, dif_neg H', mLim, dif_neg H]

end MoT.N14
