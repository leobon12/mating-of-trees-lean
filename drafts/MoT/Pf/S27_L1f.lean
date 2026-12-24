import MoT.Pf.S27_L1d

/-!
The areas of the disks of the raw forest with labels below a time have a finite sum: a reduction to the fact that
the disk seed is a probability measure, to the Borel choice of the area measure, and to the moments of the area of
the disk of perimeter `l`, `E A^q ≤ C l^{2q}` for `q < 4/γ²`.

Small disks: for `2/γ² < q < 1` the sum of the `q`-th powers of the areas has a finite mean, by the Campbell formula.
Large disks: there are finitely many of them.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S27_L1

open MoT.For MoT.Pf.S27_F1

/-- A sum of nonnegative terms whose `q`-th powers have a finite sum, `0 < q ≤ 1`, is finite. -/
theorem tsum_lt_top_of_rpow {x : ℕ → ℝ≥0∞} {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (h : ∑' n, x n ^ q < ⊤) :
    ∑' n, x n < ⊤ := by
  set S := ∑' n, x n ^ q with hS
  have hle : ∀ n, x n ≤ x n ^ q * S ^ ((1 - q) / q) := by
    intro n
    have e : x n = x n ^ q * x n ^ (1 - q) := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ hq.le (sub_nonneg.2 hq1), add_sub_cancel, ENNReal.rpow_one]
    have e2 : x n ^ (1 - q) = (x n ^ q) ^ ((1 - q) / q) := by
      rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hq.ne']
    conv_lhs => rw [e, e2]
    exact mul_le_mul_right (ENNReal.rpow_le_rpow (ENNReal.le_tsum (f := fun n => x n ^ q) n) (div_nonneg (sub_nonneg.2 hq1) hq.le)) _
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum hle) ?_
  rw [ENNReal.tsum_mul_right, ← hS]
  exact ENNReal.mul_lt_top h (ENNReal.rpow_lt_top_of_nonneg (div_nonneg (sub_nonneg.2 hq1) hq.le) h.ne)

/-- No entry of a Poisson sample lies in a null set of the intensity. -/
theorem ae_entry_notMem {X : Type} [MeasurableSpace X] [Inhabited X] (μ : Measure X) [SigmaFinite μ] {A : Set X}
    (hA : MeasurableSet A) (h0 : μ A = 0) : ∀ᵐ q ∂poissonSeq μ, ∀ n x, q n = some x → x ∉ A := by
  have h1 := POIA.mean_set (isPoisson_poissonSeq μ) hA (by rw [h0]; exact ENNReal.zero_ne_top)
  rw [h0] at h1
  have h2 : ∀ᵐ q ∂poissonSeq μ, pointMeasure q A = 0 :=
    (lintegral_eq_zero_iff ((Measure.measurable_coe hA).comp measurable_pointMeasure)).1 h1
  filter_upwards [h2] with q hq n x hn hx
  have h3 : (q n).elim 0 Measure.dirac ≤ pointMeasure q := Measure.le_sum (fun m => (q m).elim 0 Measure.dirac) n
  have h4 := h3 A
  rw [hn, hq] at h4
  change Measure.dirac x A ≤ 0 at h4
  rw [Measure.dirac_apply_of_mem hx] at h4
  exact one_ne_zero (nonpos_iff_eq_zero.1 h4)

/-- A set of finite intensity holds finitely many entries of a Poisson sample. -/
theorem ae_entry_finite {X : Type} [MeasurableSpace X] [Inhabited X] (μ : Measure X) [SigmaFinite μ] {A : Set X}
    (hA : MeasurableSet A) (h0 : μ A ≠ ⊤) : ∀ᵐ q ∂poissonSeq μ, {n | ∃ x, q n = some x ∧ x ∈ A}.Finite := by
  have h1 := POIA.mean_set (isPoisson_poissonSeq μ) hA h0
  have h2 : ∀ᵐ q ∂poissonSeq μ, pointMeasure q A < ⊤ :=
    ae_lt_top ((Measure.measurable_coe hA).comp measurable_pointMeasure) (by rw [h1]; exact h0)
  filter_upwards [h2] with q hq
  have h3 : pointMeasure q A = ∑' n, (q n).elim 0 fun x => A.indicator 1 x := by
    unfold pointMeasure
    rw [Measure.sum_apply _ hA]
    refine tsum_congr fun n => ?_
    cases q n with
    | none => rfl
    | some x => exact Measure.dirac_apply' _ hA
  rw [h3] at hq
  refine (ENNReal.finite_const_le_of_tsum_ne_top hq.ne one_ne_zero).subset ?_
  rintro n ⟨x, hx, hxA⟩
  show (1 : ℝ≥0∞) ≤ (q n).elim 0 fun x => A.indicator (1 : X → ℝ≥0∞) x
  rw [hx]
  show (1 : ℝ≥0∞) ≤ A.indicator (1 : X → ℝ≥0∞) x
  rw [indicator_of_mem hxA]
  exact le_rfl

/-- Labels and sizes of the small jumps up to time `T`: the sizes to the power `2q` have a finite integral. -/
theorem lintegral_small {p q : ℝ} (hq : p < 2 * q) (T : ℝ) :
    ∫⁻ x, (Iic T ×ˢ Iic (1 : ℝ)).indicator (fun x => ENNReal.ofReal (x.2 ^ (2 * q))) x
      ∂(volume.restrict (Ioi (0 : ℝ))).prod (jumpMeas p) < ⊤ := by
  have e : (fun x : ℝ × ℝ => (Iic T ×ˢ Iic (1 : ℝ)).indicator (fun x => ENNReal.ofReal (x.2 ^ (2 * q))) x) =
      fun x => (Iic T).indicator 1 x.1 * (Iic (1 : ℝ)).indicator (fun l => ENNReal.ofReal (l ^ (2 * q))) x.2 := by
    funext x
    by_cases h1 : x.1 ≤ T
    · by_cases h2 : x.2 ≤ 1
      · rw [indicator_of_mem (show x ∈ Iic T ×ˢ Iic (1 : ℝ) from ⟨h1, h2⟩), indicator_of_mem (mem_Iic.2 h1),
          indicator_of_mem (mem_Iic.2 h2), Pi.one_apply, one_mul]
      · rw [indicator_of_notMem (show x ∉ Iic T ×ˢ Iic (1 : ℝ) from fun h => h2 h.2),
          indicator_of_notMem (mt mem_Iic.1 h2), mul_zero]
    · rw [indicator_of_notMem (show x ∉ Iic T ×ˢ Iic (1 : ℝ) from fun h => h1 h.1),
        indicator_of_notMem (mt mem_Iic.1 h1), zero_mul]
  have m1 : Measurable ((Iic T).indicator (1 : ℝ → ℝ≥0∞)) := measurable_one.indicator measurableSet_Iic
  have m2 : Measurable ((Iic (1 : ℝ)).indicator fun l => ENNReal.ofReal (l ^ (2 * q))) :=
    ((measurable_id.pow_const _).ennreal_ofReal).indicator measurableSet_Iic
  rw [e, lintegral_prod_mul m1.aemeasurable m2.aemeasurable]
  refine ENNReal.mul_lt_top ?_ ?_
  · rw [lintegral_indicator_one measurableSet_Iic, Measure.restrict_apply measurableSet_Iic, Iic_inter_Ioi]
    exact measure_Ioc_lt_top
  unfold jumpMeas
  have md : Measurable fun z : ℝ => ENNReal.ofReal (Lev.cStable p * z ^ (-1 - p)) :=
    ((measurable_id.pow_const _).const_mul _).ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul _ md m2]
  have e2 : ∫⁻ z in Ioi (0 : ℝ), ((fun z => ENNReal.ofReal (Lev.cStable p * z ^ (-1 - p))) *
        (Iic (1 : ℝ)).indicator fun l => ENNReal.ofReal (l ^ (2 * q))) z =
      ∫⁻ z in Ioc (0 : ℝ) 1, ENNReal.ofReal (Lev.cStable p * z ^ (2 * q - 1 - p)) := by
    have h1 : ∀ z ∈ Ioi (0 : ℝ), ((fun z => ENNReal.ofReal (Lev.cStable p * z ^ (-1 - p))) *
          (Iic (1 : ℝ)).indicator fun l => ENNReal.ofReal (l ^ (2 * q))) z =
        (Iic (1 : ℝ)).indicator (fun z => ENNReal.ofReal (Lev.cStable p * z ^ (2 * q - 1 - p))) z := by
      intro z hz
      rw [Pi.mul_apply]
      by_cases h : z ≤ 1
      · rw [indicator_of_mem (mem_Iic.2 h), indicator_of_mem (mem_Iic.2 h),
          ← ENNReal.ofReal_mul' (Real.rpow_nonneg (le_of_lt hz) _), mul_assoc, ← Real.rpow_add hz]
        congr 3
        ring
      · rw [indicator_of_notMem (mt mem_Iic.1 h), indicator_of_notMem (mt mem_Iic.1 h), mul_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioi h1, setLIntegral_indicator measurableSet_Iic, Iic_inter_Ioi]
  rw [e2]
  have hi : IntegrableOn (fun z : ℝ => Lev.cStable p * z ^ (2 * q - 1 - p)) (Ioc 0 1) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul _
  exact hi.lintegral_lt_top

/-- Finitely many large jumps up to time `T` on average. -/
theorem measure_large {p : ℝ} (hp : 0 < p) (T : ℝ) :
    ((volume.restrict (Ioi (0 : ℝ))).prod (jumpMeas p)) (Iic T ×ˢ Ioi (1 : ℝ)) ≠ ⊤ := by
  rw [Measure.prod_prod]
  refine ENNReal.mul_ne_top ?_ ?_
  · rw [Measure.restrict_apply measurableSet_Iic, Iic_inter_Ioi]
    exact measure_Ioc_lt_top.ne
  unfold jumpMeas
  rw [withDensity_apply _ measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.2 (Ioi_subset_Ioi zero_le_one)]
  have hi : IntegrableOn (fun z : ℝ => Lev.cStable p * z ^ (-1 - p)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul _
  exact hi.lintegral_lt_top.ne

/-- **27.L1, the areas**: the statement of `MoT.For.l1_areas`, from the fact `MoT.For.isProb_diskSeed`, the Borel
choice of the area measure (`MoT.anc_3_1`) and the moments of the area of a disk (the area at perimeter `l` is
`l²V` with `E V^q < ∞` for `q < 4/γ²`). -/
theorem l1_areas_of (hseed : ∀ {γ : ℝ}, γ ∈ Ioo (0 : ℝ) 2 → IsProbabilityMeasure (diskSeed γ))
    (hmeas : ∀ {γ : ℝ}, γ ∈ Ioo (0 : ℝ) 2 → ∀ U : Window, Measurable (qArea γ : Fld U → Measure ℂ))
    (hmom : ∀ {γ : ℝ}, γ ∈ Ioo (√2) 2 → ∀ q ∈ Ioo (0 : ℝ) (4 / γ ^ 2), ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ l : ℝ, 0 < l → ∫⁻ h, qArea γ h univ ^ q ∂diskAt γ 2 l ≤ C * ENNReal.ofReal (l ^ (2 * q)))
    {γ : ℝ} (hγ : γ ∈ Ioo (√2) 2) :
    ∀ᵐ r ∂rawForest γ, ∀ t : ℝ, (∑' n, (r n).elim 0 fun q => if q.1 ≤ t then qArea γ q.2.2 univ else 0) < ⊤ := by
  have hγ0 : γ ∈ Ioo (0 : ℝ) 2 := ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩
  have : IsProbabilityMeasure (diskSeed γ) := hseed hγ0
  set p := 4 / γ ^ 2 with hp
  have h2 : 2 < γ ^ 2 := by
    have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith [hγ.1, Real.sqrt_nonneg 2]
  have h4 : γ ^ 2 < 4 := by nlinarith [hγ0.1, hγ0.2]
  have hp1 : 1 < p := by
    rw [hp, lt_div_iff₀ (by positivity)]
    linarith
  have hp2 : p < 2 := by
    rw [hp, div_lt_iff₀ (by positivity)]
    linarith
  set q : ℝ := (p / 2 + 1) / 2 with hqd
  have hq0 : 0 < q := by rw [hqd]; linarith
  have hq1 : q ≤ 1 := by rw [hqd]; linarith
  have hqp : q < p := by rw [hqd]; linarith
  have h2q : p < 2 * q := by rw [hqd]; linarith
  obtain ⟨C, hC, hCl⟩ := hmom hγ q ⟨hq0, hqp⟩
  set A : HField → ℝ≥0∞ := fun h => qArea γ h univ with hAd
  have hA : Measurable A := (Measure.measurable_coe MeasurableSet.univ).comp (hmeas hγ0 _)
  set μ : Measure (ℝ × ℝ) := (volume.restrict (Ioi (0 : ℝ))).prod (jumpMeas p) with hμ
  have : SigmaFinite (jumpMeas p) := by unfold jumpMeas; infer_instance
  set Q := poissonSeq μ with hQ
  set H : Measure (ℕ → HField) := Measure.infinitePi fun _ : ℕ => diskSeed γ with hH
  have hraw : rawForest γ = (Q.prod H).map (attachDisk γ) := by
    have e : asProb (diskSeed γ) = diskSeed γ := by
      unfold asProb
      exact ite_eq_left (inferInstance : IsProbabilityMeasure (diskSeed γ))
    unfold rawForest
    rw [e]
  have hres : ∀ l, Measurable (resize γ l) := fun l => (measurable_resize γ).comp measurable_prodMk_left
  -- it is enough to treat the times `T : ℕ`
  suffices key : ∀ T : ℕ, ∀ᵐ r ∂rawForest γ,
      (∑' n, (r n).elim 0 fun x => if x.1 ≤ (T : ℝ) then A x.2.2 else 0) < ⊤ by
    filter_upwards [ae_all_iff.2 key] with r hr t
    obtain ⟨T, hT⟩ := exists_nat_ge t
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun n => ?_) (hr T)
    cases r n with
    | none => exact le_rfl
    | some x =>
      show (if x.1 ≤ t then A x.2.2 else 0) ≤ if x.1 ≤ (T : ℝ) then A x.2.2 else 0
      by_cases h : x.1 ≤ t
      · rw [ite_eq_left h, ite_eq_left (h.trans hT)]
      · rw [ite_eq_right h]
        exact zero_le
  intro T
  have hterm : Measurable fun r : RawForest => ∑' n, (r n).elim 0 fun x => if x.1 ≤ (T : ℝ) then A x.2.2 else 0 := by
    refine Measurable.ennreal_tsum fun n => ?_
    refine (measurable_option_elim 0 ?_).comp (measurable_pi_apply n)
    exact Measurable.ite (measurableSet_le measurable_fst measurable_const)
      (hA.comp (measurable_snd.comp measurable_snd)) measurable_const
  rw [hraw, ae_map_iff (measurable_attachDisk γ).aemeasurable (measurableSet_lt hterm measurable_const)]
  -- the mean of the `q`-th powers of the small disks
  set w : (RawChain ℝ × (ℕ → HField)) → ℕ → ℝ≥0∞ := fun z n => (z.1 n).elim 0 fun x =>
    if x.1 ≤ (T : ℝ) ∧ x.2 ≤ 1 then A (resize γ x.2 (z.2 n)) ^ q else 0 with hw
  have hwm : ∀ n, Measurable fun z => w z n := by
    intro n
    have hF : Measurable fun y : Option (ℝ × ℝ) × HField =>
        y.1.elim 0 fun x => if x.1 ≤ (T : ℝ) ∧ x.2 ≤ 1 then A (resize γ x.2 y.2) ^ q else 0 := by
      have hG : Measurable fun y : (ℝ × ℝ) × HField =>
          if y.1.1 ≤ (T : ℝ) ∧ y.1.2 ≤ 1 then A (resize γ y.1.2 y.2) ^ q else 0 := by
        refine Measurable.ite ?_ ?_ measurable_const
        · exact (measurableSet_le (measurable_fst.comp measurable_fst) measurable_const).inter
            (measurableSet_le (measurable_snd.comp measurable_fst) measurable_const)
        have hm : Measurable fun y : (ℝ × ℝ) × HField => resize γ y.1.2 y.2 :=
          (measurable_resize γ).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
        exact (hA.comp hm).pow_const _
      intro B hB
      have e : (fun y : Option (ℝ × ℝ) × HField =>
            y.1.elim 0 fun x => if x.1 ≤ (T : ℝ) ∧ x.2 ≤ 1 then A (resize γ x.2 y.2) ^ q else 0) ⁻¹' B =
          Prod.map some id '' ((fun y : (ℝ × ℝ) × HField =>
            if y.1.1 ≤ (T : ℝ) ∧ y.1.2 ≤ 1 then A (resize γ y.1.2 y.2) ^ q else 0) ⁻¹' B) ∪
          (({none} : Set (Option (ℝ × ℝ))) ×ˢ univ ∩ {_y | (0 : ℝ≥0∞) ∈ B}) := by
        ext ⟨o, h⟩
        cases o with
        | none => simp
        | some x => simp
      rw [e]
      have hn : MeasurableSet ({none} : Set (Option (ℝ × ℝ))) :=
        MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
      exact ((measurableEmbedding_some.prodMap MeasurableEmbedding.id).measurableSet_image.2 (hG hB)).union
        ((hn.prod MeasurableSet.univ).inter (MeasurableSet.const _))
    have hp : Measurable fun z : RawChain ℝ × (ℕ → HField) => (z.1 n, z.2 n) :=
      ((measurable_pi_apply n).comp measurable_fst).prodMk ((measurable_pi_apply n).comp measurable_snd)
    exact hF.comp hp
  set g : ℝ × ℝ → ℝ≥0∞ := (Iic (T : ℝ) ×ˢ Iic (1 : ℝ)).indicator fun x => ENNReal.ofReal (x.2 ^ (2 * q)) with hg
  have hgm : Measurable g := ((measurable_snd.pow_const _).ennreal_ofReal).indicator
    (measurableSet_Iic.prod measurableSet_Iic)
  have hpos : ∀ᵐ z ∂Q, ∀ n x, z n = some x → 0 < x.2 := by
    have h0 : μ (univ ×ˢ Iic (0 : ℝ)) = 0 := by
      have : jumpMeas p (Iic 0) = 0 := by
        unfold jumpMeas
        refine withDensity_absolutelyContinuous _ _ ?_
        rw [Measure.restrict_apply measurableSet_Iic, Iic_inter_Ioi, Ioc_self, measure_empty]
      rw [hμ, Measure.prod_prod, this, mul_zero]
    filter_upwards [ae_entry_notMem μ (MeasurableSet.univ.prod measurableSet_Iic) h0] with z hz n x hn
    exact not_le.1 fun h => hz n x hn ⟨mem_univ _, h⟩
  have hsmall : ∀ᵐ z ∂Q.prod H, ∑' n, w z n < ⊤ := by
    refine ae_lt_top (Measurable.ennreal_tsum hwm) (ne_of_lt ?_)
    rw [lintegral_prod _ (Measurable.ennreal_tsum hwm).aemeasurable]
    have hle : ∀ᵐ z ∂Q, ∫⁻ h, ∑' n, w (z, h) n ∂H ≤ C * ∫⁻ x, g x ∂pointMeasure z := by
      filter_upwards [hpos] with z hz
      have hsec : ∀ n, Measurable fun h => w (z, h) n := fun n => (hwm n).comp measurable_prodMk_left
      rw [lintegral_tsum fun n => (hsec n).aemeasurable]
      have hg1 : ∫⁻ x, g x ∂pointMeasure z = ∑' n, (z n).elim 0 g := by
        unfold pointMeasure
        rw [lintegral_sum_measure]
        refine tsum_congr fun n => ?_
        cases z n with
        | none => exact lintegral_zero_measure g
        | some x => exact lintegral_dirac' x hgm
      rw [hg1, ← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun n => ?_
      cases hzn : z n with
      | none =>
        have e : (fun h => w (z, h) n) = fun _ => 0 := by
          funext h
          simp only [hw, hzn, Option.elim_none]
        rw [e, lintegral_zero]
        exact zero_le
      | some x =>
        have hl := hz n x hzn
        by_cases hc : x.1 ≤ (T : ℝ) ∧ x.2 ≤ 1
        · have e : (fun h => w (z, h) n) = fun h => A (resize γ x.2 (h n)) ^ q := by
            funext h
            simp only [hw, hzn, Option.elim_some, ite_eq_left hc]
          have hm : Measurable fun h : HField => A (resize γ x.2 h) ^ q := (hA.comp (hres _)).pow_const _
          have e2 : ∫⁻ h, A (resize γ x.2 (h n)) ^ q ∂H = ∫⁻ h, A h ^ q ∂diskAt γ 2 x.2 := by
            have mp := measurePreserving_eval_infinitePi (fun _ : ℕ => diskSeed γ) n
            have e3 := mp.lintegral_comp hm
            rw [diskAt_eq_resize, lintegral_map (hA.pow_const _) (hres _), ← e3]
          have e4 : g x = ENNReal.ofReal (x.2 ^ (2 * q)) := by
            rw [hg]
            exact indicator_of_mem (show x ∈ Iic (T : ℝ) ×ˢ Iic (1 : ℝ) from hc) _
          rw [e, e2]
          show _ ≤ C * g x
          rw [e4]
          exact hCl _ hl
        · have e : (fun h => w (z, h) n) = fun _ => 0 := by
            funext h
            simp only [hw, hzn, Option.elim_some, ite_eq_right hc]
          rw [e, lintegral_zero]
          exact zero_le
    refine lt_of_le_of_lt (lintegral_mono_ae hle) ?_
    have hmI : Measurable fun z : RawChain ℝ => ∫⁻ x, g x ∂pointMeasure z :=
      (Measure.measurable_lintegral hgm).comp measurable_pointMeasure
    rw [lintegral_const_mul _ hmI, POIA.campbell (isPoisson_poissonSeq μ) hgm]
    exact ENNReal.mul_lt_top hC (lintegral_small h2q _)
  have hfin : ∀ᵐ z ∂Q.prod H, {n | ∃ x, z.1 n = some x ∧ x ∈ Iic (T : ℝ) ×ˢ Ioi (1 : ℝ)}.Finite :=
    Measure.quasiMeasurePreserving_fst.ae
      (ae_entry_finite μ (measurableSet_Iic.prod measurableSet_Ioi) (measure_large (by linarith) _))
  have hAfin : ∀ᵐ z ∂Q.prod H, ∀ n x, z.1 n = some x → A (resize γ x.2 (z.2 n)) < ⊤ := by
    rw [ae_all_iff]
    intro n
    have hm : MeasurableSet {z : RawChain ℝ × (ℕ → HField) |
        ∀ x, z.1 n = some x → A (resize γ x.2 (z.2 n)) < ⊤} := by
      have hF : Measurable fun z : RawChain ℝ × (ℕ → HField) =>
          (((z.1 n).map fun x => (x.1, x.2, resize γ x.2 (z.2 n))).elim 0 fun x => A x.2.2) := by
        refine (measurable_option_elim 0 (hA.comp (measurable_snd.comp measurable_snd))).comp ?_
        exact (measurable_pi_apply n).comp (measurable_attachDisk γ)
      have e : {z : RawChain ℝ × (ℕ → HField) | ∀ x, z.1 n = some x → A (resize γ x.2 (z.2 n)) < ⊤} =
          {z | (((z.1 n).map fun x => (x.1, x.2, resize γ x.2 (z.2 n))).elim 0 fun x => A x.2.2) < ⊤} := by
        ext z
        have key : ∀ o : Option (ℝ × ℝ), (∀ x, o = some x → A (resize γ x.2 (z.2 n)) < ⊤) ↔
            ((o.map fun x => (x.1, x.2, resize γ x.2 (z.2 n))).elim 0 fun x => A x.2.2) < ⊤ := by
          intro o
          cases o with
          | none => exact ⟨fun _ => ENNReal.zero_lt_top, fun _ x hx => absurd hx (by simp)⟩
          | some y =>
            constructor
            · intro h
              exact h y rfl
            · intro h x hx
              rw [← Option.some.inj hx]
              exact h
        exact key (z.1 n)
      rw [e]
      exact measurableSet_lt hF measurable_const
    rw [Measure.ae_prod_iff_ae_ae hm]
    filter_upwards [hpos] with z hz
    cases hzn : z n with
    | none => exact ae_of_all _ fun h x hx => absurd hx (by simp)
    | some x =>
      have hl := hz n x hzn
      have h1 : ∫⁻ h, A h ^ q ∂diskAt γ 2 x.2 ≠ ⊤ :=
        (lt_of_le_of_lt (hCl _ hl) (ENNReal.mul_lt_top hC ENNReal.ofReal_lt_top)).ne
      have h3 := ae_lt_top (hA.pow_const q) h1
      rw [diskAt_eq_resize, ae_map_iff (hres _).aemeasurable
        (measurableSet_lt (hA.pow_const q) measurable_const)] at h3
      have h5 := (measurePreserving_eval_infinitePi (fun _ : ℕ => diskSeed γ) n).quasiMeasurePreserving.ae h3
      filter_upwards [h5] with h hh y hy
      rw [← Option.some.inj hy]
      exact (ENNReal.rpow_lt_top_iff_of_pos hq0).1 hh
  filter_upwards [hsmall, hfin, hAfin] with z h1 h2 h3
  set y : ℕ → ℝ≥0∞ := fun n => (z.1 n).elim 0 fun x =>
    if x.1 ≤ (T : ℝ) then A (resize γ x.2 (z.2 n)) else 0 with hy
  have ey : (∑' n, (attachDisk γ z n).elim 0 fun x => if x.1 ≤ (T : ℝ) then A x.2.2 else 0) = ∑' n, y n := by
    refine tsum_congr fun n => ?_
    show ((z.1 n).map _).elim _ _ = (z.1 n).elim _ _
    cases z.1 n <;> rfl
  show (∑' n, (attachDisk γ z n).elim 0 fun x => if x.1 ≤ (T : ℝ) then A x.2.2 else 0) < ⊤
  rw [ey]
  set F := h2.toFinset with hF
  set s : ℕ → ℝ≥0∞ := fun n => (z.1 n).elim 0 fun x =>
    if x.1 ≤ (T : ℝ) ∧ x.2 ≤ 1 then A (resize γ x.2 (z.2 n)) else 0 with hs
  set b : ℕ → ℝ≥0∞ := fun n => if n ∈ F then y n else 0 with hb
  have hsum : ∑' n, s n < ⊤ := by
    refine tsum_lt_top_of_rpow hq0 hq1 (lt_of_le_of_lt (ENNReal.tsum_le_tsum fun n => ?_) h1)
    show (s n) ^ q ≤ w z n
    simp only [hs, hw]
    cases z.1 n with
    | none => simp [ENNReal.zero_rpow_of_pos hq0]
    | some x =>
      simp only [Option.elim_some]
      split
      · exact le_rfl
      · rw [ENNReal.zero_rpow_of_pos hq0]
  have hbsum : ∑' n, b n < ⊤ := by
    rw [tsum_eq_sum (s := F) fun n hn => ite_eq_right hn]
    refine ENNReal.sum_lt_top.2 fun n hn => ?_
    have key : ∀ o : Option (ℝ × ℝ), (∀ x, o = some x → A (resize γ x.2 (z.2 n)) < ⊤) →
        (o.elim 0 fun x => if x.1 ≤ (T : ℝ) then A (resize γ x.2 (z.2 n)) else 0) < ⊤ := by
      intro o ho
      cases o with
      | none => exact ENNReal.zero_lt_top
      | some x =>
        show (if x.1 ≤ (T : ℝ) then A (resize γ x.2 (z.2 n)) else 0) < ⊤
        split
        · exact ho x rfl
        · exact ENNReal.zero_lt_top
    show (if n ∈ F then y n else 0) < ⊤
    rw [ite_eq_left hn]
    exact key (z.1 n) (h3 n)
  have hle : ∀ n, y n ≤ s n + b n := by
    intro n
    cases hzn : z.1 n with
    | none =>
      have : y n = 0 := by simp only [hy, hzn, Option.elim_none]
      rw [this]
      exact zero_le
    | some x =>
      by_cases ht : x.1 ≤ (T : ℝ)
      · by_cases hl : x.2 ≤ 1
        · have : y n = s n := by simp only [hy, hs, hzn, Option.elim_some, ite_eq_left ht, ite_eq_left (And.intro ht hl)]
          rw [this]
          exact le_self_add
        · have hn : n ∈ F := h2.mem_toFinset.2 ⟨x, hzn, ht, not_le.1 hl⟩
          have : b n = y n := ite_eq_left hn
          rw [this]
          exact le_add_self
      · have : y n = 0 := by simp only [hy, hzn, Option.elim_some, ite_eq_right ht]
        rw [this]
        exact zero_le
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum hle) ?_
  rw [ENNReal.tsum_add]
  exact ENNReal.add_lt_top.2 ⟨hsum, hbsum⟩

end MoT.Pf.S27_L1
