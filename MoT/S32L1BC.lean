import MoT.S32L1BB
import MoT.S27F4

/-!
# 32.L1b, part C: the infimum is not reached a second time

`Crp`: the pairs (level `a`, path `x`) such that `x` comes close to `a` at times up to which it stays below `a`, up to a small error. For almost
every path these levels `a ≥ 0` are Lebesgue null, since the running supremum moves only by jumps (27.F4, `S27F4.f4_sup_by_jumps`). The height of
`Y` at almost every fixed time `u` avoids null sets (part B) and is independent of the path after `u`. A gap of the zero set around `u` whose
ends have the same value would put (height at `u`, path after `u`) into `Crp`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S32L1B

open MoT.Lev MoT.S32L1A

/-- Countably many dense times. -/
def ds : ℕ → ℝ≥0 := TopologicalSpace.denseSeq ℝ≥0

theorem ds_between {a b : ℝ≥0} (h : a < b) : ∃ n, a < ds n ∧ ds n < b :=
  (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo (nonempty_Ioo.2 h)

/-- The level `a` is approached from below. -/
def Crp : Set (ℝ × (ℝ≥0 → ℝ)) :=
  {q | 0 ≤ q.1 ∧ ∀ n : ℕ, ∃ i : ℕ, q.1 - 1 / (n + 1) < q.2 (ds i) ∧ ∀ j : ℕ, ds j ≤ ds i → q.2 (ds j) < q.1 + 1 / (n + 1)}

theorem measurableSet_Crp : MeasurableSet Crp := by
  have : Crp = {q : ℝ × (ℝ≥0 → ℝ) | 0 ≤ q.1} ∩ ⋂ n : ℕ, ⋃ i : ℕ, {q | q.1 - 1 / (n + 1) < q.2 (ds i)} ∩
      ⋂ j : ℕ, ⋂ (_ : ds j ≤ ds i), {q | q.2 (ds j) < q.1 + 1 / (n + 1)} := by
    ext q
    simp only [Crp, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_iUnion]
  rw [this]
  refine (measurableSet_le measurable_const measurable_fst).inter (.iInter fun n => .iUnion fun i =>
    (measurableSet_lt ?_ ?_).inter (.iInter fun j => .iInter fun _ => measurableSet_lt ?_ ?_)) <;> fun_prop

/-! ## One path -/

section OnePath
variable {x : ℝ≥0 → ℝ}

theorem runSup_mono (hb : ∀ t, BddAbove (x '' Icc 0 t)) : Monotone (Sec27.runSup x) := fun _ t hst =>
  csSup_le_csSup (hb t) ⟨x 0, 0, ⟨le_rfl, zero_le⟩, rfl⟩ (image_mono (Icc_subset_Icc_right hst))

theorem le_runSup (hb : ∀ t, BddAbove (x '' Icc 0 t)) {s t : ℝ≥0} (hst : s ≤ t) : x s ≤ Sec27.runSup x t :=
  le_csSup (hb t) ⟨s, ⟨zero_le, hst⟩, rfl⟩

/-- A level of `Crp` is a limit of values of the running supremum. -/
theorem near_runSup (hr : ∀ t, ContinuousWithinAt x (Ici t) t) (hb : ∀ t, BddAbove (x '' Icc 0 t)) {a : ℝ} (ha : (a, x) ∈ Crp) {ε : ℝ}
    (hε : 0 < ε) : ∃ t, |Sec27.runSup x t - a| < ε := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨i, h1, h2⟩ := ha.2 n
  simp only at h1 h2
  refine ⟨ds i, abs_lt.2 ⟨by linarith [le_runSup hb (le_refl (ds i))], ?_⟩⟩
  have : Sec27.runSup x (ds i) ≤ a + 1 / (n + 1) := by
    refine csSup_le ⟨x 0, 0, ⟨le_rfl, zero_le⟩, rfl⟩ ?_
    rintro _ ⟨r, hr', rfl⟩
    rcases hr'.2.eq_or_lt with rfl | hlt
    · exact (h2 i le_rfl).le
    · by_contra hc
      rw [not_le] at hc
      have h3 : ∀ᶠ q in 𝓝[>] r, a + 1 / (n + 1) < x q :=
        ((hr r).mono Ioi_subset_Ici_self).tendsto.eventually (lt_mem_nhds hc)
      obtain ⟨v, hv, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hlt).1 h3
      obtain ⟨j, h4, h5⟩ := ds_between (lt_min hv hlt)
      exact absurd (h2 j (h5.trans_le (min_le_right _ _)).le) (not_lt.2 (le_of_lt (hsub ⟨h4, h5.trans_le (min_le_left _ _)⟩)))
  linarith

/-- **The levels approached from below are null**, if the running supremum moves only by jumps. -/
theorem crp_null (hr : ∀ t, ContinuousWithinAt x (Ici t) t) (hb : ∀ t, BddAbove (x '' Icc 0 t)) (h0 : x 0 = 0)
    (hub : ¬ BddAbove (range x))
    (hsum : ∀ t : ℝ≥0, HasSum (fun r : (jumps x ∩ Iic t : Set ℝ≥0) => max (x r - Function.leftLim (Sec27.runSup x) r) 0) (Sec27.runSup x t)) :
    volume {a : ℝ | (a, x) ∈ Crp} = 0 := by
  set S := Sec27.runSup x with hS
  have mono : Monotone S := runSup_mono hb
  have key : ∀ t : ℕ, volume ({a : ℝ | (a, x) ∈ Crp} ∩ Iio (S t)) = 0 := fun t => by
    set Z := {a : ℝ | (a, x) ∈ Crp} ∩ Iio (S t) with hZ
    set I : (jumps x ∩ Iic (t : ℝ≥0) : Set ℝ≥0) → Set ℝ := fun r => Ioo (Function.leftLim S r) (x r) with hI
    have hS0 : ∀ q, 0 ≤ S q := fun q => h0 ▸ le_runSup hb zero_le
    have dis : Pairwise (Function.onFun Disjoint I) := by
      have : ∀ r r' : (jumps x ∩ Iic (t : ℝ≥0) : Set ℝ≥0), (r : ℝ≥0) < r' → Disjoint (I r) (I r') := fun r r' hlt => by
        refine Set.disjoint_left.2 fun a h1 h2 => ?_
        have := (le_runSup hb le_rfl).trans (mono.le_leftLim hlt)
        exact absurd (h1.2.trans_le this) (not_lt.2 h2.1.le)
      intro r r' hne
      rcases lt_or_gt_of_ne (Subtype.coe_injective.ne hne) with h | h
      · exact this r r' h
      · exact (this r' r h).symm
    have hZI : ∀ r, Disjoint (I r) Z := fun r => by
      refine Set.disjoint_left.2 fun a h1 h2 => ?_
      obtain ⟨q, hq⟩ := near_runSup hr hb h2.1 (lt_min (sub_pos.2 h1.1) (sub_pos.2 h1.2))
      have h3 := abs_lt.1 hq
      have h4 := min_le_left (a - Function.leftLim S r) (x r - a)
      have h5 := min_le_right (a - Function.leftLim S r) (x r - a)
      rcases lt_or_ge q (r : ℝ≥0) with h6 | h6
      · have := mono.le_leftLim h6; linarith [h3.1]
      · have := le_runSup hb h6; linarith [h3.2]
    have hle : ∀ s : Finset (jumps x ∩ Iic (t : ℝ≥0) : Set ℝ≥0),
        volume Z ≤ ENNReal.ofReal (S t - ∑ r ∈ s, max (x r - Function.leftLim S r) 0) := fun s => by
      have h1 : volume (⋃ r ∈ s, I r) = ENNReal.ofReal (∑ r ∈ s, max (x r - Function.leftLim S r) 0) := by
        rw [measure_biUnion_finset (fun r _ r' _ h => dis h) fun _ _ => measurableSet_Ioo,
          ENNReal.ofReal_sum_of_nonneg fun _ _ => le_max_right _ _]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Real.volume_Ioo, ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]
      have h2 : volume ((⋃ r ∈ s, I r) ∪ Z) = volume (⋃ r ∈ s, I r) + volume Z :=
        measure_union' (Set.disjoint_iUnion₂_left.2 fun r _ => hZI r) (Finset.measurableSet_biUnion s fun _ _ => measurableSet_Ioo)
      have h3 : (⋃ r ∈ s, I r) ∪ Z ⊆ Icc 0 (S t) := by
        rintro a (ha | ha)
        · simp only [mem_iUnion] at ha
          obtain ⟨r, -, h4, h5⟩ := ha
          refine ⟨le_trans ?_ h4.le, h5.le.trans (le_runSup hb r.2.2)⟩
          rcases (zero_le : 0 ≤ (r : ℝ≥0)).eq_or_lt with h6 | h6
          · exact absurd r.2.1 (by rw [← h6]; show ¬ 0 < jump x 0; rw [Pf.S27_F1.jump_zero]; exact lt_irrefl _)
          · exact (hS0 0).trans (mono.le_leftLim h6)
        · exact ⟨ha.1.1, ha.2.le⟩
      have h4 := measure_mono (μ := volume) h3
      rw [h2, h1, Real.volume_Icc, sub_zero] at h4
      rw [ENNReal.ofReal_sub _ (Finset.sum_nonneg fun _ _ => le_max_right _ _)]
      exact ENNReal.le_sub_of_add_le_left ENNReal.ofReal_ne_top h4
    have hlim := ENNReal.tendsto_ofReal ((hsum t).const_sub (S t))
    rw [sub_self, ENNReal.ofReal_zero] at hlim
    exact le_antisymm (ge_of_tendsto' hlim hle) zero_le
  refine measure_mono_null (fun a ha => ?_) (measure_iUnion_null key)
  obtain ⟨_, ⟨q, rfl⟩, hq⟩ := not_bddAbove_iff.1 hub a
  obtain ⟨t, ht⟩ := exists_nat_ge q
  exact mem_iUnion.2 ⟨t, ha, hq.trans_le (le_runSup hb ht)⟩

end OnePath

/-- A gap whose ends have the same value, seen from a time inside. -/
theorem crp_of_gap {y : ℝ≥0 → ℝ} (h : Reg y) {a b u : ℝ≥0} (hg : IsGap (infSet y) a b) (hu : u ∈ Ioo a b) (he : y b = y a) :
    (y u - infOn y 0 u, fun v => -y (u + v) - -y u) ∈ Crp := by
  have hbot : ∀ r ≤ b, y a ≤ y r := fun r hr => he ▸ h.nice.mem_iff.1 hg.right r hr
  have hinf : infOn y 0 u = y a := IsLeast.csInf_eq ⟨⟨a, ⟨zero_le, hu.1.le⟩, rfl⟩, by
    rintro _ ⟨r, hr, rfl⟩; exact hbot r (hr.2.trans hu.2.le)⟩
  rw [hinf]
  refine ⟨sub_nonneg.2 (hbot u hu.2.le), fun n => ?_⟩
  have hn : (0 : ℝ) < 1 / (n + 1) := by positivity
  have hc := (h.nice.right b).tendsto.eventually (Ioo_mem_nhds (sub_lt_self (y b) hn) (lt_add_of_pos_right (y b) hn))
  obtain ⟨v, hv, hsub⟩ := (mem_nhdsGE_iff_exists_Ico_subset' (lt_add_of_pos_right b one_pos)).1 hc
  have hbv : b < v := hv
  obtain ⟨i, h1, h2⟩ := ds_between (tsub_lt_tsub_right_of_le hu.2.le hbv)
  have h3 : b < u + ds i := by rwa [tsub_lt_iff_left hu.2.le] at h1
  have h4 : u + ds i < v := by rwa [lt_tsub_iff_left] at h2
  refine ⟨i, ?_, fun j hj => ?_⟩
  · have := (hsub ⟨h3.le, h4⟩).2
    simp only
    linarith
  · simp only
    rcases le_or_gt (u + ds j) b with h5 | h5
    · linarith [hbot _ h5]
    · have := (hsub ⟨h5.le, (add_le_add_right hj u).trans_lt h4⟩).1
      linarith

/-! ## Probability -/

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {Y : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}

theorem ae_crp_null (hp : 1 < p ∧ p < 2) (hY : IsPosStable p 1 (fun t ω => -Y t ω) P) :
    ∀ᵐ ω ∂P, volume {a : ℝ | (a, path (fun t ω => -Y t ω) ω) ∈ Crp} = 0 := by
  filter_upwards [ae_reg hp hY, MoT.Pf.S27_F3.f3_unbounded hp hY, MoT.S27F4.f4_sup_by_jumps hp hY] with ω h1 h2 h3
  refine crp_null h1.rightX (fun t => ?_) (by show -Y 0 ω = 0; rw [show Y 0 ω = 0 from h1.zero, neg_zero]) h2.1 h3
  obtain ⟨u, hu, hm⟩ := h1.nice.attains (zero_le : 0 ≤ t)
  exact ⟨-path Y ω u, by rintro _ ⟨r, hr, rfl⟩; exact neg_le_neg (hm r hr)⟩

/-- For almost every `u` the pair (height at `u`, path after `u`) is almost surely not in `Crp`. -/
theorem ae_not_crp (hp : 1 < p ∧ p < 2) (hY : IsPosStable p 1 (fun t ω => -Y t ω) P) (h𝓕 : IsIncrFilt 𝓕 Y P) :
    ∀ᵐ u : ℝ ∂volume.restrict (Ioi 0), ∀ᵐ ω ∂P,
      (Y u.toNNReal ω - infOn (path Y ω) 0 u.toNNReal, fun v => -Y (u.toNNReal + v) ω - -Y u.toNNReal ω) ∉ Crp := by
  have hm : ∀ t, Measurable (Y t) := fun t => (h𝓕.adapted t).mono (𝓕.le t) le_rfl
  have hX : Measurable (path (fun t ω => -Y t ω)) := measurable_pi_iff.2 fun t => (hm t).neg
  set μ : Measure (ℝ≥0 → ℝ) := P.map (path fun t ω => -Y t ω) with hμ
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  have h1 : (volume.prod μ) Crp = 0 := by
    rw [Measure.prod_apply_symm measurableSet_Crp, hμ, lintegral_map (measurable_measure_prodMk_right measurableSet_Crp) hX]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [ae_crp_null hp hY] with ω h using h
  have hNm : MeasurableSet {a : ℝ | μ (Prod.mk a ⁻¹' Crp) ≠ 0} :=
    (measurable_measure_prodMk_left measurableSet_Crp) (measurableSet_singleton 0).compl
  have hN : volume {a : ℝ | μ (Prod.mk a ⁻¹' Crp) ≠ 0} = 0 := (Measure.measure_prod_null measurableSet_Crp).1 h1
  filter_upwards [height_ac hp hY hm hNm hN] with u hu
  set t := u.toNNReal with ht
  obtain ⟨C, hC, -⟩ := exists_refl (zero_le : 0 ≤ t)
  set R : Ω → ℝ := fun ω => hgt C fun r => Y r ω - Y t ω with hR
  set W : Ω → ℝ≥0 → ℝ := fun ω v => -Y (t + v) ω - -Y t ω with hW
  have hRe : R =ᵐ[P] fun ω => Y t ω - infOn (path Y ω) 0 t := by
    filter_upwards [ae_reg hp hY] with ω h using height_eq hC h
  have mRt : Measurable[𝓕 t] R := by
    have := hC.count.to_subtype
    exact Measurable.iSup fun v => (((h𝓕.adapted v).mono (𝓕.mono (hC.le v v.2)) le_rfl).sub (h𝓕.adapted t)).neg
  have mR : Measurable R := mRt.mono (𝓕.le t) le_rfl
  have mW : Measurable W := measurable_pi_iff.2 fun v => (hm _).neg.sub (hm _).neg
  have hind : IndepFun R W P := indep_of_indep_of_le_left ((isIncrFilt_neg h𝓕).indep t) mRt.comap_le
  have hlaw : P.map W = μ :=
    (MoT.Pf.S27_F3.f3_strong_markov_path hp hY (isIncrFilt_neg h𝓕) (fun _ => t) (isStoppingTime_const 𝓕 t)).1.map_eq
  have h2 : P {ω | (R ω, W ω) ∈ Crp} = 0 := by
    have h3 : P {ω | (R ω, W ω) ∈ Crp} = P.map (fun ω => (R ω, W ω)) Crp := (Measure.map_apply (mR.prodMk mW) measurableSet_Crp).symm
    have : IsProbabilityMeasure (P.map R) := (Measure.isProbabilityMeasure_map_iff mR.aemeasurable).2 inferInstance
    rw [h3, (indepFun_iff_map_prod_eq_prod_map_map mR.aemeasurable mW.aemeasurable).1 hind, hlaw,
      Measure.measure_prod_null measurableSet_Crp]
    refine (ae_map_iff mR.aemeasurable ((measurable_measure_prodMk_left measurableSet_Crp) (measurableSet_singleton 0))).2 ?_
    filter_upwards [hu, hRe] with ω h4 h5
    rw [h5]
    exact not_not.1 h4
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h2, hRe] with ω h3 h4
  rwa [h4] at h3

/-- **The old minimum is not reached a second time.** -/
theorem ae_nocreep (hp : 1 < p ∧ p < 2) (hY : IsPosStable p 1 (fun t ω => -Y t ω) P) (h𝓕 : IsIncrFilt 𝓕 Y P) :
    ∀ᵐ ω ∂P, ∀ a b, IsGap (infSet (path Y ω)) a b → path Y ω b ≠ path Y ω a := by
  have h1 := ae_not_crp hp hY h𝓕
  have h2 : ∀ i j : ℕ, ∃ u : ℝ≥0, (ds i < ds j → u ∈ Ioo (ds i) (ds j)) ∧
      ∀ᵐ ω ∂P, (Y u ω - infOn (path Y ω) 0 u, fun v => -Y (u + v) ω - -Y u ω) ∉ Crp := fun i j => by
    have hsel : ∀ a b : ℝ≥0, a < b → ∃ u ∈ Ioo a b, ∀ᵐ ω ∂P, (Y u ω - infOn (path Y ω) 0 u, fun v => -Y (u + v) ω - -Y u ω) ∉ Crp := by
      intro a b hab
      by_contra hno
      push Not at hno
      rw [ae_restrict_iff' measurableSet_Ioi, ae_iff] at h1
      have h3 : Ioo (a : ℝ) b ⊆ {u : ℝ | ¬ (u ∈ Ioi (0 : ℝ) → ∀ᵐ ω ∂P,
          (Y u.toNNReal ω - infOn (path Y ω) 0 u.toNNReal, fun v => -Y (u.toNNReal + v) ω - -Y u.toNNReal ω) ∉ Crp)} := by
        intro u hu hc
        have hu0 : 0 < u := a.coe_nonneg.trans_lt hu.1
        exact hno u.toNNReal ⟨Real.lt_toNNReal_iff_coe_lt.2 hu.1, (Real.toNNReal_lt_iff_lt_coe hu0.le).2 hu.2⟩ (hc hu0)
      have h4 := measure_mono_null h3 h1
      rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h4
      have : (a : ℝ) < b := NNReal.coe_lt_coe.2 hab
      linarith
    by_cases hij : ds i < ds j
    · obtain ⟨u, hu, h⟩ := hsel _ _ hij
      exact ⟨u, fun _ => hu, h⟩
    · obtain ⟨u, -, h⟩ := hsel 0 1 one_pos
      exact ⟨u, fun h => absurd h hij, h⟩
  choose U hU1 hU2 using h2
  filter_upwards [ae_reg hp hY, ae_all_iff.2 fun i => ae_all_iff.2 fun j => hU2 i j] with ω h3 h4 a b hg he
  obtain ⟨i, hi1, hi2⟩ := ds_between hg.lt
  obtain ⟨j, hj1, hj2⟩ := ds_between hi2
  have h5 := hU1 i j hj1
  exact h4 i j (crp_of_gap h3 hg ⟨hi1.trans h5.1, h5.2.trans hj2⟩ he)

end MoT.S32L1B
