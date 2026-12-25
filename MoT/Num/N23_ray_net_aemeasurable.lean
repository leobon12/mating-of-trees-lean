import MoT.Num.N23_RayDef
import MoT.Pf.S18_WalkMeas
import MoT.Pf.S19_Scalb
import MoT.Pf.S19_N19_3f
import IGBlueprint.Lib.CurveMeasBase
import IGBlueprint.Lib.CurveRepMeasurable
import IGBlueprint.Lib.N27_4LocalRecMeas
import IGBlueprint.Lib.N1_1LiftMeas
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N32_1FinWi
import IGBlueprint.Lib.N5_2W
import MoT.Pf.S20_N20_3e

/-! # 23.6: measurability in the curve

`ray_net_aemeasurable`: the first visit of a marked point, and the net length of the two frontier rays from that visit
and from the time `0` up to their merger, are measurable functions of the curve, up to a null set. The content measure
of a ray is read from the areas of the neighbourhoods of its arcs, which are Borel in the curve; whether the rays merge
plays no role here. At a mark time the ray has a content measure because re-rooting at the mark preserves the law of the
curve and a translation preserves contents. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.N23.Piece

open MoT.N23 MoT.Sfc

namespace RayMeas

/-- The arc of `x = (A, s, e)`. -/
private def arcOf (x : Curve × ℝ × ℝ) : Set ℂ := arc x.1 x.2.1 x.2.2

/-- The time of the arc at the rational parameter `r`. -/
private def tm (x : Curve × ℝ × ℝ) (r : ℚ) : ℝ := x.2.1 + min (max (r : ℝ) 0) 1 * (x.2.2 - x.2.1)

private lemma tm_mem {x : Curve × ℝ × ℝ} (h : x.2.1 ≤ x.2.2) (r : ℚ) : tm x r ∈ Icc x.2.1 x.2.2 := by
  have h0 : 0 ≤ min (max (r : ℝ) 0) 1 := le_min (le_max_right _ _) zero_le_one
  have h1 : min (max (r : ℝ) 0) 1 ≤ 1 := min_le_right _ _
  have h2 : 0 ≤ x.2.2 - x.2.1 := sub_nonneg.2 h
  refine ⟨le_add_of_nonneg_right (mul_nonneg h0 h2), ?_⟩
  have := mul_le_of_le_one_left h2 h1
  unfold tm
  linarith

private lemma infEDist_arc (x : Curve × ℝ × ℝ) (z : ℂ) :
    Metric.infEDist z (arcOf x) =
      if x.2.1 ≤ x.2.2 then ⨅ r : ℚ, if x.1.run (tm x r) = pole then ∞ else edist z (value (x.1.run (tm x r)))
      else ∞ := by
  obtain ⟨A, s, e⟩ := x
  split_ifs with hse
  swap
  · have : arcOf (A, s, e) = ∅ := by
      simp only [arcOf, arc, Icc_eq_empty hse, image_empty, preimage_empty]
    rw [this, Metric.infEDist_empty]
  have hval : ∀ p : Sph, p ≠ pole → pt (value p) = p := by
    intro p hp
    induction p using OnePoint.rec with
    | infty => exact absurd rfl hp
    | coe w => rfl
  refine le_antisymm (le_iInf fun r => ?_) (Metric.le_infEDist.2 ?_)
  · split_ifs with h
    · exact le_top
    refine Metric.infEDist_le_edist_of_mem ?_
    show pt (value (A.run (tm (A, s, e) r))) ∈ A.run '' Icc s e
    rw [hval _ h]
    exact mem_image_of_mem _ (tm_mem hse r)
  · rintro w ⟨u, hu, huw⟩
    change s ≤ e at hse
    rcases hse.lt_or_eq with hlt | rfl
    swap
    · have hu' : u = s := le_antisymm hu.2 hu.1
      subst hu'
      refine (iInf_le _ (0 : ℚ)).trans (le_of_eq ?_)
      have ht : tm (A, u, u) 0 = u := by simp [tm]
      rw [ht, if_neg (huw ▸ OnePoint.coe_ne_infty w), huw]
      rfl
    -- approximate the time `u` by rational parameters
    have hd : 0 < e - s := sub_pos.2 hlt
    set v := (u - s) / (e - s) with hv
    have hv0 : 0 ≤ v := div_nonneg (sub_nonneg.2 hu.1) hd.le
    have hv1 : v ≤ 1 := (div_le_one hd).2 (by linarith [hu.2])
    have hmem : v ∈ closure (Ioo (0 : ℝ) 1 ∩ range ((↑) : ℚ → ℝ)) := by
      have h1 : closure (Ioo (0 : ℝ) 1) ⊆ closure (Ioo (0 : ℝ) 1 ∩ range ((↑) : ℚ → ℝ)) :=
        closure_minimal (Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo) isClosed_closure
      exact h1 (by rw [closure_Ioo zero_ne_one]; exact ⟨hv0, hv1⟩)
    obtain ⟨y, hy, hylim⟩ := mem_closure_iff_seq_limit.1 hmem
    choose q hq using fun n => (hy n).2
    have htm : ∀ n, tm (A, s, e) (q n) = s + y n * (e - s) := by
      intro n
      have h01 := (hy n).1
      simp only [tm, hq n, max_eq_left h01.1.le, min_eq_left h01.2.le]
    have hlim : Tendsto (fun n => A.run (tm (A, s, e) (q n))) atTop (𝓝 (pt w)) := by
      have h1 : Tendsto (fun n => tm (A, s, e) (q n)) atTop (𝓝 u) := by
        simp only [htm]
        have : s + v * (e - s) = u := by rw [hv, div_mul_cancel₀ _ hd.ne']; ring
        rw [← this]
        exact (hylim.mul_const _).const_add _
      rw [← huw]
      exact ((IGBlueprint.Lib.N32_1Fin.continuous_run A).tendsto u).comp h1
    obtain ⟨f, hf, hflim⟩ : ∃ f : ℕ → ℂ, (∀ᶠ n in atTop, A.run (tm (A, s, e) (q n)) = pt (f n)) ∧
        Tendsto f atTop (𝓝 w) := by
      have hr : ∀ᶠ n in atTop, A.run (tm (A, s, e) (q n)) ∈ range pt :=
        hlim.eventually (OnePoint.isOpenEmbedding_coe.isOpen_range.mem_nhds (mem_range_self w))
      refine ⟨fun n => value (A.run (tm (A, s, e) (q n))), hr.mono fun n hn => ?_, ?_⟩
      · exact (hval _ fun h => by
          obtain ⟨a, ha⟩ := hn
          exact OnePoint.coe_ne_infty a (ha.trans h)).symm
      · refine (OnePoint.isOpenEmbedding_coe.tendsto_nhds_iff).2 (hlim.congr' (hr.mono fun n hn => ?_))
        exact (hval _ fun h => by
          obtain ⟨a, ha⟩ := hn
          exact OnePoint.coe_ne_infty a (ha.trans h)).symm
    refine ge_of_tendsto ((tendsto_const_nhds (x := z)).edist hflim) (hf.mono fun n hn => ?_)
    refine (iInf_le _ (q n)).trans (le_of_eq ?_)
    rw [if_neg (by rw [hn]; exact OnePoint.coe_ne_infty _), hn]
    rfl

private lemma measurable_area (δ : ℝ) :
    Measurable fun x : Curve × ℝ × ℝ => volume (Metric.cthickening δ (arcOf x)) := by
  have hrun : ∀ r : ℚ, Measurable fun y : (Curve × ℝ × ℝ) × ℂ => y.1.1.run (tm y.1 r) := by
    intro r
    have ht : Measurable fun y : (Curve × ℝ × ℝ) × ℂ => tm y.1 r := by
      unfold tm
      fun_prop
    exact IGBlueprint.Lib.N27_4.measurable_curve_run_uncurry.comp (ht.prodMk (measurable_fst.comp measurable_fst))
  have hdist : Measurable fun y : (Curve × ℝ × ℝ) × ℂ => Metric.infEDist y.2 (arcOf y.1) := by
    simp only [infEDist_arc]
    refine Measurable.ite ?_ (Measurable.iInf fun r => ?_) measurable_const
    · exact measurableSet_le (by fun_prop) (by fun_prop)
    · refine Measurable.ite (hrun r (measurableSet_singleton pole)) measurable_const ?_
      exact measurable_snd.edist (IGBlueprint.Lib.N1_1.measurable_value.comp (hrun r))
  have hS : MeasurableSet {y : (Curve × ℝ × ℝ) × ℂ | y.2 ∈ Metric.cthickening δ (arcOf y.1)} :=
    measurableSet_le hdist measurable_const
  exact measurable_measure_prodMk_left hS

/-- The `d`-content of the arc, read along `δ = 1/(k+1)`. -/
private def cont (d : ℝ) (x : Curve × ℝ × ℝ) : ℝ≥0∞ :=
  liminf (fun k : ℕ => volume (Metric.cthickening (1 / ((k : ℝ) + 1)) (arcOf x)) *
    ENNReal.ofReal ((1 / ((k : ℝ) + 1)) ^ (d - 2))) atTop

/-- The mass of the times `[0, a]`, read from the contents of the arcs inside `(0,1)`. -/
private def mass (d : ℝ) (p : Curve × ℝ) : ℝ≥0∞ :=
  ⨆ n : ℕ, cont d (p.1, 1 / ((n : ℝ) + 2), min p.2 (1 - 1 / ((n : ℝ) + 2)))

private lemma measurable_mass (d : ℝ) : Measurable (mass d) := by
  refine Measurable.iSup fun n => ?_
  have h : Measurable (cont d) := Measurable.liminf fun k => (measurable_area _).mul_const _
  refine h.comp (measurable_fst.prodMk (measurable_const.prodMk ?_))
  exact measurable_snd.min measurable_const

private lemma mass_eq {d : ℝ} {A : Curve} {μ : Measure ℝ} (hμ : IsContentMeasure d A μ) (a : ℝ) :
    μ (Icc 0 a) = mass d (A, a) := by
  set s : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2) with hs
  set e : ℕ → ℝ := fun n => min a (1 - s n) with he
  have hs0 : ∀ n, 0 < s n := fun n => by simp only [hs]; positivity
  have hanti : Antitone s := fun m n h => by
    simp only [hs]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right h 2)
  have hterm : ∀ n, μ (Icc (s n) (e n)) = cont d (A, s n, e n) := by
    intro n
    have ht : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        Eventually.of_forall fun k => by simp only [mem_Ioi]; positivity⟩
    rcases le_or_gt (s n) (e n) with h | h
    · have he1 : e n < 1 := lt_of_le_of_lt (min_le_right _ _) (by linarith [hs0 n])
      exact ((hμ.content _ _ (hs0 n) h he1).comp ht).liminf_eq.symm
    · have h0 : arcOf (A, s n, e n) = ∅ := by
        simp only [arcOf, arc, Icc_eq_empty h.not_ge, image_empty, preimage_empty]
      rw [Icc_eq_empty h.not_ge, measure_empty]
      simp only [cont, h0, Metric.cthickening_empty, measure_empty, zero_mul, liminf_const]
  have hmono : Monotone fun n => Icc (s n) (e n) := fun m n h =>
    Icc_subset_Icc (hanti h) (min_le_min le_rfl (by linarith [hanti h]))
  have hU : ⋃ n, Icc (s n) (e n) = Icc 0 a ∩ Ioo 0 1 := by
    refine Subset.antisymm (iUnion_subset fun n u hu => ?_) fun u hu => ?_
    · have h1 := hu.2.trans (min_le_left _ _)
      have h2 := hu.2.trans (min_le_right _ _)
      have h3 := hs0 n
      exact ⟨⟨h3.le.trans hu.1, h1⟩, h3.trans_le hu.1, by linarith⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min hu.2.1 (sub_pos.2 hu.2.2))
      have h1 : s n < min u (1 - u) := by
        refine lt_of_le_of_lt ?_ hn
        simp only [hs]
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      refine mem_iUnion.2 ⟨n, (h1.trans_le (min_le_left _ _)).le, le_min hu.1.2 ?_⟩
      have := h1.trans_le (min_le_right _ _)
      linarith
  have hsupp : μ (Icc 0 a) = μ (Icc 0 a ∩ Ioo 0 1) := (measure_inter_conull hμ.supp).symm
  rw [hsupp, ← hU, hmono.measure_iUnion]
  exact iSup_congr hterm

/-- A one-point arc has no content, so a curve with a content measure is nowhere constant. -/
private lemma not_const_of_content {d : ℝ} (hd : 0 < d) {A : Curve} {μ : Measure ℝ} (hμ : IsContentMeasure d A μ)
    {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t < 1) (x : Sph) (h : ∀ u ∈ Icc s t, A.run u = x) : False := by
  have hsub : (arc A s t).Subsingleton := by
    rintro w ⟨u, hu, huw⟩ w' ⟨u', hu', huw'⟩
    have : pt w = pt w' := by rw [← huw, ← huw', h u hu, h u' hu']
    exact OnePoint.coe_injective this
  have h0 : HasContent d (arc A s t) 0 := by
    have hlim : Tendsto (fun ε : ℝ => ENNReal.ofReal π * ENNReal.ofReal (ε ^ d)) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun ε : ℝ => ε ^ d) (𝓝[>] 0) (𝓝 0) := by
        have := (Real.continuousAt_rpow_const 0 d (Or.inr hd.le)).tendsto
        rw [Real.zero_rpow hd.ne'] at this
        exact this.mono_left nhdsWithin_le_nhds
      have h2 := ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal h1) (a := ENNReal.ofReal π)
        (Or.inr ENNReal.ofReal_ne_top)
      rwa [ENNReal.ofReal_zero, mul_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rcases hsub.eq_empty_or_singleton with he | ⟨w, hw⟩
    · rw [he, Metric.cthickening_empty, measure_empty, zero_mul]
      exact zero_le
    · rw [hw, Metric.cthickening_singleton w hε.le, Complex.volume_closedBall]
      have e : ENNReal.ofReal ε ^ 2 * (NNReal.pi : ℝ≥0∞) * ENNReal.ofReal (ε ^ (d - 2)) =
          ENNReal.ofReal π * ENNReal.ofReal (ε ^ d) := by
        have h3 : (NNReal.pi : ℝ≥0∞) = ENNReal.ofReal π := by
          rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
        have h4 : ε ^ 2 * ε ^ (d - 2) = ε ^ d := by
          rw [← Real.rpow_natCast ε 2, ← Real.rpow_add hε]
          norm_num
        rw [h3, ← ENNReal.ofReal_pow hε.le, mul_comm (ENNReal.ofReal (ε ^ 2)), mul_assoc,
          ← ENNReal.ofReal_mul (by positivity), h4]
      exact e.le
  have h1 := tendsto_nhds_unique (hμ.content s t hs hst.le ht) h0
  exact (hμ.full s t hs hst ht).ne' h1

/-- A translate of a curve with a content measure has one. -/
lemma content_translate {d : ℝ} (hd : 0 < d) {A : Curve} {μ : Measure ℝ} (hμ : IsContentMeasure d A μ)
    (z : ℂ) : ∃ ν : Measure ℝ, IsContentMeasure d (A.map (translate z)) ν := by
  set p : RawCurve := MoT.Pf.S18_WalkMeas.shiftRaw (z, A.rep) with hp
  have htr : ∀ x y : Sph, IGBlueprint.translate z x = IGBlueprint.translate z y → x = y := by
    intro x y h
    induction x using OnePoint.rec with
    | infty =>
      induction y using OnePoint.rec with
      | infty => rfl
      | coe w => exact absurd h.symm (OnePoint.coe_ne_infty (w + z))
    | coe v =>
      induction y using OnePoint.rec with
      | infty => exact absurd h (OnePoint.coe_ne_infty (v + z))
      | coe w => exact congrArg pt (add_right_cancel (OnePoint.coe_injective h))
  have hrun : ∀ u : unitInterval, A.run u = A.rep u := IGBlueprint.Lib.N17_2Chart.run_coe A
  have hA' : A.map (translate z) = Curve.ofRaw p := MoT.Pf.S18_WalkMeas.map_translate_eq _ _
  -- the curve is not constant, so its clock is positive
  have hL : 0 < Curve.clock p 1 := by
    have : ∃ a b : unitInterval, p a ≠ p b := by
      by_contra hc
      push Not at hc
      refine not_const_of_content hd hμ (s := 1 / 4) (t := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
        (A.rep 0) fun u hu => ?_
      have huI : u ∈ unitInterval := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      exact (hrun ⟨u, huI⟩).trans (htr _ _ (hc ⟨u, huI⟩ 0))
    obtain ⟨a, b, hab⟩ := this
    exact IGBlueprint.Lib.N5_2.clock_pos_of_ne p hab
  set σ : ℝ → ℝ := fun u => (IGBlueprint.Lib.N4_3Rep.Phi p (projIcc (0 : ℝ) 1 zero_le_one u) : ℝ) with hσ
  have hσc : Continuous σ :=
    continuous_subtype_val.comp ((IGBlueprint.Lib.N4_3Rep.Phi_continuous p).comp continuous_projIcc)
  have hσm : Monotone σ := fun a b h =>
    IGBlueprint.Lib.N4_3Rep.Phi_mono p (monotone_projIcc zero_le_one h)
  have hσ0 : σ 0 = 0 := by
    have h : projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := projIcc_left _
    simp only [hσ, h, IGBlueprint.Lib.N4_3Rep.Phi_zero p hL]
    rfl
  have hσ1 : σ 1 = 1 := by
    have h : projIcc (0 : ℝ) 1 zero_le_one 1 = 1 := projIcc_right _
    simp only [hσ, h, IGBlueprint.Lib.N4_3Rep.Phi_one p hL]
    rfl
  have hrun' : ∀ u ∈ Icc (0 : ℝ) 1, (A.map (translate z)).run (σ u) = translate z (A.run u) := by
    intro u hu
    have h1 : projIcc (0 : ℝ) 1 zero_le_one u = ⟨u, hu⟩ := projIcc_of_mem _ hu
    have h2 : σ u = (IGBlueprint.Lib.N4_3Rep.Phi p ⟨u, hu⟩ : ℝ) := by simp only [hσ, h1]
    rw [h2, IGBlueprint.Lib.N17_2Chart.run_coe, hA', IGBlueprint.Lib.N1_1.rep_ofRaw_Phi hL, hrun ⟨u, hu⟩]
    rfl
  have hstrict : StrictMonoOn σ (Icc 0 1) := by
    intro s hs t ht hst
    refine lt_of_le_of_ne (hσm hst.le) fun he => ?_
    set s' := s + (t - s) / 4 with hs'
    set t' := s + (t - s) / 2 with ht'
    have h1 : 0 < s' := by rw [hs']; linarith [hs.1]
    have h2 : s' < t' := by rw [hs', ht']; linarith
    have h3 : t' < 1 := by rw [ht']; linarith [ht.2]
    refine not_const_of_content hd hμ h1 h2 h3 (A.run s) fun u hu => htr _ _ ?_
    have hus : s ≤ u := by have := hu.1; rw [hs'] at this; linarith
    have hut : u ≤ t := by have := hu.2; rw [ht'] at this; linarith
    have huI : u ∈ Icc (0 : ℝ) 1 := ⟨hs.1.trans hus, hut.trans ht.2⟩
    have hσu : σ u = σ s := le_antisymm (he ▸ hσm hut) (hσm hus)
    rw [← hrun' u huI, ← hrun' s hs, hσu]
  have hmaps : ∀ u ∈ Ioo (0 : ℝ) 1, σ u ∈ Ioo (0 : ℝ) 1 := fun u hu =>
    ⟨hσ0 ▸ hstrict (left_mem_Icc.2 zero_le_one) (Ioo_subset_Icc_self hu) hu.1,
      hσ1 ▸ hstrict (Ioo_subset_Icc_self hu) (right_mem_Icc.2 zero_le_one) hu.2⟩
  have hpre : ∀ E : Set ℝ, MeasurableSet E → μ.map σ E = μ (σ ⁻¹' E ∩ Ioo 0 1) := fun E hE => by
    rw [Measure.map_apply hσc.measurable hE]
    exact (measure_inter_conull hμ.supp).symm
  -- an interval of the new times is the image of an interval of the old ones
  have hIcc : ∀ a b : ℝ, 0 < a → a ≤ b → b < 1 → ∃ s t : ℝ, 0 < s ∧ s ≤ t ∧ t < 1 ∧ σ s = a ∧ σ t = b ∧
      σ ⁻¹' Icc a b ∩ Ioo 0 1 = Icc s t ∧ σ '' Icc s t = Icc a b := by
    intro a b ha hab hb
    have hsurj : ∀ c ∈ Ioo (0 : ℝ) 1, ∃ u ∈ Ioo (0 : ℝ) 1, σ u = c := by
      intro c hc
      have := intermediate_value_Ioo zero_le_one hσc.continuousOn
      rw [hσ0, hσ1] at this
      exact this hc
    obtain ⟨s, hs, hsa⟩ := hsurj a ⟨ha, hab.trans_lt hb⟩
    obtain ⟨t, ht, htb⟩ := hsurj b ⟨ha.trans_le hab, hb⟩
    have hsI := Ioo_subset_Icc_self hs
    have htI := Ioo_subset_Icc_self ht
    have hst : s ≤ t := (hstrict.le_iff_le hsI htI).1 (by rw [hsa, htb]; exact hab)
    refine ⟨s, t, hs.1, hst, ht.2, hsa, htb, Subset.antisymm (fun u hu => ?_) (fun u hu => ?_), ?_⟩
    · have huI := Ioo_subset_Icc_self hu.2
      exact ⟨(hstrict.le_iff_le hsI huI).1 (hsa ▸ hu.1.1), (hstrict.le_iff_le huI htI).1 (htb ▸ hu.1.2)⟩
    · exact ⟨⟨hsa ▸ hσm hu.1, htb ▸ hσm hu.2⟩, hs.1.trans_le hu.1, hu.2.trans_lt ht.2⟩
    · refine Subset.antisymm ?_ ?_
      · rintro _ ⟨u, hu, rfl⟩
        exact ⟨hsa ▸ hσm hu.1, htb ▸ hσm hu.2⟩
      · rw [← hsa, ← htb]
        exact intermediate_value_Icc hst hσc.continuousOn
  have hsingle : ∀ a : ℝ, μ.map σ {a} = 0 := by
    intro a
    rw [hpre _ (measurableSet_singleton a)]
    have hs : (σ ⁻¹' {a} ∩ Ioo 0 1).Subsingleton := fun u hu v hv =>
      hstrict.injOn (Ioo_subset_Icc_self hu.2) (Ioo_subset_Icc_self hv.2) (hu.1.trans hv.1.symm)
    rcases hs.eq_empty_or_singleton with he | ⟨u, hu⟩
    · rw [he, measure_empty]
    · rw [hu, hμ.diffuse]
  refine ⟨μ.map σ, ?_, fun a b ha hab hb => ?_, fun a b ha hb => ?_, hsingle, fun a b ha hab hb => ?_⟩
  · rw [hpre _ measurableSet_Ioo.compl]
    have : σ ⁻¹' (Ioo 0 1)ᶜ ∩ Ioo 0 1 = ∅ :=
      eq_empty_of_forall_notMem fun u hu => hu.1 (hmaps u hu.2)
    rw [this, measure_empty]
  · obtain ⟨s, t, hs, hst, ht, -, -, he, him⟩ := hIcc a b ha hab hb
    have harc : arc (A.map (translate z)) a b = (fun w : ℂ => w + z) '' arc A s t := by
      have h1 : (A.map (translate z)).run '' Icc a b = IGBlueprint.translate z '' (A.run '' Icc s t) := by
        rw [← him, image_image, image_image]
        exact image_congr fun u hu => hrun' u ⟨hs.le.trans hu.1, hu.2.trans ht.le⟩
      refine Subset.antisymm (fun w hw => ?_) ?_
      · change pt w ∈ (A.map (translate z)).run '' Icc a b at hw
        rw [h1] at hw
        obtain ⟨x, hx, hxw⟩ := hw
        have hx' : x = pt (w - z) := htr _ _ (hxw.trans (congrArg pt (sub_add_cancel w z).symm))
        exact ⟨w - z, show pt (w - z) ∈ A.run '' Icc s t from hx' ▸ hx, sub_add_cancel w z⟩
      · rintro _ ⟨v, hv, rfl⟩
        change pt (v + z) ∈ (A.map (translate z)).run '' Icc a b
        rw [h1]
        exact ⟨pt v, hv, rfl⟩
    have hiso : Isometry fun w : ℂ => w + z := isometry_add_right z
    have hth : ∀ (ε : ℝ) (S : Set ℂ), volume (Metric.cthickening ε ((fun w : ℂ => w + z) '' S)) =
        volume (Metric.cthickening ε S) := by
      intro ε S
      have h1 : Metric.cthickening ε ((fun w : ℂ => w + z) '' S) =
          (fun w : ℂ => w + -z) ⁻¹' Metric.cthickening ε S := by
        ext w
        have h2 : Metric.infEDist w ((fun w : ℂ => w + z) '' S) = Metric.infEDist (w + -z) S := by
          have := Metric.infEDist_image (x := w + -z) (t := S) hiso
          rwa [neg_add_cancel_right] at this
        show Metric.infEDist w ((fun w : ℂ => w + z) '' S) ≤ ENNReal.ofReal ε ↔
          Metric.infEDist (w + -z) S ≤ ENNReal.ofReal ε
        rw [h2]
      rw [h1, measure_preimage_add_right]
    have hm : μ.map σ (Icc a b) = μ (Icc s t) := by rw [hpre _ measurableSet_Icc, he]
    rw [hm, HasContent, harc]
    simp only [hth]
    exact hμ.content s t hs hst ht
  · rcases le_or_gt a b with hab | hab
    · obtain ⟨s, t, hs, hst, ht, -, -, he, -⟩ := hIcc a b ha hab hb
      rw [hpre _ measurableSet_Icc, he]
      exact hμ.finite s t hs ht
    · rw [Icc_eq_empty hab.not_ge, measure_empty]
      exact ENNReal.zero_ne_top
  · obtain ⟨s, t, hs, hst, ht, hsa, htb, he, -⟩ := hIcc a b ha hab.le hb
    rw [hpre _ measurableSet_Icc, he]
    refine hμ.full s t hs (lt_of_le_of_ne hst fun h => hab.ne ?_) ht
    rw [← hsa, ← htb, h]

end RayMeas

open RayMeas

/-- The difference of the masses of two curves up to their merger is Borel in the two curves. -/
private lemma measurable_netDiff {α : Type*} [MeasurableSpace α] (d : ℝ) {G W : α → Curve} (hG : Measurable G)
    (hW : Measurable W) : Measurable fun c => if G c = W c then 0 else
      (RayMeas.mass d (G c, ((G c).merger (W c)).1)).toReal -
        (RayMeas.mass d (W c, ((G c).merger (W c)).2)).toReal := by
  have hM : Measurable fun c => (G c).merger (W c) :=
    IGBlueprint.Lib.CurveMeas.measurable_merger.comp (f := fun c => (G c, W c)) (hG.prodMk hW)
  refine Measurable.ite (measurableSet_eq_fun hG hW) measurable_const (Measurable.sub ?_ ?_)
  · exact ((RayMeas.measurable_mass d).comp (f := fun c => (G c, (G c |>.merger (W c)).1))
      (hG.prodMk hM.fst)).ennreal_toReal
  · exact ((RayMeas.measurable_mass d).comp (f := fun c => (W c, (G c |>.merger (W c)).2))
      (hW.prodMk hM.snd)).ennreal_toReal

/-- The walk at the time `0` is the root walk. -/
theorem walk_zero (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (i : Side) :
    ∀ᵐ c ∂Sfc.curveLaw γ,
      Sfc.walk (γ ^ 2) c 0 i = i.select (rootWalks (γ ^ 2) c).1 (rootWalks (γ ^ 2) c).2 := by
  have hk : flowing (γ ^ 2) := flowing_sq hγ
  have hmap0 : ∀ A : Curve, A.map (translate 0) = A := by
    intro A
    have h0 : MoT.Pf.S18_WalkMeas.shiftRaw (0, A.rep) = A.rep := by
      refine ContinuousMap.ext fun u => ?_
      show translate 0 (A.rep u) = A.rep u
      induction A.rep u using OnePoint.rec with
      | infty => rfl
      | coe w => exact congrArg pt (add_zero w)
    rw [MoT.Pf.S18_WalkMeas.map_translate_eq, h0]
    exact IGBlueprint.Lib.N1_2.ofRaw_rep (IGBlueprint.Lib.N4_3Rep.hasRep _)
  filter_upwards [MoT.Pf.S17_N17_2.ae_md hk] with c hc
  have hc0 : c.η 0 = 0 := hc.1.2.1
  have hcl : clocked volume c = c := clocked_unique (MoT.Pf.S17_N17_2.area_of_md hc) (OrderIso.refl ℝ) rfl rfl
  simp only [Sfc.walk, reroot_zero hc0, hcl, hc0, hmap0]

/-- The rays from the first visit of a marked point have content measures, if the rays from the time `0` do. -/
theorem content_at_mark (γ : ℝ) (hγ : γ ∈ Ioo 0 2)
    (hrays : ∀ t : ℝ, ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, ∃ μ : Measure ℝ, IsContentMeasure (dim γ) (Sfc.walk (γ ^ 2) c t i) μ)
    (z : ℂ) (i : Side) :
    ∀ᵐ c ∂Sfc.curveLaw γ, ∃ μ, IsContentMeasure (dim γ) (Sfc.walk (γ ^ 2) c (c.through z) i) μ := by
  have hk : flowing (γ ^ 2) := flowing_sq hγ
  have hd : 0 < dim γ := by unfold dim; positivity
  set W : Contour → Curve := fun c => i.select (rootWalks (γ ^ 2) c).1 (rootWalks (γ ^ 2) c).2 with hWd
  have e0 : ∀ᵐ c ∂Sfc.curveLaw γ, ∃ μ, IsContentMeasure (dim γ) (W c) μ := by
    filter_upwards [hrays 0, walk_zero γ hγ i] with c h1 h2
    simp only [hWd, ← h2]
    exact h1 i
  have hlaw := MoT.Pf.S17_N17_2.curveLaw_mark γ hγ z
  have h1 : ∀ᵐ c ∂Sfc.curveLaw γ, ∃ μ, IsContentMeasure (dim γ) (W (reroot c (c.through z))) μ := by
    refine ae_of_ae_map (p := fun c' => ∃ μ, IsContentMeasure (dim γ) (W c') μ) hlaw.1 ?_
    rw [hlaw.2]
    exact e0
  filter_upwards [h1, MoT.Pf.S17_N17_2.ae_md hk] with c ⟨μ, hμ⟩ hc
  rw [MoT.Pf.S18_N6.walk_mark hc z i]
  exact RayMeas.content_translate hd hμ z

/-- Measurability in the curve, at the first visit of a marked point. -/
theorem ray_net_aemeasurable (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (m : Curve → Measure ℝ) (hm : IsChordContent γ m)
    (hrays : ∀ t : ℝ, ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, ∃ μ : Measure ℝ, IsContentMeasure (dim γ) (Sfc.walk (γ ^ 2) c t i) μ)
    (y : ℕ → ℂ) (k : ℕ) (i : Side) :
    AEMeasurable (fun c => c.through (y k)) (Sfc.curveLaw γ) ∧
      AEMeasurable (fun c => rayNet γ c 0 (c.through (y k)) i) (Sfc.curveLaw γ) := by
  have hk : flowing (γ ^ 2) := flowing_sq hγ
  have hd : 0 < dim γ := by unfold dim; positivity
  have hW := MoT.Pf.S19_Scal.measurable_rootWalks hγ
  have hMd : ∀ᵐ c ∂Sfc.curveLaw γ, c ∈ MoT.Pf.S17_N17_2.Md := MoT.Pf.S17_N17_2.ae_md hk
  set z := y k with hz
  refine ⟨MoT.Pf.S20_N20_3.aemeas_through (hMd.mono fun c hc =>
    ⟨hc.1.1.1, hc.1.1.2, MoT.Pf.S17_N17_2.area_of_md hc⟩) z, ?_⟩
  -- the root walk of colour `i`
  set W : Contour → Curve := fun c => i.select (rootWalks (γ ^ 2) c).1 (rootWalks (γ ^ 2) c).2 with hWd
  have hWm : Measurable W := by
    simp only [hWd]
    cases i
    · exact hW.fst
    · exact hW.snd
  have h00 := walk_zero γ hγ i
  have e0 : ∀ᵐ c ∂Sfc.curveLaw γ, ∃ μ, IsContentMeasure (dim γ) (W c) μ := by
    filter_upwards [hrays 0, h00] with c h1 h2
    simp only [hWd, ← h2]
    exact h1 i
  have e1 := content_at_mark γ hγ hrays z i
  have hG := MoT.Pf.S18_N6.aemeasurable_walk γ hγ z i
  set G := hG.mk _ with hGd
  set H : Contour → ℝ := fun c => if G c = W c then 0 else
    (mass (dim γ) (G c, ((G c).merger (W c)).1)).toReal -
      (mass (dim γ) (W c, ((G c).merger (W c)).2)).toReal with hH
  have hHm : Measurable H := measurable_netDiff (dim γ) hG.measurable_mk hWm
  refine ⟨H, hHm, ?_⟩
  filter_upwards [hG.ae_eq_mk, h00, e0, e1] with c hc h0 h0c h1c
  have hcontent : ∀ (A : Curve) (a : ℝ), (∃ μ, IsContentMeasure (dim γ) A μ) →
      contentOf γ A (Icc 0 a) = mass (dim γ) (A, a) := fun A a h => mass_eq (Classical.epsilon_spec h) a
  unfold rayNet
  simp only [h0, hc, hH, ← hGd]
  rw [hc] at h1c
  rw [hcontent _ _ h1c, hcontent _ _ h0c]

end MoT.N23.Piece
