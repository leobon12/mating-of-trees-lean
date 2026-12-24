import MoT.Pf.S17_N17Wa
import IGBlueprint.Lib.N28_4FinPath
import IGBlueprint.Lib.N30_1RawClock
import IGBlueprint.Lib.N27_5PlainRead

/-!
# 18.N18.8, first part: the deterministic facts

A curve whose path is locally injective inside `(0, 1)`; the time measure of a curve parametrized by a measure; and the
real variable lemma behind the fixed times: if the weight `e^{γ u φ}` is put on the clock, the time which has the new time
`T` lies in a given null set only for a null set of `u`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Sfc
open scoped NNReal ENNReal Real Classical unitInterval

namespace MoT.Pf.S18_N8

open IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin

/-! ### Locally injective curves -/

/-- The path of the curve is injective near every interior point of `(0, 1)`. -/
def Loc (A : Curve) : Prop := ∀ a ∈ Ioo (0 : ℝ) 1, ∃ d : ℝ, 0 < d ∧ InjOn A.run (Icc (a - d) (a + d))

theorem loc_ofRaw (p : RawCurve) (h : ∀ t : I, (t : ℝ) ∈ Ioo (0 : ℝ) 1 → ∃ U ∈ 𝓝 t, InjOn p U) :
    Loc (Curve.ofRaw p) := by
  have hne : ∀ a b : I, a < b → ∃ x ∈ Icc a b, p x ≠ p a := by
    intro a b hab
    have hab' : (a : ℝ) < b := hab
    have hm : ((a : ℝ) + b) / 2 ∈ unitInterval :=
      ⟨by linarith [a.2.1, b.2.1], by linarith [a.2.2, b.2.2]⟩
    set m : I := ⟨((a : ℝ) + b) / 2, hm⟩ with hmdef
    have hma : a < m := show (a : ℝ) < (a + b) / 2 by linarith
    have hmb : m < b := show ((a : ℝ) + b) / 2 < b by linarith
    have hm0 : (m : ℝ) ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_lt a.2.1 hma, lt_of_lt_of_le (show (m : ℝ) < b from hmb) b.2.2⟩
    obtain ⟨U, hU, hinj⟩ := h m hm0
    have hV : U ∩ Ioo a b ∈ 𝓝 m := inter_mem hU (Ioo_mem_nhds hma hmb)
    have : (𝓝[≠] m).NeBot := by
      have h1 : (𝓝[>] m).NeBot := nhdsGT_neBot_of_exists_gt ⟨b, hmb⟩
      exact h1.mono (nhdsWithin_mono m fun x hx => ne_of_gt hx)
    obtain ⟨y, hy, hym⟩ : ∃ y, y ∈ U ∩ Ioo a b ∧ y ≠ m := by
      have h2 : ∀ᶠ y in 𝓝[≠] m, y ∈ U ∩ Ioo a b := mem_nhdsWithin_of_mem_nhds hV
      obtain ⟨y, hy, hy'⟩ := (h2.and self_mem_nhdsWithin).exists
      exact ⟨y, hy, hy'⟩
    by_cases hpm : p m = p a
    · refine ⟨y, ⟨hy.2.1.le, hy.2.2.le⟩, fun hpy => hym ?_⟩
      exact hinj hy.1 (mem_of_mem_nhds hU) (hpy.trans hpm.symm)
    · exact ⟨m, ⟨hma.le, hmb.le⟩, hpm⟩
  obtain ⟨E, hE, hE', hE0, hE1, hrun⟩ := Lib.N30_1RawClock.exists_raw_clock hne
  intro a ha
  set a' : I := ⟨a, ha.1.le, ha.2.le⟩ with ha'
  set t0 : I := E.symm a' with ht0
  have h00 : E.symm 0 = 0 := E.injective (by rw [E.apply_symm_apply, hE0])
  have h11 : E.symm 1 = 1 := E.injective (by rw [E.apply_symm_apply, hE1])
  have ht : (t0 : ℝ) ∈ Ioo (0 : ℝ) 1 := by
    have h1 : E.symm 0 < E.symm a' := hE' (show (0 : ℝ) < a from ha.1)
    have h2 : E.symm a' < E.symm 1 := hE' (show a < (1 : ℝ) from ha.2)
    rw [h00] at h1
    rw [h11] at h2
    exact ⟨h1, h2⟩
  obtain ⟨U, hU, hinj⟩ := h t0 ht
  have hU' : E.symm ⁻¹' U ∈ 𝓝 a' := E.symm.continuous.continuousAt.preimage_mem_nhds hU
  obtain ⟨e, he, hball⟩ := Metric.mem_nhds_iff.1 hU'
  refine ⟨min (e / 2) (min (a / 2) ((1 - a) / 2)),
    lt_min (by linarith) (lt_min (by linarith [ha.1]) (by linarith [ha.2])), fun x hx y hy hxy => ?_⟩
  set d := min (e / 2) (min (a / 2) ((1 - a) / 2)) with hd
  have hd1 : d ≤ e / 2 := min_le_left _ _
  have hd2 : d ≤ a / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hd3 : d ≤ (1 - a) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
  have key : ∀ z ∈ Icc (a - d) (a + d), ∃ z' : I, (z' : ℝ) = z ∧ E.symm z' ∈ U := by
    intro z hz
    have hz01 : z ∈ unitInterval := ⟨by linarith [hz.1, ha.1], by linarith [hz.2, ha.2]⟩
    refine ⟨⟨z, hz01⟩, rfl, hball ?_⟩
    show dist z a < e
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  obtain ⟨x', hx', hxU⟩ := key x hx
  obtain ⟨y', hy', hyU⟩ := key y hy
  have hr : ∀ z : I, (Curve.ofRaw p).run z = p (E.symm z) := fun z => by
    have := hrun (E.symm z)
    rwa [E.apply_symm_apply] at this
  rw [← hx', ← hy', hr, hr] at hxy
  have := E.symm.injective (hinj hxU hyU hxy)
  rw [← hx', ← hy', this]

/-- Local injectivity at interior points of the path, read from the real variable. -/
theorem nhds_of_run {f : I → Sph} {g : ℝ → Sph} (hfg : ∀ u : I, f u = g u) {t : I}
    (h : ∃ d : ℝ, 0 < d ∧ InjOn g (Icc ((t : ℝ) - d) (t + d))) : ∃ U ∈ 𝓝 t, InjOn f U := by
  obtain ⟨d, hd, hinj⟩ := h
  refine ⟨((↑) : I → ℝ) ⁻¹' Icc ((t : ℝ) - d) (t + d), ?_, fun x hx y hy hxy => ?_⟩
  · exact continuous_subtype_val.continuousAt.preimage_mem_nhds (Icc_mem_nhds (by linarith) (by linarith))
  · rw [hfg, hfg] at hxy
    exact Subtype.ext (hinj hx hy hxy)

theorem loc_map {A : Curve} (hA : Loc A) {f : Sph → Sph} (hf : Continuous f) (hfi : Function.Injective f) :
    Loc (A.map f) := by
  have hc : Continuous fun u : I => f (A.run u) :=
    hf.comp ((Lib.N1_2.continuousOn_run A).comp_continuous continuous_subtype_val fun u => u.2)
  have e : A.map f = Curve.ofRaw ⟨fun u => f (A.run u), hc⟩ := Lib.N17_2Chart.ofFun_eq fun _ => rfl
  rw [e]
  refine loc_ofRaw _ fun t ht => nhds_of_run (g := fun x => f (A.run x)) (fun _ => rfl) ?_
  obtain ⟨d, hd, hinj⟩ := hA t ht
  exact ⟨d, hd, fun x hx y hy hxy => hinj hx hy (hfi hxy)⟩

theorem loc_crv {x : ℝ → ℂ} {z : ℂ} (h : Ridge x z) (hx : ∀ s : ℝ, ∃ d : ℝ, 0 < d ∧ InjOn x (Icc (s - d) (s + d))) :
    Loc (crv x z) := by
  rw [crv_eq h]
  refine loc_ofRaw _ fun t ht => ?_
  set F : ℝ → ℝ := fun u => Real.log (u / (1 - u)) with hF
  have hsig : ∀ u ∈ Ioo (0 : ℝ) 1, pathX x z u = pt (x (F u)) := by
    intro u hu
    unfold pathX
    simp only [not_le.2 hu.1, hu.2, ↓reduceIte, hF]
  have hFinj : InjOn F (Ioo (0 : ℝ) 1) := by
    intro u hu v hv huv
    have h1 : 0 < u / (1 - u) := div_pos hu.1 (by linarith [hu.2])
    have h2 : 0 < v / (1 - v) := div_pos hv.1 (by linarith [hv.2])
    have h3 := Real.log_injOn_pos h1 h2 huv
    have h4 : (1 : ℝ) - u ≠ 0 := by have := hu.2; linarith
    have h5 : (1 : ℝ) - v ≠ 0 := by have := hv.2; linarith
    rw [div_eq_div_iff h4 h5] at h3
    linarith
  have hFc : ContinuousAt F t := by
    have h1 : (1 : ℝ) - t ≠ 0 := by have := ht.2; linarith
    have h2 : (t : ℝ) / (1 - t) ≠ 0 := div_ne_zero ht.1.ne' h1
    exact ((continuousAt_id.div (continuousAt_const.sub continuousAt_id) h1)).log h2
  obtain ⟨d, hd, hinj⟩ := hx (F t)
  have hmem : F ⁻¹' Icc (F t - d) (F t + d) ∩ Ioo (0 : ℝ) 1 ∈ 𝓝 (t : ℝ) :=
    inter_mem (hFc.preimage_mem_nhds (Icc_mem_nhds (by linarith) (by linarith))) (Ioo_mem_nhds ht.1 ht.2)
  refine ⟨((↑) : I → ℝ) ⁻¹' (F ⁻¹' Icc (F t - d) (F t + d) ∩ Ioo (0 : ℝ) 1),
    continuous_subtype_val.continuousAt.preimage_mem_nhds hmem, fun a ha b hb hab => ?_⟩
  change pathX x z a = pathX x z b at hab
  rw [hsig _ ha.2, hsig _ hb.2] at hab
  exact Subtype.ext (hFinj ha.2 hb.2 (hinj ha.1 hb.1 (OnePoint.coe_injective hab)))

theorem measurableSet_loc : MeasurableSet {A : Curve | Loc A} := by
  have e : {A : Curve | Loc A} = ⋂ n : ℕ, ⋃ m : ℕ, ⋂ p : ℚ, ⋂ q : ℚ,
      ⋂ _ : 1 / ((n : ℝ) + 3) ≤ p ∧ (q : ℝ) ≤ 1 - 1 / ((n : ℝ) + 3) ∧ p < q ∧ (q : ℝ) - p ≤ 1 / ((m : ℝ) + 1),
        {A : Curve | InjOn A.run (Icc (p : ℝ) q)} := by
    ext A
    simp only [mem_iInter, mem_iUnion, mem_ofPred_eq]
    constructor
    · intro hA n
      have h3 : (0 : ℝ) < 1 / ((n : ℝ) + 3) := by positivity
      -- a finite cover of the compact interval by the intervals of injectivity
      set K : Set ℝ := Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3)) with hK
      have hKsub : K ⊆ Ioo (0 : ℝ) 1 := fun a ha => ⟨lt_of_lt_of_le h3 ha.1, lt_of_le_of_lt ha.2 (by linarith)⟩
      choose d hd hinj using fun a : K => hA a (hKsub a.2)
      obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc : IsCompact K)
        (c := fun a : K => Ioo ((a : ℝ) - d a) (a + d a)) (fun _ => isOpen_Ioo)
        (fun a ha => mem_iUnion.2 ⟨⟨a, ha⟩, by
          have := hd ⟨a, ha⟩
          exact ⟨by simp only; linarith, by simp only; linarith⟩⟩)
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
      refine ⟨m, fun p q hpq => ?_⟩
      obtain ⟨hp, hq, hlt, hle⟩ := hpq
      have hpq' : (p : ℝ) < q := by exact_mod_cast hlt
      obtain ⟨a, ha⟩ := hleb p ⟨hp, le_trans hpq'.le hq⟩
      refine (hinj a).mono fun y hy => ?_
      have hy' : y ∈ Metric.ball (p : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
      exact Ioo_subset_Icc_self (ha hy')
    · intro hA a ha
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < min a (1 - a) from lt_min ha.1 (by linarith [ha.2]))
      have hn3 : 1 / ((n : ℝ) + 3) < min a (1 - a) :=
        lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by linarith)) hn
      have hn1 : 1 / ((n : ℝ) + 3) < a := lt_of_lt_of_le hn3 (min_le_left _ _)
      have hn2 : 1 / ((n : ℝ) + 3) < 1 - a := lt_of_lt_of_le hn3 (min_le_right _ _)
      obtain ⟨m, hm⟩ := hA n
      have hm0 : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      set r : ℝ := min (1 / ((m : ℝ) + 1) / 2) (min (a - 1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3) - a)) with hr
      have hr0 : 0 < r := lt_min (by linarith) (lt_min (by linarith) (by linarith))
      have hr1 : r ≤ 1 / ((m : ℝ) + 1) / 2 := min_le_left _ _
      have hr2 : r ≤ a - 1 / ((n : ℝ) + 3) := le_trans (min_le_right _ _) (min_le_left _ _)
      have hr3 : r ≤ 1 - 1 / ((n : ℝ) + 3) - a := le_trans (min_le_right _ _) (min_le_right _ _)
      obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show a - r < a - r / 2 by linarith)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show a + r / 2 < a + r by linarith)
      have hpq : p < q := by exact_mod_cast (show (p : ℝ) < q by linarith)
      have h := hm p q ⟨by linarith, by linarith, hpq, by linarith⟩
      exact ⟨r / 2, by linarith, h.mono (Icc_subset_Icc hp2.le hq1.le)⟩
  rw [e]
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m => MeasurableSet.iInter fun p =>
    MeasurableSet.iInter fun q => MeasurableSet.iInter fun h => ?_
  exact Lib.N27_5.measurableSet_injOn_run (by exact_mod_cast h.2.2.1)

/-! ### The time measure of a curve -/

/-- If `μ(a[s,t]) = t - s`, then `a` carries the Lebesgue measure of a time interval to `μ` on its image. -/
theorem map_time (μ : Measure ℂ) (a : Contour) (ha : Continuous a.η) (hμ : MeasureTime μ a) (u v : ℝ) (huv : u ≤ v) :
    (volume.restrict (Icc u v)).map a.η = μ.restrict (a.η '' Icc u v) := by
  have : IsFiniteMeasure (μ.restrict (a.η '' Icc u v)) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact lt_of_eq_of_lt (hμ u v huv) ENNReal.ofReal_lt_top⟩
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun w => ?_
  rw [integral_map ha.aemeasurable w.continuous.aestronglyMeasurable,
    S17_N17W.integral_interval μ a ha hμ w w.continuous u v huv, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le huv]

/-- A `μ`-null set is met only at a null set of times. -/
theorem time_null (μ : Measure ℂ) (a : Contour) (ha : Continuous a.η) (hμ : MeasureTime μ a) {S : Set ℂ}
    (hS : MeasurableSet S) (h0 : μ S = 0) : volume (a.η ⁻¹' S) = 0 := by
  have h : ∀ n : ℕ, volume (a.η ⁻¹' S ∩ Icc (-n : ℝ) n) = 0 := fun n => by
    have h1 := congrArg (fun m : Measure ℂ => m S)
      (map_time μ a ha hμ (-n) n (by have := n.cast_nonneg (α := ℝ); linarith))
    rw [Measure.map_apply ha.measurable hS, Measure.restrict_apply (ha.measurable hS)] at h1
    rw [h1]
    exact le_antisymm (le_trans (Measure.restrict_apply_le _ _) h0.le) (zero_le)
  have e : a.η ⁻¹' S = ⋃ n : ℕ, a.η ⁻¹' S ∩ Icc (-n : ℝ) n := by
    refine subset_antisymm (fun t ht => ?_) (iUnion_subset fun n => inter_subset_left)
    obtain ⟨n, hn⟩ := exists_nat_ge |t|
    exact mem_iUnion.2 ⟨n, ht, abs_le.1 hn⟩
  rw [e]
  exact measure_iUnion_null h

/-- The points which may be visited twice. -/
def twice (c : ℝ → ℂ) : Set ℂ := ⋃ (p : ℚ) (q : ℚ) (r : ℚ) (_ : p < q ∧ q < r), c '' Icc (p : ℝ) q ∩ c '' Icc (q : ℝ) r

theorem adj_null (μ : Measure ℂ) (a : Contour) (ha : Continuous a.η) (hμ : MeasureTime μ a) {u v w : ℝ} (h1 : u ≤ v)
    (h2 : v ≤ w) : μ (a.η '' Icc u v ∩ a.η '' Icc v w) = 0 := by
  have hun : a.η '' Icc u w = a.η '' Icc u v ∪ a.η '' Icc v w := by
    rw [← image_union, Icc_union_Icc_eq_Icc h1 h2]
  have hm := measure_union_add_inter (μ := μ) (a.η '' Icc u v) ((isCompact_Icc.image ha).measurableSet
    (s := a.η '' Icc v w))
  have e : ∀ s t : ℝ, s ≤ t → μ (a.η '' Icc s t) = ENNReal.ofReal (t - s) := fun s t hst => hμ s t hst
  rw [← hun, e _ _ (h1.trans h2), e _ _ h1, e _ _ h2,
    ← ENNReal.ofReal_add (by linarith) (by linarith), show v - u + (w - v) = w - u by ring] at hm
  exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 (hm.trans (add_zero _).symm)

/-- The points visited twice by a time change of a curve timed by `μ` are `μ`-null. -/
theorem twice_null (μ : Measure ℂ) (a : Contour) (ha : Continuous a.η) (hμ : MeasureTime μ a) (τ : ℝ ≃o ℝ) :
    μ (twice (retime a τ).η) = 0 := by
  refine measure_iUnion_null fun p => measure_iUnion_null fun q => measure_iUnion_null fun r =>
    measure_iUnion_null fun h => ?_
  have h1 : (p : ℝ) ≤ q := by exact_mod_cast h.1.le
  have h2 : (q : ℝ) ≤ r := by exact_mod_cast h.2.le
  have e : ∀ s t : ℝ, (retime a τ).η '' Icc s t = a.η '' Icc (τ s) (τ t) := fun s t => by
    show (a.η ∘ τ) '' Icc s t = _
    rw [image_comp, τ.image_Icc]
  rw [e, e]
  exact adj_null μ a ha hμ (τ.monotone h1) (τ.monotone h2)

theorem once_of_notMem {c : ℝ → ℂ} {s t : ℝ} (hst : c s = c t) (h : c s ∉ twice c) : s = t := by
  by_contra hne
  wlog hlt : s < t generalizing s t
  · exact this hst.symm (hst ▸ h) (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
  obtain ⟨p, hp⟩ := exists_rat_lt s
  obtain ⟨r, hr⟩ := exists_rat_gt t
  have h1 : p < q := by exact_mod_cast (hp.trans hq1)
  have h2 : q < r := by exact_mod_cast (hq2.trans hr)
  refine h (mem_iUnion.2 ⟨p, mem_iUnion.2 ⟨q, mem_iUnion.2 ⟨r, mem_iUnion.2 ⟨⟨h1, h2⟩, ?_, ?_⟩⟩⟩⟩)
  · exact mem_image_of_mem c ⟨hp.le, hq1.le⟩
  · exact hst ▸ mem_image_of_mem c ⟨hq2.le, hr.le⟩

/-! ### The weighted clock -/

/-- The times `v(u)` at which the clock with the weight `e^{γ u φ}` shows `T > 0` lie in a null set only for a null set of
`u`, as far as they are beyond a time `r` before which `φ` is not zero. -/
theorem null_shift_pos {γ M T r : ℝ} (hγ : 0 < γ) {φ : ℝ → ℝ} (hφ : Continuous φ) (h0 : ∀ x, 0 ≤ φ x)
    (hM : ∀ x, φ x ≤ M) {Z : Set ℝ} (hZ : volume Z = 0) (hr : 0 < r) (hm : 0 < ∫ x in (0 : ℝ)..r, φ x)
    (v : ℝ → ℝ) (hv : ∀ u ∈ Icc (0 : ℝ) 1, ∫ x in (0 : ℝ)..v u, Real.exp (γ * (u * φ x)) = T) :
    volume {u ∈ Icc (0 : ℝ) 1 | r < v u ∧ v u ∈ Z} = 0 := by
  set U : Set ℝ := {u ∈ Icc (0 : ℝ) 1 | r < v u} with hU
  have hM0 : 0 ≤ M := (h0 0).trans (hM 0)
  have hcont : ∀ u : ℝ, Continuous fun x => Real.exp (γ * (u * φ x)) := fun u =>
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.mul hφ))
  have hint : ∀ u a b : ℝ, IntervalIntegrable (fun x => Real.exp (γ * (u * φ x))) volume a b :=
    fun u a b => (hcont u).intervalIntegrable a b
  set C : ℝ := Real.exp (γ * M) / (γ * ∫ x in (0 : ℝ)..r, φ x) with hC
  have hC0 : 0 ≤ C := by have := mul_pos hγ hm; positivity
  have key : ∀ u₁ ∈ U, ∀ u₂ ∈ U, u₁ ≤ u₂ → u₂ - u₁ ≤ C * |v u₁ - v u₂| := by
    intro u₁ h₁ u₂ h₂ h12
    have hle : ∀ x, Real.exp (γ * (u₁ * φ x)) ≤ Real.exp (γ * (u₂ * φ x)) := fun x =>
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h12 (h0 x)) hγ.le)
    have hv2 : 0 ≤ v u₂ := (hr.trans h₂.2).le
    have hv21 : v u₂ ≤ v u₁ := by
      by_contra hlt
      rw [not_le] at hlt
      have h3 : ∫ x in (0 : ℝ)..v u₁, Real.exp (γ * (u₁ * φ x)) ≤ ∫ x in (0 : ℝ)..v u₁, Real.exp (γ * (u₂ * φ x)) :=
        intervalIntegral.integral_mono_on (hr.trans h₁.2).le (hint _ _ _) (hint _ _ _) fun x _ => hle x
      have h4 : 0 < ∫ x in v u₁..v u₂, Real.exp (γ * (u₂ * φ x)) :=
        intervalIntegral.intervalIntegral_pos_of_pos (hint _ _ _) (fun _ => Real.exp_pos _) hlt
      have h5 := intervalIntegral.integral_add_adjacent_intervals (hint u₂ 0 (v u₁)) (hint u₂ (v u₁) (v u₂))
      rw [hv u₁ h₁.1] at h3
      rw [hv u₂ h₂.1] at h5
      linarith
    have h1 : ∫ x in v u₂..v u₁, Real.exp (γ * (u₁ * φ x)) =
        ∫ x in (0 : ℝ)..v u₂, (Real.exp (γ * (u₂ * φ x)) - Real.exp (γ * (u₁ * φ x))) := by
      rw [intervalIntegral.integral_sub (hint _ _ _) (hint _ _ _), hv u₂ h₂.1]
      have h5 := intervalIntegral.integral_add_adjacent_intervals (hint u₁ 0 (v u₂)) (hint u₁ (v u₂) (v u₁))
      rw [hv u₁ h₁.1] at h5
      linarith
    have h2 : ∫ x in v u₂..v u₁, Real.exp (γ * (u₁ * φ x)) ≤ Real.exp (γ * M) * (v u₁ - v u₂) := by
      have h3 : ∫ x in v u₂..v u₁, Real.exp (γ * (u₁ * φ x)) ≤ ∫ _ in v u₂..v u₁, Real.exp (γ * M) := by
        refine intervalIntegral.integral_mono_on hv21 (hint _ _ _) intervalIntegrable_const fun x _ => ?_
        refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hγ.le)
        calc u₁ * φ x ≤ 1 * φ x := mul_le_mul_of_nonneg_right h₁.1.2 (h0 x)
          _ ≤ M := by rw [one_mul]; exact hM x
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h3
      exact h3
    have h3 : γ * (u₂ - u₁) * ∫ x in (0 : ℝ)..r, φ x ≤
        ∫ x in (0 : ℝ)..v u₂, (Real.exp (γ * (u₂ * φ x)) - Real.exp (γ * (u₁ * φ x))) := by
      have h4 : ∫ x in (0 : ℝ)..r, γ * (u₂ - u₁) * φ x ≤
          ∫ x in (0 : ℝ)..r, (Real.exp (γ * (u₂ * φ x)) - Real.exp (γ * (u₁ * φ x))) := by
        refine intervalIntegral.integral_mono_on hr.le ((hφ.intervalIntegrable _ _).const_mul _)
          ((hint _ _ _).sub (hint _ _ _)) fun x _ => ?_
        have ha : 0 ≤ γ * (u₁ * φ x) := mul_nonneg hγ.le (mul_nonneg h₁.1.1 (h0 x))
        have hb : γ * (u₁ * φ x) ≤ γ * (u₂ * φ x) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h12 (h0 x)) hγ.le
        have h5 := Real.add_one_le_exp (γ * (u₂ * φ x) - γ * (u₁ * φ x))
        have h6 : 1 ≤ Real.exp (γ * (u₁ * φ x)) := Real.one_le_exp ha
        have h7 : Real.exp (γ * (u₂ * φ x)) =
            Real.exp (γ * (u₁ * φ x)) * Real.exp (γ * (u₂ * φ x) - γ * (u₁ * φ x)) := by
          rw [← Real.exp_add]; congr 1; ring
        have h8 : γ * (u₂ - u₁) * φ x = γ * (u₂ * φ x) - γ * (u₁ * φ x) := by ring
        have h9 : 1 * (γ * (u₂ * φ x) - γ * (u₁ * φ x)) ≤
            Real.exp (γ * (u₁ * φ x)) * (Real.exp (γ * (u₂ * φ x) - γ * (u₁ * φ x)) - 1) :=
          mul_le_mul h6 (by linarith) (by linarith) (Real.exp_pos _).le
        rw [h8, h7]
        linarith
      rw [intervalIntegral.integral_const_mul] at h4
      refine h4.trans (intervalIntegral.integral_mono_interval le_rfl hr.le h₂.2.le ?_ ((hint _ _ _).sub (hint _ _ _)))
      exact Eventually.of_forall fun x => sub_nonneg.2 (hle x)
    have h4 : γ * (u₂ - u₁) * ∫ x in (0 : ℝ)..r, φ x ≤ Real.exp (γ * M) * (v u₁ - v u₂) := h3.trans (h1 ▸ h2)
    rw [abs_of_nonneg (by linarith), hC, div_mul_eq_mul_div, le_div_iff₀ (mul_pos hγ hm)]
    linarith [h4]
  have key' : ∀ u₁ ∈ U, ∀ u₂ ∈ U, |u₁ - u₂| ≤ C * |v u₁ - v u₂| := by
    intro u₁ h₁ u₂ h₂
    rcases le_total u₁ u₂ with h | h
    · rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      exact key u₁ h₁ u₂ h₂ h
    · rw [abs_of_nonneg (by linarith), abs_sub_comm (v u₁)]
      exact key u₂ h₂ u₁ h₁ h
  have hinj : InjOn v U := fun a ha b hb hab => by
    have := key' a ha b hb
    rw [hab, sub_self, abs_zero, mul_zero] at this
    exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
  set g : ℝ → ℝ := Function.invFunOn v U with hg
  have hlip : LipschitzOnWith C.toNNReal g (v '' U ∩ Z) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    have h1 := Function.invFunOn_pos (f := v) (s := U) (b := x) hx.1
    have h2 := Function.invFunOn_pos (f := v) (s := U) (b := y) hy.1
    have h3 := key' _ h1.1 _ h2.1
    rw [h1.2, h2.2] at h3
    rwa [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal C hC0]
  have hsub : {u ∈ Icc (0 : ℝ) 1 | r < v u ∧ v u ∈ Z} ⊆ g '' (v '' U ∩ Z) := by
    intro u hu
    have huU : u ∈ U := ⟨hu.1, hu.2.1⟩
    exact ⟨v u, ⟨mem_image_of_mem v huU, hu.2.2⟩, hinj.leftInvOn_invFunOn huU⟩
  refine measure_mono_null hsub ?_
  have h1 := hlip.hausdorffMeasure_image_le (zero_le_one' ℝ)
  rw [hausdorffMeasure_real] at h1
  rw [measure_mono_null (inter_subset_right (s := v '' U)) hZ, mul_zero] at h1
  exact le_antisymm h1 (zero_le)

/-- The same for both signs of `T`. -/
theorem null_shift {γ M T r : ℝ} (hγ : 0 < γ) {φ : ℝ → ℝ} (hφ : Continuous φ) (h0 : ∀ x, 0 ≤ φ x)
    (hM : ∀ x, φ x ≤ M) {Z : Set ℝ} (hZ : volume Z = 0) (hφr : 0 < φ r)
    (hr : if 0 < T then 0 < r else r < 0)
    (v : ℝ → ℝ) (hv : ∀ u ∈ Icc (0 : ℝ) 1, ∫ x in (0 : ℝ)..v u, Real.exp (γ * (u * φ x)) = T) :
    volume {u ∈ Icc (0 : ℝ) 1 | (if 0 < T then r < v u else v u < r) ∧ v u ∈ Z} = 0 := by
  have hpos : ∀ (ψ : ℝ → ℝ), Continuous ψ → (∀ x, 0 ≤ ψ x) → ∀ s : ℝ, 0 < s → 0 < ψ s → 0 < ∫ x in (0 : ℝ)..s, ψ x :=
    fun ψ hψ hψ0 s hs hψs => intervalIntegral.integral_pos hs hψ.continuousOn (fun x _ => hψ0 x)
      ⟨s, right_mem_Icc.2 hs.le, hψs⟩
  by_cases h : 0 < T
  · simp only [ite_eq_left h] at hr ⊢
    exact null_shift_pos hγ hφ h0 hM hZ hr (hpos φ hφ h0 r hr hφr) v hv
  · simp only [ite_eq_right h] at hr ⊢
    have hZ' : volume (-Z) = 0 := by rw [Measure.measure_neg]; exact hZ
    have hψ : Continuous fun x => φ (-x) := hφ.comp continuous_neg
    have h1 := null_shift_pos (γ := γ) (M := M) (r := -r) (T := -T) hγ hψ (fun x => h0 _) (fun x => hM _) hZ'
      (by linarith) (hpos _ hψ (fun x => h0 _) (-r) (by linarith) (by rwa [neg_neg])) (fun u => -v u)
      (fun u hu => by
        have h2 := intervalIntegral.integral_comp_neg (a := 0) (b := -v u) fun x => Real.exp (γ * (u * φ x))
        rw [neg_neg, neg_zero] at h2
        rw [h2, intervalIntegral.integral_symm, hv u hu])
    refine measure_mono_null (fun u hu => ?_) h1
    exact ⟨hu.1, neg_lt_neg hu.2.1, by rw [Set.mem_neg, neg_neg]; exact hu.2.2⟩

end MoT.Pf.S18_N8
