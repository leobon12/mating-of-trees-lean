import IGBlueprint.Lib.N76_1FinRefl
import MoT.Sk24tDef
import MoT.S09B1A

/-!
# 24.N15a, part A: drawing a variable again from one of its functions; the time of the maximum of a path

* `redraw`: `L y` is a function of `y`; with one uniform variable one can draw `y` again from `L y`. This is how the free field is rebuilt from the outer
  data, the lateral field and a new radial path.
* `argF`: the time of the maximum as a Borel function of the path.
* `newB`: the Brownian path with a given maximum, from 24.N14 (b).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical unitInterval

namespace MoT.S24N15A

open MoT.Anc MoT.For MoT.Sk24t

/-- **Drawing again.** The conditional law of `y` given `L y`, realized by a uniform variable. -/
theorem redraw {Y Z : Type*} [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] [MeasurableSpace Z] {R : Measure Y} [IsProbabilityMeasure R]
    {L : Y → Z} (hL : AEMeasurable L R) :
    ∃ f : Z × I → Y, Measurable f ∧ ((R.map L).prod (volume : Measure I)).map (fun q => (q.1, f q)) = R.map fun y => (L y, y) := by
  obtain ⟨f, hf, hfκ⟩ := Kernel.exists_measurable_map_eq_unitInterval (condDistrib id L R)
  have hf' : Measurable fun q : Z × I => f q.1 q.2 := hf
  have hΦ : Measurable fun q : Z × I => (q.1, f q.1 q.2) := measurable_fst.prodMk hf'
  refine ⟨fun q => f q.1 q.2, hf', ?_⟩
  have h1 := compProd_map_condDistrib (μ := R) hL aemeasurable_id
  refine Eq.trans (Measure.ext fun s hs => ?_) h1
  rw [Measure.map_apply hΦ hs, Measure.prod_apply (hΦ hs), Measure.compProd_apply hs]
  refine lintegral_congr fun z => ?_
  have hz : Measurable (f z) := hf'.comp measurable_prodMk_left
  rw [← hfκ z, Measure.map_apply hz (measurable_prodMk_left hs)]
  rfl

/-! ## The time of the maximum -/

/-- The maximum over `[0,q]` is smaller than the maximum. -/
def before (q : ℚ≥0) : Set HalfPath := {w | ∃ (r : ℚ≥0) (n : ℕ), ∀ s : ℚ≥0, s ≤ q → w (s : ℝ≥0) + ((n : ℝ) + 1)⁻¹ ≤ w (r : ℝ≥0)}

theorem measurable_before (q : ℚ≥0) : MeasurableSet (before q) := by
  have e : before q = ⋃ (r : ℚ≥0) (n : ℕ), ⋂ (s : ℚ≥0) (_ : s ≤ q), {w : HalfPath | w (s : ℝ≥0) + ((n : ℝ) + 1)⁻¹ ≤ w (r : ℝ≥0)} := by
    ext w; simp [before]
  rw [e]
  exact .iUnion fun r => .iUnion fun n => .iInter fun s => .iInter fun _ =>
    measurableSet_le ((ContinuousMap.measurable_eval _).add_const _) (ContinuousMap.measurable_eval _)

/-- The time of the maximum. -/
def argF (w : HalfPath) : ℝ := (⨆ q : ℚ≥0, (before q).indicator (fun _ => ((q : ℝ≥0) : ℝ≥0∞)) w).toReal

theorem measurable_argF : Measurable argF :=
  (Measurable.iSup fun q => measurable_const.indicator (measurable_before q)).ennreal_toReal

theorem dense_cast : DenseRange ((↑) : ℚ≥0 → ℝ≥0) := by
  refine dense_iff_inter_open.2 fun U hU ⟨x, hx⟩ => ?_
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hU x hx
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show (x : ℝ) < x + ε by linarith)
  have h0 : (0 : ℚ) ≤ q := by exact_mod_cast x.2.trans h1.le
  lift q to ℚ≥0 using h0
  have e : ((q : ℝ≥0) : ℝ) = ((q : ℚ) : ℝ) := rfl
  rw [← e] at h1 h2
  refine ⟨(q : ℝ≥0), hb ?_, mem_range_self _⟩
  rw [Metric.mem_ball, NNReal.dist_eq, abs_of_pos (by linarith)]
  linarith

theorem argF_eq {w : HalfPath} {L : ℝ≥0} (hL : 0 < L) (h : ∀ t, t ≠ L → w t < w L) : argF w = L := by
  have h1 (q : ℚ≥0) (hq : (q : ℝ≥0) < L) : w ∈ before q := by
    obtain ⟨t, ht, hm⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := q)).exists_isMaxOn ⟨0, le_rfl, zero_le⟩ w.continuous.continuousOn
    have h2 : w t < w L := h t (ht.2.trans_lt hq).ne
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 h2)
    have h3 : IsOpen {r : ℝ≥0 | w t + ((n : ℝ) + 1)⁻¹ < w r} := isOpen_lt continuous_const w.continuous
    obtain ⟨r, hr⟩ := dense_cast.exists_mem_open h3 ⟨L, by
      show w t + ((n : ℝ) + 1)⁻¹ < w L
      rw [one_div] at hn; linarith⟩
    refine ⟨r, n, fun s hs => ?_⟩
    have h4 : w (s : ℝ≥0) ≤ w t := hm ⟨zero_le, by exact_mod_cast hs⟩
    exact (add_le_add_left h4 _).trans (le_of_lt hr)
  have h2 (q : ℚ≥0) (hq : L ≤ (q : ℝ≥0)) : w ∉ before q := by
    rintro ⟨r, n, hr⟩
    have hle : ∀ t, w t ≤ w L := fun t => by
      by_cases e : t = L
      · rw [e]
      · exact (h t e).le
    have hn : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    have h3 : IsOpen ({t : ℝ≥0 | w L - ((n : ℝ) + 1)⁻¹ < w t} ∩ Iio L) := (isOpen_lt continuous_const w.continuous).inter isOpen_Iio
    have h4 : ({t : ℝ≥0 | w L - ((n : ℝ) + 1)⁻¹ < w t} ∩ Iio L).Nonempty := by
      have h5 : {t : ℝ≥0 | w L - ((n : ℝ) + 1)⁻¹ < w t} ∈ 𝓝 L := (isOpen_lt continuous_const w.continuous).mem_nhds (by
        show w L - _ < w L; linarith)
      have : (𝓝[<] L).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hL⟩
      exact ((mem_nhdsWithin_of_mem_nhds h5 : _ ∈ 𝓝[<] L) |> fun a => (inter_mem a self_mem_nhdsWithin : _ ∈ 𝓝[<] L)) |> nonempty_of_mem
    obtain ⟨s, hs, hs'⟩ := dense_cast.exists_mem_open h3 h4
    have h6 := hr s (by exact_mod_cast (le_of_lt hs').trans hq)
    have h7 := hle r
    have h8 : w L - ((n : ℝ) + 1)⁻¹ < w (s : ℝ≥0) := hs
    linarith
  have e : (⨆ q : ℚ≥0, (before q).indicator (fun _ => ((q : ℝ≥0) : ℝ≥0∞)) w) = (L : ℝ≥0∞) := by
    refine le_antisymm (iSup_le fun q => ?_) (le_of_forall_lt fun a ha => ?_)
    · by_cases hq : (q : ℝ≥0) < L
      · rw [indicator_of_mem (h1 q hq)]; exact_mod_cast hq.le
      · rw [indicator_of_notMem (h2 q (not_lt.1 hq))]; exact zero_le
    · lift a to ℝ≥0 using ha.ne_top
      have ha' : a < L := by exact_mod_cast ha
      obtain ⟨q, hq⟩ := dense_cast.exists_mem_open (isOpen_Ioo (a := a) (b := L)) (nonempty_Ioo.2 ha')
      refine lt_of_lt_of_le ?_ (le_iSup _ q)
      rw [indicator_of_mem (h1 q hq.2)]
      exact_mod_cast hq.1
  unfold argF
  rw [e]; rfl

/-! ## The path with a given maximum -/

/-- `w ↦ √2 w - d τ`. -/
def lin (d : ℝ) (w : HalfPath) : HalfPath := ⟨fun τ => √2 * w τ - d * τ, by fun_prop⟩

/-- `p ↦ (p + d τ)/√2`. -/
def unlin (d : ℝ) (p : HalfPath) : HalfPath := ⟨fun τ => (√2)⁻¹ * (p τ + d * τ), by fun_prop⟩

theorem lin_unlin (d : ℝ) (p : HalfPath) : lin d (unlin d p) = p := by
  ext τ
  show √2 * ((√2)⁻¹ * (p τ + d * τ)) - d * τ = p τ
  rw [mul_inv_cancel_left₀ (Real.sqrt_ne_zero'.2 two_pos)]; ring

theorem unlin_lin (d : ℝ) (p : HalfPath) : unlin d (lin d p) = p := by
  ext τ
  show (√2)⁻¹ * (√2 * p τ - d * τ + d * τ) = p τ
  rw [sub_add_cancel, inv_mul_cancel_left₀ (Real.sqrt_ne_zero'.2 two_pos)]

theorem measurable_path {f : HalfPath → HalfPath} (h : ∀ τ, Measurable fun w => f w τ) : Measurable f :=
  ContinuousMap.measurable_iff_eval.2 h

theorem measurable_lin (d : ℝ) : Measurable (lin d) :=
  measurable_path fun τ => ((ContinuousMap.measurable_eval τ).const_mul _).sub_const _

theorem measurable_unlin (d : ℝ) : Measurable (unlin d) :=
  measurable_path fun τ => ((ContinuousMap.measurable_eval τ).add_const _).const_mul _

/-- What a pair `(M, b)` must satisfy: `p` has its maximum `M` at the time `maxTime`. -/
structure GoodMax (d : ℝ) (p : HalfPath) (M : ℝ) (b : TwoSided) : Prop where
  path : ∀ τ : ℝ≥0, p τ = M + hat 2 d b (maxTime d b M - τ)
  pos : 0 < maxTime d b M
  arg : argF p = maxTime d b M
  cont : Continuous (hat 2 d b)

/-- The two paths about the maximum are zero at zero, then positive; the one in front of the maximum tends to infinity. -/
theorem ae_sides {d : ℝ} (hd : 0 < d) : ∀ᵐ b ∂twoSided, Continuous (hat 2 d b) ∧ hat 2 d b 0 = 0 ∧ (∀ x, x ≠ 0 → hat 2 d b x < 0) ∧
    Tendsto (hat 2 d b) atTop atBot := by
  have h1 := S04L2.ae_condPosLaw two_pos hd.le
  rw [← S04B1.map_rPath] at h1
  have h2 := ae_of_ae_map (S04B1.measurable_rPath 2 d).aemeasurable h1
  have h3 := S04B1.ae_tendsto_condPos (S09B1.lastPassage two_pos hd.le) two_pos
  have q2 : ∀ {p : (Fin 3 → HalfPath) → Prop}, (∀ᵐ b ∂Measure.pi fun _ => wiener, p b) → ∀ᵐ b ∂twoSided, p b.2.1 := fun h =>
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae h)
  have q3 : ∀ {p : (Fin 3 → HalfPath) → Prop}, (∀ᵐ b ∂Measure.pi fun _ => wiener, p b) → ∀ᵐ b ∂twoSided, p b.2.2 := fun h =>
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae h)
  filter_upwards [q2 h2, q3 h2, q3 h3] with b a a' t
  have a0 : condPos 2 d b.2.1 0 = 0 := a.1
  have a0' : condPos 2 d b.2.2 0 = 0 := a'.1
  refine ⟨?_, ?_, fun x hx => ?_, ?_⟩
  · unfold hat
    refine Continuous.if_le ((continuous_condPos 2 d b.2.2).comp (by fun_prop)).neg
      ((continuous_condPos 2 d b.2.1).comp (by fun_prop)).neg continuous_const continuous_id fun x hx => ?_
    rw [← hx]; simp [a0, a0']
  · simp [hat, a0']
  · unfold hat
    split_ifs with h
    · exact neg_neg_of_pos (a'.2 _ (Real.toNNReal_pos.2 (lt_of_le_of_ne h hx.symm)))
    · exact neg_neg_of_pos (a.2 _ (Real.toNNReal_pos.2 (by linarith [not_le.1 h])))
  · refine (tendsto_neg_atTop_atBot.comp (t.comp tendsto_real_toNNReal_atTop)).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with x hx
    simp [hat, hx]

/-- For every `M > 0` the last zero is attained, and the path read back from the maximum has its maximum there only. -/
theorem goodMax {d M : ℝ} {b : TwoSided} (hM : 0 < M) (h : Continuous (hat 2 d b) ∧ hat 2 d b 0 = 0 ∧ (∀ x, x ≠ 0 → hat 2 d b x < 0) ∧
    Tendsto (hat 2 d b) atTop atBot) : Continuous (pathMax d M b) ∧ GoodMax d (pathMaxC d (M, b)) M b := by
  obtain ⟨hc, h0, hn, ht⟩ := h
  obtain ⟨s, hs0, hs⟩ := ((eventually_ge_atTop (0 : ℝ)).and (ht.eventually_lt_atBot (-M))).exists
  obtain ⟨x, hx, ex⟩ := intermediate_value_Icc' hs0 hc.continuousOn (show -M ∈ Icc (hat 2 d b s) (hat 2 d b 0) from ⟨hs.le, by rw [h0]; linarith⟩)
  have hx0 : 0 < x := lt_of_le_of_ne hx.1 fun e => by rw [← e, h0] at ex; linarith
  obtain ⟨T, hT⟩ := eventually_atTop.1 (ht.eventually_lt_atBot (-M))
  have hb : BddAbove {x | M + hat 2 d b x = 0} := ⟨T, fun y hy => by
    by_contra hc'
    have h1 := hT y (not_le.1 hc').le
    have h2 : M + hat 2 d b y = 0 := hy
    linarith⟩
  have hL : 0 < maxTime d b M := hx0.trans_le (le_csSup hb (show M + hat 2 d b x = 0 by rw [ex]; ring))
  have hcp : Continuous (pathMax d M b) := continuous_const.add (hc.comp (continuous_const.sub NNReal.continuous_coe))
  have hp : ∀ τ : ℝ≥0, pathMaxC d (M, b) τ = M + hat 2 d b (maxTime d b M - τ) := fun τ => S04L2.toC_apply hcp τ
  refine ⟨hcp, hp, hL, ?_, hc⟩
  have e : ((maxTime d b M).toNNReal : ℝ) = maxTime d b M := Real.coe_toNNReal _ hL.le
  refine (argF_eq (Real.toNNReal_pos.2 hL) fun t htn => ?_).trans e
  rw [hp, hp, e, sub_self, h0]
  have := hn (maxTime d b M - t) fun h1 => htn (NNReal.coe_injective (by rw [e]; linarith))
  linarith

/-- 24.N14 (b) in the form in which it is used: a Borel function of `(M, b)` with values in the paths. -/
theorem exists_path {d : ℝ} (hd : 0 < d)
    (hlaw : HasLawOn ((expLaw d).prod twoSided) (pathMaxC d) (wiener.map fun w => Lev.toC fun τ => √2 * w τ - d * τ)) :
    IsProbabilityMeasure (expLaw d) ∧ ∃ p : ℝ × TwoSided → HalfPath, Measurable p ∧
      ((expLaw d).prod twoSided).map (fun q => unlin d (p q)) = wiener ∧ ∀ᵐ q ∂(expLaw d).prod twoSided, GoodMax d (p q) q.1 q.2 := by
  have hsf : SFinite (expLaw d) := by unfold expLaw; infer_instance
  have hl : (fun w : HalfPath => Lev.toC fun τ : ℝ≥0 => √2 * w τ - d * τ) = lin d := by
    funext w
    exact dite_eq_left (lin d w).continuous
  rw [hl] at hlaw
  obtain ⟨hm, he⟩ := hlaw
  have hp : IsProbabilityMeasure (expLaw d) := by
    have h1 : ((expLaw d).prod twoSided).map (pathMaxC d) univ = 1 := by
      rw [he, Measure.map_apply (measurable_lin d) MeasurableSet.univ, preimage_univ, measure_univ]
    rw [Measure.map_apply_of_aemeasurable hm MeasurableSet.univ, preimage_univ, ← univ_prod_univ, Measure.prod_prod,
      measure_univ (μ := twoSided), mul_one] at h1
    exact ⟨h1⟩
  refine ⟨hp, hm.mk _, hm.measurable_mk, ?_, ?_⟩
  · have h1 := Measure.map_map (μ := (expLaw d).prod twoSided) (measurable_unlin d) hm.measurable_mk
    have h2 := Measure.map_map (μ := wiener) (measurable_unlin d) (measurable_lin d)
    refine h1.symm.trans ?_
    rw [Measure.map_congr hm.ae_eq_mk.symm, he, h2, show unlin d ∘ lin d = id from funext (unlin_lin d), Measure.map_id]
  · have hpos : ∀ᵐ m ∂expLaw d, 0 < m := (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [hm.ae_eq_mk, Measure.quasiMeasurePreserving_fst.ae hpos, Measure.quasiMeasurePreserving_snd.ae (ae_sides hd)] with q h1 h2 h3
    rw [← h1]
    exact (goodMax h2 h3).2

end MoT.S24N15A
