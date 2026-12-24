import MoT.Pf.S17_N17_5c
import MoT.Anc_3_text2
import MoT.Anc4Def

/-!
# N17.5, part 4: the two-sided path `c + β_x + d x` seen from its first zero

Moving the origin along the path keeps Lebesgue levels times Wiener measure. So the law of (first
zero, path seen from
it) is invariant under translation of the first component, and the two facts on the levels with
first zero in `(0,1]`
give the law.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.Pf.S17_N17_5d

open MoT.Pf.S17_N17_5a MoT.Pf.S17_N17_5b MoT.Pf.S17_N17_5c MoT.Lev MoT.Anc

variable {d : ℝ}

theorem measurable_beta_at (x : ℝ) : Measurable fun q => S17_N17_5a.beta q x :=
  measurable_beta.comp (measurable_id.prodMk measurable_const)

/-- `c + β_x + d x`. -/
def W (d : ℝ) (p : ℝ × (HalfPath × HalfPath)) (x : ℝ) : ℝ := S17_N17_5a.beta p.2 x + d * x + p.1

/-- The first zero. -/
def S (d : ℝ) (p : ℝ × (HalfPath × HalfPath)) : ℝ := sInf {x | W d p x = 0}

def μ : Measure (ℝ × (HalfPath × HalfPath)) := volume.prod two

instance : SFinite μ := by unfold μ; infer_instance

theorem continuous_W (d : ℝ) (p : ℝ × (HalfPath × HalfPath)) : Continuous (W d p) :=
  ((continuous_beta p.2).add (continuous_const.mul continuous_id)).add continuous_const

theorem measurable_W (d x : ℝ) : Measurable fun p => W d p x :=
  (((measurable_beta_at x).comp measurable_snd).add_const _).add measurable_fst

/-- The paths for which the drift wins at both ends. -/
def Gd (d : ℝ) (q : HalfPath × HalfPath) : Prop :=
  Up d q.1 ∧ q.2 0 = 0 ∧ Tendsto (fun t : ℝ≥0 => q.2 t - d * t) atTop atBot

def Dn (d : ℝ) (w : HalfPath) : Prop :=
  w 0 = 0 ∧ Tendsto (fun t : ℝ≥0 => w t - d * t) atTop atBot

theorem ae_dn (hd : 0 < d) : ∀ᵐ w ∂wiener, Dn d w := by
  filter_upwards [ae_good_half] with w h
  refine ⟨h.1, ?_⟩
  have h' : Tendsto (fun t : ℝ≥0 => (t : ℝ)⁻¹ * -w t) atTop (𝓝 0) := by
    simpa using h.2.neg
  refine tendsto_neg_atTop_iff.1 ((tendsto_drift hd 0 h').congr fun t => ?_)
  ring

theorem ae_gd (hd : 0 < d) : ∀ᵐ q ∂two, Gd d q := by
  have h1 : ∀ᵐ q ∂two, Up d q.1 := mp_fst.quasiMeasurePreserving.ae (ae_up hd)
  have h2 : ∀ᵐ q ∂two, Dn d q.2 := mp_snd.quasiMeasurePreserving.ae (ae_dn hd)
  filter_upwards [h1, h2] with q h h' using ⟨h, h'.1, h'.2⟩

theorem W_nonneg_time {p : ℝ × (HalfPath × HalfPath)} (h : p.2.2 0 = 0) (t : ℝ≥0) :
    W d p t = driftP d p.2.1 t + p.1 := by
  have h0 : (-(t : ℝ)).toNNReal = 0 := Real.toNNReal_of_nonpos (neg_nonpos.2 t.2)
  simp [W, S17_N17_5a.beta, driftP, h, h0]

theorem W_neg_time {p : ℝ × (HalfPath × HalfPath)} (h : p.2.1 0 = 0) (t : ℝ≥0) :
    W d p (-t) = p.2.2 t - d * t + p.1 := by
  have h0 : (-(t : ℝ)).toNNReal = 0 := Real.toNNReal_of_nonpos (neg_nonpos.2 t.2)
  simp [W, S17_N17_5a.beta, h, h0]
  ring

theorem W_atTop {p : ℝ × (HalfPath × HalfPath)} (h : Gd d p.2) : Tendsto (W d p) atTop atTop := by
  have h1 : Tendsto (fun x : ℝ => driftP d p.2.1 x.toNNReal + p.1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (h.1.2.comp tendsto_real_toNNReal_atTop)
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  have := W_nonneg_time (d := d) h.2.1 x.toNNReal
  rw [Real.coe_toNNReal x hx] at this
  exact this.symm

theorem W_atBot {p : ℝ × (HalfPath × HalfPath)} (h : Gd d p.2) : Tendsto (W d p) atBot atBot := by
  have h1 : Tendsto (fun x : ℝ => p.2.2 (-x).toNNReal - d * (-x).toNNReal + p.1) atBot atBot :=
    tendsto_atBot_add_const_right _ _
      (h.2.2.comp (tendsto_real_toNNReal_atTop.comp tendsto_neg_atBot_atTop))
  refine h1.congr' ?_
  filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
  have := W_neg_time (d := d) h.1.1 (-x).toNNReal
  rw [Real.coe_toNNReal _ (neg_nonneg.2 hx), neg_neg] at this
  rw [Real.coe_toNNReal _ (neg_nonneg.2 hx)]
  exact this.symm

/-- The first zero exists and is a zero, and the path is negative before it. -/
theorem S_spec {p : ℝ × (HalfPath × HalfPath)} (h : Gd d p.2) :
    {x | W d p x = 0}.Nonempty ∧ BddBelow {x | W d p x = 0} ∧ W d p (S d p) = 0 ∧
      ∀ x, x < S d p → W d p x < 0 := by
  have hc := continuous_W d p
  have hzero : ∀ a b, a ≤ b → W d p a ≤ 0 → 0 ≤ W d p b → ∃ x ∈ Icc a b, W d p x = 0 :=
    fun a b hab ha hb => intermediate_value_Icc hab hc.continuousOn ⟨ha, hb⟩
  obtain ⟨L, hL⟩ := eventually_atBot.1 ((W_atBot h).eventually_lt_atBot 0)
  obtain ⟨R, hR⟩ := eventually_atTop.1 ((W_atTop h).eventually_gt_atTop 0)
  have hne : {x | W d p x = 0}.Nonempty := by
    obtain ⟨x, _, hx⟩ := hzero (min L R) (max L R) min_le_max (hL _ (min_le_left _ _)).le
      (hR _ (le_max_right _ _)).le
    exact ⟨x, hx⟩
  have hbdd : BddBelow {x | W d p x = 0} :=
    ⟨L, fun x hx => le_of_not_gt fun h' => (hL x h'.le).ne hx⟩
  have hmem : W d p (S d p) = 0 := (isClosed_eq hc continuous_const).csInf_mem hne hbdd
  refine ⟨hne, hbdd, hmem, fun x hx => ?_⟩
  by_contra hle
  push Not at hle
  have h1 := hL (min L x) (min_le_left _ _)
  obtain ⟨y, hy, hy0⟩ := hzero (min L x) x (min_le_right _ _) h1.le hle
  exact absurd (csInf_le hbdd hy0) (not_le.2 (hy.2.trans_lt hx))

theorem S_le_iff {p : ℝ × (HalfPath × HalfPath)} (h : Gd d p.2) (s : ℝ) :
    S d p ≤ s ↔ ∀ n : ℕ, ∃ r : ℚ, (r : ℝ) ≤ s ∧ -(1 / ((n : ℝ) + 1)) < W d p r := by
  obtain ⟨hne, hbdd, hmem, hneg⟩ := S_spec h
  have hc := continuous_W d p
  constructor
  · intro hs n
    have hn : (0 : ℝ) < 1 / (n + 1) := by positivity
    have hU : IsOpen {x | -(1 / ((n : ℝ) + 1)) < W d p x} := isOpen_lt continuous_const hc
    have hSU : S d p ∈ {x | -(1 / ((n : ℝ) + 1)) < W d p x} := by
      rw [mem_ofPred_eq, hmem]
      linarith
    obtain ⟨l, hl, hsub⟩ := exists_Ioc_subset_of_mem_nhds (hU.mem_nhds hSU) (exists_lt _)
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hl
    exact ⟨r, hr2.le.trans hs, hsub ⟨hr1, hr2.le⟩⟩
  · intro H
    obtain ⟨L, hL⟩ := eventually_atBot.1 ((W_atBot h).eventually_lt_atBot (-1))
    have hL' (r : ℝ) (n : ℕ) (hr : -(1 / ((n : ℝ) + 1)) < W d p r) : L ≤ r := by
      refine le_of_not_gt fun h' => ?_
      have h1 := hL r h'.le
      have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        simp
      linarith
    obtain ⟨r0, hr0, hw0⟩ := H 0
    obtain ⟨m, hm, hmax⟩ := (isCompact_Icc (a := L) (b := s)).exists_isMaxOn
      ⟨r0, hL' _ _ hw0, hr0⟩ hc.continuousOn
    have h0 : 0 ≤ W d p m := by
      by_contra hlt
      push Not at hlt
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (neg_pos.2 hlt)
      obtain ⟨r, hr, hw⟩ := H n
      have := isMaxOn_iff.1 hmax r ⟨hL' _ _ hw, hr⟩
      linarith
    refine le_trans (le_of_not_gt fun h' => ?_) hm.2
    exact absurd (hneg m h') (not_lt.2 h0)

/-- A measurable set of good paths of full measure. -/
theorem exists_E2 (hd : 0 < d) :
    ∃ E : Set (HalfPath × HalfPath), MeasurableSet E ∧ (∀ q ∈ E, Gd d q) ∧ ∀ᵐ q ∂two, q ∈ E := by
  have h0 : two {q | ¬ Gd d q} = 0 := ae_iff.1 (ae_gd hd)
  obtain ⟨t, hsub, hm, ht⟩ := exists_measurable_superset_of_null h0
  refine ⟨tᶜ, hm.compl, fun q hq => ?_, ?_⟩
  · by_contra h
    exact hq (hsub h)
  · rw [ae_iff]
    refine measure_mono_null (fun q hq => ?_) ht
    exact of_not_not hq

def E2 (hd : 0 < d) : Set (HalfPath × HalfPath) := (exists_E2 hd).choose

theorem E2_spec (hd : 0 < d) :
    MeasurableSet (E2 hd) ∧ (∀ q ∈ E2 hd, Gd d q) ∧ ∀ᵐ q ∂two, q ∈ E2 hd :=
  (exists_E2 hd).choose_spec

/-- The first zero, made measurable. -/
def Sm (hd : 0 < d) (p : ℝ × (HalfPath × HalfPath)) : ℝ :=
  (Prod.snd ⁻¹' E2 hd : Set (ℝ × (HalfPath × HalfPath))).indicator (S d) p

theorem measurable_Sm (hd : 0 < d) : Measurable (Sm hd) := by
  refine measurable_of_Iic fun s => ?_
  set F : Set (ℝ × (HalfPath × HalfPath)) := Prod.snd ⁻¹' E2 hd with hF
  have hFm : MeasurableSet F := (E2_spec hd).1.preimage measurable_snd
  have h : Sm hd ⁻¹' Iic s = (F ∩ ⋂ n : ℕ, ⋃ r : ℚ, ⋃ _ : (r : ℝ) ≤ s,
      {p | -(1 / ((n : ℝ) + 1)) < W d p r}) ∪ (Fᶜ ∩ {_p | (0 : ℝ) ≤ s}) := by
    ext p
    by_cases hp : p ∈ F
    · have hG : Gd d p.2 := (E2_spec hd).2.1 _ hp
      simp only [mem_preimage, Sm, ← hF, indicator_of_mem hp, mem_Iic, S_le_iff hG, mem_union,
        mem_inter_iff, hp, true_and, mem_iInter, mem_iUnion, mem_ofPred_eq, exists_prop,
        mem_compl_iff, not_true, false_and, or_false]
    · simp only [mem_preimage, Sm, ← hF, indicator_of_notMem hp, mem_Iic, mem_union,
        mem_inter_iff, hp, false_and, false_or, mem_compl_iff, not_false_eq_true, true_and,
        mem_ofPred_eq]
  rw [h]
  refine (hFm.inter (.iInter fun n => .iUnion fun r => .iUnion fun _ => ?_)).union
    (hFm.compl.inter (MeasurableSet.const _))
  exact measurableSet_lt measurable_const (measurable_W d r)

/-- The path seen from the first zero. -/
def Y (hd : 0 < d) (p : ℝ × (HalfPath × HalfPath)) : C(ℝ, ℝ) :=
  ⟨fun x => W d p (Sm hd p + x), (continuous_W d p).comp (continuous_const.add continuous_id)⟩

theorem measurable_Y (hd : 0 < d) : Measurable (Y hd) := by
  refine ContinuousMap.measurable_iff_eval.2 fun x => ?_
  have h : Measurable (Function.uncurry fun (y : ℝ) (p : ℝ × (HalfPath × HalfPath)) => W d p y) :=
    measurable_uncurry_of_continuous_of_measurable (fun p => continuous_W d p)
      fun y => measurable_W d y
  exact h.comp (((measurable_Sm hd).add_const x).prodMk measurable_id)

theorem ae_E2 (hd : 0 < d) : ∀ᵐ p ∂μ, p.2 ∈ E2 hd :=
  Measure.quasiMeasurePreserving_snd.ae (E2_spec hd).2.2

theorem ae_Gd_mu (hd : 0 < d) : ∀ᵐ p ∂μ, Gd d p.2 :=
  Measure.quasiMeasurePreserving_snd.ae (ae_gd hd)

theorem Sm_eq (hd : 0 < d) {p : ℝ × (HalfPath × HalfPath)} (h : p.2 ∈ E2 hd) : Sm hd p = S d p :=
  indicator_of_mem (s := Prod.snd ⁻¹' E2 hd) h _

/-! ## Moving the origin, and reflection -/

/-- Move the origin to `a`. -/
def T (d a : ℝ) (p : ℝ × (HalfPath × HalfPath)) : ℝ × (HalfPath × HalfPath) :=
  (p.1 + d * a + S17_N17_5a.beta p.2 a, theta a p.2)

theorem measurePreserving_T (d a : ℝ) : MeasurePreserving (T d a) μ μ := by
  have hsw1 : MeasurePreserving Prod.swap μ (two.prod volume) := Measure.measurePreserving_swap
  have hsw2 : MeasurePreserving Prod.swap (two.prod volume) μ := Measure.measurePreserving_swap
  have hk : MeasurePreserving (fun r : (HalfPath × HalfPath) × ℝ =>
      (theta a r.1, r.2 + d * a + S17_N17_5a.beta r.1 a)) (two.prod volume) (two.prod volume) := by
    refine (measurePreserving_theta a).skew_product
      (g := fun q c => c + d * a + S17_N17_5a.beta q a) ?_ (Eventually.of_forall fun q => ?_)
    · exact (measurable_snd.add_const _).add ((measurable_beta_at a).comp measurable_fst)
    · have e : (fun c : ℝ => c + d * a + S17_N17_5a.beta q a) =
          fun c => c + (d * a + S17_N17_5a.beta q a) := by
        funext c
        ring
      rw [e]
      exact (measurePreserving_add_right volume _).map_eq
  exact hsw2.comp (hk.comp hsw1)

theorem W_T (d a : ℝ) (p : ℝ × (HalfPath × HalfPath)) (x : ℝ) : W d (T d a p) x = W d p (a + x) :=
    by
  simp only [W, T, beta_theta]
  ring

theorem S_T {a : ℝ} {p : ℝ × (HalfPath × HalfPath)} (h : Gd d p.2) :
    S d (T d a p) = S d p - a := by
  obtain ⟨_, hbdd, hmem, _⟩ := S_spec h
  refine IsLeast.csInf_eq ⟨?_, fun x hx => ?_⟩
  · show W d (T d a p) (S d p - a) = 0
    rw [W_T, add_sub_cancel, hmem]
  · have h1 : W d p (a + x) = 0 := (W_T d a p x) ▸ hx
    have : S d p ≤ a + x := csInf_le hbdd h1
    linarith

/-- Reflection: `W (ρ p) x = - W p (-x)`. -/
def rho (p : ℝ × (HalfPath × HalfPath)) : ℝ × (HalfPath × HalfPath) := (-p.1, (-p.2.2, -p.2.1))

theorem measurePreserving_negW : MeasurePreserving (fun w : HalfPath => -w) wiener wiener := by
  have hm : Measurable fun w : HalfPath => -w :=
    ContinuousMap.measurable_iff_eval.2 fun t => (ContinuousMap.measurable_eval t).neg
  exact ⟨hm, map_eq_wiener hm.aemeasurable pre_wiener.neg⟩

theorem measurePreserving_rho : MeasurePreserving rho μ μ := by
  have h1 : MeasurePreserving (fun q : HalfPath × HalfPath => (-q.2, -q.1)) two two := by
    have h := (measurePreserving_negW.prod measurePreserving_negW).comp
      (Measure.measurePreserving_swap (μ := wiener) (ν := wiener))
    exact h
  exact (Measure.measurePreserving_neg (volume : Measure ℝ)).prod h1

theorem W_rho (d : ℝ) (p : ℝ × (HalfPath × HalfPath)) (x : ℝ) : W d (rho p) x = -W d p (-x) := by
  simp only [W, rho, S17_N17_5a.beta, ContinuousMap.neg_apply, neg_neg]
  ring

/-! ## The levels with first zero in `(0,1]` -/

def Yp (hd : 0 < d) (p : ℝ × (HalfPath × HalfPath)) : HalfPath :=
  ⟨fun t => Y hd p t, (Y hd p).continuous.comp NNReal.continuous_coe⟩

def Ym (hd : 0 < d) (p : ℝ × (HalfPath × HalfPath)) : HalfPath :=
  ⟨fun t => -Y hd p (-t), ((Y hd p).continuous.comp NNReal.continuous_coe.neg).neg⟩

theorem measurable_Yp (hd : 0 < d) : Measurable (Yp hd) :=
  ContinuousMap.measurable_iff_eval.2 fun t =>
    (ContinuousMap.measurable_eval (t : ℝ)).comp (measurable_Y hd)

theorem measurable_Ym (hd : 0 < d) : Measurable (Ym hd) :=
  ContinuousMap.measurable_iff_eval.2 fun t =>
    ((ContinuousMap.measurable_eval (-(t : ℝ))).comp (measurable_Y hd)).neg

theorem measure_Ym (hd : 0 < d) {A : Set HalfPath} (hA : MeasurableSet A) :
    μ {p | Sm hd p ∈ Ioc 0 1 ∧ Ym hd p ∈ A} = ENNReal.ofReal d * R d A := by
  set Ψ := fun p => T d (-1) (rho p) with hΨ
  have hΨm : MeasurePreserving Ψ μ μ := (measurePreserving_T d (-1)).comp measurePreserving_rho
  have hpr : MeasurePreserving (fun p : ℝ × (HalfPath × HalfPath) => (p.1, p.2.1)) μ
      (volume.prod wiener) := (MeasurePreserving.id volume).prod mp_fst
  rw [← measure_E hd hA, ← (hpr.comp hΨm).measure_preimage (measurableSet_E d hA).nullMeasurableSet]
  refine measure_congr ?_
  filter_upwards [ae_E2 hd, hΨm.quasiMeasurePreserving.ae (ae_Gd_mu hd)] with p hE hG'
  refine propext ?_
  have hG : Gd d p.2 := (E2_spec hd).2.1 _ hE
  obtain ⟨_, hbdd, hmem, hneg⟩ := S_spec hG
  set u : ℝ := (Ψ p).1 with hu
  set w : HalfPath := (Ψ p).2.1 with hw
  have hup : Up d w := hG'.1
  have hZ (t : ℝ≥0) : Zp d u w t = -W d p (1 - t) := by
    have h1 : W d (Ψ p) t = Zp d u w t := by
      rw [W_nonneg_time hG'.2.1, add_comm]
      rfl
    rw [← h1]
    simp only [hΨ, W_T, W_rho]
    congr 2
    ring
  have hZt : Tendsto (fun t => Zp d u w t) atTop atTop :=
    tendsto_atTop_add_const_left _ u hup.2
  change (Sm hd p ∈ Ioc 0 1 ∧ Ym hd p ∈ A) ↔
    (J d 0 w ≤ -u ∧ -u < J d 1 w ∧ after (Lz (Zp d u w)) (Zp d u w) ∈ A)
  have hJ1 : -u < J d 1 w ↔ ∀ t : ℝ≥0, 1 ≤ t → 0 < Zp d u w t := by
    obtain ⟨m, hm1, hm, hmin⟩ := J_spec hup 1
    constructor
    · intro h t ht
      have := hmin t ht
      change 0 < u + driftP d w t
      linarith
    · intro h
      have h' : 0 < u + driftP d w m := h m hm1
      rw [hm]
      linarith
  have hJ0 : J d 0 w ≤ -u ↔ ∃ t, Zp d u w t = 0 := by
    obtain ⟨m, _, hm, hmin⟩ := J_spec hup 0
    constructor
    · intro h
      obtain ⟨N, hN⟩ := eventually_atTop.1 (hZt.eventually_ge_atTop 0)
      have h1 : Zp d u w m ≤ 0 := by
        change u + driftP d w m ≤ 0
        linarith
      obtain ⟨v, _, hv⟩ := intermediate_value_Icc (le_max_left m N)
        (Zp d u w).continuous.continuousOn ⟨h1, hN _ (le_max_right _ _)⟩
      exact ⟨v, hv⟩
    · rintro ⟨t, ht⟩
      have h1 := hmin t zero_le
      change u + driftP d w t = 0 at ht
      linarith
  have hrange : (S d p ∈ Ioc 0 1) ↔ (J d 0 w ≤ -u ∧ -u < J d 1 w) := by
    rw [hJ0, hJ1]
    constructor
    · rintro ⟨h0, h1⟩
      refine ⟨⟨(1 - S d p).toNNReal, ?_⟩, fun t ht => ?_⟩
      · rw [hZ, Real.coe_toNNReal _ (sub_nonneg.2 h1), sub_sub_cancel, hmem, neg_zero]
      · have : (1 : ℝ) ≤ t := by exact_mod_cast ht
        rw [hZ, neg_pos]
        exact hneg _ (by linarith)
    · rintro ⟨⟨t, ht⟩, hpos⟩
      rw [hZ, neg_eq_zero] at ht
      have h1 : S d p ≤ 1 - t := csInf_le hbdd ht
      refine ⟨lt_of_not_ge fun h0 => ?_, h1.trans (sub_le_self _ t.2)⟩
      have h2 : (1 : ℝ≥0) ≤ (1 - S d p).toNNReal := by
        rw [Real.le_toNNReal_iff_coe_le (by linarith), NNReal.coe_one]
        linarith
      have := hpos _ h2
      rw [hZ, Real.coe_toNNReal _ (by linarith), sub_sub_cancel, hmem, neg_zero] at this
      exact lt_irrefl _ this
  have hpath (h : S d p ∈ Ioc 0 1) : after (Lz (Zp d u w)) (Zp d u w) = Ym hd p := by
    set z : ℝ≥0 := (1 - S d p).toNNReal with hz
    have hzc : (z : ℝ) = 1 - S d p := Real.coe_toNNReal _ (sub_nonneg.2 h.2)
    have hz0 : Zp d u w z = 0 := by rw [hZ, hzc, sub_sub_cancel, hmem, neg_zero]
    have hafter : ∀ t, z < t → Zp d u w t ≠ 0 := by
      intro t ht
      have : (z : ℝ) < t := by exact_mod_cast ht
      rw [hZ, neg_ne_zero]
      exact (hneg _ (by linarith)).ne
    have hL : Lz (Zp d u w) = z := by
      unfold Lz
      rw [lastQ_eq ⟨_, hz0⟩ hZt, ENNReal.toNNReal_coe, lastVisit_eq_of hz0 hafter]
    ext t
    change Zp d u w (Lz (Zp d u w) + t) = -W d p (Sm hd p + -t)
    rw [hL, hZ, Sm_eq hd hE, NNReal.coe_add, hzc]
    congr 2
    ring
  rw [Sm_eq hd hE, ← and_assoc, ← hrange]
  exact and_congr_right fun h => by rw [hpath h]

/-- Past and future of the first zero are independent on these levels. -/
theorem measure_Yp_Ym (hd : 0 < d) {A G : Set HalfPath} (hA : MeasurableSet A)
    (hG : MeasurableSet G) :
    μ {p | Sm hd p ∈ Ioc 0 1 ∧ Ym hd p ∈ A ∧ Yp hd p ∈ G} =
      μ {p | Sm hd p ∈ Ioc 0 1 ∧ Ym hd p ∈ A} * D d G := by
  set X : Set HalfPath → Set (ℝ × (HalfPath × HalfPath)) := fun H =>
    {p | Sm hd p ∈ Ioc 0 1 ∧ Ym hd p ∈ A ∧ Yp hd p ∈ H} with hX
  have hXm (H : Set HalfPath) (hH : MeasurableSet H) : MeasurableSet (X H) :=
    ((measurable_Sm hd) measurableSet_Ioc).inter
      (((measurable_Ym hd) hA).inter ((measurable_Yp hd) hH))
  have e0 : {p | Sm hd p ∈ Ioc 0 1 ∧ Ym hd p ∈ A} = X univ := by
    ext p
    simp [hX]
  rw [e0]
  change μ (X G) = μ (X univ) * D d G
  -- Tonelli, with the forward path innermost
  have hton (H : Set HalfPath) (hH : MeasurableSet H) :
      μ (X H) = ∫⁻ c, ∫⁻ q2, wiener {w | (c, (w, q2)) ∈ X H} ∂wiener := by
    unfold μ two
    rw [Measure.prod_apply (hXm H hH)]
    refine lintegral_congr fun c => ?_
    rw [Measure.prod_apply_symm ((hXm H hH).preimage measurable_prodMk_left)]
    rfl
  -- at a fixed level and backward path
  have hsec (c : ℝ) (q2 : HalfPath) (hq : Dn d q2) (hqE : ∀ᵐ w ∂wiener, (w, q2) ∈ E2 hd)
      (H : Set HalfPath) :
      ∀ᵐ w ∂wiener, ((c, (w, q2)) ∈ X H ↔ (∀ t : ℝ≥0, q2 t - d * t + c < 0) ∧
        (w ∈ hits d (-c) ∧ hit d (-c) w ≤ 1 ∧ past d c q2 w ∈ A ∧ post d (-c) w ∈ H)) := by
    filter_upwards [ae_up hd, hqE] with w hw hmemE'
    set p : ℝ × (HalfPath × HalfPath) := (c, (w, q2)) with hp
    have hmemE : p.2 ∈ E2 hd := hmemE'
    have hGp : Gd d p.2 := ⟨hw, hq.1, hq.2⟩
    obtain ⟨hne, hbdd, hmem, hneg⟩ := S_spec hGp
    have hpos (t : ℝ≥0) : W d p t = driftP d w t + c := W_nonneg_time hq.1 t
    have hback (t : ℝ≥0) : W d p (-t) = q2 t - d * t + c := W_neg_time hw.1 t
    have hS0 : 0 < S d p ↔ ∀ t : ℝ≥0, q2 t - d * t + c < 0 := by
      constructor
      · intro h t
        rw [← hback]
        exact hneg _ ((neg_nonpos.2 t.2).trans_lt h)
      · intro h
        refine lt_of_not_ge fun h0 => ?_
        have := h (-S d p).toNNReal
        rw [← hback, Real.coe_toNNReal _ (neg_nonneg.2 h0), neg_neg, hmem] at this
        exact lt_irrefl _ this
    have hhit (h0 : 0 < S d p) : w ∈ hits d (-c) ∧ S d p = hit d (-c) w := by
      have h1 : driftP d w (S d p).toNNReal = -c := by
        have := hpos (S d p).toNNReal
        rw [Real.coe_toNNReal _ h0.le, hmem] at this
        linarith
      have hh : w ∈ hits d (-c) := ⟨_, h1⟩
      refine ⟨hh, le_antisymm (csInf_le hbdd ?_) ?_⟩
      · show W d p (hit d (-c) w) = 0
        rw [hpos, hit_mem hh, neg_add_cancel]
      · have := (hit_le_iff hh _).2 ⟨_, le_rfl, h1⟩
        rw [← Real.le_toNNReal_iff_coe_le h0.le]
        exact this
    change (Sm hd p ∈ Ioc 0 1 ∧ Ym hd p ∈ A ∧ Yp hd p ∈ H) ↔ _
    rw [Sm_eq hd hmemE, ← hS0]
    have hpaths (h0 : 0 < S d p) : Yp hd p = post d (-c) w ∧ Ym hd p = past d c q2 w := by
      obtain ⟨hh, hS⟩ := hhit h0
      constructor
      · ext t
        change W d p (Sm hd p + t) = driftP d w (hit d (-c) w + t) - -c
        rw [Sm_eq hd hmemE, hS, ← NNReal.coe_add, hpos, sub_neg_eq_add]
      · ext t
        change -W d p (Sm hd p + -t) = -(c + driftP d w (hit d (-c) w - t) +
          (q2 (t - hit d (-c) w) - d * ((t - hit d (-c) w : ℝ≥0) : ℝ)))
        rw [Sm_eq hd hmemE, hS]
        congr 1
        rcases le_total t (hit d (-c) w) with h | h
        · rw [tsub_eq_zero_of_le h, ← sub_eq_add_neg, ← NNReal.coe_sub h, hpos, hq.1]
          simp
          ring
        · have e : ((hit d (-c) w : ℝ≥0) : ℝ) + -(t : ℝ) =
              -((t - hit d (-c) w : ℝ≥0) : ℝ) := by
            rw [NNReal.coe_sub h]
            ring
          have h00 : driftP d w 0 = 0 := by simp [driftP, hw.1]
          rw [tsub_eq_zero_of_le h, e, hback, h00]
          ring
    constructor
    · rintro ⟨⟨h0, h1⟩, hm, hpl⟩
      obtain ⟨hh, hS⟩ := hhit h0
      obtain ⟨e1, e2⟩ := hpaths h0
      refine ⟨h0, hh, ?_, e2 ▸ hm, e1 ▸ hpl⟩
      rw [hS] at h1
      exact_mod_cast h1
    · rintro ⟨h0, hh, h1, hm, hpl⟩
      obtain ⟨_, hS⟩ := hhit h0
      obtain ⟨e1, e2⟩ := hpaths h0
      refine ⟨⟨h0, ?_⟩, e2 ▸ hm, e1 ▸ hpl⟩
      rw [hS]
      exact_mod_cast h1
  have hin (c : ℝ) (q2 : HalfPath) (hq : Dn d q2) (hqE : ∀ᵐ w ∂wiener, (w, q2) ∈ E2 hd) :
      wiener {w | (c, (w, q2)) ∈ X G} = wiener {w | (c, (w, q2)) ∈ X univ} * D d G := by
    by_cases hN : ∀ t : ℝ≥0, q2 t - d * t + c < 0
    · have h (H : Set HalfPath) : wiener {w | (c, (w, q2)) ∈ X H} =
          wiener {w | w ∈ hits d (-c) ∧ hit d (-c) w ≤ 1 ∧ past d c q2 w ∈ A ∧
            post d (-c) w ∈ H} := by
        refine measure_congr ?_
        filter_upwards [hsec c q2 hq hqE H] with w hw
        exact propext (hw.trans (and_iff_right hN))
      rw [h G, h univ]
      simp only [mem_univ, and_true]
      exact past_post d c q2 hA hG
    · have h (H : Set HalfPath) : wiener {w | (c, (w, q2)) ∈ X H} = 0 := by
        refine measure_eq_zero_iff_ae_notMem.2 ?_
        filter_upwards [hsec c q2 hq hqE H] with w hw h
        exact hN (hw.1 h).1
      rw [h G, h univ, zero_mul]
  rw [hton G hG, hton univ .univ,
    ← lintegral_mul_const' (D d G) _ (measure_ne_top _ _)]
  refine lintegral_congr fun c => ?_
  rw [← lintegral_mul_const' (D d G) _ (measure_ne_top _ _)]
  refine lintegral_congr_ae ?_
  have hsw : ∀ᵐ q ∂two, Prod.swap q ∈ E2 hd :=
    (Measure.measurePreserving_swap (μ := wiener) (ν := wiener)).quasiMeasurePreserving.ae
      (E2_spec hd).2.2
  filter_upwards [ae_dn hd, Measure.ae_ae_of_ae_prod hsw] with q2 hq hqE
  exact hin c q2 hq hqE

end MoT.Pf.S17_N17_5d
