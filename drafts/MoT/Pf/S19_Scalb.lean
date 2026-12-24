import MoT.Pf.S19_Scala
import MoT.Pf.S17_N1
import MoT.Pf.S17_N17_2b

/-!
# 19.N19.7, scaling, second part: the walks under a similarity, at typical times

`walks_dilate` speaks of one similarity and of the walks at the origin. Here: for almost every curve it holds for almost every
similarity (`ae_typ`), the curve rerooted at a visited point is a measurable function (`rootAt`), and the walks of the dilated
curve at a time `r` are the dilated walks if the rerooted curve is typical (`walk_dil`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Sfc
open scoped NNReal ENNReal Real Classical unitInterval

namespace MoT.Pf.S19_Scal

open IGBlueprint.Lib MoT.Pf.S17_N7

-- the metric of `Lib.CurveBorel` is the one whose Borel sets are the measurable sets of `Curve`
attribute [-instance] curveTopology

/-! ## Measurable versions on curves -/

theorem measurableSet_cont : MeasurableSet {c : Contour | Continuous c.η} := by
  have h : Measurable fun c : Contour => decide (Continuous c.η) :=
    measurable_snd.comp (comap_measurable fun c : Contour => (c.η, decide (Continuous c.η)))
  have := h (measurableSet_singleton true)
  simpa [Set.preimage, decide_eq_true_iff] using this

theorem measurable_toContour {α : Type*} [MeasurableSpace α] (f : α → Contour) (hc : ∀ x, Continuous (f x).η)
    (hm : ∀ t, Measurable fun x => (f x).η t) : Measurable f := by
  refine measurable_comap_iff.2 ?_
  have e : ((fun c : Contour => (c.η, decide (Continuous c.η))) ∘ f) = fun x => ((f x).η, true) := by
    funext x
    simp [hc x]
  rw [e]
  exact (measurable_pi_iff.2 hm).prodMk measurable_const

/-- The curve if it is continuous, the constant curve if not. -/
def safe (c : Contour) : Contour := if Continuous c.η then c else ⟨fun _ => 0⟩

theorem continuous_safe (c : Contour) : Continuous (safe c).η := by
  unfold safe
  split_ifs with h
  exacts [h, continuous_const]

theorem safe_of {c : Contour} (h : Continuous c.η) : safe c = c := if_pos h

theorem measurable_safe_uncurry : Measurable fun p : ℝ × Contour => (safe p.2).η p.1 := by
  have h : ∀ u, Measurable fun c : Contour => (safe c).η u := fun u => by
    have e : (fun c : Contour => (safe c).η u) = fun c => if c ∈ {c : Contour | Continuous c.η} then c.η u else 0 := by
      funext c
      unfold safe
      by_cases hc : Continuous c.η
      · rw [if_pos hc, if_pos (show c ∈ {c : Contour | Continuous c.η} from hc)]
      · rw [if_neg hc, if_neg (show c ∉ {c : Contour | Continuous c.η} from hc)]
    rw [e]
    exact Measurable.ite measurableSet_cont (measurable_contour_eval u) measurable_const
  exact measurable_uncurry_of_continuous_of_measurable (u := fun (u : ℝ) (c : Contour) => (safe c).η u)
    (fun c => continuous_safe c) h

/-! ## Similarities -/

def nz (a : ℂ) : ℂ := if a = 0 then 1 else a

theorem nz_ne (a : ℂ) : nz a ≠ 0 := by
  unfold nz
  split_ifs with h
  exacts [one_ne_zero, h]

theorem nz_of {a : ℂ} (ha : a ≠ 0) : nz a = a := if_neg ha

theorem measurable_nz : Measurable nz := Measurable.ite (measurableSet_singleton 0) measurable_const measurable_id

theorem continuous_mapInf : Continuous fun p : {a : ℂ // a ≠ 0} × Sph => atInfinity (mulChart p.1.1) p.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨a, z⟩
  induction z using OnePoint.rec with
  | infty =>
    change Tendsto _ (𝓝 (a, (OnePoint.infty : Sph))) (𝓝 (OnePoint.infty : Sph))
    rw [OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
    rintro K ⟨-, hK⟩
    obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    have hn : 0 < ‖a.1‖ := norm_pos_iff.2 a.2
    have h1 : ∀ᶠ b : {a : ℂ // a ≠ 0} in 𝓝 a, ‖a.1‖ / 2 < ‖b.1‖ :=
      (continuous_subtype_val.norm.tendsto a).eventually (lt_mem_nhds (half_lt_self hn))
    have h2 : ∀ᶠ y in 𝓝 (OnePoint.infty : Sph), y ∈ (OnePoint.some '' (Metric.closedBall 0 (2 * |R| / ‖a.1‖))ᶜ) ∪
        {(OnePoint.infty : Sph)} :=
      (OnePoint.hasBasis_nhds_infty (X := ℂ)).mem_of_mem (i := Metric.closedBall 0 (2 * |R| / ‖a.1‖))
        ⟨Metric.isClosed_closedBall, isCompact_closedBall _ _⟩
    refine (h1.prod_nhds h2).mono ?_
    rintro ⟨b, y⟩ ⟨hb, hy⟩
    rcases hy with ⟨w, hw, rfl⟩ | hy
    · refine Or.inl ⟨b.1 * w, fun hmem => ?_, rfl⟩
      have hw' : 2 * |R| / ‖a.1‖ < ‖w‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
      have h3 : 2 * |R| < ‖w‖ * ‖a.1‖ := (div_lt_iff₀ hn).1 hw'
      have h4 := hR _ hmem
      rw [norm_mul] at h4
      have h5 : ‖a.1‖ / 2 * ‖w‖ ≤ ‖b.1‖ * ‖w‖ := mul_le_mul_of_nonneg_right hb.le (norm_nonneg _)
      nlinarith [le_abs_self R]
    · rw [mem_singleton_iff] at hy
      subst hy
      exact Or.inr rfl
  | coe w =>
    have ho : IsOpenEmbedding (Prod.map (id : {a : ℂ // a ≠ 0} → _) (OnePoint.some : ℂ → Sph)) :=
      IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe
    refine (ho.continuousAt_iff (x := (a, w))).1 ?_
    have : Continuous fun p : {a : ℂ // a ≠ 0} × ℂ => pt (p.1.1 * p.2) :=
      OnePoint.continuous_coe.comp ((continuous_subtype_val.comp continuous_fst).mul continuous_snd)
    exact this.continuousAt

theorem continuous_scale {a : ℂ} (ha : a ≠ 0) : Continuous (atInfinity (mulChart a)) := by
  rw [← aff_eq a ha]
  exact (aff a 0 ha).continuous

theorem map_raw (A : Curve) {g : Sph → Sph} (hg : Continuous g) :
    A.map g = Curve.ofRaw ⟨fun u => g (A.rep u), hg.comp A.rep.continuous⟩ := by
  set p : RawCurve := ⟨fun u => g (A.rep u), hg.comp A.rep.continuous⟩ with hp
  have hrun : ∀ u : I, A.run u = A.rep u := fun u => by
    unfold Curve.run
    rw [dite_eq_left u.2]
  unfold Curve.map Curve.ofFun
  congr 1
  have h : ∃ q : RawCurve, ∀ u, q u = (g ∘ A.run) u := ⟨p, fun u => by simp [hp, hrun]⟩
  refine ContinuousMap.ext fun u => ?_
  rw [Classical.epsilon_spec h u]
  simp [hp, hrun]

attribute [local irreducible] Curve.map

/-- Mapping a curve by a map which depends continuously on a parameter is measurable in the pair. -/
theorem measurable_mapCurve_uncurry {X : Type*} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    [MeasurableSpace X] [SecondCountableTopology X] [OpensMeasurableSpace X] {g : X → Sph → Sph}
    (hg : ∀ a, Continuous (g a)) (hj : Continuous fun p : X × Sph => g p.1 p.2) :
    Measurable fun p : X × Curve => p.2.map (g p.1) := by
  have hc : ∀ A : Curve, Continuous fun a => A.map (g a) := fun A => by
    have e : (fun a => A.map (g a)) = fun a : X => Curve.ofRaw
        ⟨fun u => g a (A.rep u), (hg a).comp A.rep.continuous⟩ := funext fun a => map_raw A (hg a)
    rw [e]
    refine Lib.CurveBorel.continuous_ofRaw.comp (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
    exact hj.comp (continuous_fst.prodMk (A.rep.continuous.comp continuous_snd))
  have hm : ∀ a : X, Measurable fun A : Curve => A.map (g a) := fun a => Lib.N26_3Fin.measurable_mapCurve (hg a)
  exact measurable_uncurry_of_continuous_of_measurable (u := fun (a : X) (A : Curve) => A.map (g a)) hc hm

theorem measurable_scale_uncurry :
    Measurable fun p : ℂ × Curve => p.2.map (atInfinity (mulChart (nz p.1)⁻¹)) := by
  have hu : Measurable fun p : {a : ℂ // a ≠ 0} × Curve => p.2.map (atInfinity (mulChart p.1.1)) :=
    measurable_mapCurve_uncurry (g := fun (a : {a : ℂ // a ≠ 0}) => atInfinity (mulChart a.1))
      (fun a => continuous_scale a.2) continuous_mapInf
  have hg : Measurable fun p : ℂ × Curve => ((⟨(nz p.1)⁻¹, inv_ne_zero (nz_ne _)⟩ : {a : ℂ // a ≠ 0}), p.2) :=
    ((measurable_nz.comp measurable_fst).inv.subtype_mk).prodMk measurable_snd
  exact hu.comp hg

/-- The dilated curve in its area clock, measurable in the pair. -/
def dilm (a : ℂ) (c : Contour) : Contour :=
  ⟨fun t => (nz a)⁻¹ * (safe c).η (Complex.normSq (nz a) * t)⟩

theorem dilm_eq {a : ℂ} (ha : a ≠ 0) {c : Contour} (hc : Continuous c.η) : dilm a c = dil a c := by
  unfold dilm
  rw [nz_of ha, safe_of hc]
  rfl

theorem measurable_dilm : Measurable fun p : ℂ × Contour => dilm p.1 p.2 := by
  refine measurable_toContour _ (fun p => ?_) fun t => ?_
  · exact continuous_const.mul ((continuous_safe _).comp (continuous_const.mul continuous_id))
  · have mn : Measurable fun p : ℂ × Contour => nz p.1 := measurable_nz.comp measurable_fst
    have mu : Measurable fun p : ℂ × Contour => Complex.normSq (nz p.1) * t :=
      (Complex.continuous_normSq.measurable.comp mn).mul measurable_const
    exact mn.inv.mul (measurable_safe_uncurry.comp (mu.prodMk measurable_snd))

/-! ## Typical curves -/

/-- The walks of the dilated curve are the dilated walks. -/
def Cov (γ : ℝ) (a : ℂ) (c : Contour) : Prop :=
  rootWalks (γ ^ 2) (dil a c) =
    ((rootWalks (γ ^ 2) c).1.map (atInfinity (mulChart a⁻¹)), (rootWalks (γ ^ 2) c).2.map (atInfinity (mulChart a⁻¹)))

def covSet (γ : ℝ) : Set (ℂ × Contour) :=
  {p | rootWalks (γ ^ 2) (dilm p.1 p.2) =
    ((rootWalks (γ ^ 2) p.2).1.map (atInfinity (mulChart (nz p.1)⁻¹)),
      (rootWalks (γ ^ 2) p.2).2.map (atInfinity (mulChart (nz p.1)⁻¹)))}

theorem measurable_rootWalks {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : Measurable (rootWalks (γ ^ 2)) :=
  (Classical.epsilon_spec (MoT.Pf.S17_N1.exists_walkVersion (flowing_sq hγ))).1

attribute [local irreducible] rootWalks dilm mulChart atInfinity nz in
theorem measurableSet_covSet {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : MeasurableSet (covSet γ) := by
  have mW := measurable_rootWalks hγ
  have m2 : Measurable fun p : ℂ × Contour => rootWalks (γ ^ 2) p.2 := mW.comp measurable_snd
  refine measurableSet_eq_fun (mW.comp measurable_dilm) (Measurable.prodMk ?_ ?_)
  · exact measurable_scale_uncurry.comp (measurable_fst.prodMk (measurable_fst.comp m2))
  · exact measurable_scale_uncurry.comp (measurable_fst.prodMk (measurable_snd.comp m2))

theorem cov_iff {γ : ℝ} {a : ℂ} (ha : a ≠ 0) {c : Contour} (hc : Continuous c.η) : (a, c) ∈ covSet γ ↔ Cov γ a c := by
  show _ = _ ↔ _
  rw [dilm_eq ha hc, nz_of ha]
  rfl

theorem ae_cov {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {a : ℂ} (ha : a ≠ 0) : ∀ᵐ c ∂curveLaw γ, Cov γ a c := by
  filter_upwards [MoT.Pf.S17_N17_2b.walks_dilate γ hγ a⁻¹ (inv_ne_zero ha), curveLaw_good hγ] with c h1 h2
  unfold Cov
  rw [← clocked_dil h2.1 ha]
  exact h1

def Typ (γ : ℝ) (c : Contour) : Prop := ∀ᵐ a : ℂ, (a, c) ∈ covSet γ

theorem measurableSet_typ {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : MeasurableSet {c | Typ γ c} := by
  have h := measurable_measure_prodMk_right (μ := (volume : Measure ℂ)) (measurableSet_covSet hγ).compl
  exact h (measurableSet_singleton 0)

theorem ae_typ {γ : ℝ} (hγ : γ ∈ Ioo 0 2) [IsProbabilityMeasure (curveLaw γ)] : ∀ᵐ c ∂curveLaw γ, Typ γ c := by
  have h : ∀ᵐ a : ℂ, ∀ᵐ c ∂curveLaw γ, (a, c) ∈ covSet γ := by
    filter_upwards [Measure.ae_ne volume (0 : ℂ)] with a ha
    filter_upwards [ae_cov hγ ha, curveLaw_good hγ] with c h1 h2
    exact (cov_iff ha h2.1.1.1).2 h1
  exact (Measure.ae_ae_comm (p := fun a c => (a, c) ∈ covSet γ) (measurableSet_covSet hγ)).1 h

/-! ## The curve rerooted at a visited point -/

/-- The times near which the curve is at `w`, up to `s`. -/
def hit (w : ℂ) (c : Contour) (s : ℝ) : Prop :=
  ∀ k : ℕ, ∃ q : ℚ, (q : ℝ) < s + 1 / (k + 1) ∧ ‖(safe c).η q - w‖ < 1 / (k + 1)

/-- A measurable version of the first visit of `w`. -/
def firstAt (w : ℂ) (c : Contour) : ℝ := sInf {s : ℝ | hit w c s}

theorem hit_mono {w : ℂ} {c : Contour} {s t : ℝ} (h : s ≤ t) (H : hit w c s) : hit w c t := fun k => by
  obtain ⟨q, h1, h2⟩ := H k
  exact ⟨q, by linarith, h2⟩

theorem hit_self {c : Contour} (hc : Continuous c.η) (t : ℝ) : hit (c.η t) c t := fun k => by
  have hk : (0 : ℝ) < 1 / (k + 1) := by positivity
  rw [safe_of hc]
  have h1 : ∀ᶠ u in 𝓝 t, ‖c.η u - c.η t‖ < 1 / (k + 1) :=
    ((hc.sub continuous_const).norm.tendsto t).eventually (gt_mem_nhds (by simpa using hk))
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 h1
  obtain ⟨q, q1, q2⟩ := exists_rat_btwn (show t - min δ (1 / (k + 1)) < t by
    have := lt_min hδ hk; linarith)
  have hm1 := min_le_left δ (1 / ((k : ℝ) + 1))
  refine ⟨q, by linarith, h ?_⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

theorem firstAt_eq {c : Contour} (hc : c.proper) {t : ℝ} (h1 : c.η ⁻¹' {c.η t} = {t}) : firstAt (c.η t) c = t := by
  have least : IsLeast {s : ℝ | hit (c.η t) c s} t := by
    refine ⟨hit_self hc.1 t, fun s hs => ?_⟩
    by_contra hlt
    rw [not_le] at hlt
    set e : ℝ := (t - s) / 2 with he
    have he0 : 0 < e := by rw [he]; linarith
    set m : ℝ := s + e with hm
    have hmt : m < t := by rw [hm, he]; linarith
    have hbig : Tendsto (fun u => ‖c.η u‖) atBot atTop := by
      have := (MoT.Pf.S17_N7.proper_iff c).1 hc
      exact tendsto_norm_cocompact_atTop.comp this.2.1
    obtain ⟨N, hN⟩ := eventually_atBot.1 (hbig.eventually_gt_atTop (‖c.η t‖ + 1))
    have hpos : ∀ u ∈ Icc N m, 0 < ‖c.η u - c.η t‖ := fun u hu => by
      rw [norm_pos_iff, sub_ne_zero]
      intro e1
      have : u ∈ c.η ⁻¹' {c.η t} := e1
      rw [h1, mem_singleton_iff] at this
      linarith [hu.2]
    have hmin : ∃ d > 0, d ≤ 1 ∧ ∀ u ∈ Icc N m, d ≤ ‖c.η u - c.η t‖ := by
      rcases (Icc N m).eq_empty_or_nonempty with h | h
      · exact ⟨1, one_pos, le_rfl, fun u hu => by rw [h] at hu; exact hu.elim⟩
      · obtain ⟨u, hu, hle⟩ := isCompact_Icc.exists_isMinOn h (hc.1.sub continuous_const).norm.continuousOn
        exact ⟨min 1 ‖c.η u - c.η t‖, lt_min one_pos (hpos u hu), min_le_left _ _,
          fun v hv => (min_le_right _ _).trans (hle hv)⟩
    obtain ⟨d, hd, hd1, hle⟩ := hmin
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (lt_min hd he0)
    obtain ⟨q, q1, q2⟩ := hs k
    rw [safe_of hc.1] at q2
    have hkd : 1 / ((k : ℝ) + 1) < d := hk.trans_le (min_le_left _ _)
    have hke : 1 / ((k : ℝ) + 1) < e := hk.trans_le (min_le_right _ _)
    have hqm : (q : ℝ) ≤ m := by rw [hm]; linarith
    rcases le_or_gt N q with h | h
    · exact absurd (hle q ⟨h, hqm⟩) (not_le.2 (q2.trans hkd))
    · have h3 := hN q h.le
      have h4 := norm_sub_norm_le (c.η q) (c.η t)
      linarith
  exact least.csInf_eq

theorem measurableSet_hit (s : ℝ) : MeasurableSet {p : ℂ × Contour | hit p.1 p.2 s} := by
  simp only [hit, setOf_forall, setOf_exists, setOf_and]
  refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun q => (MeasurableSet.const _).inter ?_
  refine measurableSet_lt (Measurable.norm (Measurable.sub ?_ measurable_fst)) measurable_const
  exact measurable_safe_uncurry.comp (measurable_const.prodMk measurable_snd)

theorem measurable_firstAt : Measurable fun p : ℂ × Contour => firstAt p.1 p.2 := by
  refine measurable_of_Iio fun x => ?_
  have e : (fun p : ℂ × Contour => firstAt p.1 p.2) ⁻¹' Iio x =
      ((⋃ q ∈ {q : ℚ | (q : ℝ) < x}, {p : ℂ × Contour | hit p.1 p.2 q}) ∩
        ⋃ m : ℤ, {p : ℂ × Contour | hit p.1 p.2 m}ᶜ) ∪
      ((⋂ m : ℤ, {p : ℂ × Contour | hit p.1 p.2 m}) ∩ {p | 0 < x}) ∪
      ((⋂ m : ℤ, {p : ℂ × Contour | hit p.1 p.2 m}ᶜ) ∩ {p | 0 < x}) := by
    ext p
    set S : Set ℝ := {s | hit p.1 p.2 s} with hS
    have up : ∀ s t, s ≤ t → s ∈ S → t ∈ S := fun s t h H => hit_mono h H
    have hf : firstAt p.1 p.2 = sInf S := rfl
    simp only [mem_preimage, mem_Iio, mem_union, mem_inter_iff, mem_iUnion, mem_iInter, mem_compl_iff, mem_setOf_eq,
      exists_prop, hf]
    by_cases hne : S.Nonempty
    · by_cases hbd : BddBelow S
      · have h1 : ∃ m : ℤ, ¬ hit p.1 p.2 m := by
          obtain ⟨b, hb⟩ := hbd
          obtain ⟨m, hm⟩ := exists_int_lt b
          exact ⟨m, fun h => absurd (hb h) (not_le.2 hm)⟩
        have h2 : ¬ ∀ m : ℤ, hit p.1 p.2 m := fun h => h1.elim fun m hm => hm (h m)
        have h3 : ¬ ∀ m : ℤ, ¬ hit p.1 p.2 m := by
          intro h
          obtain ⟨t, ht⟩ := hne
          obtain ⟨m, hm⟩ := exists_int_gt t
          exact h m (up _ _ hm.le ht)
        simp only [h1, h2, h3, false_and, or_false, and_true]
        constructor
        · intro h
          obtain ⟨t, ht, htx⟩ := exists_lt_of_csInf_lt hne h
          obtain ⟨q, q1, q2⟩ := exists_rat_btwn htx
          exact ⟨q, q2, up _ _ q1.le ht⟩
        · rintro ⟨q, q1, q2⟩
          exact lt_of_le_of_lt (csInf_le hbd q2) q1
      · have h1 : ∀ m : ℤ, hit p.1 p.2 m := fun m => by
          obtain ⟨t, ht, htm⟩ := not_bddBelow_iff.1 hbd m
          exact up _ _ htm.le ht
        have h2 : ¬ ∃ m : ℤ, ¬ hit p.1 p.2 m := fun ⟨m, hm⟩ => hm (h1 m)
        have h3 : ¬ ∀ m : ℤ, ¬ hit p.1 p.2 m := fun h => h 0 (h1 0)
        rw [Real.sInf_of_not_bddBelow hbd]
        simp only [h2, h3, and_false, false_and, false_or, or_false]
        exact ⟨fun h => ⟨h1, h⟩, fun h => h.2⟩
    · have h1 : ∀ t : ℝ, ¬ hit p.1 p.2 t := fun t h => hne ⟨t, h⟩
      have h2 : S = ∅ := not_nonempty_iff_eq_empty.1 hne
      have h3 : ¬ ∃ q : ℚ, (q : ℝ) < x ∧ hit p.1 p.2 q := fun ⟨q, _, h⟩ => h1 q h
      have h4 : ¬ ∀ m : ℤ, hit p.1 p.2 m := fun h => h1 _ (h 0)
      have h5 : ∀ m : ℤ, ¬ hit p.1 p.2 m := fun m => h1 _
      rw [h2, Real.sInf_empty]
      simp only [h3, h4, false_and, false_or]
      exact ⟨fun h => ⟨h5, h⟩, fun h => h.2⟩
  rw [e]
  have m1 : ∀ s : ℝ, MeasurableSet {p : ℂ × Contour | hit p.1 p.2 s} := measurableSet_hit
  refine MeasurableSet.union (MeasurableSet.union (MeasurableSet.inter ?_ ?_) (MeasurableSet.inter ?_ ?_))
    (MeasurableSet.inter ?_ ?_)
  · exact MeasurableSet.biUnion (to_countable _) fun q _ => m1 q
  · exact MeasurableSet.iUnion fun m => (m1 m).compl
  · exact MeasurableSet.iInter fun m => m1 m
  · exact MeasurableSet.const _
  · exact MeasurableSet.iInter fun m => (m1 m).compl
  · exact MeasurableSet.const _

/-- The curve rerooted at the first visit of `w`, measurable in the pair. -/
def rootAt (w : ℂ) (c : Contour) : Contour := reroot (safe c) (firstAt w c)

theorem rootAt_eq {c : Contour} (hc : c.proper) {t : ℝ} (h1 : c.η ⁻¹' {c.η t} = {t}) : rootAt (c.η t) c = reroot c t := by
  unfold rootAt
  rw [safe_of hc.1, firstAt_eq hc h1]

theorem measurable_rootAt : Measurable fun p : ℂ × Contour => rootAt p.1 p.2 := by
  refine measurable_toContour _ (fun p => ?_) fun u => ?_
  · exact ((continuous_safe _).comp (continuous_const.add continuous_id)).sub continuous_const
  · have h1 : Measurable fun p : ℂ × Contour => (safe p.2).η (firstAt p.1 p.2 + u) :=
      measurable_safe_uncurry.comp ((measurable_firstAt.add_const u).prodMk measurable_snd)
    have h2 : Measurable fun p : ℂ × Contour => (safe p.2).η (firstAt p.1 p.2) :=
      measurable_safe_uncurry.comp (measurable_firstAt.prodMk measurable_snd)
    exact h1.sub h2

/-! ## The walks of the dilated curve -/

theorem areaTime_dil {c : Contour} (hc : c.areaTime) {a : ℂ} (ha : a ≠ 0) : (dil a c).areaTime := by
  intro s t hst
  set m : ℝ := Complex.normSq a⁻¹ with hm
  have hm0 : 0 < m := Complex.normSq_pos.2 (inv_ne_zero ha)
  have hn0 : 0 < Complex.normSq a := Complex.normSq_pos.2 ha
  have h := Measure.addHaar_image_linearMap (volume : Measure ℂ) (LinearMap.mulLeft ℝ a⁻¹)
    (c.interval (Complex.normSq a * s) (Complex.normSq a * t))
  have hd : LinearMap.det (LinearMap.mulLeft ℝ a⁻¹) = m := by
    rw [hm, ← Algebra.norm_complex_apply, Algebra.norm_apply]
    rfl
  rw [hd, abs_of_pos hm0, hc _ _ (mul_le_mul_of_nonneg_left hst hn0.le), ← ENNReal.ofReal_mul hm0.le] at h
  rw [(interval_dil a c s t).resolve_right ha]
  refine h.trans (congrArg ENNReal.ofReal ?_)
  rw [hm, map_inv₀]
  field_simp

theorem map_comp_curve (A : Curve) {f g : Sph → Sph} (hf : Continuous f) (hg : Continuous g) :
    (A.map f).map g = A.map (g ∘ f) := by
  have hc : Continuous A.run := Lib.N17_2Window.continuous_run A
  with_unfolding_all exact Lib.N47_2Fin.map_ofFun (F := f ∘ A.run) (hf.comp hc).continuousOn hg.continuousOn

/-- The walks of the dilated curve at the time `r` are the dilated walks, for a curve whose rerooting is good for the
dilation. -/
theorem walk_dil {γ : ℝ} {a : ℂ} (ha : a ≠ 0) {ξ : Contour} (hξ : ξ.areaTime) (τs : ℝ ≃o ℝ) (r : ℝ)
    (H : Cov γ a (reroot ξ (τs r))) (i : Side) :
    walk (γ ^ 2) (dilate a⁻¹ (retime ξ τs)) r i = (walk (γ ^ 2) (retime ξ τs) r i).map (atInfinity (mulChart a⁻¹)) := by
  set ρ := reroot ξ (τs r) with hρ
  have hρa : ρ.areaTime := areaTime_reroot hξ _
  obtain ⟨τ', h0, h1⟩ := reroot_retime ξ τs r
  have e1 : clocked volume (reroot (retime ξ τs) r) = ρ := clocked_unique hρa τ' h0 h1
  have e2 : reroot (dilate a⁻¹ (retime ξ τs)) r = dilate a⁻¹ (retime ρ τ') := by
    rw [← h1]
    unfold reroot dilate
    congr 1
    funext u
    exact (mul_sub _ _ _).symm
  have hn0 : 0 < (Complex.normSq a)⁻¹ := inv_pos.2 (Complex.normSq_pos.2 ha)
  have e3 : clocked volume (reroot (dilate a⁻¹ (retime ξ τs)) r) = dil a ρ := by
    rw [e2]
    refine clocked_unique (areaTime_dil hρa ha) (τ'.trans (OrderIso.mulLeft₀ _ hn0)) ?_ ?_
    · show (Complex.normSq a)⁻¹ * τ' 0 = 0
      rw [h0, mul_zero]
    · unfold retime dil dilate
      congr 1
      funext u
      show a⁻¹ * ρ.η (τ' u) = a⁻¹ * ρ.η (Complex.normSq a * ((Complex.normSq a)⁻¹ * τ' u))
      rw [mul_inv_cancel_left₀ (Complex.normSq_pos.2 ha).ne']
  have hmove : ∀ (X : Curve) (z : ℂ), (X.map (atInfinity (mulChart a⁻¹))).map (translate (a⁻¹ * z)) =
      (X.map (translate z)).map (atInfinity (mulChart a⁻¹)) := fun X z => by
    have c1 : Continuous (atInfinity (mulChart a⁻¹)) := continuous_scale (inv_ne_zero ha)
    rw [map_comp_curve X c1 (Lib.N30_2Trace.continuous_translate _),
      map_comp_curve X (Lib.N30_2Trace.continuous_translate _) c1]
    congr 1
    funext w
    induction w using OnePoint.rec with
    | infty => rfl
    | coe w =>
      show pt (a⁻¹ * w + a⁻¹ * z) = pt (a⁻¹ * (w + z))
      rw [mul_add]
  unfold walk
  rw [e1, e3, H]
  cases i <;> exact hmove _ _

end MoT.Pf.S19_Scal
