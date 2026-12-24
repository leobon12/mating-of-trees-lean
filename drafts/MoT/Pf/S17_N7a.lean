import MoT.SfcCone
import MoT.Anc_3_1
import IGBlueprint.Lib.N2_3Restrict
import IGBlueprint.Lib.N4_6FieldRandom
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N1_2Restart

/-!
# Measurability for 17.N17.7

The area measure as a function of the field, the mass it gives to the part of the plane visited by a curve between two times,
translations of fields, and the path as a point of the space of curves.

This rests on 3.1 (`MoT.Anc.anc_3_1`) for the Borel choice of the area measure.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S17_N7

open MoT MoT.Sfc MoT.Anc

/-! ### The area measure -/

/-- The annuli which cover the punctured plane. -/
def ann (n : ℤ) : Set ℂ := {z | z ≠ 0 ∧ ⌊Real.log ‖z‖⌋ = n}

theorem measurableSet_ann (n : ℤ) : MeasurableSet (ann n) :=
  (measurableSet_singleton (0 : ℂ)).compl.inter
    ((Int.measurable_floor.comp (Real.measurable_log.comp measurable_norm)) (measurableSet_singleton n))

theorem measurable_planeArea {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : Measurable (planeArea γ) :=
  ((anc_3_1 hγ).2.2.1 deletedPlane).comp (Lib.N2_3R.measurable_restrictField le_top)

theorem qArea_compl (γ : ℝ) {U : Window} (h : Fld U) : qArea γ h (points U)ᶜ = 0 := by
  unfold qArea
  split
  · rename_i H; exact H.choose_spec.1
  · simp

theorem qArea_fin (γ : ℝ) {U : Window} (h : Fld U) {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ points U) :
    qArea γ h K < ⊤ := by
  unfold qArea
  split
  · rename_i H; exact H.choose_spec.2.1 K hK hKU
  · simp

theorem points_deleted : points deletedPlane = ({0} : Set ℂ)ᶜ :=
  (isClosed_singleton.isOpen_compl).interior_eq

theorem planeArea_zero (γ : ℝ) (h : PlaneField) : planeArea γ h {0} = 0 := by
  have := qArea_compl γ (restrictField deletedPlane h)
  rwa [points_deleted, compl_compl] at this

theorem planeArea_ann (γ : ℝ) (h : PlaneField) (n : ℤ) : planeArea γ h (ann n) ≠ ⊤ := by
  set K : Set ℂ := Metric.closedBall 0 (Real.exp (n + 1)) \ Metric.ball 0 (Real.exp n) with hKdef
  have hK : IsCompact K := (isCompact_closedBall _ _).diff Metric.isOpen_ball
  have hK0 : K ⊆ points deletedPlane := by
    rw [points_deleted]
    rintro z hz (rfl : z = 0)
    exact hz.2 (Metric.mem_ball_self (Real.exp_pos _))
  have hsub : ann n ⊆ K := by
    rintro z ⟨hz, hn⟩
    have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
    have h1 := (Int.floor_eq_iff.1 hn)
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall_zero_iff, ← Real.exp_log hz']
      exact Real.exp_le_exp.2 h1.2.le
    · rw [mem_ball_zero_iff, not_lt, ← Real.exp_log hz']
      exact Real.exp_le_exp.2 h1.1
  exact ((measure_mono hsub).trans_lt (qArea_fin γ _ hK hK0)).ne

/-- The mass of a measurably moving set is measurable, for measures which are finite on every annulus. -/
theorem measurable_mass {α : Type*} [MeasurableSpace α] (μ : α → Measure ℂ) (hμ : Measurable μ)
    (h0 : ∀ a, μ a {0} = 0) (hfin : ∀ a n, μ a (ann n) ≠ ⊤) (S : Set (α × ℂ)) (hS : MeasurableSet S) :
    Measurable fun a => μ a (Prod.mk a ⁻¹' S) := by
  have hsum : ∀ a (T : Set ℂ), MeasurableSet T → μ a T = ∑' n : ℤ, μ a (T ∩ ann n) := by
    intro a T hT
    have hu : T ∩ ({0} : Set ℂ)ᶜ = ⋃ n : ℤ, T ∩ ann n := by
      ext z
      simp only [mem_inter_iff, mem_compl_iff, mem_singleton_iff, mem_iUnion]
      exact ⟨fun h => ⟨_, h.1, h.2, rfl⟩, fun ⟨_, h1, h2, _⟩ => ⟨h1, h2⟩⟩
    rw [← measure_iUnion, ← hu]
    · exact (measure_inter_conull (by rw [compl_compl]; exact h0 a)).symm
    · intro m n hmn
      exact disjoint_left.2 fun z hm hn => hmn (hm.2.2.symm.trans hn.2.2)
    · exact fun n => hT.inter (measurableSet_ann n)
  have key : ∀ n : ℤ, Measurable fun a => μ a (Prod.mk a ⁻¹' S ∩ ann n) := by
    intro n
    have hm : Measurable fun a => μ a (ann n) := (Measure.measurable_coe (measurableSet_ann n)).comp hμ
    let κ : Kernel α ℂ := ⟨fun a => (μ a (ann n))⁻¹ • (μ a).restrict (ann n), by
      refine Measure.measurable_of_measurable_coe _ fun T hT => ?_
      simp only [Measure.smul_apply, Measure.restrict_apply hT, smul_eq_mul]
      exact hm.inv.mul ((Measure.measurable_coe (hT.inter (measurableSet_ann n))).comp hμ)⟩
    haveI : IsFiniteKernel κ := by
      refine ⟨⟨1, ENNReal.one_lt_top, fun a => ?_⟩⟩
      change ((μ a (ann n))⁻¹ • (μ a).restrict (ann n)) univ ≤ 1
      rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
      exact ENNReal.inv_mul_le_one _
    have e : (fun a => μ a (Prod.mk a ⁻¹' S ∩ ann n)) = fun a => μ a (ann n) * κ a (Prod.mk a ⁻¹' S) := by
      funext a
      change _ = μ a (ann n) * ((μ a (ann n))⁻¹ • (μ a).restrict (ann n)) (Prod.mk a ⁻¹' S)
      rw [Measure.smul_apply, Measure.restrict_apply (measurable_prodMk_left hS), smul_eq_mul, ← mul_assoc]
      by_cases hz : μ a (ann n) = 0
      · rw [measure_mono_null inter_subset_right hz, hz]
        simp
      · rw [ENNReal.mul_inv_cancel hz (hfin a n), one_mul]
    rw [e]
    exact hm.mul (Kernel.measurable_kernel_prodMk_left hS)
  have e : (fun a => μ a (Prod.mk a ⁻¹' S)) = fun a => ∑' n : ℤ, μ a (Prod.mk a ⁻¹' S ∩ ann n) :=
    funext fun a => hsum a _ (measurable_prodMk_left hS)
  rw [e]
  exact Measurable.tsum key

/-! ### The visited set and the clock -/

/-- The closure of the points visited at the rational times between `s` and `t`. -/
def vis (c : ℚ → ℂ) (s t : ℝ) : Set ℂ := closure (c '' {q : ℚ | (q : ℝ) ∈ Icc s t})

theorem vis_eq {c : ℝ → ℂ} (hc : Continuous c) {s t : ℝ} (hst : s < t) :
    vis (fun q => c q) s t = c '' Icc s t := by
  apply subset_antisymm
  · refine closure_minimal ?_ (isCompact_Icc.image hc).isClosed
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨q, hq, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    have h1 : Icc s t ⊆ closure (Ioo s t ∩ range ((↑) : ℚ → ℝ)) := by
      rw [← closure_Ioo hst.ne]
      exact closure_minimal (Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo) isClosed_closure
    have h2 := image_closure_subset_closure_image hc (mem_image_of_mem c (h1 hx))
    refine closure_mono ?_ h2
    rintro _ ⟨_, ⟨hy, q, rfl⟩, rfl⟩
    exact ⟨q, Ioo_subset_Icc_self hy, rfl⟩

theorem vis_zero (c : ℝ → ℂ) : vis (fun q => c q) 0 0 = c '' Icc 0 0 := by
  have e : {q : ℚ | (q : ℝ) ∈ Icc (0 : ℝ) 0} = {0} := by
    ext q
    simp
  rw [vis, e, image_singleton, closure_singleton, Icc_self, image_singleton, Rat.cast_zero]

/-- The clock read from the values of the curve at rational times. -/
def qclock (μ : Measure ℂ) (c : ℚ → ℂ) (t : ℝ) : ℝ :=
  if 0 ≤ t then (μ (vis c 0 t)).toReal else -(μ (vis c t 0)).toReal

theorem qclock_eq (μ : Measure ℂ) (c : Contour) (hc : Continuous c.η) (t : ℝ) :
    qclock μ (fun q => c.η q) t = clock μ c t := by
  unfold qclock clock Contour.interval
  split_ifs with ht
  · rcases ht.lt_or_eq with h | rfl
    · rw [vis_eq hc h]
    · rw [vis_zero]
  · rw [vis_eq hc (not_le.1 ht)]

theorem measurableSet_vis {α : Type*} [MeasurableSpace α] (c : α → ℚ → ℂ) (hc : ∀ q, Measurable fun a => c a q) (s t : ℝ) :
    MeasurableSet {p : α × ℂ | p.2 ∈ vis (c p.1) s t} := by
  have e : {p : α × ℂ | p.2 ∈ vis (c p.1) s t} =
      ⋂ k : ℕ, ⋃ q ∈ {q : ℚ | (q : ℝ) ∈ Icc s t}, {p : α × ℂ | dist p.2 (c p.1 q) < 1 / (k + 1)} := by
    ext p
    simp only [vis, mem_setOf_eq, mem_iInter, mem_iUnion, Metric.mem_closure_iff]
    constructor
    · intro h k
      obtain ⟨_, ⟨q, hq, rfl⟩, hd⟩ := h (1 / (k + 1)) (by positivity)
      exact ⟨q, hq, hd⟩
    · intro h ε hε
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      obtain ⟨q, hq, hd⟩ := h k
      exact ⟨_, mem_image_of_mem _ hq, hd.trans hk⟩
  rw [e]
  refine MeasurableSet.iInter fun k => MeasurableSet.biUnion (to_countable _) fun q _ => ?_
  exact measurableSet_lt (measurable_snd.dist ((hc q).comp measurable_fst)) measurable_const

theorem measurable_qclock {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {α : Type*} [MeasurableSpace α] (g : α → PlaneField)
    (hg : Measurable g) (c : α → ℚ → ℂ) (hc : ∀ q, Measurable fun a => c a q) (t : ℝ) :
    Measurable fun a => qclock (planeArea γ (g a)) (c a) t := by
  have key : ∀ s u : ℝ, Measurable fun a => (planeArea γ (g a) (vis (c a) s u)).toReal := fun s u =>
    (measurable_mass (fun a => planeArea γ (g a)) ((measurable_planeArea hγ).comp hg) (fun a => planeArea_zero γ _)
      (fun a n => planeArea_ann γ _ n) _ (measurableSet_vis c hc s u)).ennreal_toReal
  unfold qclock
  split_ifs
  · exact key 0 t
  · exact (key t 0).neg

/-! ### Translations of fields -/

theorem corr_add (γ : ℝ) (a : ℂ) : corr γ (fun z => z + a) = fun _ => 0 := by
  funext z
  have h : deriv (fun w : ℂ => w + a) z = 1 := ((hasDerivAt_id z).add_const a).deriv
  simp [corr, h]

theorem measurable_translate (γ : ℝ) :
    Measurable fun p : ℂ × PlaneField => (chg γ ⊤ (fun z => z + p.1) p.2 : PlaneField) := by
  have e : (fun p : ℂ × PlaneField => (chg γ ⊤ (fun z => z + p.1) p.2 : PlaneField)) =
      fun p => pullAdd ⊤ (fun z => z + p.1) (fun _ => 0) p.2 := by
    funext p
    rw [chg, corr_add]
  rw [e]
  refine Lib.N4_6FieldRandom.measurable_pullAdd_family (Ω := ℂ) (U := ⊤) (V := ⊤) (F := fun a z => z + a)
    (G := fun a w => w - a) (b := fun _ _ => 0) (fun a => (differentiable_id.add_const a).differentiableOn)
    (fun a => (add_left_injective a).injOn) (fun a _ _ => trivial) (fun _ => continuousOn_const)
    (fun a z _ => add_sub_cancel_right z a) (fun z => ?_) (fun z => measurable_const.sub measurable_id)
    measurable_const
  have e2 : {a : ℂ | z ∈ (fun w => w + a) '' points (⊤ : Window)} = univ :=
    eq_univ_of_forall fun a => ⟨z - a, trivial, sub_add_cancel z a⟩
  rw [e2]
  exact MeasurableSet.univ

/-! ### The path as a curve -/

/-- The path on the unit interval, extended by the point at infinity. -/
def lp (c : ℝ → ℂ) (u : ℝ) : Sph := if u ∈ Ioo (0 : ℝ) 1 then pt (c (Real.log (u / (1 - u)))) else pole

theorem loop_eq_lp (c : Contour) : loop c = Curve.ofFun (lp c.η) := rfl

theorem tendsto_logit_zero : Tendsto (fun u : ℝ => Real.log (u / (1 - u))) (𝓝[>] 0) atBot := by
  refine Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · have h : ContinuousAt (fun u : ℝ => u / (1 - u)) 0 :=
      continuousAt_id.div (continuousAt_const.sub continuousAt_id) (by norm_num)
    simpa using h.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with u hu
    exact div_pos hu.1 (sub_pos.2 hu.2)

theorem tendsto_logit_one : Tendsto (fun u : ℝ => Real.log (u / (1 - u))) (𝓝[<] 1) atTop := by
  refine Real.tendsto_log_atTop.comp ?_
  have h1 : Tendsto (fun u : ℝ => 1 - u) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : ContinuousAt (fun u : ℝ => 1 - u) 1 := continuousAt_const.sub continuousAt_id
      simpa using h.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u (hu : u < 1)
      exact sub_pos.2 hu
  have h2 : Tendsto (fun u : ℝ => u) (𝓝[<] 1) (𝓝 1) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  simp only [div_eq_mul_inv]
  exact h2.pos_mul_atTop zero_lt_one (tendsto_inv_nhdsGT_zero.comp h1)

theorem continuous_lp {c : Contour} (hc : c.proper) : Continuous (lp c.η) := by
  have hin : ∀ u ∈ Ioo (0 : ℝ) 1, ContinuousAt (lp c.η) u := by
    intro u hu
    have hpt : Continuous (fun t => pt (c.η t)) := continuous_iff_continuousAt.2 fun t =>
      ((show Continuous pt from OnePoint.continuous_coe).comp hc.1).continuousAt
    have hL : ContinuousAt (fun v : ℝ => Real.log (v / (1 - v))) u :=
      (continuousAt_id.div (continuousAt_const.sub continuousAt_id) (sub_pos.2 hu.2).ne').log
        (div_pos hu.1 (sub_pos.2 hu.2)).ne'
    refine (hpt.continuousAt.comp hL).congr ?_
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with v hv
    exact (if_pos hv).symm
  have hout : ∀ u, u ∉ Ioo (0 : ℝ) 1 → lp c.η u = pole := fun u hu => if_neg hu
  have hbot : Tendsto (lp c.η) (𝓝[>] 0) (𝓝 pole) := by
    refine (hc.2.1.comp tendsto_logit_zero).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with v hv
    exact (if_pos hv).symm
  have htop : Tendsto (lp c.η) (𝓝[<] 1) (𝓝 pole) := by
    refine (hc.2.2.comp tendsto_logit_one).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with v hv
    exact (if_pos hv).symm
  have hconst : ∀ (u : ℝ) (s : Set ℝ), s ⊆ (Ioo (0 : ℝ) 1)ᶜ → u ∉ Ioo (0 : ℝ) 1 →
      Tendsto (lp c.η) (𝓝[s] u) (𝓝 (lp c.η u)) := by
    intro u s hs hu
    rw [hout u hu]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with v hv
    exact (hout v (hs hv)).symm
  refine continuous_iff_continuousAt.2 fun u => ?_
  by_cases hu : u ∈ Ioo (0 : ℝ) 1
  · exact hin u hu
  rcases lt_trichotomy u 0 with h | rfl | h
  · have := hconst u (Iio 0) (fun v (hv : v < 0) h => (h.1.trans hv).false) hu
    rwa [nhdsWithin_eq_nhds.2 (Iio_mem_nhds h)] at this
  · rw [ContinuousAt, ← nhdsLE_sup_nhdsGT (0 : ℝ), tendsto_sup]
    refine ⟨hconst 0 (Iic 0) (fun v (hv : v ≤ 0) h => (h.1.trans_le hv).false) hu, ?_⟩
    rw [hout 0 hu]
    exact hbot
  rcases (not_lt.1 fun h1 => hu ⟨h, h1⟩).lt_or_eq with h1 | rfl
  · have := hconst u (Ioi 1) (fun v (hv : 1 < v) h => (h.2.trans hv).false) hu
    rwa [nhdsWithin_eq_nhds.2 (Ioi_mem_nhds h1)] at this
  · rw [ContinuousAt, ← nhdsLT_sup_nhdsGE (1 : ℝ), tendsto_sup]
    refine ⟨?_, hconst 1 (Ici 1) (fun v (hv : 1 ≤ v) h => (h.2.trans_le hv).false) hu⟩
    rw [hout 1 hu]
    exact htop

section

attribute [-instance] curveTopology

theorem measurable_ofRaw : Measurable (Curve.ofRaw : RawCurve → Curve) := by
  let _ := Lib.CurveBorel.sphMetric
  exact Lib.CurveBorel.continuous_ofRaw.measurable

end

local instance : BorelSpace Sph := ⟨rfl⟩

local instance : SecondCountableTopology Sph := Lib.CurveBorel.sph_secondCountable

/-- A measurable family of proper paths gives a measurable family of curves. -/
theorem measurable_loop {α : Type*} [MeasurableSpace α] (c : α → Contour) (hc : ∀ a, (c a).proper)
    (hm : ∀ t : α → ℝ, Measurable t → Measurable fun a => (c a).η (t a)) : Measurable fun a => loop (c a) := by
  let R : α → RawCurve := fun a =>
    ⟨fun u => lp (c a).η u, (continuous_lp (hc a)).comp continuous_subtype_val⟩
  have e : (fun a => loop (c a)) = fun a => Curve.ofRaw (R a) := by
    funext a
    exact Lib.N1_2.ofFun_eq_ofRaw (q := R a) fun u => rfl
  rw [e]
  have h2 : Measurable R := by
    refine ContinuousMap.measurable_iff_eval.2 fun u => ?_
    change Measurable fun a => lp (c a).η u
    unfold lp
    split_ifs
    · exact (show Continuous pt from OnePoint.continuous_coe).measurable.comp (hm _ measurable_const)
    · exact measurable_const
  exact measurable_ofRaw.comp h2

end MoT.Pf.S17_N7
