import MoT.S11ZCB
import MoT.S11ZA2C
import MoT.S04L5
import MoT.S05M4A
import MoT.S05M4E

/-!
# The zoom at a point of the plane, part C: the model `G - θ log|z|` and the cone on one sample space

On `fieldSample ⊤ latC` the model `modC` is equal on the unit disk to the last-zero chart `lzC` of the cone with drift `Q - θ` (`ae_couple`, from
`S04L4.ambient_aux`). For every `b` the cone plus `b`, in the chart in which the unit disk has area one, has the law `unitCone` (`unit_law`).
`zoom_near`: the zoom of the model is on radius `R` the cone plus `b` in this chart, as soon as the area of the cone on radius `δ` exceeds `e^{-γb}`.
Text `13-roots.tex` 46 to 68.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S11ZC

open Anc S04L4
open MoT.S11ZA2 (fz measurable_fz recF mp_recF bump_zero)
open MoT.S05M4 (IsRoot root scaleOf_eq isRoot_scaleOf)

variable {γ d : ℝ}

/-! ## Good fields -/

/-- What is used of a field: its area exists off the root, and grows from `0` to `∞`. -/
structure Good (γ : ℝ) (h : PlaneField) : Prop where
  area : Sk03.AreaGood γ (restrictField deletedPlane h)
  grow : Sk04.Grows (ar γ h)

theorem Good.root {h : PlaneField} (H : Good γ h) {m : ℝ≥0∞} (h0 : 0 < m) (h1 : m < ⊤) : ∃ x, IsRoot (ar γ h) m x :=
  S05M4.root H.grow.cont H.grow.mono H.grow.zero H.grow.top h0 h1

theorem size_univ (γ : ℝ) (h : PlaneField) : discSize γ univ h = ar γ h := funext fun a => S05M4.size_disc γ h a

theorem ar_dil (hγ : γ ∈ Ioo 0 2) {h : PlaneField} (H : Sk03.AreaGood γ (restrictField deletedPlane h)) {q : ℝ} (hq : 0 < q) (a : ℝ) :
    ar γ (chg γ ⊤ (mulChart q) h) a = ar γ h (q * a) := by
  have := S05M4.disc_dil hγ H (Complex.ofReal_ne_zero.2 hq.ne') a
  rwa [size_univ, size_univ, Complex.norm_real, Real.norm_of_nonneg hq.le] at this

theorem Good.dil (hγ : γ ∈ Ioo 0 2) {h : PlaneField} (H : Good γ h) {q : ℝ} (hq : 0 < q) : Good γ (chg γ ⊤ (mulChart q) h) := by
  have hC := S05M4.conf_del (Complex.ofReal_ne_zero.2 hq.ne')
  refine ⟨?_, ?_⟩
  · rw [S03S2.rest_chg γ (conf_pos hq) le_top, ← S03S2.chg_rest γ hC le_top]
    exact (S03A4.area_chart hγ H.area hC).1
  · have G := H.grow
    rw [show ar γ (chg γ ⊤ (mulChart q) h) = fun a => ar γ h (q * a) from funext (ar_dil hγ H.area hq)]
    have hc : Continuous fun a : ℝ => q * a := continuous_const.mul continuous_id
    have hp : MapsTo (fun a : ℝ => q * a) (Ioi 0) (Ioi 0) := fun a ha => mul_pos hq ha
    refine ⟨fun x => G.fin _, G.cont.comp hc.continuousOn hp, fun a ha b hb hab => G.mono (hp ha) (hp hb) (mul_lt_mul_of_pos_left hab hq), ?_, ?_⟩
    · refine G.zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono hp⟩)
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    · exact G.top.comp (tendsto_id.const_mul_atTop hq)

/-- Adding a continuous function. -/
theorem area_add (hγ : γ ∈ Ioo 0 2) {h : PlaneField} (H : Sk03.AreaGood γ (restrictField deletedPlane h)) {u : ℂ → ℝ} (hu : Continuous u) :
    Sk03.AreaGood γ (restrictField deletedPlane (h + regular ⊤ u)) ∧ qArea γ (restrictField deletedPlane (h + regular ⊤ u)) =
      (qArea γ (restrictField deletedPlane h)).withDensity fun z => ENNReal.ofReal (Real.exp (γ * u z)) := by
  rw [S03S2.rest_add le_top, S03S2.rest_reg le_top (S03S2.loc_cont hu.continuousOn)]
  exact S03A2M.area_add hγ H hu.continuousOn

theorem ar_shift (hγ : γ ∈ Ioo 0 2) {h : PlaneField} (H : Sk03.AreaGood γ (restrictField deletedPlane h)) (c a : ℝ) :
    ar γ (shift h c) a = ENNReal.ofReal (Real.exp (γ * c)) * ar γ h a := by
  unfold ar planeArea shift
  rw [(area_add hγ H continuous_const).2, withDensity_const, Measure.smul_apply, smul_eq_mul]

theorem ofReal_exp_ne (x : ℝ) : ENNReal.ofReal (Real.exp x) ≠ 0 := (level_pos x).ne'

theorem Good.shift (hγ : γ ∈ Ioo 0 2) {h : PlaneField} (H : Good γ h) (b : ℝ) : Good γ (shift h b) := by
  refine ⟨(area_add hγ H.area continuous_const).1, ?_⟩
  have G := H.grow
  have hne := ofReal_exp_ne (γ * b)
  have hnt : ENNReal.ofReal (Real.exp (γ * b)) ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [show ar γ (IGBlueprint.shift h b) = fun a => ENNReal.ofReal (Real.exp (γ * b)) * ar γ h a from funext (ar_shift hγ H.area b)]
  refine ⟨fun x => ENNReal.mul_lt_top hnt.lt_top (G.fin x), (ENNReal.continuous_const_mul hnt).comp_continuousOn G.cont,
    fun x hx y hy hxy => (ENNReal.mul_lt_mul_iff_right hne hnt).2 (G.mono hx hy hxy), ?_, ?_⟩
  · have := ENNReal.Tendsto.const_mul G.zero (Or.inr hnt)
    rwa [mul_zero] at this
  · have := ENNReal.Tendsto.const_mul G.top (Or.inr hnt)
    rwa [ENNReal.mul_top hne] at this

/-! ## The chart in which the unit disk has area one -/

theorem unit_eq {h : PlaneField} {c : ℝ} (hc : IsRoot (ar γ h) 1 c) : unitChartC γ h = rescale γ c 0 h := by
  unfold unitChartC
  rw [size_univ, scaleOf_eq hc]

theorem chg_mul (γ : ℝ) {q c : ℝ} (hq : 0 < q) (hc : 0 < c) (h : PlaneField) :
    chg γ ⊤ (mulChart c) (chg γ ⊤ (mulChart q) h) = chg γ ⊤ (mulChart ((q * c : ℝ) : ℂ)) h := by
  rw [S05M4.chg_mul_mul γ (conf_pos hq) (conf_pos hc), Complex.ofReal_mul]

/-- This chart does not see a dilation. -/
theorem unit_dil (hγ : γ ∈ Ioo 0 2) {h : PlaneField} (H : Good γ h) {q : ℝ} (hq : 0 < q) :
    unitChartC γ (chg γ ⊤ (mulChart q) h) = unitChartC γ h := by
  obtain ⟨c, hc⟩ := H.root one_pos ENNReal.one_lt_top
  have h1 : 0 < c / q := div_pos hc.pos hq
  rw [unit_eq hc, unit_eq (hc.dil hq fun a _ => ar_dil hγ H.area hq a)]
  unfold rescale
  rw [chg_mul γ hq h1, mul_div_cancel₀ c hq.ne']

/-! ## The sample space -/

abbrev SmC : Measure (TwoSided × PlaneField) := fieldSample ⊤ latC

/-- The model `G - θ log|z|` on the sample space. -/
def modC (θ : ℝ) (p : TwoSided × PlaneField) : PlaneField :=
  (p.2 + S03F3.radFld ⊤ (bmL 1 p.1)) + regular ⊤ fun z => -θ * Real.log ‖z‖

theorem modC_law (θ : ℝ) : HasLawOn SmC (modC θ) (modelC θ) := by
  have h1 := pinned_law .cylinder (Or.inl ⟨rfl, rfl, rfl⟩)
  have h2 : MeasurePreserving (fun p : TwoSided × PlaneField => (bmL 1 p.1, p.2)) SmC ((S03F3.radLaw 1).prod (gaussField ⊤ latC)) :=
    (mp_bmL 1).prod (MeasurePreserving.id _)
  have hA := S11ZG.measurable_add_fld (U := ⊤) (regular ⊤ fun z => -θ * Real.log ‖z‖)
  have h3 : AEMeasurable (fun p : TwoSided × PlaneField => p.2 + S03F3.radFld ⊤ (bmL 1 p.1)) SmC :=
    h1.1.comp_quasiMeasurePreserving h2.quasiMeasurePreserving
  refine ⟨hA.comp_aemeasurable h3, ?_⟩
  unfold modelC
  rw [← h1.2, ← h2.map_eq, AEMeasurable.map_map_of_aemeasurable (by rw [h2.map_eq]; exact h1.1) h2.measurable.aemeasurable]
  exact (AEMeasurable.map_map_of_aemeasurable hA.aemeasurable h3).symm

/-- The last-zero chart of the cone with drift `d`, on the sample space. -/
def lzC (γ d : ℝ) (p : TwoSided × PlaneField) : PlaneField := fieldOf γ (two (hz 1 d p.1), p.2)

abbrev muF (d : ℝ) : Measure (C(ℝ, ℝ) × PlaneField) := (radF 1 d).prod (gaussField ⊤ latC)
abbrev muZ (d : ℝ) : Measure (C(ℝ, ℝ) × PlaneField) := (radZ 1 d).prod (gaussField ⊤ latC)

theorem mp_lz (d : ℝ) : MeasurePreserving (fun p : TwoSided × PlaneField => (two (hz 1 d p.1), p.2)) SmC (muZ d) := mp_sampleZ ⊤ latC 1 d

theorem measurable_lzC (γ d : ℝ) : Measurable (lzC γ d) := (measurable_fieldOf γ).comp (mp_lz d).measurable

theorem loc_logC (θ : ℝ) : LocallyIntegrableOn (fun z : ℂ => -θ * Real.log ‖z‖) (points ⊤) := (loc_log.smul (-θ)).locallyIntegrableOn _

/-- The two fields differ by a continuous function. -/
theorem ae_mod_lz (γ : ℝ) (θ : ℝ) : ∀ᵐ p ∂SmC, lzC γ (Q γ - θ) p = modC θ p + regular ⊤ (bump 1 (Q γ - θ) p.1) := by
  filter_upwards [ambient_aux γ .cylinder (α := θ), ae_lastZero_field γ ⊤ latC 1 (Q γ - θ)] with p h1 h2
  have h3 : lzC γ (Q γ - θ) p = radField γ (Anc.lastZero 1 (Q γ - θ) p.1) p.2 := h2.symm
  rw [h3, ← h1, S03S2.reg_add (loc_logC θ) (S03S2.loc_cont (continuous_bump _ _ _).continuousOn)]
  exact (add_assoc _ _ _).symm

/-! ## The cone is good -/

/-- The weight of the cone with drift `d`. -/
def wt (γ d : ℝ) : ℝ := 2 * γ * d

theorem drift_wt (hγ : γ ∈ Ioo 0 2) (d : ℝ) : coneDrift γ (wt γ d) = d := by
  have := hγ.1.ne'
  unfold coneDrift wt; field_simp

theorem wt_pos (hγ : γ ∈ Ioo 0 2) (hd : 0 < d) : 0 < wt γ d := mul_pos (mul_pos two_pos hγ.1) hd

theorem wt_eq (hγ : γ ∈ Ioo 0 2) (θ : ℝ) : wt γ (Q γ - θ) = 4 + γ ^ 2 - 2 * γ * θ := by
  have := hγ.1.ne'
  unfold wt Q QuantumZipper.Qc; field_simp; ring

/-- Almost every cone is good. Uses 3.A2 (`S05M4.ae_cone`) and 4.L5 (`S04L5.two_ends`). -/
theorem ae_cone (hγ : γ ∈ Ioo 0 2) {W : ℝ} (hW : 0 < W) : ∀ᵐ h ∂coneField γ W, Good γ h := by
  filter_upwards [S05M4.ae_cone hγ hW, (S04L5.two_ends hγ).2 W hW] with h h1 h2
  exact ⟨h1, h2⟩

theorem cone_eq (hγ : γ ∈ Ioo 0 2) (d : ℝ) : coneField γ (wt γ d) = (muF d).map (fieldOf γ) := by
  have := (firstHit_law γ .cylinder d).2
  unfold coneField
  rw [drift_wt hγ]
  exact this

theorem ae_goodF (hγ : γ ∈ Ioo 0 2) (hd : 0 < d) : ∀ᵐ q ∂muF d, Good γ (fieldOf γ q) := by
  have h := ae_cone hγ (wt_pos hγ hd)
  rw [cone_eq hγ] at h
  exact ae_of_ae_map (measurable_fieldOf γ).aemeasurable h

/-- The way back from the last-zero chart to the first-hit chart. -/
def back (q : C(ℝ, ℝ) × PlaneField) : C(ℝ, ℝ) × PlaneField := (recF q.1, dil ⊤ (fz q.1) q.2)

theorem mp_back (hd : 0 < d) : MeasurePreserving back (muZ d) (muF d) := mp_skew .cylinder (mp_recF one_pos hd) measurable_fz

theorem fieldOf_back {q : C(ℝ, ℝ) × PlaneField} (hq : Tme q.1) :
    fieldOf γ (back q) = chg γ ⊤ (mulChart (Real.exp (fz q.1))) (fieldOf γ q) := by
  have h := fieldOf_chart γ .cylinder hq (fz q.1) 0 q.2
  rw [shift_zero] at h
  exact h.symm

theorem ae_goodZ (hγ : γ ∈ Ioo 0 2) (hd : 0 < d) : ∀ᵐ q ∂muZ d, Good γ (fieldOf γ q) := by
  filter_upwards [(mp_back hd).quasiMeasurePreserving.ae (ae_goodF hγ hd), Measure.quasiMeasurePreserving_fst.ae (ae_tme_Z 1 d)] with q h1 h2
  rw [fieldOf_back h2] at h1
  have h3 := h1.dil hγ (Real.exp_pos (-fz q.1))
  rw [chg_mul γ (Real.exp_pos _) (Real.exp_pos _), ← Real.exp_add, add_neg_cancel, Real.exp_zero] at h3
  have e : mulChart ((1 : ℝ) : ℂ) = id := by
    funext z
    show ((1 : ℝ) : ℂ) * z = z
    rw [Complex.ofReal_one, one_mul]
  rwa [e, chg_id] at h3

theorem ae_good_lz (hγ : γ ∈ Ioo 0 2) (hd : 0 < d) : ∀ᵐ p ∂SmC, Good γ (lzC γ d p) :=
  (mp_lz d).quasiMeasurePreserving.ae (ae_goodZ hγ hd)

/-- **The coupling.** Almost surely the last-zero chart is good, the area of the model exists, and the two are equal on radius `1`. -/
theorem ae_couple (hγ : γ ∈ Ioo 0 2) {θ : ℝ} (hθ : θ < Q γ) :
    ∀ᵐ p ∂SmC, Good γ (lzC γ (Q γ - θ) p) ∧ Lm γ (modC θ p) ∧ near 1 (modC θ p) = near 1 (lzC γ (Q γ - θ) p) := by
  filter_upwards [ae_good_lz hγ (sub_pos.2 hθ), ae_mod_lz γ θ] with p h1 h2
  have hc := continuous_bump 1 (Q γ - θ) p.1
  refine ⟨h1, ?_, ?_⟩
  · have h3 : Lm γ (lzC γ (Q γ - θ) p + regular ⊤ (fun z => -bump 1 (Q γ - θ) p.1 z)) := (area_add hγ h1.area hc.neg).1.lim
    have e : lzC γ (Q γ - θ) p + regular ⊤ (fun z => -bump 1 (Q γ - θ) p.1 z) = modC θ p := by
      rw [h2]
      refine S03S2.fext fun φ => ?_
      rw [S03S2.add_app, S03S2.add_app, S03S2.reg_apply (S03S2.loc_cont hc.continuousOn),
        S03S2.reg_apply (g := fun z => -bump 1 (Q γ - θ) p.1 z) (S03S2.loc_cont hc.neg.continuousOn)]
      simp only [neg_mul, integral_neg]
      ring
    rwa [e] at h3
  · rw [h2, S11ZG.near_add]
    have h4 : near 1 (regular ⊤ (bump 1 (Q γ - θ) p.1)) = 0 := by
      unfold near
      rw [S03S2.rest_reg (S11ZG.ballWin_le ⊤ 1) (S03S2.loc_cont hc.continuousOn),
        S03S2.reg_congr (g := fun _ => 0) fun z hz => bump_zero 1 _ p.1 (S11ZG.mem_ballWin_top.1 hz)]
      refine S03S2.fext fun φ => ?_
      rw [S03S2.reg_apply (S03S2.loc_cont continuousOn_const)]
      simp
    rw [h4, add_zero]

/-! ## Level invariance -/

/-- **The cone plus a constant, in the chart with area one**, has the law of the cone in this chart; here for the last-zero chart. -/
theorem unit_law (hγ : γ ∈ Ioo 0 2) (hd : 0 < d) (b : ℝ) :
    SmC.map (fun p => unitChartC γ (shift (lzC γ d p) b)) = unitCone γ (wt γ d) := by
  have hF := measurable_fieldOf (U := (⊤ : Window)) γ
  have hU := measurable_unitC γ
  have hUb : Measurable fun q : C(ℝ, ℝ) × PlaneField => unitChartC γ (shift (fieldOf γ q) b) := hU.comp ((measurable_shift b).comp hF)
  have h1 : SmC.map (fun p => unitChartC γ (shift (lzC γ d p) b)) = (muZ d).map fun q => unitChartC γ (shift (fieldOf γ q) b) := by
    have h := Measure.map_map (μ := SmC) hUb (mp_lz d).measurable
    rw [(mp_lz d).map_eq] at h
    exact h.symm
  have h2 : (muZ d).map (fun q => unitChartC γ (shift (fieldOf γ q) b)) = (muF d).map fun q => unitChartC γ (shift (fieldOf γ q) b) := by
    rw [← (mp_back hd).map_eq, Measure.map_map hUb (mp_back hd).measurable]
    refine Measure.map_congr ?_
    filter_upwards [ae_goodZ hγ hd, Measure.quasiMeasurePreserving_fst.ae (ae_tme_Z 1 d)] with q hq ht
    show _ = unitChartC γ (shift (fieldOf γ (back q)) b)
    rw [fieldOf_back ht, show shift (chg γ ⊤ (mulChart (Real.exp (fz q.1))) (fieldOf γ q)) b =
      chg γ ⊤ (mulChart (Real.exp (fz q.1))) (shift (fieldOf γ q) b) from (S03S2.chg_add γ (conf_pos (Real.exp_pos _)) _ continuousOn_const).symm]
    exact (unit_dil hγ (hq.shift hγ b) (Real.exp_pos _)).symm
  have hs : MeasurePreserving (fun q : C(ℝ, ℝ) × PlaneField => (rec (-b) q.1, dil ⊤ (tau (-b) q.1) q.2)) (muF d) (muF d) :=
    mp_skew .cylinder (mp_rec one_pos hd.le (-b)) (measurable_tau (-b))
  have h3 : (muF d).map (fun q => unitChartC γ (shift (fieldOf γ q) b)) = (muF d).map fun q => unitChartC γ (fieldOf γ q) := by
    have hUF : Measurable fun q : C(ℝ, ℝ) × PlaneField => unitChartC γ (fieldOf γ q) := hU.comp hF
    conv_rhs => rw [← hs.map_eq, Measure.map_map hUF hs.measurable]
    refine Measure.map_congr ?_
    filter_upwards [ae_goodF hγ hd, Measure.quasiMeasurePreserving_fst.ae (ae_tme_F zero_le_one d)] with q hq ht
    show _ = unitChartC γ (fieldOf γ (shR (tau (-b) q.1, -b, q.1), dil ⊤ (tau (-b) q.1) q.2))
    rw [← fieldOf_chart γ .cylinder ht, neg_neg]
    exact (unit_dil hγ (hq.shift hγ b) (Real.exp_pos _)).symm
  rw [h1, h2, h3]
  unfold unitCone
  rw [cone_eq hγ, Measure.map_map hU hF]
  rfl

/-! ## The zoom -/

theorem scaleOf_single {A : ℝ → ℝ≥0∞} {r m : ℝ≥0∞} {c : ℝ} (h0 : 0 < c) (hr : ENNReal.ofReal c < r)
    (h : ∀ a, 0 < a → ENNReal.ofReal a < r → (A a = m ↔ a = c)) : scaleOf A r m = c := by
  have e : {a : ℝ | 0 < a ∧ ENNReal.ofReal a < r ∧ A a = m} = {c} := by
    ext a
    exact ⟨fun ha => (h a ha.1 ha.2.1).1 ha.2.2, fun ha => by rw [mem_singleton_iff.1 ha]; exact ⟨h0, hr, (h c h0 hr).2 rfl⟩⟩
  unfold scaleOf
  rw [e, ite_eq_left (singleton_nonempty c), csInf_singleton]

/-- **The zoom of a field which is good near the root**: there is one scale for all gauge radii `r ≥ δ`, and the zoom is on radius `R` the good field
plus `b` in the chart with area one. -/
theorem zoom_near (hγ : γ ∈ Ioo 0 2) {h h' : PlaneField} (H : Lm γ h) (H' : Good γ h') (he : near 1 h = near 1 h') {δ b : ℝ} (hδ : 0 < δ)
    (hδ1 : δ < 1) (hm : ENNReal.ofReal (Real.exp (-γ * b)) < ar γ h' δ) :
    ∃ c, 0 < c ∧ c < δ ∧ (∀ r, δ ≤ r → scaleC γ r b h = c) ∧
      ∀ r R, δ ≤ r → R * δ ≤ 1 → 0 < R → near R (zoomC γ r b h) = near R (unitChartC γ (shift h' b)) := by
  obtain ⟨c, hc⟩ := H'.root (level_pos (-γ * b)) ENNReal.ofReal_lt_top
  have hcδ : c < δ := (hc.lt δ hδ).2 hm
  have hS : ∀ r, δ ≤ r → scaleC γ r b h = c := fun r hδr => by
    refine scaleOf_single hc.pos ((ENNReal.ofReal_lt_ofReal_iff (hδ.trans_le hδr)).2 (hcδ.trans_le hδr)) fun a ha har => ?_
    have har := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha.le).1 har
    rw [size_ball H har.le]
    rcases le_or_gt a 1 with h1 | h1
    · rw [ar_local H H'.area.lim he h1]; exact ⟨hc.only a ha, fun e => e ▸ hc.eq⟩
    · refine ⟨fun e => ?_, fun e => absurd h1 (not_lt.2 (e ▸ (hcδ.trans hδ1).le))⟩
      have h2 := ar_mono γ h (hδ1.le.trans h1.le)
      rw [ar_local H H'.area.lim he hδ1.le] at h2
      exact absurd hm (not_lt.2 (h2.trans e.le))
  refine ⟨c, hc.pos, hcδ, hS, fun r R hδr hRδ hR => ?_⟩
  have hroot : IsRoot (ar γ (shift h' b)) 1 c := by
    obtain ⟨c', hc'⟩ := (H'.shift hγ b).root one_pos ENNReal.one_lt_top
    have e1 : ENNReal.ofReal (Real.exp (γ * b)) * ENNReal.ofReal (Real.exp (-γ * b)) = 1 := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; simp
    have : c = c' := hc'.only c hc.pos (by rw [ar_shift hγ H'.area, hc.eq, e1])
    exact this ▸ hc'
  have h2 : rescale γ c 0 (shift h' b) = rescale γ c b h' := by
    unfold rescale
    rw [show chg γ ⊤ (mulChart c) (shift h' b) = shift (chg γ ⊤ (mulChart c) h') b from
      S03S2.chg_add γ (conf_pos hc.pos) h' continuousOn_const, ← neg_zero, S04L4.shift_zero]
  rw [unit_eq hroot, h2, zoomC_eq, hS r hδr]
  exact rescale_near hc.pos ((mul_comm c R).le.trans ((mul_le_mul_of_nonneg_left hcδ.le hR.le).trans hRδ)) b he

end MoT.S11ZC
