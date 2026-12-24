import MoT.S05M5B
import MoT.S08KB
import MoT.S03A6B
import MoT.Pf.S24_N11

/-!
# 25.Fl3, part A: an independent curve which misses prescribed points has no area

Text `38-flats` 88-97. `Thin γ p`: the curve of the decorated field `p` has no area, read in a countable family of
small windows (so that nothing is asked of the field at the image of the point `0` of the cone, which may lie in the open bead). `Null γ`: this
holds in almost every dilated chart; this event is Borel and does not depend on the chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S25FL3

variable {γ : ℝ}

/-- A countable base of windows in the half-plane. -/
def cell (q : (ℚ × ℚ) × ℚ) : Window := ⟨Metric.ball ⟨q.1.1, q.1.2⟩ q.2, Metric.isOpen_ball⟩ ⊓ hWin

theorem cell_le (q : (ℚ × ℚ) × ℚ) : cell q ≤ hWin := inf_le_right

theorem exists_cell {U : Set ℂ} (hU : IsOpen U) {z : ℂ} (hz : z ∈ U) (hH : z ∈ points hWin) :
    ∃ q, z ∈ points (cell q) ∧ points (cell q) ⊆ U := by
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hU z hz
  obtain ⟨r, hr0, hr⟩ := exists_rat_btwn (half_pos hε)
  have hdense : DenseRange fun q : ℚ × ℚ => (⟨q.1, q.2⟩ : ℂ) := by
    have h : DenseRange fun q : ℚ × ℚ => ((q.1 : ℝ), (q.2 : ℝ)) := Rat.denseRange_cast.prodMap Rat.denseRange_cast
    exact Complex.equivRealProdCLM.symm.surjective.denseRange.comp h Complex.equivRealProdCLM.symm.continuous
  obtain ⟨q, hq⟩ := hdense.exists_dist_lt z (show (0 : ℝ) < r by exact_mod_cast hr0)
  refine ⟨(q, r), ⟨hq, hH⟩, fun w hw => hsub ?_⟩
  have hw' : dist w ⟨q.1, q.2⟩ < r := hw.1
  rw [Metric.mem_ball]
  calc dist w z ≤ dist w ⟨q.1, q.2⟩ + dist z ⟨q.1, q.2⟩ := dist_triangle_right _ _ _
    _ < ε := by linarith

/-- The curve has no area, window by window. -/
def Thin (γ : ℝ) (p : Dec hWin 1) : Prop := ∀ q, qArea γ (restrictField (cell q) p.1) (p.2 0).finiteTrace = 0

theorem meas_thin (γ : ℝ) : MeasurableSet {p : Dec hWin 1 | Thin γ p} := by
  have h1 : MeasurableSet {q : Curve × ℂ | q.2 ∈ q.1.finiteTrace} := measurable_swap Lib.N35_4FinCho.measurableSet_finite
  have e : {p : Dec hWin 1 | Thin γ p} = ⋂ q, {p | qArea γ (restrictField (cell q) p.1) (p.2 0).finiteTrace = 0} := by
    ext p; simp [Thin]
  rw [e]
  refine MeasurableSet.iInter fun q => ?_
  exact (((measurable_pi_apply 0).comp measurable_snd).prodMk
    ((Lib.N2_3R.measurable_restrictField (cell_le q)).comp measurable_fst)) (S08K.measurableSet_null γ (cell q) h1)

/-- The event which does not depend on the chart: thin in almost every dilated chart. -/
def Null (γ : ℝ) : Set (Dec hWin 1) := {p | ∀ᵐ a : ℝ, Thin γ (mulDec γ ((Real.exp a : ℝ) : ℂ) p)}

theorem meas_pair (γ : ℝ) : MeasurableSet {q : Dec hWin 1 × ℝ | Thin γ (mulDec γ ((Real.exp q.2 : ℝ) : ℂ) q.1)} :=
  (S05M5.measurable_mulDec (Real.measurable_exp.comp measurable_snd) (fun _ => Real.exp_pos _) measurable_fst) (meas_thin γ)

theorem meas_null (γ : ℝ) : MeasurableSet (Null γ) := by
  have h2 : Measurable fun p : Dec hWin 1 => (volume : Measure ℝ) (Prod.mk p ⁻¹' {q : Dec hWin 1 × ℝ | Thin γ (mulDec γ ((Real.exp q.2 : ℝ) : ℂ) q.1)}ᶜ) :=
    measurable_measure_prodMk_left (meas_pair γ).compl
  exact h2 (measurableSet_singleton 0)

theorem null_mul {p : Dec hWin 1} (hp : p ∈ Null γ) {c : ℝ} (hc : 0 < c) : mulDec γ (c : ℂ) p ∈ Null γ := by
  have h := (measurePreserving_add_left (volume : Measure ℝ) (Real.log c)).quasiMeasurePreserving.ae hp
  refine h.mono fun a ha => ?_
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  have he : ((Real.exp a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos a).ne'
  rw [mulDec_mul γ hc0 he (conf_mul_half hc) (conf_mul_half (Real.exp_pos a)), ← Complex.ofReal_mul]
  have e : c * Real.exp a = Real.exp (Real.log c + a) := by rw [Real.exp_add, Real.exp_log hc]
  rw [e]; exact ha

theorem null_same {p q : Dec hWin 1} (h : DBead.mk γ p = DBead.mk γ q) (hq : q ∈ Null γ) : p ∈ Null γ := by
  obtain ⟨a, ha, rfl⟩ := (DBead.mk_eq_iff γ q p).1 h.symm
  exact null_mul hq ha

/-- **Tonelli.** A random curve which misses each prescribed point of the half-plane is null for every fixed field. -/
theorem ae_null (h : HField) {ν : Measure (Fin 1 → Curve)} [IsProbabilityMeasure ν] (hν : ∀ z ∈ H, ∀ᵐ c ∂ν, pt z ∉ (c 0).trace) :
    ∀ᵐ c ∂ν, (h, c) ∈ Null γ := by
  have hm : MeasurableSet {q : (Fin 1 → Curve) × ℝ | Thin γ (mulDec γ ((Real.exp q.2 : ℝ) : ℂ) (h, q.1))} :=
    ((measurable_const.prodMk measurable_fst).prodMk measurable_snd) (meas_pair γ)
  refine (Measure.ae_ae_comm (p := fun (a : ℝ) (c : Fin 1 → Curve) => Thin γ (mulDec γ ((Real.exp a : ℝ) : ℂ) (h, c)))
    (measurable_swap hm)).1 (Eventually.of_forall fun a => ?_)
  refine ae_all_iff.2 fun q => ?_
  set e := Real.exp a with he
  have he0 : 0 < e := Real.exp_pos a
  set k : Fld (cell q) := restrictField (cell q) (chg γ hWin (mulChart (e : ℂ)) h) with hk
  have hQ := S08K.area_meas γ (cell q)
  have := Pf.S24_N11.sfinite_area γ hQ
  have : SFinite (qArea γ k) := inferInstanceAs (SFinite ((⟨qArea γ, hQ⟩ : Kernel (Fld (cell q)) ℂ) k))
  have ht : ∀ (c : Curve) (z : ℂ), pt z ∈ (c.map (atInfinity (mulChart (e : ℂ)⁻¹))).trace ↔ pt ((e : ℂ) * z) ∈ c.trace := by
    intro c z
    have he' : (e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 he0.ne'
    rw [Lib.N30_2Trace.trace_map c (continuous_mulSph (inv_ne_zero he'))]
    constructor
    · rintro ⟨y, hy, hyz⟩
      have h1 := congrArg (atInfinity (mulChart (e : ℂ))) hyz
      rw [← Function.comp_apply (f := atInfinity (mulChart (e : ℂ))) (g := atInfinity _), mulSph_comp, mul_inv_cancel₀ he', mulSph_one] at h1
      exact (show y = pt ((e : ℂ) * z) from h1) ▸ hy
    · intro hy
      exact ⟨_, hy, congrArg pt (by show (e : ℂ)⁻¹ * ((e : ℂ) * z) = z; rw [inv_mul_cancel_left₀ he'])⟩
  have hs : MeasurableSet {x : ℂ × (Fin 1 → Curve) | pt ((e : ℂ) * x.1) ∉ (x.2 0).trace} :=
    (MeasurableSet.preimage Lib.N35_4FinCho.measurableSet_finite
      (((measurable_const_mul (e : ℂ)).comp measurable_fst).prodMk ((measurable_pi_apply 0).comp measurable_snd))).compl
  have h1 : ∀ᵐ z ∂qArea γ k, ∀ᵐ c ∂ν, pt ((e : ℂ) * z) ∉ (c 0).trace := by
    have h2 : ∀ᵐ z ∂qArea γ k, z ∈ points (cell q) := (Pf.S24_N11.qArea_props γ k).1
    refine h2.mono fun z hz => hν _ ?_
    exact (conf_mul_half he0).maps (cell_le q hz)
  refine ((Measure.ae_ae_comm (p := fun (z : ℂ) (c : Fin 1 → Curve) => pt ((e : ℂ) * z) ∉ (c 0).trace) hs).1 h1).mono fun c hc => ?_
  refine measure_mono_null (fun z hz => ?_) (ae_iff.1 hc)
  exact not_not.2 ((ht (c 0) z).1 hz)

/-! ## From the chart to the plane -/

theorem mem_del (z : ℂ) : z ∈ points deletedPlane ↔ z ≠ 0 := by
  show z ∈ interior ({0}ᶜ : Set ℂ) ↔ _
  rw [isOpen_compl_singleton.interior_eq]; rfl

/-- The cone field is good for the area off the mark `0`. -/
theorem good_cone (hγ : γ ∈ Ioo 0 2) (w : ℝ) : ∀ᵐ h ∂coneField γ w, Sk03.AreaGood γ (restrictField deletedPlane h) := by
  have hc : Anc.LocGFF deletedPlane ((coneField γ w).map (restrictField deletedPlane)) := by
    have h := (S03S2.marked_cone γ w).1
    rwa [S03A6B.off_eq] at h
  refine ae_of_ae_map (Lib.N2_3R.measurable_restrictField (le_top : deletedPlane ≤ ⊤)).aemeasurable ?_
  filter_upwards [S03A2.area_class hγ _ _ hc, S03A2M.class_test.1 _ _ hc] with h h1 h2
  exact ⟨h1.self.lim, h1.self.bands, h2⟩

/-- **A null curve in a chart of a plane field has no area in the plane.** The chart may cover the point `0`. -/
theorem plane_null (hγ : γ ∈ Ioo 0 2) {h : PlaneField} (H : Sk03.AreaGood γ (restrictField deletedPlane h)) {ψ : ℂ → ℂ}
    (hψ : Conf ψ hWin ⊤) {c : Fin 1 → Curve} (hp : (chg γ hWin ψ h, c) ∈ Null γ) :
    planeArea γ h (ψ '' ((c 0).finiteTrace ∩ points hWin)) = 0 := by
  obtain ⟨a, ha⟩ := (show ∀ᵐ a : ℝ, Thin γ (mulDec γ ((Real.exp a : ℝ) : ℂ) (chg γ hWin ψ h, c)) from hp).exists
  set e := Real.exp a with he
  have he0 : 0 < e := Real.exp_pos a
  have he' : (e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 he0.ne'
  set θ : ℂ → ℂ := ψ ∘ mulChart (e : ℂ) with hθ
  have hc : Conf θ hWin ⊤ := hψ.comp (conf_mul_half he0)
  set S : Set ℂ := ((c 0).map (atInfinity (mulChart (e : ℂ)⁻¹))).finiteTrace with hS
  have hSm : MeasurableSet S := ((Lib.N9_8.isClosed_trace _).preimage OnePoint.continuous_coe).measurableSet
  have hcell : ∀ q, points (cell q) ⊆ θ ⁻¹' {0}ᶜ → planeArea γ h (θ '' (S ∩ points (cell q))) = 0 := by
    intro q hq
    have hcq : Conf θ (cell q) deletedPlane :=
      ⟨hc.diff.mono (cell_le q), hc.inj.mono (cell_le q), fun z hz => (mem_del _).2 (hq hz)⟩
    have h1 : qArea γ (restrictField (cell q) (chg γ hWin (mulChart (e : ℂ)) (chg γ hWin ψ h))) S = 0 := ha q
    rw [chg_comp γ hψ (conf_mul_half he0), S03S2.rest_chg γ hc (cell_le q), ← S03S2.chg_rest γ hcq le_top] at h1
    exact ((S03A4.area_chart hγ H hcq).2 _ inter_subset_right (hSm.inter (cell q).isOpen.measurableSet)).symm.trans
      (measure_mono_null inter_subset_left h1)
  have h0 : planeArea γ h {0} = 0 :=
    measure_mono_null (fun z hz hz' => (mem_del _).1 hz' hz) (Pf.S24_N11.qArea_props γ (restrictField deletedPlane h)).1
  have hopen : IsOpen (points hWin ∩ θ ⁻¹' {0}ᶜ) := hc.diff.continuousOn.isOpen_inter_preimage hWin.isOpen isOpen_compl_singleton
  refine measure_mono_null (t := {0} ∪ ⋃ q : {q // points (cell q) ⊆ θ ⁻¹' {0}ᶜ}, θ '' (S ∩ points (cell q))) ?_
    (measure_union_null h0 (measure_iUnion_null fun q => hcell q q.2))
  rintro _ ⟨z, ⟨hz, hzH⟩, rfl⟩
  by_cases hz0 : ψ z = 0
  · exact Or.inl hz0
  set w : ℂ := (e : ℂ)⁻¹ * z with hw
  have hew : (e : ℂ) * w = z := by rw [hw, mul_inv_cancel_left₀ he']
  have hwH : w ∈ points hWin := by
    have h := (conf_mul_half (inv_pos.2 he0)).maps hzH
    rwa [Complex.ofReal_inv] at h
  have hθw : θ w = ψ z := by rw [← hew]; rfl
  have hwS : w ∈ S := by
    show pt w ∈ ((c 0).map _).trace
    rw [Lib.N30_2Trace.trace_map _ (continuous_mulSph (inv_ne_zero he'))]
    exact ⟨pt z, hz, rfl⟩
  obtain ⟨q, hq, hsub⟩ := exists_cell hopen ⟨hwH, by show θ w ∈ ({0}ᶜ : Set ℂ); rw [hθw]; exact hz0⟩ hwH
  exact Or.inr (mem_iUnion.2 ⟨⟨q, hsub.trans inter_subset_right⟩, w, ⟨hwS, hq⟩, hθw⟩)

end MoT.S25FL3
