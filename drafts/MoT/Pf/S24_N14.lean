import MoT.Pf.S24_N14c
import MoT.Pf.S24_N14l
import MoT.Anc_3_1
import MoT.Anc_3_text

/-!
# 24.N14: the field near the tag

The statement follows from the anchors of Section 3 (radial parts, local rules, field laws, symmetries), the
split and the translation of the pinned field, the positivity facts for rooted fields, and part (a) of the
previous node (all negative moments of the length of the upper edge).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped NNReal ENNReal Real Classical BoundedContinuousFunction

namespace MoT.Pf.S24_N14

/-- Part (a) of 24.N12: the length of the upper edge is positive and has all negative moments. -/
def H_mom (γ : ℝ) : Prop :=
  (∀ q : ℝ, 0 < q → Integrable (fun p => x0 γ p ^ (-q)) (fieldSample hWin latH)) ∧
    ∀ᵐ p ∂fieldSample hWin latH, 0 < x0 γ p

instance : IsProbabilityMeasure pi3 := by
  unfold pi3
  infer_instance

/-! ## Measurability -/

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {n k l : ℕ}

theorem meas_fld_add {f g : X → HField} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => f x + g x := by
  refine LQGMetric.measurable_distOn_iff.2 fun φ => ?_
  show Measurable fun x => f x φ + g x φ
  exact ((IGBlueprint.Lib.N25_2.measurable_eval φ).comp hf).add ((IGBlueprint.Lib.N25_2.measurable_eval φ).comp hg)

theorem aemeas_fld_add {f g : X → HField} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    AEMeasurable (fun x => f x + g x) μ := by
  refine ⟨fun x => hf.mk f x + hg.mk g x, meas_fld_add hf.measurable_mk hg.measurable_mk, ?_⟩
  filter_upwards [hf.ae_eq_mk, hg.ae_eq_mk] with x h1 h2
  rw [← h1, ← h2]

theorem aemeas_reg {W : X → ℂ → ℝ} (hW : Measurable fun p : X × ℂ => W p.1 p.2)
    (hc : ∀ᵐ x ∂μ, ContinuousOn (W x) (points hWin)) : AEMeasurable (fun x => regular hWin (W x)) μ := by
  set N := toMeasurable μ {x | ¬ ContinuousOn (W x) (points hWin)} with hN
  have hN0 : μ N = 0 := by
    rw [hN, measure_toMeasurable]
    exact ae_iff.1 hc
  refine ⟨fun x => if x ∈ N then 0 else regular hWin (W x), LQGMetric.measurable_distOn_iff.2 fun φ => ?_, ?_⟩
  · have e : (fun x => (if x ∈ N then (0 : HField) else regular hWin (W x)) φ)
        = fun x => if x ∈ N then 0 else ∫ z, W x z * φ z := by
      funext x
      split_ifs with h
      · rfl
      · exact reg_apply (by_contra fun c => h (subset_toMeasurable _ _ c)) φ
    rw [e]
    refine Measurable.ite (measurableSet_toMeasurable _ _) measurable_const ?_
    have h1 : StronglyMeasurable fun p : X × ℂ => W p.1 p.2 * φ p.2 :=
      (hW.mul (φ.continuous.measurable.comp measurable_snd)).stronglyMeasurable
    exact (h1.integral_prod_right' (ν := volume)).measurable
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with x hx
    rw [ite_eq_right hx]

theorem meas_readings {γ : ℝ} (hA : Measurable (qArea γ : HField → Measure ℂ))
    (hL : Measurable (qLen γ : HField → Measure ℝ)) (φ : Fin n → HTest) {f : Fin k → ℂ → ℝ} {g : Fin l → ℝ → ℝ}
    (hf : ∀ i, Measurable (f i)) (hg : ∀ i, Measurable (g i)) {h : X → HField} (hh : AEMeasurable h μ)
    {s : X → ℝ} (hs : AEMeasurable s μ) : AEMeasurable (fun x => readings γ φ f g (h x) (s x)) μ := by
  unfold readings
  refine AEMeasurable.prodMk (aemeasurable_pi_iff.2 fun i => ?_)
    (AEMeasurable.prodMk (aemeasurable_pi_iff.2 fun i => ?_)
      (AEMeasurable.prodMk (aemeasurable_pi_iff.2 fun i => ?_) hs))
  · exact (IGBlueprint.Lib.N25_2.measurable_eval (φ i)).comp_aemeasurable hh
  · exact ((meas_bint (hf i)).comp hA).comp_aemeasurable hh
  · exact ((meas_bint (hg i)).comp hL).comp_aemeasurable hh

theorem meas_dil2 : Measurable fun p : ℝ × HField => S03F1.comp hWin (mulChart (Real.exp (-p.1))) p.2 := by
  have hne : ∀ r : ℝ, (Real.exp (-r) : ℂ) ≠ 0 := fun r => Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
  have hmem : ∀ (r : ℝ) (z : ℂ), 0 < ((Real.exp (-r) : ℂ) * z).im ↔ 0 < z.im := fun r z => by
    rw [Complex.im_ofReal_mul]
    exact mul_pos_iff_of_pos_left (Real.exp_pos _)
  refine IGBlueprint.Lib.N4_6FieldRandom.measurable_pullAdd_family (U := hWin) (V := hWin)
    (F := fun r z => (Real.exp (-r) : ℂ) * z) (G := fun r z => z / (Real.exp (-r) : ℂ)) (b := fun _ _ => 0)
    (fun r => (differentiable_id.const_mul _).differentiableOn)
    (fun r x _ y _ h => mul_left_cancel₀ (hne r) h) (fun r z hz => (hmem r z).2 hz)
    (fun _ => continuousOn_const) (fun r z _ => mul_div_cancel_left₀ z (hne r)) (fun z => ?_) (fun z => ?_)
    measurable_const
  · have e : {r : ℝ | z ∈ (fun w => (Real.exp (-r) : ℂ) * w) '' points hWin} = {_r : ℝ | 0 < z.im} := by
      ext r
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact (hmem r w).2 hw
      · intro hz
        refine ⟨z / (Real.exp (-r) : ℂ), (hmem r _).1 ?_, mul_div_cancel₀ z (hne r)⟩
        rwa [mul_div_cancel₀ z (hne r)]
    rw [e]
    exact MeasurableSet.const _
  · exact measurable_const.div (Complex.measurable_ofReal.comp (Real.measurable_exp.comp measurable_neg))

theorem meas_hat2 (e : ℝ) : Measurable fun p : Two × ℝ => hat 2 e (0, p.1.swap) p.2 := by
  unfold hat
  refine Measurable.ite (measurableSet_le measurable_const measurable_snd) ?_ ?_
  · exact ((measurable_condPos 2 e).comp
      (Measurable.prodMk (measurable_fst.comp measurable_fst) measurable_snd.real_toNNReal)).neg
  · exact ((measurable_condPos 2 e).comp
      (Measurable.prodMk (measurable_snd.comp measurable_fst) measurable_snd.neg.real_toNNReal)).neg

/-- The field near the tag is measurable in all data. -/
theorem aemeas_near (γ m : ℝ) {H s : X → ℝ} {β : X → Two} {Z : X → HField} (hH : Measurable H)
    (hs : AEMeasurable s μ) (hβ : Measurable β) (hZ : AEMeasurable Z μ) (hfine : ∀ᵐ x ∂μ, Fine2 (β x).swap) :
    AEMeasurable (fun x => S03F1.comp hWin (mulChart (Real.exp (-H x))) (Z x)
      + regular hWin (nearC γ m (H x) (s x) (β x).swap)) μ := by
  have h0 : AEMeasurable (fun x => S03F1.comp hWin (mulChart (Real.exp (-H x))) (Z x)) μ :=
    meas_dil2.comp_aemeasurable (f := fun x => (H x, Z x)) (hH.aemeasurable.prodMk hZ)
  refine aemeas_fld_add (f := fun x => S03F1.comp hWin (mulChart (Real.exp (-H x))) (Z x))
    (g := fun x => regular hWin (nearC γ m (H x) (s x) (β x).swap)) h0 ?_
  have h1 : AEMeasurable (fun x => regular hWin (nearC γ m (H x) (hs.mk s x) (β x).swap)) μ := by
    refine aemeas_reg ?_ (hfine.mono fun x hx => (nearC_cont γ m _ _ hx).mono subset_union_left)
    have hl : Measurable fun p : X × ℂ => Real.log ‖p.2‖ :=
      Real.measurable_log.comp (measurable_norm.comp measurable_snd)
    have hH' : Measurable fun p : X × ℂ => H p.1 := hH.comp measurable_fst
    have h2 : Measurable fun p : X × ℂ => hat 2 (d γ) (0, (β p.1).swap) (min (Real.log ‖p.2‖) (H p.1)) :=
      (meas_hat2 (d γ)).comp (Measurable.prodMk (hβ.comp measurable_fst) (hl.min hH'))
    have h3 : Measurable fun p : X × ℂ => eps γ ((Real.exp (-H p.1) : ℂ) * p.2) := by
      unfold eps
      exact measurable_const.mul (Real.measurable_log.comp (measurable_norm.comp (measurable_const.add
        (((Complex.measurable_ofReal.comp (Real.measurable_exp.comp hH'.neg)).mul measurable_snd).div_const _))))
    unfold nearC
    exact (((((hs.measurable_mk.comp measurable_fst).add_const m).add h2).sub (hl.const_mul (Q γ))).add h3)
  refine h1.congr (hs.ae_eq_mk.mono fun x hx => ?_)
  show regular hWin (nearC γ m (H x) (hs.mk s x) (β x).swap) = regular hWin (nearC γ m (H x) (s x) (β x).swap)
  rw [← hx]

/-! ## The statement -/

theorem tag_eq {γ R m : ℝ} {D : TwoSided × HField → ℝ} {Y : TwoSided × HField → HField}
    (a : (TwoSided × HField) × ℝ) {β : Two} (h1 : Fine (d γ) β.1) (h2 : ∀ i, β.2 i (0 : ℝ≥0) = 0) :
    tagField γ R m D Y (a, β)
      = S03F1.comp hWin (mulChart (Real.exp (-(lastAt 2 (d γ) β.1 (maxAt γ R m) : ℝ)))) (Y a.1)
        + regular hWin (nearC γ m (lastAt 2 (d γ) β.1 (maxAt γ R m)) (D a.1 + uOf γ a) β.swap) := by
  rw [← near_eq h1 h2]
  rfl

theorem biased_ac {γ : ℝ} (hlam : 0 < lam γ) (hmom : H_mom γ) : biased γ ≪ fieldSample hWin latH := by
  set Q0 := fieldSample hWin latH with hQ0
  set w : TwoSided × HField → ℝ≥0∞ := fun p => ENNReal.ofReal (x0 γ p ^ (-lam γ)) with hw
  have hint := hmom.1 (lam γ) hlam
  have h1 : (Q0.withDensity w) univ ≠ ⊤ := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hint.lintegral_lt_top.ne
  have h2 : (Q0.withDensity w) univ ≠ 0 := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    intro c0
    have h3 := (lintegral_eq_zero_iff' hint.aemeasurable.ennreal_ofReal).1 c0
    obtain ⟨p, hp1, hp2⟩ := (h3.and hmom.2).exists
    have h4 : ENNReal.ofReal (x0 γ p ^ (-lam γ)) = 0 := hp1
    exact (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hp2 _)).ne' h4
  unfold biased prb
  rw [ite_eq_right (not_or.2 ⟨h2, h1⟩)]
  exact (withDensity_absolutelyContinuous _ _).smul_left _

theorem meas_area_len {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) (h31 : type_of% @MoT.Anc.anc_3_1) :
    Measurable (qArea γ : HField → Measure ℂ) ∧ Measurable (qLen γ : HField → Measure ℝ) := by
  refine ⟨(h31 hγ).2.2.1 hWin, ?_⟩
  have hflat : FlatEdge hWin {0}ᶜ := by
    refine ⟨isOpen_compl_singleton, fun x _ => ⟨1, one_pos, ?_⟩⟩
    rw [inter_comm]
    rfl
  have h1 := (h31 hγ).2.2.2.1 hWin {0}ᶜ hflat
  have e : (qLen γ : HField → Measure ℝ) = edgeLen γ {0}ᶜ := by
    funext h
    exact (edgeLen_half γ {0}ᶜ h).symm
  rw [e]
  exact h1

/-- 24.N14, from the anchors and the open nodes it rests on. -/
theorem n14_of (γ : ℝ) (hγ : γ ∈ Ioo √2 2) (hr : type_of% @MoT.Anc.anc_3_text_radial) (hsp : H_split)
    (htr : H_trans) (hgd : H_good) (h31 : type_of% @MoT.Anc.anc_3_1) (hfl : type_of% @MoT.Anc.anc_3_text_fields)
    (hsy : type_of% @MoT.Anc.anc_3_text_symm) (hmom : H_mom γ) :
    ∃ (D : TwoSided × HField → ℝ) (B : TwoSided × HField → HalfPath) (Y : TwoSided × HField → HField),
      Measurable D ∧ Measurable B ∧ Measurable Y ∧
      (∀ᵐ p ∂fieldSample hWin latH, restrictField halfDisk (atTag γ p) = restrictField halfDisk (Y p) +
          regular halfDisk fun z => D p + √2 * B p (-Real.log ‖z‖).toNNReal - γ * Real.log ‖z‖ + eps γ z) ∧
      (fieldSample hWin latH).map B = wiener ∧
      (fieldSample hWin latH).map Y = gaussField hWin latH ∧
      AEMeasurable (x0 γ) (fieldSample hWin latH) ∧ AEMeasurable (yOut γ) (fieldSample hWin latH) ∧
      IndepFun B (fun p => (D p, x0 γ p, yOut γ p, Y p)) (fieldSample hWin latH) ∧
      (∀ t : ℝ, Integrable (fun p => Real.exp (t * D p)) (fieldSample hWin latH)) ∧
      ∀ (m : ℝ) (n k l : ℕ) (φ : Fin n → HTest) (f : Fin k → ℂ → ℝ) (g : Fin l → ℝ → ℝ),
        (∀ i, Continuous (f i) ∧ HasCompactSupport (f i) ∧ (0 : ℂ) ∉ tsupport (f i)) →
        (∀ i, Continuous (g i) ∧ HasCompactSupport (g i) ∧ (0 : ℝ) ∉ tsupport (g i)) →
        (∀ R : ℝ, AEMeasurable (fun ω => readings γ φ f g (tagField γ R m D Y ω) (D ω.1.1 + uOf γ ω.1)) (preLaw γ)) ∧
        AEMeasurable (fun q : ℝ × (TwoSided × HField) => readings γ φ f g (beadOf γ (d γ) 2 (q.2, q.1 + m)) q.1)
          ((lawDu γ D).prod (fieldSample hWin latH)) ∧
        ∀ F : ((Fin n → ℝ) × (Fin k → ℝ) × (Fin l → ℝ) × ℝ) →ᵇ ℝ,
          Tendsto (fun R : ℝ => ∫ ω, F (readings γ φ f g (tagField γ R m D Y ω) (D ω.1.1 + uOf γ ω.1)) ∂preLaw γ) atTop
            (𝓝 (∫ q, F (readings γ φ f g (beadOf γ (d γ) 2 (q.2, q.1 + m)) q.1) ∂(lawDu γ D).prod (fieldSample hWin latH))) := by
  have h2 : (0 : ℝ) < γ := lt_trans (by positivity) hγ.1
  have hγ0 : γ ∈ Ioo (0 : ℝ) 2 := ⟨h2, hγ.2⟩
  have hb : 0 < b γ := half_pos h2
  have hd : 0 < d γ := by
    have h4 : γ ^ 2 < 4 := by nlinarith [hγ.2]
    have e : d γ = (4 - γ ^ 2) / (2 * γ) := by
      unfold d
      field_simp
      ring
    rw [e]
    exact div_pos (by linarith) (by linarith)
  have hlam : 0 < lam γ := div_pos hd hb
  obtain ⟨D, B, Y, hD, hB, hY, ha, hBlaw, hYlaw, hx0, hy, hind, hexp⟩ := n14a γ hγ hr hsp htr hgd (h31 (γ := γ)
    |> fun _ => (fun U J h => (h31 hγ0).2.2.2.1 U J h))
  refine ⟨D, B, Y, hD, hB, hY, ha, hBlaw, hYlaw, hx0, hy, hind, hexp, ?_⟩
  intro m n k l φ f g hf hg
  obtain ⟨hA, hL⟩ := meas_area_len hγ0 h31
  have hfm : ∀ i, Measurable (f i) := fun i => (hf i).1.measurable
  have hgm : ∀ i, Measurable (g i) := fun i => (hg i).1.measurable
  -- the laws
  have : IsProbabilityMeasure (gammaMeasure (lam γ) 1) := isProbabilityMeasure_gammaMeasure hlam one_pos
  have : IsProbabilityMeasure (biased γ) := by
    unfold biased
    infer_instance
  have : IsProbabilityMeasure (tagged γ) := by
    unfold tagged
    infer_instance
  set P := tagged γ with hP
  set Qm := (fieldSample hWin latH).prod (gammaMeasure (lam γ) 1) with hQm
  have hbac := biased_ac hlam hmom
  have hPQ : P ≪ Qm := hbac.prod Measure.AbsolutelyContinuous.rfl
  set Y' : (TwoSided × HField) × ℝ → HField := fun a => Y a.1 with hY'
  have hY'm : Measurable Y' := hY.comp measurable_fst
  have hQmap : Qm.map Y' = gaussField hWin latH := by
    have e : Qm.map Y' = (Qm.map Prod.fst).map Y := (Measure.map_map hY measurable_fst).symm
    rw [e, hQm, measurePreserving_fst.map_eq, hYlaw]
  set s : (TwoSided × HField) × ℝ → ℝ := fun a => D a.1 + uOf γ a with hsdef
  have hs : AEMeasurable s P := by
    have h3 : AEMeasurable (fun a : (TwoSided × HField) × ℝ => x0 γ a.1) P :=
      (hx0.mono_ac hbac).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    exact (hD.comp measurable_fst).aemeasurable.add
      ((Real.measurable_log.comp_aemeasurable (measurable_snd.aemeasurable.div h3)).const_mul _)
  have hlaw : lawDu γ D = P.map s := rfl
  have : IsProbabilityMeasure (lawDu γ D) := by
    rw [hlaw]
    infer_instance
  have : IsProbabilityMeasure (preLaw γ) := by
    unfold preLaw
    infer_instance
  -- the radial paths
  have hfine : ∀ᵐ β ∂pi3.prod pi3, Fine (d γ) β.1 ∧ ∀ i, β.2 i (0 : ℝ≥0) = 0 := by
    have h3 : ∀ᵐ β ∂pi3, ∀ i, β i (0 : ℝ≥0) = 0 := (fine_pi one_pos).mono fun β h => h.1
    exact (measurePreserving_fst.quasiMeasurePreserving.ae (fine_pi hd)).and
      (measurePreserving_snd.quasiMeasurePreserving.ae h3)
  -- the readings near the tag are measurable
  have hXm : ∀ R : ℝ, AEMeasurable (fun ω : Pre =>
      readings γ φ f g (tagField γ R m D Y ω) (D ω.1.1 + uOf γ ω.1)) (preLaw γ) := by
    intro R
    have hfine' : ∀ᵐ ω ∂preLaw γ, Fine (d γ) ω.2.1 ∧ ∀ i, ω.2.2 i (0 : ℝ≥0) = 0 :=
      measurePreserving_snd.quasiMeasurePreserving.ae hfine
    have hs' : AEMeasurable (fun ω : Pre => s ω.1) (preLaw γ) :=
      hs.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    set H : Pre → ℝ := fun ω => (lastM (d γ) (maxAt γ R m) ω.2.1 : ℝ) with hH
    have hHm : Measurable H := by
      have h4 : Measurable fun ω : Pre => (maxAt γ R m, ω.2.1) :=
        measurable_const.prodMk (measurable_fst.comp measurable_snd)
      exact measurable_coe_nnreal_real.comp
        ((meas_lastM (d γ)).comp (f := fun ω : Pre => (maxAt γ R m, ω.2.1)) h4)
    have h3 := aemeas_near (μ := preLaw γ) γ m (H := H) (s := fun ω => s ω.1) (β := fun ω => ω.2)
      (Z := fun ω => Y' ω.1) hHm hs' measurable_snd (hY'm.comp measurable_fst).aemeasurable
      (hfine'.mono fun ω h => fine_swap h.1 h.2)
    refine meas_readings hA hL φ hfm hgm (h3.congr ?_) hs'
    filter_upwards [hfine'] with ω hω
    have e : H ω = lastAt 2 (d γ) ω.2.1 (maxAt γ R m) := by
      simp only [hH, lastM_eq hω.1]
    rw [e]
    exact (tag_eq ω.1 hω.1 hω.2).symm
  -- the readings of the bead are measurable
  set ν0 := ((pi3.prod pi3).prod (gaussField hWin latH)).prod (lawDu γ D) with hν0
  set K : (Two × HField) × ℝ → (Fin n → ℝ) × (Fin k → ℝ) × (Fin l → ℝ) × ℝ :=
    fun x => readings γ φ f g (x.1.2 + regular hWin fun z => x.2 + m + w0 γ x.1.1 z) x.2 with hK
  have hfine2 : ∀ᵐ c ∂pi3.prod pi3, Fine2 c := by
    have h3 : ∀ᵐ β ∂pi3, ∀ i, β i (0 : ℝ≥0) = 0 := (fine_pi one_pos).mono fun β h => h.1
    exact (measurePreserving_fst.quasiMeasurePreserving.ae h3).and
      (measurePreserving_snd.quasiMeasurePreserving.ae h3)
  have hKm : AEMeasurable K ν0 := by
    have hfine3 : ∀ᵐ x ∂ν0, Fine2 x.1.1 :=
      (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_fst).ae hfine2
    refine meas_readings hA hL φ hfm hgm ?_ measurable_snd.aemeasurable
    refine aemeas_fld_add (measurable_snd.comp measurable_fst).aemeasurable (aemeas_reg ?_ ?_)
    · have hl : Measurable fun p : ((Two × HField) × ℝ) × ℂ => Real.log ‖p.2‖ :=
        Real.measurable_log.comp (measurable_norm.comp measurable_snd)
      have h3 : Measurable fun p : ((Two × HField) × ℝ) × ℂ => hat 2 (d γ) (0, p.1.1.1) (Real.log ‖p.2‖) :=
        (meas_hat2 (d γ)).comp (Measurable.prodMk
          (measurable_swap.comp (measurable_fst.comp (measurable_fst.comp measurable_fst))) hl)
      unfold w0
      exact ((measurable_snd.comp measurable_fst).add_const m).add (h3.sub (hl.const_mul (Q γ)))
    · filter_upwards [hfine3] with x hx
      exact continuousOn_const.add (w0_cont γ hx fun z hz => ne_zero_line (Or.inl hz))
  set e : ℝ × (TwoSided × HField) → (Two × HField) × ℝ := fun q => ((q.2.1.2, q.2.2), q.1) with he
  have hemp : MeasurePreserving e ((lawDu γ D).prod (fieldSample hWin latH)) ν0 := by
    have h3 : MeasurePreserving (Prod.map (Prod.snd : TwoSided → Two) (id : HField → HField))
        (fieldSample hWin latH) ((pi3.prod pi3).prod (gaussField hWin latH)) :=
      (measurePreserving_snd (μ := wiener) (ν := pi3.prod pi3)).prod (MeasurePreserving.id _)
    exact Measure.measurePreserving_swap.comp ((MeasurePreserving.id (lawDu γ D)).prod h3)
  have hbead : (fun q : ℝ × (TwoSided × HField) =>
      readings γ φ f g (beadOf γ (d γ) 2 (q.2, q.1 + m)) q.1) = K ∘ e := by
    funext q
    have e1 : beadOf γ (d γ) 2 (q.2, q.1 + m)
        = q.2.2 + regular hWin fun z => q.1 + m + w0 γ q.2.1.2 z := by
      unfold beadOf radField
      congr 2
      funext z
      show q.1 + m + hat 2 (d γ) q.2.1 (Real.log ‖z‖) - Q γ * Real.log ‖z‖
        = q.1 + m + (hat 2 (d γ) (0, q.2.1.2) (Real.log ‖z‖) - Q γ * Real.log ‖z‖)
      rw [add_sub_assoc]
      rfl
    show readings γ φ f g (beadOf γ (d γ) 2 (q.2, q.1 + m)) q.1 = _
    rw [e1]
    rfl
  have hbm : AEMeasurable (fun q : ℝ × (TwoSided × HField) =>
      readings γ φ f g (beadOf γ (d γ) 2 (q.2, q.1 + m)) q.1) ((lawDu γ D).prod (fieldSample hWin latH)) := by
    rw [hbead]
    refine AEMeasurable.comp_aemeasurable ?_ hemp.measurable.aemeasurable
    rwa [hemp.map_eq]
  refine ⟨hXm, hbm, fun F => ?_⟩
  -- the limit, path by path
  have hbd : ∀ {Z : Type} (_ : MeasurableSpace Z) (ν : Measure Z) [IsFiniteMeasure ν]
      (G : Z → (Fin n → ℝ) × (Fin k → ℝ) × (Fin l → ℝ) × ℝ), AEMeasurable G ν → Integrable (fun z => F (G z)) ν :=
    fun _ ν _ G hG => Integrable.of_bound (F.continuous.measurable.comp_aemeasurable hG).aestronglyMeasurable ‖F‖
      (ae_of_all _ fun z => F.norm_coe_le_norm _)
  set Λ : Two → ℝ := fun c => ∫ q : HField × ℝ, F (rd γ m c φ (obs γ m c φ f g q.1) q.2)
    ∂(gaussField hWin latH).prod (lawDu γ D) with hΛ
  have hRHS : ∫ q, F (readings γ φ f g (beadOf γ (d γ) 2 (q.2, q.1 + m)) q.1) ∂(lawDu γ D).prod (fieldSample hWin latH)
      = ∫ c, Λ c ∂pi3.prod pi3 := by
    have i1 : Integrable (fun x => F (K x)) ν0 := hbd _ ν0 K hKm
    have e1 : ∫ q, F (readings γ φ f g (beadOf γ (d γ) 2 (q.2, q.1 + m)) q.1) ∂(lawDu γ D).prod (fieldSample hWin latH)
        = ∫ x, F (K x) ∂ν0 := by
      rw [← hemp.map_eq, integral_map hemp.measurable.aemeasurable]
      · exact integral_congr_ae (ae_of_all _ fun q => congrArg F (congrFun hbead q))
      · rw [hemp.map_eq]
        exact i1.aestronglyMeasurable
    rw [e1, hν0, integral_prod _ i1, integral_prod _ i1.integral_prod_left]
    refine integral_congr_ae ?_
    filter_upwards [hfine2] with c hc
    have ho : Measurable (obs γ m c φ f g) := meas_obs hA hL m hc φ hfm hgm
    have i2 : Integrable (fun q : HField × ℝ => F (rd γ m c φ (obs γ m c φ f g q.1) q.2))
        ((gaussField hWin latH).prod (lawDu γ D)) :=
      hbd _ _ _ ((rd_cont γ m c φ).measurable.comp
        ((ho.comp measurable_fst).prodMk measurable_snd)).aemeasurable
    simp only [hΛ]
    rw [integral_prod _ i2]
    refine integral_congr_ae ?_
    filter_upwards [len_gauss (fun v hv => ae_len_neg hsy hgd hγ0 hv) h2.le,
      (h31 hγ0).1 hWin _ (hfl hγ0).2.2.2.1.1] with h hl har
    refine integral_congr_ae (ae_of_all _ fun r => ?_)
    exact congrArg F (read_bead hc φ f g hl har)
  have hswap : ∫ c, Λ c ∂pi3.prod pi3 = ∫ β, Λ β.swap ∂pi3.prod pi3 := (integral_prod_swap Λ).symm
  rw [hRHS, hswap]
  have i3 : ∀ R : ℝ, Integrable (fun ω => F (readings γ φ f g (tagField γ R m D Y ω) (D ω.1.1 + uOf γ ω.1)))
      (P.prod (pi3.prod pi3)) := fun R => hbd _ (preLaw γ) _ (hXm R)
  have hL1 : (fun R : ℝ => ∫ ω, F (readings γ φ f g (tagField γ R m D Y ω) (D ω.1.1 + uOf γ ω.1)) ∂preLaw γ)
      = fun R => ∫ β, ∫ a, F (readings γ φ f g (tagField γ R m D Y (a, β)) (s a)) ∂P ∂pi3.prod pi3 :=
    funext fun R => integral_prod_symm _ (i3 R)
  rw [hL1]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => ‖F‖) (Eventually.of_forall fun R => ?_)
    (Eventually.of_forall fun R => ae_of_all _ fun β => ?_) (integrable_const _) ?_
  · exact (i3 R).aestronglyMeasurable.prod_swap.integral_prod_right'
  · refine (norm_integral_le_of_norm_le_const (ae_of_all _ fun a => F.norm_coe_le_norm _)).trans_eq ?_
    rw [probReal_univ, mul_one]
  filter_upwards [hfine] with β hβ
  refine tendsto_iff_seq_tendsto.2 fun R hR => ?_
  set H : ℕ → ℝ := fun j => (lastAt 2 (d γ) β.1 (maxAt γ (R j) m) : ℝ) with hH
  have hHt : Tendsto H atTop atTop := by
    have h3 : Tendsto (fun j => maxAt γ (R j) m) atTop atTop :=
      ((Real.tendsto_log_atTop.comp hR).const_mul_atTop (inv_pos.2 hb)).atTop_add tendsto_const_nhds
    exact NNReal.tendsto_coe_atTop.2 ((lastAt_top hβ.1).comp h3)
  have hc : Fine2 β.swap := fine_swap hβ.1 hβ.2
  have htag : ∀ (j : ℕ) a, tagField γ (R j) m D Y (a, β)
      = S03F1.comp hWin (mulChart (Real.exp (-H j))) (Y' a) + regular hWin (nearC γ m (H j) (s a) β.swap) :=
    fun j a => tag_eq a hβ.1 hβ.2
  have hX : ∀ j, AEMeasurable (fun a => readings γ φ f g
      (S03F1.comp hWin (mulChart (Real.exp (-H j))) (Y' a) + regular hWin (nearC γ m (H j) (s a) β.swap))
      (s a)) P := fun j =>
    meas_readings hA hL φ hfm hgm (aemeas_near (μ := P) γ m (H := fun _ => H j) (s := s) (β := fun _ => β)
      (Z := Y') measurable_const hs measurable_const hY'm.aemeasurable (ae_of_all _ fun _ => hc)) hs
  have h3 := near_limit (P := P) (Q := Qm) hPQ hY'm hQmap hs h2.le m hc hA hL
    ((h31 hγ0).1 hWin _ (hfl hγ0).2.2.2.1.1) (fun v hv => ae_len_neg hsy hgd hγ0 hv) hsy.1 φ f g hf hg H hHt
    (fun j => NNReal.coe_nonneg _) hX F
  refine h3.congr fun j => ?_
  exact integral_congr_ae (ae_of_all _ fun a => by simp only [htag])

end MoT.Pf.S24_N14
