import MoT.Pf.S17_N17_3c
import MoT.SfcCone
import MoT.Pf.S17_N1a

/-!
# N17.3, the quantum clock

`quantum_clock` is `MoT.Sfc.quantum_clock`; `n17_3_area` and `n17_3_once` are what that statement does not say. All three are
reduced to the open statements of Sections 3 and 4 used in `S17_N17_3c`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Sfc
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S17_N17_3

open MoT.Pf.S17_N17_3b

/-- A measurable version of the good area: the visited sets are taken along rational times. -/
def GoodPair (γ : ℝ) (y : PlaneField × Contour) : Prop :=
  (∀ n : ℕ, planeArea γ y.1 (Metric.closedBall 0 n) < ⊤) ∧
  (∀ᵐ x ∂planeArea γ y.1, planeArea γ y.1 {x} = 0) ∧
  (∀ (q : ℚ × ℚ) (r : ℚ), 0 < r → 0 < planeArea γ y.1 (Metric.ball ⟨q.1, q.2⟩ r)) ∧
  planeArea γ y.1 (Mu y.2) = 0 ∧ planeArea γ y.1 (Hs y.2 (Iic 0)) = ⊤ ∧ planeArea γ y.1 (Hs y.2 (Ici 0)) = ⊤

theorem meas_goodPair {γ : ℝ} (hm : Measurable (qArea γ : Fld deletedPlane → Measure ℂ)) :
    MeasurableSet {y | GoodPair γ y} := by
  obtain ⟨κ, hκ, he⟩ := sfinite hm
  have hA : ∀ h, planeArea γ h = κ h := fun h => (he h).symm
  set κ' : Kernel (PlaneField × Contour) ℂ := κ.comap Prod.fst measurable_fst with hκ'
  have hA' : ∀ y : PlaneField × Contour, planeArea γ y.1 = κ' y := fun y => hA y.1
  have hsec : ∀ S : Set ((PlaneField × Contour) × ℂ), MeasurableSet S →
      Measurable fun y => planeArea γ y.1 (Prod.mk y ⁻¹' S) := fun S hS => by
    simp only [hA']
    exact Kernel.measurable_kernel_prodMk_left hS
  have hco : ∀ S : Set ℂ, MeasurableSet S → Measurable fun y : PlaneField × Contour => planeArea γ y.1 S := fun S hS => by
    simp only [hA']
    exact κ'.measurable_coe hS
  have h1 : MeasurableSet {y : PlaneField × Contour | ∀ n : ℕ, planeArea γ y.1 (Metric.closedBall 0 n) < ⊤} := by
    simp only [setOf_forall]
    exact MeasurableSet.iInter fun n => measurableSet_lt (hco _ Metric.isClosed_closedBall.measurableSet) measurable_const
  have h2 : MeasurableSet {y : PlaneField × Contour | ∀ᵐ x ∂planeArea γ y.1, planeArea γ y.1 {x} = 0} := by
    have e : {y : PlaneField × Contour | ∀ᵐ x ∂planeArea γ y.1, planeArea γ y.1 {x} = 0} =
        {y | (κ' ×ₖ κ') y (diagonal ℂ) = 0} := by
      ext y
      have hfy : planeArea γ y.1 = κ' y := hA' y
      have : SFinite (κ' y) := inferInstance
      rw [mem_ofPred_eq, mem_ofPred_eq, Kernel.prod_apply, Measure.prod_apply isClosed_diagonal.measurableSet, hfy,
        lintegral_eq_zero_iff (measurable_measure_prodMk_left isClosed_diagonal.measurableSet)]
      have e : ∀ x : ℂ, Prod.mk x ⁻¹' diagonal ℂ = {x} := fun x => by
        ext z; simp [eq_comm]
      simp only [e]
      rfl
    rw [e]
    exact measurableSet_eq_fun ((κ' ×ₖ κ').measurable_coe isClosed_diagonal.measurableSet) measurable_const
  have h3 : MeasurableSet {y : PlaneField × Contour |
      ∀ (q : ℚ × ℚ) (r : ℚ), 0 < r → 0 < planeArea γ y.1 (Metric.ball ⟨q.1, q.2⟩ r)} := by
    simp only [setOf_forall]
    exact MeasurableSet.iInter fun q => MeasurableSet.iInter fun r => MeasurableSet.iInter fun _ =>
      measurableSet_lt measurable_const (hco _ Metric.isOpen_ball.measurableSet)
  have h4 : MeasurableSet {y : PlaneField × Contour | planeArea γ y.1 (Mu y.2) = 0} :=
    measurableSet_eq_fun (hsec {p | p.2 ∈ Mu p.1.2}
      (meas_Mu_comp (measurable_snd.comp measurable_fst) measurable_snd)) measurable_const
  have h5 : ∀ I, MeasurableSet {y : PlaneField × Contour | planeArea γ y.1 (Hs y.2 I) = ⊤} := fun I =>
    measurableSet_eq_fun (hsec {p | p.2 ∈ Hs p.1.2 I}
      ((meas_Hs I).preimage ((measurable_snd.comp measurable_fst).prodMk measurable_snd))) measurable_const
  exact h1.inter (h2.inter (h3.inter (h4.inter ((h5 _).inter (h5 _)))))

theorem goodPair_of {γ : ℝ} {y : PlaneField × Contour} (hc : y.2.proper)
    (h : MoT.Pf.S17_N17_3a.GoodArea y.2 (planeArea γ y.1)) : GoodPair γ y := by
  refine ⟨fun n => h.finite _ (isCompact_closedBall _ _), Eventually.of_forall h.noAtom,
    fun q r hr => h.pos _ Metric.isOpen_ball (Metric.nonempty_ball.2 (by exact_mod_cast hr)),
    measure_mono_null (Mu_sub hc) h.multiple, ?_, ?_⟩
  · rw [Hs_eq hc isClosed_Iic (sub_Iic 0)]; exact h.past_inf
  · rw [Hs_eq hc isClosed_Ici (sub_Ici 0)]; exact h.future_inf

theorem of_goodPair {γ : ℝ} {y : PlaneField × Contour} (hc : y.2.proper) (h : GoodPair γ y) :
    MoT.Pf.S17_N17_3a.GoodArea y.2 (planeArea γ y.1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨fun K hK => ?_, fun z => ?_, fun U hU hne => ?_, measure_mono_null (mult_sub hc.1) h4, ?_, ?_⟩
  · obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    obtain ⟨n, hn⟩ := exists_nat_ge R
    exact lt_of_le_of_lt (measure_mono (hR.trans (Metric.closedBall_subset_closedBall hn))) (h1 n)
  · by_contra hz
    obtain ⟨x, hx, hx0⟩ : ∃ x ∈ ({z} : Set ℂ), planeArea γ y.1 {x} = 0 := by
      by_contra h
      push Not at h
      exact hz (measure_mono_null (fun x (hx : x ∈ ({z} : Set ℂ)) => h x hx) (ae_iff.1 h2))
    rw [mem_singleton_iff.1 hx] at hx0
    exact hz hx0
  · obtain ⟨z, hz⟩ := hne
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hU z hz
    obtain ⟨r, hr0, hr⟩ := exists_rat_btwn (half_pos hε)
    have hdense : DenseRange fun q : ℚ × ℚ => (⟨q.1, q.2⟩ : ℂ) := by
      have h : DenseRange fun q : ℚ × ℚ => ((q.1 : ℝ), (q.2 : ℝ)) := Rat.denseRange_cast.prodMap Rat.denseRange_cast
      exact Complex.equivRealProdCLM.symm.surjective.denseRange.comp h Complex.equivRealProdCLM.symm.continuous
    obtain ⟨q, hq⟩ := hdense.exists_dist_lt z (show (0 : ℝ) < r by exact_mod_cast hr0)
    refine lt_of_lt_of_le (h3 q r (by exact_mod_cast hr0)) (measure_mono fun w hw => hsub ?_)
    rw [Metric.mem_ball] at hw ⊢
    calc dist w z ≤ dist w ⟨q.1, q.2⟩ + dist z ⟨q.1, q.2⟩ := dist_triangle_right _ _ _
      _ < ε := by linarith
  · rw [past, ← Hs_eq hc isClosed_Iic (sub_Iic 0)]; exact h5
  · rw [future, ← Hs_eq hc isClosed_Ici (sub_Ici 0)]; exact h6

/-! ## The field of the cone as a measurable map of the sample -/

theorem meas_start : MeasurableSet {b : TwoSided | Start b} := by
  have h0 : ∀ f : TwoSided → HalfPath, Measurable f → MeasurableSet {b | f b 0 = 0} := fun f hf =>
    measurableSet_eq_fun ((continuous_eval_const (0 : ℝ≥0)).measurable.comp hf) measurable_const
  have e : {b : TwoSided | Start b} = {b | b.1 0 = 0} ∩ ⋂ i, {b | b.2.1 i 0 = 0} := by
    ext b; simp only [Start, mem_ofPred_eq, mem_inter_iff, mem_iInter]
  rw [e]
  exact (h0 _ mp_fst.measurable).inter (MeasurableSet.iInter fun i => h0 _ (mp_neg i).measurable)

theorem aemeas_coneF (γ : ℝ) : ∃ F : TwoSided × PlaneField → PlaneField, Measurable F ∧
    coneF γ =ᵐ[fieldSample ⊤ latC] F := by
  classical
  set S : Set TwoSided := {b | Start b ∧ ∫⁻ z in Metric.closedBall (0 : ℂ) 1, ENNReal.ofReal |gR γ (R γ b) z| < ⊤}
    with hS
  have hSm : MeasurableSet S := by
    have h : Measurable fun b => ∫⁻ z in Metric.closedBall (0 : ℂ) 1, ENNReal.ofReal |gR γ (R γ b) z| :=
      Measurable.lintegral_prod_right' (ν := volume.restrict (Metric.closedBall (0 : ℂ) 1))
        (meas_gR γ).norm.ennreal_ofReal
    exact meas_start.inter (measurableSet_lt h measurable_const)
  set g : TwoSided → ℝ → ℝ := fun b => if b ∈ S then R γ b else fun _ => 0 with hg
  have hloc : ∀ b, LocallyIntegrableOn (gR γ (g b)) (points (⊤ : Window)) := by
    intro b
    refine LocallyIntegrable.locallyIntegrableOn ?_ _
    by_cases h : b ∈ S
    · rw [show g b = R γ b by simp [hg, h]]
      have hc := cont_R γ h.1
      refine locInt (contOn_gR γ hc) ⟨?_, ?_⟩
      · have hm : Measurable fun z : ℂ => gR γ (R γ b) z :=
          (meas_gR γ).comp measurable_prodMk_left
        exact hm.aestronglyMeasurable
      · rw [hasFiniteIntegral_iff_norm]
        simpa only [Real.norm_eq_abs] using h.2
    · rw [show g b = fun _ => 0 by simp [hg, h]]
      exact locInt0 γ
  have hae : ∀ᵐ b ∂twoSided, b ∈ S := by
    filter_upwards [ae_start, ae_int γ] with b h1 h2
    refine ⟨h1, ?_⟩
    have h := h2.2
    rw [hasFiniteIntegral_iff_norm] at h
    simpa only [Real.norm_eq_abs] using h
  refine ⟨fun p => p.2 + regular ⊤ (gR γ (g p.1)), ?_, ?_⟩
  swap
  · have h : ∀ᵐ p ∂fieldSample ⊤ latC, p.1 ∈ S := by
      unfold fieldSample
      exact Measure.quasiMeasurePreserving_fst.ae hae
    filter_upwards [h] with p hp
    show p.2 + regular ⊤ (gR γ (R γ p.1)) = p.2 + regular ⊤ (gR γ (g p.1))
    rw [show g p.1 = R γ p.1 by simp [hg, hp]]
  refine IGBlueprint.Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_
  have hev : Measurable fun p : TwoSided × PlaneField => p.2 φ :=
    (IGBlueprint.Lib.N2_3R.measurable_fld_iff.1 measurable_id φ).comp measurable_snd
  have hgm : Measurable fun x : (TwoSided × PlaneField) × ℂ => gR γ (g x.1.1) x.2 * φ x.2 := by
    have hR : Measurable fun x : (TwoSided × PlaneField) × ℂ => gR γ (R γ x.1.1) x.2 :=
      (meas_gR γ).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    have h0 : Measurable fun x : (TwoSided × PlaneField) × ℂ => gR γ (fun _ => 0) x.2 := by
      unfold gR; fun_prop
    have e : (fun x : (TwoSided × PlaneField) × ℂ => gR γ (g x.1.1) x.2) =
        fun x => if x.1.1 ∈ S then gR γ (R γ x.1.1) x.2 else gR γ (fun _ => 0) x.2 := by
      funext x
      by_cases h : x.1.1 ∈ S <;> simp [hg, h]
    refine Measurable.mul ?_ (φ.contDiff.continuous.measurable.comp measurable_snd)
    rw [e]
    exact Measurable.ite (hSm.preimage (measurable_fst.comp measurable_fst)) hR h0
  have hint : Measurable fun p : TwoSided × PlaneField => ∫ z, gR γ (g p.1) z * φ z :=
    (hgm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have e : (fun p : TwoSided × PlaneField => (p.2 + regular ⊤ (gR γ (g p.1))) φ) =
      fun p => p.2 φ + ∫ z, gR γ (g p.1) z * φ z := by
    funext p
    rw [← IGBlueprint.Lib.N25_2.regular_apply (hloc p.1)]
    rfl
  rw [e]
  exact hev.add hint

/-! ## The coupled field and curve are good -/

theorem ae_coupled {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField}
    {ξ : Ω → Contour} (hC : Coupled γ P h ξ) :
    ∀ᵐ x ∂P, MoT.Pf.S17_N17_3a.GoodArea (ξ x) (planeArea γ (h x)) ∧ (ξ x).atArea ∧ (ξ x).centered ∧
      ContourFacts (ξ x) ∧ (ξ x).atMark 0 := by
  have := hC.prob
  have := curve_prob hγ
  have hI := MoT.Pf.S17_N17_3c.inputs hγ
  have : IsProbabilityMeasure (fieldSample ⊤ latC) := by infer_instance
  have hc : ∀ᵐ x ∂P, (ξ x).atArea ∧ (ξ x).centered ∧ ContourFacts (ξ x) ∧ (ξ x).atMark 0 := by
    refine ae_of_ae_map (p := fun c : Contour => c.atArea ∧ c.centered ∧ ContourFacts c ∧ c.atMark 0) hC.curve.1 ?_
    rw [hC.curve.2]
    filter_upwards [MoT.Pf.S17_N1.n17_1 γ hγ, MoT.Pf.S17_N1.n17_1_once γ hγ 0] with c h1 h2
      using ⟨h1.1, h1.2.1, h1.2.2, h2⟩
  have hgood : ∀ᵐ x ∂P, GoodPair γ (h x, ξ x) := by
    obtain ⟨F, hF, heq⟩ := aemeas_coneF γ
    have hXm : AEMeasurable (fun x => (h x, ξ x)) P := hC.field.1.prodMk hC.curve.1
    refine ae_of_ae_map (p := fun y => GoodPair γ y) hXm ?_
    have hlaw : P.map (fun x => (h x, ξ x)) = ((fieldSample ⊤ latC).prod (curveLaw γ)).map (Prod.map F id) := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map hC.field.1 hC.curve.1).1 hC.indep, hC.field.2, hC.curve.2,
        coneField_eq, Measure.map_congr heq, ← Measure.map_prod_map _ _ hF measurable_id, Measure.map_id]
    rw [hlaw]
    refine (ae_map_iff (hF.prodMap measurable_id).aemeasurable (meas_goodPair hI.meas)).2 ?_
    have h1 := (Measure.quasiMeasurePreserving_fst (μ := fieldSample ⊤ latC) (ν := curveLaw γ)).ae heq
    have h2 := (Measure.quasiMeasurePreserving_snd (μ := fieldSample ⊤ latC) (ν := curveLaw γ)).ae
      (MoT.Pf.S17_N1.n17_1 γ hγ)
    filter_upwards [ae_good hγ hI, h1, h2] with q hq he hc'
    refine goodPair_of hc'.1.1 ?_
    show MoT.Pf.S17_N17_3a.GoodArea q.2 (planeArea γ (F q.1))
    rw [← he]
    exact hq
  filter_upwards [hgood, hc] with x hx hcx
  exact ⟨of_goodPair hcx.1.1 hx, hcx.1, hcx.2.1, hcx.2.2.1, hcx.2.2.2⟩

variable {Ω : Type} [MeasurableSpace Ω]

theorem quantum_clock (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      MeasureTime (planeArea γ (h x)) η ∧ η.proper ∧ Function.Surjective η.η ∧ η.atMark 0 ∧ η.η 0 = 0 ∧
        ∃ τ : ℝ ≃o ℝ, (∀ t, τ t = clock (planeArea γ (h x)) (ξ x) t) ∧ τ 0 = 0 ∧ ξ x = retime η τ := by
  filter_upwards [ae_coupled hγ hC] with x hx
  obtain ⟨hμ, hc, hc0, hf, h0⟩ := hx
  have H := MoT.Pf.S17_N17_3a.clock_main hc hf h0 hc0 hμ
  exact ⟨H.1, H.2.1, H.2.2.1, H.2.2.2.1, H.2.2.2.2.1, H.2.2.2.2.2.1⟩

theorem n17_3_area (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      planeArea γ (h x) = volume.map η.η ∧ MoT.ContourFacts η ∧
        planeArea γ (h x) {z | (η.η ⁻¹' {z}).Nontrivial} = 0 ∧ ∀ t, planeArea γ (h x) (MoT.Sfc.cut η t) = 0 := by
  filter_upwards [ae_coupled hγ hC] with x hx
  obtain ⟨hμ, hc, hc0, hf, h0⟩ := hx
  have H := MoT.Pf.S17_N17_3a.clock_main hc hf h0 hc0 hμ
  exact ⟨H.2.2.2.2.2.2.1, H.2.2.2.2.2.2.2.1, H.2.2.2.2.2.2.2.2.1, H.2.2.2.2.2.2.2.2.2.1⟩

theorem n17_3_once (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) (z : ℂ) :
    ∀ᵐ x ∂P, (quantumCurve γ (h x) (ξ x)).atMark z := by
  have := hC.prob
  have hz : ∀ᵐ x ∂P, (ξ x).atMark z := by
    refine ae_of_ae_map (p := fun c : Contour => c.atMark z) hC.curve.1 ?_
    rw [hC.curve.2]
    exact MoT.Pf.S17_N1.n17_1_once γ hγ z
  filter_upwards [ae_coupled hγ hC, hz] with x hx hxz
  obtain ⟨hμ, hc, hc0, hf, h0⟩ := hx
  have H := MoT.Pf.S17_N17_3a.clock_main hc hf h0 hc0 hμ
  exact H.2.2.2.2.2.2.2.2.2.2 z hxz

end MoT.Pf.S17_N17_3
