import MoT.Pf.S18_N4base
import MoT.Pf.S18_N4wb
import MoT.Pf.S18_N4wc
import MoT.Pf.S17_N4
import MoT.Pf.S17_N17_5

/-!
# The two clauses for the walk from a fixed point, for the pinned field

The clauses are known for the walk from `0` on the cone (`ae_Gw`). Here they are carried, in turn, to the Lebesgue start
of 17.N17.5, to the radial frame of the pinned field, to the pinned field itself, and by a translation to the walk from a
point `z`, for the field `G - γ log|· - z|` (`ae_at`). The translation is used in place of re-rooting.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S18_N4wd

open LQGMetric LQGMetric.CircleAvg
open IGBlueprint IGBlueprint.Lib MoT.Sfc MoT.Anc MoT.Lev MoT.Pf.S17_N17_2 MoT.Pf.S18_N4

/-- The pinned whole-plane field. -/
def pinned : Measure PlaneField := gaussField ⊤ MoT.Pf.S17_N4.K

/-- The singularity `-γ log|· - z|`. -/
def lz (γ : ℝ) (z w : ℂ) : ℝ := -γ * Real.log ‖w - z‖

theorem li_lz (γ : ℝ) (z : ℂ) : LocallyIntegrable (lz γ z) volume :=
  (MoT.Pf.S17_N4.locInt_log_sub z).smul (-γ)

theorem isProb_pinned : IsProbabilityMeasure pinned := MoT.Pf.S17_N4.isGauss_K.1

/-! ### Adding a function -/

theorem measurable_add (k : PlaneField) : Measurable fun g : PlaneField => g + k := by
  refine LQGMetric.measurable_distOn_iff.2 fun φ => ?_
  have h : Measurable fun g : PlaneField => g φ := LQGMetric.measurable_distOn_iff.1 measurable_id φ
  exact h.add_const (k φ)

/-- A constant added to the field does not matter, for a curve from `0` which does not return. -/
theorem good2_const {γ : ℝ} (hγ : 0 < γ) {k : PlaneField} {A : Curve} (c : ℝ)
    (hnr : ∀ a ∈ unitInterval, A.run a = pt 0 → a = 0) (hg : Good2 γ k A (pt 0)) :
    Good2 γ (k + regular ⊤ fun _ => c) A (pt 0) :=
  MoT.Pf.S18_N4wb.good2_add hγ (f := fun _ => c) measurable_const (locallyIntegrable_const c) continuousOn_const
    ⟨c, 1, one_pos, fun _ _ _ => le_rfl⟩ ⟨c, 0, fun _ _ => le_rfl⟩ hnr hg

theorem add_const_cancel (g : PlaneField) (c : ℝ) :
    (g + regular ⊤ fun _ => c) + regular ⊤ (fun _ => -c) = g := by
  have h : regular (⊤ : Window) (fun _ => c) + regular ⊤ (fun _ => -c) = 0 := by
    refine IGBlueprint.Lib.N25_2.fld_ext fun φ => ?_
    change regular ⊤ (fun _ => c) φ + regular ⊤ (fun _ => -c) φ = 0
    rw [IGBlueprint.Lib.N25_2.regular_apply ((locallyIntegrable_const c).locallyIntegrableOn _),
      IGBlueprint.Lib.N25_2.regular_apply ((locallyIntegrable_const (-c)).locallyIntegrableOn _)]
    simp only [neg_mul, integral_neg, add_neg_cancel]
  rw [add_assoc, h, add_zero]

theorem ae_nr (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    ∀ᵐ c ∂curveLaw γ, ∀ i, ∀ a ∈ unitInterval, (rootWalk (γ ^ 2) i c).run a = pt 0 → a = 0 := by
  have h : ∀ i, ∀ᵐ c ∂curveLaw γ, ∀ a ∈ unitInterval, (rootWalk (γ ^ 2) i c).run a = pt 0 → a = 0 := fun i =>
    (MoT.Pf.S18_N4wc.ae_walk_avoids γ hγ i one_ne_zero).mono fun _ h => h.1
  filter_upwards [h .left, h .right] with c hl hr i
  cases i
  · exact hl
  · exact hr

variable (γ : ℝ) (hγ : γ ∈ Ioo 0 2) [IsProbabilityMeasure (coneField γ (4 - γ ^ 2))]
  [IsProbabilityMeasure (curveLaw γ)]

include hγ

/-! ### The cone -/

theorem ae_cone : ∀ᵐ p ∂(coneField γ (4 - γ ^ 2)).prod (curveLaw γ),
    ∀ i, Good2 γ p.1 (rootWalk (γ ^ 2) i p.2) (pt 0) := by
  have hwit : ∀ᵐ p ∂(coneField γ (4 - γ ^ 2)).prod (curveLaw γ),
      ∀ i, Wit γ i p.2 (rootWalk (γ ^ 2) i p.2) :=
    (Measure.quasiMeasurePreserving_snd (μ := coneField γ (4 - γ ^ 2)) (ν := curveLaw γ)).ae (ae_wit hγ)
  filter_upwards [ae_Gw γ hγ, hwit] with p h1 h2 i
  obtain ⟨B, hB, hg⟩ := h1 i
  rwa [wit_unique hB (h2 i)] at hg

/-! ### The Lebesgue start -/

theorem sfinite_start : SFinite (MoT.Pf.S17_N17_5.lebesgueStart γ) := by
  haveI := isProb_pinned
  unfold MoT.Pf.S17_N17_5.lebesgueStart modelC
  unfold pinned MoT.Pf.S17_N4.K at this
  infer_instance

theorem frame_facts : AEMeasurable (MoT.Pf.S17_N17_5.frameTime γ) (MoT.Pf.S17_N17_5.lebesgueStart γ) ∧
    AEMeasurable (MoT.Pf.S17_N17_5.frameField γ) (MoT.Pf.S17_N17_5.lebesgueStart γ) ∧
    (MoT.Pf.S17_N17_5.lebesgueStart γ).map (MoT.Pf.S17_N17_5.frameField γ) ≪ coneField γ (4 - γ ^ 2) := by
  have h := (MoT.Pf.S17_N17_5.n17_5 γ hγ).2
  have hQ : 0 < Q γ - γ := by
    have h0 := hγ.1
    have h1 : γ / 2 < 2 / γ := by
      rw [div_lt_div_iff₀ two_pos h0]
      nlinarith [hγ.2]
    unfold Q QuantumZipper.Qc
    linarith
  set c : Measure ℝ := ENNReal.ofReal (Q γ - γ) • volume with hc
  have huniv : (c.prod (coneField γ (4 - γ ^ 2))) univ = ⊤ := by
    rw [← univ_prod_univ, Measure.prod_prod, measure_univ (μ := coneField γ (4 - γ ^ 2)), mul_one, hc,
      Measure.smul_apply, Real.volume_univ, smul_eq_mul, ENNReal.mul_top (ENNReal.ofReal_pos.2 hQ).ne']
  have hp : AEMeasurable (fun h => (MoT.Pf.S17_N17_5.frameTime γ h, MoT.Pf.S17_N17_5.frameField γ h))
      (MoT.Pf.S17_N17_5.lebesgueStart γ) := by
    by_contra hn
    rcases eq_or_ne (MoT.Pf.S17_N17_5.lebesgueStart γ) 0 with h0 | h0
    · have h1 := congrArg (fun m : Measure (ℝ × PlaneField) => m univ) h
      simp only [h0, Measure.map_zero, Measure.coe_zero, Pi.zero_apply, huniv] at h1
      exact ENNReal.zero_ne_top h1
    · rw [Measure.map_of_not_aemeasurable_of_ne_zero hn h0] at h
      have h1 := congrArg (fun m : Measure (ℝ × PlaneField) => m univ) h
      simp only [measure_univ, huniv] at h1
      exact ENNReal.one_ne_top h1
  have hf : AEMeasurable (MoT.Pf.S17_N17_5.frameField γ) (MoT.Pf.S17_N17_5.lebesgueStart γ) := hp.snd
  refine ⟨hp.fst, hf, ?_⟩
  have e : (MoT.Pf.S17_N17_5.lebesgueStart γ).map (MoT.Pf.S17_N17_5.frameField γ)
      = c univ • coneField γ (4 - γ ^ 2) := by
    rw [← Measure.map_snd_prod, ← h, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hp]
    rfl
  rw [e]
  exact Measure.smul_absolutelyContinuous

theorem ae_frame : ∀ᵐ p ∂(MoT.Pf.S17_N17_5.lebesgueStart γ).prod (curveLaw γ),
    ∀ i, Good2 γ p.1 ((rootWalk (γ ^ 2) i p.2).map (dil (MoT.Pf.S17_N17_5.frameTime γ p.1))) (pt 0) := by
  haveI := sfinite_start γ hγ
  obtain ⟨-, hf, hac⟩ := frame_facts γ hγ
  set L := MoT.Pf.S17_N17_5.lebesgueStart γ with hL
  set f := hf.mk _ with hfdef
  have hfm : Measurable f := hf.measurable_mk
  have h1 : ∀ᵐ p ∂(L.map f).prod (curveLaw γ), ∀ i, Good2 γ p.1 (rootWalk (γ ^ 2) i p.2) (pt 0) := by
    rw [← Measure.map_congr hf.ae_eq_mk]
    exact (hac.prod Measure.AbsolutelyContinuous.rfl).ae_le (ae_cone γ hγ)
  have e : (L.map f).prod (curveLaw γ) = (L.prod (curveLaw γ)).map (Prod.map f id) := by
    rw [← Measure.map_prod_map _ _ hfm measurable_id, Measure.map_id]
  rw [e] at h1
  have h2 := ae_of_ae_map (hfm.prodMap measurable_id).aemeasurable h1
  have h3 : ∀ᵐ p ∂L.prod (curveLaw γ), MoT.Pf.S17_N17_5.frameField γ p.1 = f p.1 :=
    (Measure.quasiMeasurePreserving_fst (μ := L) (ν := curveLaw γ)).ae hf.ae_eq_mk
  filter_upwards [h2, h3] with p hp he i
  have hg : Good2 γ (MoT.Pf.S17_N17_5.frameField γ p.1) (rootWalk (γ ^ 2) i p.2) (pt 0) := by
    rw [he]
    exact hp i
  have e0 : (fun z : ℂ => (Real.exp (MoT.Pf.S17_N17_5.frameTime γ p.1) : ℂ) * z)
      = fun z => (Real.exp (MoT.Pf.S17_N17_5.frameTime γ p.1) : ℂ) * z + 0 := by
    funext z
    rw [add_zero]
  unfold MoT.Pf.S17_N17_5.frameField at hg
  rw [e0] at hg
  exact good2_move (Complex.ofReal_ne_zero.2 (Real.exp_ne_zero _)) hg

omit hγ [IsProbabilityMeasure (coneField γ (4 - γ ^ 2))] [IsProbabilityMeasure (curveLaw γ)] in
/-- Two measurable functions on a product which agree on almost every point of every section agree almost
everywhere. -/
theorem ae_prod_eq {α β M : Type*} [MeasurableSpace α] [MeasurableSpace β] [MetricSpace M] [MeasurableSpace M]
    [OpensMeasurableSpace M] [SecondCountableTopology M] {μ : Measure α} {ν : Measure β} [SFinite ν]
    {F G : α × β → M} (hF : Measurable F) (hG : Measurable G) (h : ∀ a, ∀ᵐ b ∂ν, F (a, b) = G (a, b)) :
    ∀ᵐ p ∂μ.prod ν, F p = G p := by
  have hE : MeasurableSet {p : α × β | dist (F p) (G p) = 0} :=
    measurableSet_eq_fun (hF.dist hG) measurable_const
  have h1 : ∀ᵐ p ∂μ.prod ν, dist (F p) (G p) = 0 :=
    (Measure.ae_prod_iff_ae_ae hE).2 (Eventually.of_forall fun a => (h a).mono fun b hb => by rw [hb, dist_self])
  exact h1.mono fun p hp => dist_eq_zero.1 hp

omit [IsProbabilityMeasure (coneField γ (4 - γ ^ 2))] in
/-- Dilating the contour by a factor read off from another variable, and then the curve back. -/
theorem ae_back (L : Measure PlaneField) [SFinite L] (T : PlaneField → ℝ) (hT : Measurable T) (i : Side) :
    ∀ᵐ p ∂L.prod (curveLaw γ),
      (rootWalk (γ ^ 2) i (Hm (-(T p.1)) p.2)).map (dil (T p.1)) = rootWalk (γ ^ 2) i p.2 := by
  have hk : flowing (γ ^ 2) := flowing_sq hγ
  have hcont : ∀ᵐ c ∂curveLaw γ, Continuous c.η :=
    (ae_md (flowing_sq hγ)).mono fun c hc => hc.1.1.1.1
  have hF : Measurable fun q : ℝ × Contour => (rootWalk (γ ^ 2) i (Hm q.1 q.2)).map (dil (-q.1)) :=
    measurable_map_dil.comp (g := fun q : ℝ × Curve => q.2.map (dil q.1))
      (f := fun q : ℝ × Contour => (-q.1, rootWalk (γ ^ 2) i (Hm q.1 q.2)))
      (measurable_fst.neg.prodMk ((measurable_rootWalk hk i).comp measurable_Hm))
  have hG : Measurable fun q : ℝ × Contour => rootWalk (γ ^ 2) i q.2 :=
    (measurable_rootWalk hk i).comp measurable_snd
  have hm : Measurable fun g => -(T g) := hT.neg
  have h := ae_prod_eq (μ := L.map fun g => -(T g)) (ν := curveLaw γ) hF hG fun s => by
    filter_upwards [rootWalk_Hb hγ i s, hcont] with c hc h2
    change (rootWalk (γ ^ 2) i (Hm s c)).map (dil (-s)) = rootWalk (γ ^ 2) i c
    rw [Hm_eq h2]
    exact hc
  have e : (L.map fun g => -(T g)).prod (curveLaw γ)
      = (L.prod (curveLaw γ)).map (Prod.map (fun g => -(T g)) id) := by
    rw [← Measure.map_prod_map _ _ hm measurable_id, Measure.map_id]
  rw [e] at h
  refine (ae_of_ae_map (hm.prodMap measurable_id).aemeasurable h).mono fun p hp => ?_
  have h4 : (rootWalk (γ ^ 2) i (Hm (-(T p.1)) p.2)).map (dil (-(-(T p.1)))) = rootWalk (γ ^ 2) i p.2 := hp
  rwa [neg_neg] at h4

theorem ae_start : ∀ᵐ p ∂(MoT.Pf.S17_N17_5.lebesgueStart γ).prod (curveLaw γ),
    ∀ i, Good2 γ p.1 (rootWalk (γ ^ 2) i p.2) (pt 0) := by
  haveI := sfinite_start γ hγ
  obtain ⟨hT, -, -⟩ := frame_facts γ hγ
  have h0 := ae_frame γ hγ
  set L := MoT.Pf.S17_N17_5.lebesgueStart γ with hL
  set T := hT.mk _ with hTdef
  have hTm : Measurable T := hT.measurable_mk
  have hk : flowing (γ ^ 2) := flowing_sq hγ
  have hmd : ∀ᵐ c ∂curveLaw γ, c ∈ Md := ae_md (flowing_sq hγ)
  have hcont : ∀ᵐ c ∂curveLaw γ, Continuous c.η := hmd.mono fun c hc => hc.1.1.1.1
  have hinv : ∀ s : ℝ, (curveLaw γ).map (Hm s) = curveLaw γ := fun s => by
    have ha : (Real.exp s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_ne_zero s)
    have h1 := (MoT.Pf.S17_N17_2.curveLaw_dilate γ hγ _ ha).2
    refine (Measure.map_congr ?_).trans h1
    filter_upwards [hmd, hcont] with c hm hc
    rw [Hm_eq hc, clocked_dilate hm ha, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos s).le]
    rfl
  have hΨ : MeasurePreserving (fun p : PlaneField × Contour => (p.1, Hm (-(T p.1)) p.2))
      (L.prod (curveLaw γ)) (L.prod (curveLaw γ)) :=
    MeasurePreserving.skew_product (g := fun g c => Hm (-(T g)) c) (MeasurePreserving.id L)
      (measurable_Hm.comp (((hTm.comp measurable_fst).neg).prodMk measurable_snd))
      (Eventually.of_forall fun g => hinv _)
  have h1 := hΨ.quasiMeasurePreserving.ae h0
  have hTe : ∀ᵐ p ∂L.prod (curveLaw γ), MoT.Pf.S17_N17_5.frameTime γ p.1 = T p.1 :=
    (Measure.quasiMeasurePreserving_fst (μ := L) (ν := curveLaw γ)).ae hT.ae_eq_mk
  have h2 : ∀ i, ∀ᵐ p ∂L.prod (curveLaw γ),
      (rootWalk (γ ^ 2) i (Hm (-(T p.1)) p.2)).map (dil (T p.1)) = rootWalk (γ ^ 2) i p.2 :=
    fun i => ae_back γ hγ L T hTm i
  filter_upwards [h1, hTe, ae_all_iff.2 h2] with p hp he hw i
  have h3 := hp i
  rw [he, hw i] at h3
  exact h3

/-! ### The pinned field -/

theorem ae_pinned : ∀ᵐ p ∂pinned.prod (curveLaw γ),
    ∀ i, Good2 γ (p.1 + regular ⊤ (lz γ 0)) (rootWalk (γ ^ 2) i p.2) (pt 0) := by
  haveI := sfinite_start γ hγ
  haveI := isProb_pinned
  set m : PlaneField → PlaneField := fun g => g + regular ⊤ (lz γ 0) with hm
  have hmm : Measurable m := measurable_add _
  have hC : modelC γ = pinned.map m := by
    have e : (fun z : ℂ => -γ * Real.log ‖z‖) = lz γ 0 := by
      funext z
      simp only [lz, sub_zero]
    unfold modelC
    rw [e]
    rfl
  haveI : IsProbabilityMeasure (modelC γ) := hC ▸ (Measure.isProbabilityMeasure_map_iff hmm.aemeasurable).2 inferInstance
  have hsh : Measurable fun p : ℝ × PlaneField => shift p.2 p.1 := by
    refine LQGMetric.measurable_distOn_iff.2 fun φ => ?_
    have h1 : Measurable fun g : PlaneField => g φ := LQGMetric.measurable_distOn_iff.1 measurable_id φ
    have e : (fun p : ℝ × PlaneField => shift p.2 p.1 φ) = fun p => p.2 φ + p.1 * ∫ x, φ x := by
      funext p
      change p.2 φ + regular ⊤ (fun _ => p.1) φ = _
      rw [IGBlueprint.Lib.N25_2.regular_apply ((locallyIntegrable_const p.1).locallyIntegrableOn _),
        integral_const_mul]
    rw [e]
    exact (h1.comp measurable_snd).add (measurable_fst.mul_const _)
  set F : (ℝ × PlaneField) × Contour → PlaneField × Contour := fun q => (shift q.1.2 q.1.1, q.2) with hF
  have hFm : Measurable F := (hsh.comp measurable_fst).prodMk measurable_snd
  have eL : (MoT.Pf.S17_N17_5.lebesgueStart γ).prod (curveLaw γ)
      = ((volume.prod (modelC γ)).prod (curveLaw γ)).map F := by
    have h := Measure.map_prod_map (volume.prod (modelC γ)) (curveLaw γ) hsh measurable_id
    rw [Measure.map_id] at h
    exact h
  have h0 := ae_start γ hγ
  rw [eL] at h0
  have h1 := ae_of_ae_map hFm.aemeasurable h0
  have h2 := (measurePreserving_prodAssoc (volume : Measure ℝ) (modelC γ) (curveLaw γ)).symm.quasiMeasurePreserving.ae h1
  obtain ⟨a, ha⟩ := (Measure.ae_ae_of_ae_prod h2).exists
  have hnr : ∀ᵐ p ∂(modelC γ).prod (curveLaw γ), ∀ i, ∀ a ∈ unitInterval,
      (rootWalk (γ ^ 2) i p.2).run a = pt 0 → a = 0 :=
    (Measure.quasiMeasurePreserving_snd (μ := modelC γ) (ν := curveLaw γ)).ae (ae_nr γ hγ)
  have h3 : ∀ᵐ p ∂(modelC γ).prod (curveLaw γ), ∀ i, Good2 γ p.1 (rootWalk (γ ^ 2) i p.2) (pt 0) := by
    filter_upwards [ha, hnr] with p hp hn i
    have hg : Good2 γ (p.1 + regular ⊤ fun _ => a) (rootWalk (γ ^ 2) i p.2) (pt 0) := hp i
    have h := good2_const hγ.1 (-a) (hn i) hg
    rwa [add_const_cancel] at h
  have eC : (modelC γ).prod (curveLaw γ) = (pinned.prod (curveLaw γ)).map (Prod.map m id) := by
    rw [hC, ← Measure.map_prod_map _ _ hmm measurable_id, Measure.map_id]
  rw [eC] at h3
  exact ae_of_ae_map (hmm.prodMap measurable_id).aemeasurable h3

/-! ### Translation -/

theorem chg_at (z : ℂ) (G : PlaneField) :
    chg γ ⊤ (fun w => 1 * w + z) (G + regular ⊤ (lz γ z))
      = affineComp 1 z G + regular ⊤ (lz γ 0) := by
  have e : (fun w : ℂ => 1 * w + z) = fun w => w - -z := by
    funext w
    ring
  rw [e, MoT.Pf.S17_N4.chg_translate, neg_neg]
  refine IGBlueprint.Lib.N25_2.fld_ext fun φ => ?_
  have happ : ∀ H : PlaneField, affineComp 1 z H φ = H (testAffinePull 1 z φ) := fun H => by
    show ((1 : ℝ) ^ 2)⁻¹ * H (testAffinePull 1 z φ) = _
    simp
  have hpull : ∀ w : ℂ, testAffinePull 1 z φ w = φ (w - z) := fun w => by
    rw [testAffinePull_apply 1 z one_ne_zero]
    simp
  change _ = affineComp 1 z G φ + regular ⊤ (lz γ 0) φ
  rw [happ, happ]
  change G (testAffinePull 1 z φ) + regular ⊤ (lz γ z) (testAffinePull 1 z φ) = _
  rw [IGBlueprint.Lib.N25_2.regular_apply ((li_lz γ z).locallyIntegrableOn _),
    IGBlueprint.Lib.N25_2.regular_apply ((li_lz γ 0).locallyIntegrableOn _)]
  congr 1
  rw [← integral_add_right_eq_self (fun w => lz γ z w * testAffinePull 1 z φ w) z]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [hpull, add_sub_cancel_right, lz, sub_zero]

/-- **The two clauses for the walks from `z`**, for the pinned field with its singularity at `z`. -/
theorem ae_at (z : ℂ) : ∀ᵐ p ∂pinned.prod (curveLaw γ),
    ∀ i, Good2 γ (p.1 + regular ⊤ (lz γ z))
      ((rootWalk (γ ^ 2) i p.2).map (aff 1 z one_ne_zero)) (pt z) := by
  haveI := isProb_pinned
  have hturn : MeasurePreserving (MoT.Pf.S17_N4.turn z) pinned pinned :=
    ⟨MoT.Pf.S17_N4.measurable_turn z, MoT.Pf.S17_N4.map_turn z⟩
  have h0 := (hturn.prod (MeasurePreserving.id (curveLaw γ))).quasiMeasurePreserving.ae (ae_pinned γ hγ)
  have hnr : ∀ᵐ p ∂pinned.prod (curveLaw γ), ∀ i, ∀ a ∈ unitInterval,
      (rootWalk (γ ^ 2) i p.2).run a = pt 0 → a = 0 :=
    (Measure.quasiMeasurePreserving_snd (μ := pinned) (ν := curveLaw γ)).ae (ae_nr γ hγ)
  filter_upwards [h0, hnr] with p hp hn i
  set c := circleAvg p.1 1 z with hc
  have hg : Good2 γ (MoT.Pf.S17_N4.turn z p.1 + regular ⊤ (lz γ 0)) (rootWalk (γ ^ 2) i p.2) (pt 0) := hp i
  have h1 := good2_const hγ.1 c (hn i) hg
  have e : MoT.Pf.S17_N4.turn z p.1 + regular ⊤ (lz γ 0) + regular ⊤ (fun _ => c)
      = affineComp 1 z p.1 + regular ⊤ (lz γ 0) := by
    have et : MoT.Pf.S17_N4.turn z p.1 = affineComp 1 z p.1 + regular ⊤ (fun _ => -c) := by
      refine IGBlueprint.Lib.N25_2.fld_ext fun φ => ?_
      change LQGMetric.addConst (affineComp 1 z p.1) (-c) φ = affineComp 1 z p.1 φ + regular ⊤ (fun _ => -c) φ
      rw [LQGMetric.GFFInv.addConst_apply,
        IGBlueprint.Lib.N25_2.regular_apply ((locallyIntegrable_const (-c)).locallyIntegrableOn _),
        integral_const_mul, mul_comm]
    rw [et, add_right_comm]
    have h := add_const_cancel (affineComp 1 z p.1) (-c)
    rw [neg_neg] at h
    rw [h]
  rw [e, ← chg_at γ hγ z p.1] at h1
  exact good2_move one_ne_zero h1

end MoT.Pf.S18_N4wd
