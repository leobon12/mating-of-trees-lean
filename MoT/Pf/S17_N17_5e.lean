import MoT.Pf.S17_N17_5d
import MoT.Anc4Def
import MoT.Anc_3_text2Def

/-!
# N17.5, part 5: the law of the first zero and of the path seen from it
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.Pf.S17_N17_5e

open MoT.Pf.S17_N17_5a MoT.Pf.S17_N17_5b MoT.Pf.S17_N17_5c MoT.Pf.S17_N17_5d MoT.Lev MoT.Anc

variable {d : ℝ}

/-- The two-sided path glued from a forward and a backward half. -/
def glue (z : HalfPath × HalfPath) : C(ℝ, ℝ) :=
  ⟨fun x => z.1 x.toNNReal - z.2 (-x).toNNReal,
    (z.1.continuous.comp continuous_real_toNNReal).sub
      (z.2.continuous.comp (continuous_real_toNNReal.comp continuous_neg))⟩

theorem measurable_glue : Measurable glue :=
  ContinuousMap.measurable_iff_eval.2 fun x =>
    ((ContinuousMap.measurable_eval x.toNNReal).comp measurable_fst).sub
      ((ContinuousMap.measurable_eval (-x).toNNReal).comp measurable_snd)

def nu (d : ℝ) : Measure C(ℝ, ℝ) := ((D d).prod (R d)).map glue

instance : IsProbabilityMeasure (D d) :=
  ⟨by rw [D, Measure.map_apply (measurable_driftP d) .univ, preimage_univ, measure_univ]⟩

instance : IsProbabilityMeasure (nu d) := by
  refine ⟨?_⟩
  rw [nu, Measure.map_apply measurable_glue .univ, preimage_univ, measure_univ]

theorem Y_zero (hd : 0 < d) {p : ℝ × (HalfPath × HalfPath)} (h : p.2 ∈ E2 hd) : Y hd p 0 = 0 := by
  change W d p (Sm hd p + 0) = 0
  rw [add_zero, Sm_eq hd h]
  exact (S_spec ((E2_spec hd).2.1 _ h)).2.2.1

theorem glue_Y (hd : 0 < d) {p : ℝ × (HalfPath × HalfPath)} (h : p.2 ∈ E2 hd) :
    glue (Yp hd p, Ym hd p) = Y hd p := by
  have h0 := Y_zero hd h
  ext x
  change Y hd p (x.toNNReal : ℝ) - -Y hd p (-((-x).toNNReal : ℝ)) = Y hd p x
  rcases le_total 0 x with hx | hx
  · rw [Real.coe_toNNReal x hx, Real.toNNReal_of_nonpos (neg_nonpos.2 hx), NNReal.coe_zero,
      neg_zero, h0, neg_zero, sub_zero]
  · rw [Real.toNNReal_of_nonpos hx, Real.coe_toNNReal _ (neg_nonneg.2 hx), neg_neg,
      NNReal.coe_zero, h0, zero_sub, neg_neg]

/-- The law of the path seen from a first zero in `(0,1]`. -/
theorem map_Y (hd : 0 < d) :
    (μ.restrict (Sm hd ⁻¹' Ioc 0 1)).map (Y hd) = d.toNNReal • nu d := by
  set ρ := μ.restrict (Sm hd ⁻¹' Ioc 0 1) with hρ
  have hP : Measurable fun p => (Yp hd p, Ym hd p) := (measurable_Yp hd).prodMk (measurable_Ym hd)
  have hE : MeasurableSet (Sm hd ⁻¹' Ioc 0 1) := measurable_Sm hd measurableSet_Ioc
  have hof : ENNReal.ofReal d = (d.toNNReal : ℝ≥0∞) := rfl
  have hprod : ρ.map (fun p => (Yp hd p, Ym hd p)) = (d.toNNReal • D d).prod (R d) := by
    refine (Measure.prod_eq fun G A hG hA => ?_).symm
    have e : (fun p => (Yp hd p, Ym hd p)) ⁻¹' (G ×ˢ A) ∩ Sm hd ⁻¹' Ioc 0 1 =
        {p | Sm hd p ∈ Ioc 0 1 ∧ Ym hd p ∈ A ∧ Yp hd p ∈ G} := by
      ext p
      simp only [mem_inter_iff, mem_preimage, mem_prod, mem_ofPred_eq]
      tauto
    rw [Measure.map_apply hP (hG.prod hA), hρ, Measure.restrict_apply' hE, e,
      measure_Yp_Ym hd hA hG, measure_Ym hd hA, Measure.smul_apply, ENNReal.smul_def,
      smul_eq_mul, hof]
    ring
  have e : ρ.map (Y hd) = ρ.map (glue ∘ fun p => (Yp hd p, Ym hd p)) := by
    refine Measure.map_congr ?_
    filter_upwards [ae_restrict_of_ae (ae_E2 hd)] with p hp using (glue_Y hd hp).symm
  rw [e, ← Measure.map_map measurable_glue hP, hprod, Measure.prod_smul_left,
    Measure.map_smul _ measurable_glue.aemeasurable, nu]

/-- The first zero and the path seen from it. -/
def Z (hd : 0 < d) (p : ℝ × (HalfPath × HalfPath)) : ℝ × C(ℝ, ℝ) := (Sm hd p, Y hd p)

theorem measurable_Z (hd : 0 < d) : Measurable (Z hd) :=
  (measurable_Sm hd).prodMk (measurable_Y hd)

theorem map_Z_shift (hd : 0 < d) (a : ℝ) :
    (μ.map (Z hd)).map (fun z => (z.1 - a, z.2)) = μ.map (Z hd) := by
  have hs : Measurable fun z : ℝ × C(ℝ, ℝ) => (z.1 - a, z.2) :=
    (measurable_fst.sub_const a).prodMk measurable_snd
  have hT := measurePreserving_T d a
  have e : ((fun z : ℝ × C(ℝ, ℝ) => (z.1 - a, z.2)) ∘ Z hd) =ᵐ[μ] (Z hd ∘ T d a) := by
    filter_upwards [ae_E2 hd, hT.quasiMeasurePreserving.ae (ae_E2 hd)] with p h1 h2
    have hS : Sm hd (T d a p) = Sm hd p - a := by
      rw [Sm_eq hd h2, Sm_eq hd h1, S_T ((E2_spec hd).2.1 _ h1)]
    refine Prod.ext hS.symm ?_
    ext x
    change W d p (Sm hd p + x) = W d (T d a p) (Sm hd (T d a p) + x)
    rw [W_T, hS]
    congr 1
    ring
  rw [Measure.map_map hs (measurable_Z hd), Measure.map_congr e,
    ← Measure.map_map (measurable_Z hd) hT.measurable, hT.map_eq]

theorem map_Z (hd : 0 < d) : μ.map (Z hd) = volume.prod (d.toNNReal • nu d) := by
  refine (Measure.prod_eq fun I B hI hB => ?_).symm
  set ρ := μ.restrict (Y hd ⁻¹' B) with hρ
  set l := ρ.map (Sm hd) with hl
  have hBm : MeasurableSet (Y hd ⁻¹' B) := measurable_Y hd hB
  have hlZ (J : Set ℝ) (hJ : MeasurableSet J) : l J = μ.map (Z hd) (J ×ˢ B) := by
    rw [hl, Measure.map_apply (measurable_Sm hd) hJ, hρ, Measure.restrict_apply' hBm,
      Measure.map_apply (measurable_Z hd) (hJ.prod hB)]
    rfl
  have hinv (a : ℝ) : l.map (a + ·) = l := by
    ext J hJ
    have hJ' : MeasurableSet ((a + ·) ⁻¹' J) := measurable_const_add a hJ
    have hs : Measurable fun z : ℝ × C(ℝ, ℝ) => (z.1 - -a, z.2) :=
      (measurable_fst.sub_const _).prodMk measurable_snd
    rw [Measure.map_apply (measurable_const_add a) hJ, hlZ _ hJ', hlZ _ hJ]
    conv_rhs => rw [← map_Z_shift hd (-a), Measure.map_apply hs (hJ.prod hB)]
    congr 1
    ext z
    simp [add_comm]
  have : l.IsAddLeftInvariant := ⟨hinv⟩
  have h01 : μ (Sm hd ⁻¹' Ioc 0 1) = d.toNNReal := by
    have h := congrArg (fun m : Measure C(ℝ, ℝ) => m univ) (map_Y hd)
    change Measure.map (Y hd) (μ.restrict (Sm hd ⁻¹' Ioc 0 1)) univ =
      (d.toNNReal • nu d) univ at h
    rw [Measure.map_apply (measurable_Y hd) .univ, preimage_univ, Measure.restrict_apply_univ,
      Measure.smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one] at h
    exact h
  have hunit (k : ℝ) : μ (Sm hd ⁻¹' Ioc k (k + 1)) = d.toNNReal := by
    have e : Sm hd ⁻¹' Ioc k (k + 1) = Z hd ⁻¹' (Ioc k (k + 1) ×ˢ univ) := by
      ext p
      simp [Z]
    have e' : (fun z : ℝ × C(ℝ, ℝ) => (z.1 - k, z.2)) ⁻¹' (Ioc (0 : ℝ) 1 ×ˢ univ) =
        Ioc k (k + 1) ×ˢ univ := by
      ext z
      simp [add_comm]
    have hs : Measurable fun z : ℝ × C(ℝ, ℝ) => (z.1 - k, z.2) :=
      (measurable_fst.sub_const _).prodMk measurable_snd
    rw [e, ← Measure.map_apply (measurable_Z hd) (measurableSet_Ioc.prod .univ), ← e',
      ← Measure.map_apply hs (measurableSet_Ioc.prod .univ), map_Z_shift,
      Measure.map_apply (measurable_Z hd) (measurableSet_Ioc.prod .univ), ← h01]
    congr 1
    ext p
    simp [Z]
  have : IsFiniteMeasureOnCompacts l := by
    refine ⟨fun K hK => ?_⟩
    obtain ⟨n, hn⟩ := hK.isBounded.subset_closedBall 0
    obtain ⟨N, hN⟩ := exists_nat_gt n
    have hsub : K ⊆ ⋃ i ∈ Finset.range (2 * N + 1), Ioc ((i : ℝ) - N - 1) ((i : ℝ) - N - 1 + 1) := by
      intro x hx
      have h1 := hn hx
      rw [Metric.mem_closedBall, Real.dist_0_eq_abs, abs_le] at h1
      have h2 : 0 ≤ x + N := by linarith
      have h3 : ⌈x + N⌉₊ ≤ 2 * N := by
        rw [Nat.ceil_le]
        push_cast
        linarith
      refine mem_iUnion₂.2 ⟨⌈x + N⌉₊, Finset.mem_range.2 (by omega), ?_, ?_⟩
      · have := Nat.ceil_lt_add_one h2
        linarith
      · have := Nat.le_ceil (x + N)
        linarith
    refine (measure_mono hsub).trans_lt ((measure_biUnion_finset_le _ _).trans_lt ?_)
    refine ENNReal.sum_lt_top.2 fun i _ => ?_
    rw [hl, Measure.map_apply (measurable_Sm hd) measurableSet_Ioc]
    refine (Measure.restrict_apply_le _ _).trans_lt ?_
    rw [hunit]
    exact ENNReal.coe_lt_top
  have hhaar := Measure.isAddLeftInvariant_eq_smul l volume
  have hval : l (Ioc 0 1) = d.toNNReal • nu d B := by
    have h := congrArg (fun m : Measure C(ℝ, ℝ) => m B) (map_Y hd)
    simp only [Measure.map_apply (measurable_Y hd) hB, Measure.smul_apply] at h
    rw [Measure.restrict_apply hBm] at h
    rw [hl, Measure.map_apply (measurable_Sm hd) measurableSet_Ioc, hρ,
      Measure.restrict_apply' hBm, inter_comm]
    exact h
  have hc : (Measure.addHaarScalarFactor l volume : ℝ≥0∞) = l (Ioc 0 1) := by
    conv_rhs => rw [hhaar]
    rw [Measure.smul_apply, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, ENNReal.smul_def,
      smul_eq_mul, mul_one]
  rw [← hlZ I hI]
  conv_lhs => rw [hhaar]
  rw [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, hc, hval, Measure.smul_apply, mul_comm]

/-! ## Back to the sample space of the statement -/

def three (b : Fin 3 → HalfPath) : HalfPath × HalfPath × HalfPath := (b 0, b 1, b 2)

theorem measurePreserving_three :
    MeasurePreserving three (Measure.pi fun _ : Fin 3 => wiener)
      (wiener.prod (wiener.prod wiener)) := by
  have h1 := measurePreserving_piFinSuccAbove (fun _ : Fin 3 => wiener) 0
  have h2 := measurePreserving_finTwoArrow (wiener : Measure HalfPath)
  exact ((MeasurePreserving.id wiener).prod h2).comp h1

theorem measurable_three : Measurable three := measurePreserving_three.measurable

theorem continuous_condPos3 (d : ℝ) (w : HalfPath × HalfPath × HalfPath) :
    Continuous fun t : ℝ≥0 =>
      √((√1 * w.1 t + d * t) ^ 2 + 1 * w.2.1 t ^ 2 + 1 * w.2.2 t ^ 2) := by
  fun_prop

def cond3 (d : ℝ) (w : HalfPath × HalfPath × HalfPath) : HalfPath :=
  toC fun t => √((√1 * w.1 t + d * t) ^ 2 + 1 * w.2.1 t ^ 2 + 1 * w.2.2 t ^ 2)

theorem measurable_cond3 (d : ℝ) : Measurable (cond3 d) := by
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  simp only [cond3, toC, dif_pos (continuous_condPos3 d _), ContinuousMap.coe_mk]
  have h1 : Measurable fun w : HalfPath × HalfPath × HalfPath => w.1 t :=
    (ContinuousMap.measurable_eval t).comp measurable_fst
  have h2 : Measurable fun w : HalfPath × HalfPath × HalfPath => w.2.1 t :=
    (ContinuousMap.measurable_eval t).comp (measurable_fst.comp measurable_snd)
  have h3 : Measurable fun w : HalfPath × HalfPath × HalfPath => w.2.2 t :=
    (ContinuousMap.measurable_eval t).comp (measurable_snd.comp measurable_snd)
  exact ((((h1.const_mul _).add_const _).pow_const 2).add ((h2.pow_const 2).const_mul _)
    |>.add ((h3.pow_const 2).const_mul _)).sqrt

/-- The norm path of three Brownian motions with drift. -/
def condP (d : ℝ) (b : Fin 3 → HalfPath) : HalfPath := cond3 d (three b)

theorem measurable_condP (d : ℝ) : Measurable (condP d) :=
  (measurable_cond3 d).comp measurable_three

theorem map_condP (d : ℝ) : (Measure.pi fun _ : Fin 3 => wiener).map (condP d) = R d := by
  have e : condP d = cond3 d ∘ three := rfl
  have hR : R d = (MoT.Lev.wiener.prod (MoT.Lev.wiener.prod MoT.Lev.wiener)).map (cond3 d) := rfl
  rw [e, ← Measure.map_map (measurable_cond3 d) measurable_three,
    measurePreserving_three.map_eq, hR, lev_wiener_eq]

theorem condP_apply (d : ℝ) (b : Fin 3 → HalfPath) (t : ℝ≥0) : condP d b t = condPos 1 d b t := by
  have h := continuous_condPos3 d (three b)
  simp only [condP, cond3, toC, dif_pos h, ContinuousMap.coe_mk]
  rfl

theorem toR_coe (f : C(ℝ, ℝ)) : toR f = f := dif_pos f.continuous

/-- The first-hit chart is almost surely the gluing of its two halves. -/
theorem ae_firstHit (d : ℝ) : (fun b => toR (firstHit 1 d b)) =ᵐ[twoSided]
    (glue ∘ fun b : TwoSided => (driftP d b.1, condP d b.2.1)) := by
  set F : TwoSided → HalfPath × HalfPath := fun b => (driftP d b.1, condP d b.2.1) with hF
  have h0 : ∀ᵐ w ∂wiener, w 0 = 0 := pre_wiener.eval_zero_ae_eq_zero
  have hb1 : ∀ᵐ b ∂twoSided, b.1 0 = 0 := measurePreserving_fst.quasiMeasurePreserving.ae h0
  have hb2 : ∀ᵐ b ∂twoSided, ∀ i : Fin 3, b.2.1 i 0 = 0 := by
    have hq : MeasurePreserving (fun b : TwoSided => b.2.1) twoSided
        (Measure.pi fun _ : Fin 3 => wiener) :=
      measurePreserving_fst.comp measurePreserving_snd
    refine ae_all_iff.2 fun i => ?_
    exact ((measurePreserving_eval (fun _ : Fin 3 => wiener) i).comp
      hq).quasiMeasurePreserving.ae h0
  filter_upwards [hb1, hb2] with b h1 h2
  have h : firstHit 1 d b = glue (F b) := by
    funext x
    change firstHit 1 d b x = driftP d b.1 x.toNNReal - condP d b.2.1 (-x).toNNReal
    rw [condP_apply]
    unfold firstHit
    split_ifs with hx
    · rw [Real.toNNReal_of_nonpos (neg_nonpos.2 hx)]
      have h00 : condPos 1 d b.2.1 0 = 0 := by simp [condPos, h2]
      rw [h00, sub_zero]
      simp [driftP, Real.coe_toNNReal x hx]
    · rw [Real.toNNReal_of_nonpos (not_le.1 hx).le]
      have h00 : driftP d b.1 0 = 0 := by simp [driftP, h1]
      rw [h00, zero_sub]
  rw [h, toR_coe]
  rfl

theorem map_firstHit (d : ℝ) : twoSided.map (fun b => toR (firstHit 1 d b)) = nu d := by
  set F : TwoSided → HalfPath × HalfPath := fun b => (driftP d b.1, condP d b.2.1) with hF
  have hFm : Measurable F := ((measurable_driftP d).comp measurable_fst).prodMk
    ((measurable_condP d).comp (measurable_fst.comp measurable_snd))
  have hlaw : twoSided.map F = (D d).prod (R d) := by
    have h1 : MeasurePreserving (fun q : (Fin 3 → HalfPath) × (Fin 3 → HalfPath) => condP d q.1)
        ((Measure.pi fun _ : Fin 3 => wiener).prod (Measure.pi fun _ : Fin 3 => wiener)) (R d) :=
      (⟨measurable_condP d, map_condP d⟩ : MeasurePreserving (condP d) _ _).comp
        measurePreserving_fst
    have h2 : MeasurePreserving (driftP d) wiener (D d) := ⟨measurable_driftP d, rfl⟩
    exact (h2.prod h1).map_eq
  rw [Measure.map_congr (ae_firstHit d), ← Measure.map_map measurable_glue hFm, hlaw, nu]

/-- The path of the statement. -/
def sp (d : ℝ) (p : ℝ × TwoSided) (x : ℝ) : ℝ := twoBM 1 p.2 x + d * x + p.1

def proj (p : ℝ × TwoSided) : ℝ × (HalfPath × HalfPath) := (p.1, (p.2.1, p.2.2.1 0))

theorem measurePreserving_proj : MeasurePreserving proj (volume.prod twoSided) μ := by
  have h1 : MeasurePreserving (fun q : (Fin 3 → HalfPath) × (Fin 3 → HalfPath) => q.1 0)
      ((Measure.pi fun _ : Fin 3 => wiener).prod (Measure.pi fun _ : Fin 3 => wiener)) wiener :=
    (measurePreserving_eval (fun _ : Fin 3 => wiener) 0).comp measurePreserving_fst
  exact (MeasurePreserving.id volume).prod ((MeasurePreserving.id wiener).prod h1)

theorem sp_eq {p : ℝ × TwoSided} (h1 : p.2.1 0 = 0) (h2 : p.2.2.1 0 0 = 0) :
    sp d p = W d (proj p) := by
  funext x
  unfold sp W twoBM proj S17_N17_5a.beta
  rw [Real.sqrt_one, one_mul]
  split_ifs with hx
  · rw [Real.toNNReal_of_nonpos (neg_nonpos.2 hx), h2, add_zero]
  · rw [Real.toNNReal_of_nonpos (not_le.1 hx).le, h1, zero_add]

theorem path_law (hd : 0 < d) :
    (∀ᵐ p ∂(volume : Measure ℝ).prod twoSided, {x | sp d p x = 0}.Nonempty ∧
        BddBelow {x | sp d p x = 0}) ∧
      ((volume : Measure ℝ).prod twoSided).map
          (fun p => (firstTime (sp d p) 0, toR fun x => sp d p (firstTime (sp d p) 0 + x))) =
        (ENNReal.ofReal d • (volume : Measure ℝ)).prod
          (twoSided.map fun b => toR (firstHit 1 d b)) := by
  have hpr := measurePreserving_proj
  have hgood : ∀ᵐ p ∂(volume : Measure ℝ).prod twoSided,
      sp d p = W d (proj p) ∧ (proj p).2 ∈ E2 hd := by
    filter_upwards [hpr.quasiMeasurePreserving.ae (ae_E2 hd)] with p hp
    have hG : Gd d (proj p).2 := (E2_spec hd).2.1 _ hp
    exact ⟨sp_eq hG.1.1 hG.2.1, hp⟩
  constructor
  · filter_upwards [hgood] with p hp
    have h := S_spec ((E2_spec hd).2.1 _ hp.2)
    rw [hp.1]
    exact ⟨h.1, h.2.1⟩
  · have e : (fun p => (firstTime (sp d p) 0, toR fun x => sp d p (firstTime (sp d p) 0 + x)))
        =ᵐ[(volume : Measure ℝ).prod twoSided] (Z hd ∘ proj) := by
      filter_upwards [hgood] with p hp
      have hS : firstTime (sp d p) 0 = Sm hd (proj p) := by
        rw [Sm_eq hd hp.2, hp.1]
        rfl
      refine Prod.ext hS ?_
      change toR (fun x => sp d p (firstTime (sp d p) 0 + x)) = Y hd (proj p)
      have e : (fun x => sp d p (firstTime (sp d p) 0 + x)) = Y hd (proj p) := by
        funext x
        rw [hS, hp.1]
        rfl
      rw [e, toR_coe]
    rw [Measure.map_congr e, ← Measure.map_map (measurable_Z hd) hpr.measurable, hpr.map_eq,
      map_Z, map_firstHit]
    have hof : ENNReal.ofReal d • (volume : Measure ℝ) = d.toNNReal • (volume : Measure ℝ) := rfl
    rw [hof, Measure.prod_smul_left, Measure.prod_smul_right]

end MoT.Pf.S17_N17_5e
