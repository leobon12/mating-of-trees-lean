import MoT.Num.N30_Laplace

/-!
# The law of the field under (eq:palmordinary)

`Qm`: the measure (eq:palmordinary), with `∫ F dQm = Qe F`. `qm_star`: given the continuation, the field has the law (eq:starfield), because both have the
same Laplace transform.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.N30

open MoT.S29N0 MoT.S03F1
open MoT.S03A5 (ex ex_add ex_zero ex_ne_top ex_mono measurable_ex)

variable {γ CA : ℝ} {ρ : ℂ → ℝ} {x : HField × Curve}

/-- The measure for one pair. -/
def mf (γ CA : ℝ) (ρ : ℂ → ℝ) (x : HField × Curve) : Measure (HField × Curve) :=
  (((areaClock γ CA x).restrict (Ioc 0 1)).withDensity (wgt γ ρ x)).map fun t => th γ ρ t x

theorem th_sec (ρ : ℂ → ℝ) (hc : x.2 ∈ Chords) : Measurable fun t => th γ ρ t x :=
  (meas_th γ ρ).comp (show Measurable fun t : ℝ≥0 => ((x.1, (⟨x.2, hc⟩ : Chords)), t) from measurable_const.prodMk measurable_id)

theorem mf_int (hc : x.2 ∈ Chords) {F : HField × Curve → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y, F y ∂mf γ CA ρ x = tint γ CA ρ (fun x t => F (th γ ρ t x)) 1 x := by
  unfold mf tint
  have h1 : Measurable fun t => F (th γ ρ t x) := hF.comp (th_sec ρ hc)
  rw [lintegral_map hF (th_sec ρ hc), lintegral_withDensity_eq_lintegral_mul _ (fun_sec (meas_wgt γ ρ) hc) h1]
  exact lintegral_congr fun t => mul_comm _ _

theorem mf_meas (hγ : Zip.Range γ) (hρ : IsSigma ρ) (hCA : 0 < CA) : AEMeasurable (mf γ CA ρ) (pairLaw γ ρ) := by
  obtain ⟨N, κ, h1, h2, h3, h4, h5, h6⟩ := exists_ker hγ hρ hCA (T := 1)
  let f : HField × Chords → Measure (HField × Curve) := fun p =>
    (((κ p).restrict (Ioc 0 1)).withDensity (wgt γ ρ (emb p))).map fun t => th γ ρ t (emb p)
  have hf : Measurable f := by
    refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
    have h7 := meas_int h4 h5 (f := fun q => (Ioc (0 : ℝ≥0) 1).indicator (fun t => S.indicator 1 (th γ ρ t (emb q.1)) * wgt γ ρ (emb q.1) t) q.2)
      (by
        have h8 : Measurable fun q : (HField × Chords) × ℝ≥0 => S.indicator (1 : HField × Curve → ℝ≥0∞) (th γ ρ q.2 (emb q.1)) :=
          (measurable_one.indicator hS).comp (meas_th γ ρ)
        exact (h8.mul (meas_wgt γ ρ)).indicator (s := {q : (HField × Chords) × ℝ≥0 | q.2 ∈ Ioc 0 1}) (measurable_snd measurableSet_Ioc))
    refine meas_eq h7 ?_
    funext p
    show ∫⁻ t, (Ioc (0 : ℝ≥0) 1).indicator (fun t => S.indicator 1 (th γ ρ t (emb p)) * wgt γ ρ (emb p) t) t ∂κ p = _
    have h9 : Measurable fun t => S.indicator (1 : HField × Curve → ℝ≥0∞) (th γ ρ t (emb p)) := (measurable_one.indicator hS).comp (th_sec ρ p.2.2)
    show _ = (((κ p).restrict (Ioc 0 1)).withDensity (wgt γ ρ (emb p))).map (fun t => th γ ρ t (emb p)) S
    rw [← lintegral_indicator_one hS, lintegral_map (measurable_one.indicator hS) (th_sec ρ p.2.2),
      lintegral_withDensity_eq_lintegral_mul _ (fun_sec (meas_wgt γ ρ) p.2.2) h9, lintegral_indicator measurableSet_Ioc]
    exact lintegral_congr fun t => mul_comm _ _
  obtain ⟨g, hg, hg'⟩ := emb_meas.exists_measurable_extend hf fun _ => ⟨0⟩
  refine ⟨g, hg, ?_⟩
  filter_upwards [h3] with x hx
  obtain ⟨p, hp, rfl⟩ := hx
  have h8 : g (emb p) = f p := congrFun hg' p
  rw [h8]
  show _ = (((κ p).restrict (Ioc 0 1)).withDensity (wgt γ ρ (emb p))).map fun t => th γ ρ t (emb p)
  rw [h6 p hp, Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.2 fun t ht => ht.2]
  rfl

/-- **(eq:palmordinary) as a measure.** -/
def Qm (γ CA : ℝ) (ρ : ℂ → ℝ) : Measure (HField × Curve) := (pairLaw γ ρ).bind (mf γ CA ρ)

theorem qm_int (hγ : Zip.Range γ) (hρ : IsSigma ρ) (hCA : 0 < CA) {F : HField × Curve → ℝ≥0∞} (hF : Measurable F) : ∫⁻ y, F y ∂Qm γ CA ρ = Qe γ CA ρ F := by
  unfold Qm Qe
  rw [Measure.lintegral_bind (mf_meas hγ hρ hCA) hF.aemeasurable]
  exact lintegral_congr_ae ((ae_nice hγ hρ hCA).mono fun x hx => mf_int hx.1.chd hF)

/-! ## The field -/

theorem star_cont (hρ : IsSigma ρ) : ContinuousOn (fun z => pinKer kerH (pinOf ρ) z 0) IGBlueprint.H := by
  have h1 : (fun z => pinKer kerH (pinOf ρ) z 0) = fun z => kerH z 0 + gs ρ z 0 := by
    funext z
    have := Ks_eq hρ z 0
    unfold Anc.edgeKer at this; exact this
  have h2 : (fun z : ℂ => kerH z 0) = fun z => -Real.log ‖z‖ - Real.log ‖z‖ := by
    funext z; unfold kerH; simp
  rw [h1]
  have h3 : ContinuousOn (fun z : ℂ => Real.log ‖z‖) IGBlueprint.H := continuous_norm.continuousOn.log fun _ hz => norm_ne_zero_iff.2 (S03S2.half_nz hz)
  refine ContinuousOn.add (h2 ▸ h3.neg.sub h3) ?_
  exact (((pq_cont ρ).neg.sub continuous_const).add continuous_const).continuousOn

theorem lg_cont (γ : ℝ) : ContinuousOn (fun z : ℂ => bN γ * Real.log ‖z‖) IGBlueprint.H :=
  continuousOn_const.mul (continuous_norm.continuousOn.log fun _ hz => norm_ne_zero_iff.2 (S03S2.half_nz hz))

theorem star_mgf (hρ : IsSigma ρ) (ψ : HTest) : ∫⁻ h, ex (h ψ) ∂starLaw γ ρ = ex (kap γ ρ ψ + cN γ * pt1 ρ ψ 0) := by
  have hK := star_cont hρ
  have hm : Measurable fun h : HField => ex (h ψ) := measurable_ex.comp (Lib.N25_2.measurable_eval ψ)
  have h1 : regular hWin (fun z => bN γ * Real.log ‖z‖ + cN γ * pinKer kerH (pinOf ρ) z 0) ψ = lg γ ψ + cN γ * pt1 ρ ψ 0 := by
    have hK' : ContinuousOn (fun z => cN γ * pinKer kerH (pinOf ρ) z 0) (points hWin) := continuousOn_const.mul hK
    rw [S03S2.reg_add (S03S2.loc_cont (W := hWin) (lg_cont γ)) (S03S2.loc_cont hK'), S03S2.add_app]
    congr 1
    rw [S03S2.reg_apply (S03S2.loc_cont hK')]
    unfold pt1 S03A12.potL
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun z => by dsimp only; ring)
  unfold starLaw
  rw [lintegral_map hm (Lib.N25_2.measurable_add_fld _)]
  have h2 : ∀ h : HField, ex ((h + regular hWin (fun z => bN γ * Real.log ‖z‖ + cN γ * pinKer kerH (pinOf ρ) z 0)) ψ) = ex (h ψ) * ex (lg γ ψ + cN γ * pt1 ρ ψ 0) := fun h => by
    rw [S03S2.add_app, h1, ex_add]
  simp only [h2]
  rw [lintegral_mul_const _ hm, pinned_mgf hρ, ← ex_add]
  unfold kap; congr 1; ring

instance star_prob (γ : ℝ) (ρ : ℂ → ℝ) : IsProbabilityMeasure (starLaw γ ρ) := (Measure.isProbabilityMeasure_map_iff (Lib.N25_2.measurable_add_fld _).aemeasurable).2 inferInstance

theorem qm_fin (hγ : Zip.Range γ) (hρ : IsSigma ρ) (hCA : 0 < CA) (hM : ∫⁻ x, areaClock γ CA x (Iic 1) ∂pairLaw γ ρ < ⊤) : IsFiniteMeasure (Qm γ CA ρ) := ⟨by
  have h1 := qm_int hγ hρ hCA (F := fun _ => 1) measurable_const
  rw [lintegral_one] at h1
  rw [h1]; exact qe_fin hγ hρ hCA hM⟩

/-- **The field given the continuation.** -/
theorem qm_star (hγ : Zip.Range γ) (hρ : IsSigma ρ) (hCA : 0 < CA) (hM : ∫⁻ x, areaClock γ CA x (Iic 1) ∂pairLaw γ ρ < ⊤) {A : Set HField} {B : Set Curve}
    (hA : MeasurableSet A) (hB : MeasurableSet B) : Qm γ CA ρ (A ×ˢ B) = starLaw γ ρ A * (Qm γ CA ρ).map Prod.snd B := by
  have hf := qm_fin hγ hρ hCA hM
  have hB' : MeasurableSet (Prod.snd ⁻¹' B : Set (HField × Curve)) := measurable_snd hB
  set q := (Qm γ CA ρ).map Prod.snd B with hq
  have hq' : q = Qm γ CA ρ (Prod.snd ⁻¹' B) := Measure.map_apply measurable_snd hB
  have hqt : q < ⊤ := by rw [hq']; exact measure_lt_top _ _
  have hfin : IsFiniteMeasure (q • starLaw γ ρ) := ⟨by rw [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]; exact hqt⟩
  have key : ∀ φ : HTest, ∫⁻ h, ex (h φ) ∂((Qm γ CA ρ).restrict (Prod.snd ⁻¹' B)).map Prod.fst = ex (kap γ ρ φ + cN γ * pt1 ρ φ 0) * q := fun φ => by
    have hm : Measurable fun h : HField => ex (h φ) := measurable_ex.comp (Lib.N25_2.measurable_eval φ)
    have hi : Measurable (B.indicator (1 : Curve → ℝ≥0∞)) := measurable_one.indicator hB
    have h1 := qe_lap hγ hρ hCA φ hi
    have m2 : Measurable fun y : HField × Curve => B.indicator (1 : Curve → ℝ≥0∞) y.2 := hi.comp measurable_snd
    have m1 : Measurable fun y : HField × Curve => ex (y.1 φ) * B.indicator (1 : Curve → ℝ≥0∞) y.2 := (hm.comp measurable_fst).mul m2
    rw [← qm_int hγ hρ hCA m1, ← qm_int hγ hρ hCA m2] at h1
    have h2 : ∫⁻ y : HField × Curve, B.indicator (1 : Curve → ℝ≥0∞) y.2 ∂Qm γ CA ρ = q := by rw [hq', ← lintegral_indicator_one hB']; rfl
    rw [h2] at h1
    rw [lintegral_map hm measurable_fst, ← lintegral_indicator hB', ← h1]
    refine lintegral_congr fun y => ?_
    by_cases hy : y.2 ∈ B
    · rw [indicator_of_mem (show y ∈ Prod.snd ⁻¹' B from hy), indicator_of_mem hy, Pi.one_apply, mul_one]
    · rw [indicator_of_notMem (show y ∉ Prod.snd ⁻¹' B from hy), indicator_of_notMem hy, mul_zero]
  have h3 : ((Qm γ CA ρ).restrict (Prod.snd ⁻¹' B)).map Prod.fst = q • starLaw γ ρ := by
    refine S03A12.law_ext_exp (fun φ => ?_) fun φ => ?_
    · rw [key, lintegral_smul_measure, star_mgf hρ, smul_eq_mul, mul_comm]
    · rw [key]; exact ENNReal.mul_lt_top (ex_ne_top _).lt_top hqt
  have h4 := congrArg (fun μ : Measure HField => μ A) h3
  rw [Measure.map_apply measurable_fst hA, Measure.restrict_apply (measurable_fst hA), Measure.smul_apply, smul_eq_mul, mul_comm] at h4
  exact h4

end MoT.N30
