import IGBlueprint.Lib.N21_2FinPush
import IGBlueprint.Lib.N25_6WindowReadMeas
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.Lib.N76_1FinRefl
import IGBlueprint.Lib.N76_1FinTransport
import IGBlueprint.S76WeldingData
import LQGMetric.Papers.CONF.S3D112M2
import LQGMetric.Papers.CONF.S3D127A1
import MoT.LevBasic

/-!
# 22.C1, part E: a stable subordinator is carried to another space by equal laws

`X v` on `(A, μ)` is a subordinator, `X v = Y v ∘ g` almost surely for each `v`, and `f : Ω → B` has the law of `g`. Then `Y v ∘ f` is a subordinator with the same
exponent, if its paths are nondecreasing and have left limits (`carry`). Change of the unit of the label: `unit_label`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S22C1

open MoT.Lev

theorem carry {A B Ω : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace Ω] {μ : Measure A} {P : Measure Ω} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure P] {β c : ℝ} {X : ℝ≥0 → A → ℝ} (hX : IsStableSub β c X μ) {f : Ω → B} {g : A → B} (hf : AEMeasurable f P) (hg : AEMeasurable g μ)
    (hfg : P.map f = μ.map g) {Y : ℝ≥0 → B → ℝ} (hY : ∀ v, Measurable (Y v)) (hXY : ∀ v, X v =ᵐ[μ] fun a => Y v (g a))
    (hpath : ∀ᵐ ω ∂P, Monotone (fun v => Y v (f ω)) ∧ IsCadlag fun v => Y v (f ω)) : IsStableSub β c (fun v ω => Y v (f ω)) P := by
  -- a Borel function of finitely many labels has the same law on both sides
  have law : ∀ {E : Type} [MeasurableSpace E] (φ : B → E), Measurable φ → P.map (fun ω => φ (f ω)) = μ.map fun a => φ (g a) := fun φ hφ => by
    have h1 := congrArg (Measure.map φ) hfg
    rwa [AEMeasurable.map_map_of_aemeasurable hφ.aemeasurable hf, AEMeasurable.map_map_of_aemeasurable hφ.aemeasurable hg] at h1
  have idn : ∀ φ : B → ℝ, Measurable φ → IdentDistrib (fun ω => φ (f ω)) (fun a => φ (g a)) P μ := fun φ hφ =>
    ⟨hφ.comp_aemeasurable hf, hφ.comp_aemeasurable hg, law φ hφ⟩
  have back : ∀ v, IdentDistrib (fun ω => Y v (f ω)) (X v) P μ := fun v =>
    (idn (Y v) (hY v)).trans (IdentDistrib.of_ae_eq (hX.meas v) (hXY v)).symm
  refine ⟨⟨fun v => (hY v).comp_aemeasurable hf, ?_, ?_, fun s t hst => ?_, hpath.mono fun _ h => h.2⟩, hpath.mono fun _ h => h.1, fun v q hq => ?_⟩
  · exact (back 0).symm.ae_snd (p := fun x : ℝ => x = 0) (measurableSet_singleton 0) hX.zero
  · intro m t ht
    have h1 := hX.indep m t ht
    have h2 : iIndepFun (fun (i : Fin m) a => Y (t i.succ) (g a) - Y (t i.castSucc) (g a)) μ :=
      h1.congr fun i => by filter_upwards [hXY (t i.succ), hXY (t i.castSucc)] with a h3 h4; rw [h3, h4]
    have hm : ∀ i : Fin m, Measurable fun b => Y (t i.succ) b - Y (t i.castSucc) b := fun i => (hY _).sub (hY _)
    refine (iIndepFun_iff_map_fun_eq_pi_map fun i => (hm i).comp_aemeasurable hf).2 ?_
    have h3 := (iIndepFun_iff_map_fun_eq_pi_map fun i => (hm i).comp_aemeasurable hg).1 h2
    have h4 := law (fun b (i : Fin m) => Y (t i.succ) b - Y (t i.castSucc) b) (measurable_pi_iff.2 hm)
    refine h4.trans (h3.trans ?_)
    congr 1
    funext i
    exact (law _ (hm i)).symm
  · have h1 := idn (fun b => Y t b - Y s b) ((hY t).sub (hY s))
    have h2 : IdentDistrib (fun a => X t a - X s a) (fun a => Y t (g a) - Y s (g a)) μ μ :=
      IdentDistrib.of_ae_eq ((hX.meas t).sub (hX.meas s)) (by filter_upwards [hXY t, hXY s] with a h3 h4; rw [h3, h4])
    exact (h1.trans h2.symm).trans ((hX.stat s t hst).trans (back (t - s)).symm)
  · have h1 := ((back v).comp (u := fun x => Real.exp (-q * x)) (by fun_prop)).integral_eq
    exact h1.trans (hX.laplace v q hq)

/-- The constant of the exponent goes into the unit of the label. -/
theorem unit_label {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {β c : ℝ} (hc : 0 < c) {T : ℝ≥0 → Ω → ℝ} (hT : IsStableSub β c T P) :
    IsStableSub β 1 (fun v ω => T (c.toNNReal⁻¹ * v) ω) P := by
  set k : ℝ≥0 := c.toNNReal⁻¹ with hk
  have hk0 : 0 < k := inv_pos.2 (Real.toNNReal_pos.2 hc)
  have hm : Monotone fun v : ℝ≥0 => k * v := fun a b h => mul_le_mul_of_nonneg_left h hk0.le
  have hsm : StrictMono fun v : ℝ≥0 => k * v := fun a b h => mul_lt_mul_of_pos_left h hk0
  have hct : Continuous fun v : ℝ≥0 => k * v := by fun_prop
  refine ⟨⟨fun v => hT.meas _, by simpa using hT.zero, fun m t ht => hT.indep m _ (hm.comp ht), fun s t hst => ?_, ?_⟩, ?_, fun v q hq => ?_⟩
  · have h1 := hT.stat _ _ (hm hst)
    simp only [← mul_tsub] at h1
    exact h1
  · filter_upwards [hT.cadlag, hT.mono] with ω h1 h2
    refine ⟨fun v => ?_, fun v => ⟨_, (h2.comp hm).tendsto_leftLim v⟩⟩
    have h3 : Tendsto (fun u : ℝ≥0 => k * u) (𝓝[>] v) (𝓝[>] (k * v)) :=
      tendsto_nhdsWithin_iff.2 ⟨(hct.tendsto v).mono_left nhdsWithin_le_nhds, by filter_upwards [self_mem_nhdsWithin] with u hu using hsm hu⟩
    exact (h1.1 (k * v)).tendsto.comp h3
  · filter_upwards [hT.mono] with ω h using h.comp hm
  · have h1 := hT.laplace (k * v) q hq
    rw [h1]
    congr 2
    rw [NNReal.coe_mul, hk, NNReal.coe_inv, Real.coe_toNNReal _ hc.le]
    field_simp

end MoT.S22C1
