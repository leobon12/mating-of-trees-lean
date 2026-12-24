import MoT.FullEA
import MoT.FullEB
import MoT.FullEDef
import MoT.S16RAD

/-!
# Items for every embedding, part C: a cone with an independent space-filling curve is a sample in another chart

`law_inv`: the law of (field, second variable) on events which do not see the charts. `exists_coupling`: if `(h, ξ)` is `AnyCoupled`, then with one uniform
variable there is a sample `(h₀, ξ₀)` of `Sfc.Coupled` and, almost surely, a factor `m ≠ 0` with `h` the field `h₀` and `ξ` the curve `ξ₀`, both moved by `z ↦ m z`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical unitInterval

namespace MoT.Full

open MoT.Sfc MoT.Pf.S17_N17_2

variable {γ : ℝ}

/-- **The law on invariant events**, for a second variable whose law does not see the charts. -/
theorem law_inv {W : ℝ} {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → PlaneField} {c : Ω → Y}
    {ν : Measure Y} [SFinite ν] (hm : AEMeasurable h P) (hh : HasLawOn P (fun ω => DSphere.mk γ (h ω, (Fin.elim0 : Fin 0 → Curve))) (cone γ W))
    (hc : P.map (fun ω => (h ω, c ω)) = (P.map h).prod ν) {mv : ℂ → Y → Y} (hmv : ∀ s : ℂ, s ≠ 0 → MeasurePreserving (mv s) ν ν)
    {D : Set (PlaneField × Y)} (hD : MeasurableSet D) (hi : ∀ s : ℂ, s ≠ 0 → ∀ g y, (chg γ ⊤ (mulChart s) g, mv s y) ∈ D ↔ (g, y) ∈ D) :
    P.map (fun ω => (h ω, c ω)) D = ((coneField γ W).prod ν) D := by
  let f : PlaneField → ℝ≥0∞ := fun g => ν (Prod.mk g ⁻¹' D)
  have hf : Measurable f := measurable_measure_prodMk_left hD
  have hfi : ∀ (g : PlaneField) (s : ℂ), s ≠ 0 → f (chg γ ⊤ (mulChart s) g) = f g := fun g s hs => by
    show ν _ = ν _
    rw [← (hmv s hs).measure_preimage (measurable_prodMk_left hD).nullMeasurableSet]
    exact congrArg _ (ext fun d => hi s hs g d)
  let F : DSphere γ 0 → ℝ≥0∞ := Quot.lift (fun p => f p.1) (by rintro p _ ⟨s, hs, rfl⟩; exact (hfi p.1 s hs).symm)
  have hF : Measurable F := fun _ hs => (hf.comp measurable_fst) hs
  have hk := measurable_surf γ
  have e1 : ∫⁻ g, f g ∂P.map h = ∫⁻ b, F b ∂cone γ W := by
    rw [← hh.2, lintegral_map' hF.aemeasurable hh.1, lintegral_map' hf.aemeasurable hm]; rfl
  have e2 : ∫⁻ g, f g ∂coneField γ W = ∫⁻ b, F b ∂cone γ W := by
    unfold cone; rw [lintegral_map hF hk]; rfl
  rw [hc, Measure.prod_apply hD, Measure.prod_apply hD]
  exact e1.trans e2.symm

/-! ## The coupling -/

/-- The charts `z ↦ s z` on pairs of field and continuous curve. -/
def actC (γ : ℝ) (s : ℂ) (p : PlaneField × C(ℝ, ℂ)) : PlaneField × C(ℝ, ℂ) := (chg γ ⊤ (mulChart (S16RA.nz s)) p.1, mvC s p.2)

theorem measurable_actC (γ : ℝ) : Measurable fun q : ℂ × (PlaneField × C(ℝ, ℂ)) => actC γ q.1 q.2 := by
  refine Measurable.prodMk ?_ (measurable_mvC measurable_fst (measurable_snd.comp measurable_snd))
  have h := S16RA.measurable_mulDec (Ω := ℂ × (PlaneField × C(ℝ, ℂ))) γ (n := 0) (a := fun q => S16RA.nz q.1) (S16RA.measurable_nz.comp measurable_fst)
    (fun q => S16RA.nz_ne _) (p := fun q => (q.2.1, Fin.elim0)) ((measurable_fst.comp measurable_snd).prodMk measurable_const)
  exact h.fst

theorem chg_chg (γ : ℝ) {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (g : PlaneField) :
    chg γ ⊤ (mulChart b) (chg γ ⊤ (mulChart a) g) = chg γ ⊤ (mulChart (a * b)) g := by
  rw [chg_comp γ (conf_mul_plane ha) (conf_mul_plane hb)]
  congr 1; funext z; exact (mul_assoc a b z).symm

theorem chg_one (γ : ℝ) (g : PlaneField) : chg γ ⊤ (mulChart 1) g = g := by
  have : mulChart 1 = (id : ℂ → ℂ) := funext fun z => one_mul z
  rw [this, chg_id]

/-- **The sample in the first-hit chart.** -/
theorem exists_coupling (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour}
    (hC : AnyCoupled γ P h ξ) :
    ∃ (h₀ : Ω × I → PlaneField) (ξ₀ : Ω × I → Contour), Coupled γ (P.prod (volume : Measure I)) h₀ ξ₀ ∧
      ∀ᵐ q ∂P.prod (volume : Measure I), ∃ m : ℂ, m ≠ 0 ∧ h q.1 = chg γ ⊤ (fun z => m⁻¹ * z) (h₀ q) ∧
        ξ₀ q ∈ Md ∧ ξ q.1 = clocked volume (dilate m (ξ₀ q)) := by
  have := hC.prob
  have hW : 0 < 4 - γ ^ 2 := by nlinarith [hγ.1, hγ.2]
  have := curve_prob hγ
  have : IsProbabilityMeasure (lawC γ) := by unfold lawC; exact (Measure.isProbabilityMeasure_map_iff measurable_toC.aemeasurable).2 inferInstance
  obtain ⟨P₀, hC₀⟩ := exists_coupled hγ
  have := hC₀.prob
  have : IsProbabilityMeasure (coneField γ (4 - γ ^ 2)) := hC₀.field.2 ▸ (Measure.isProbabilityMeasure_map_iff hC₀.field.1).2 inferInstance
  have : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
  have hcm : AEMeasurable (fun x => toC (ξ x)) P := measurable_toC.comp_aemeasurable hC.curve.1
  have hcl : P.map (fun x => toC (ξ x)) = lawC γ := by
    have := AEMeasurable.map_map_of_aemeasurable (measurable_toC.aemeasurable (μ := P.map ξ)) hC.curve.1
    rw [hC.curve.2] at this; exact this.symm
  have hj : P.map (fun x => (h x, toC (ξ x))) = (P.map h).prod (lawC γ) := by
    have h1 : IndepFun h (fun x => toC (ξ x)) P := hC.indep.comp measurable_id measurable_toC
    rw [(indepFun_iff_map_prod_eq_prod_map_map hC.meas hcm).1 h1, hcl]
  have hrad : ∀ᵐ g ∂coneField γ (4 - γ ^ 2), ∀ s : ℂ, s ≠ 0 → S16RA.rad γ (chg γ ⊤ (mulChart (S16RA.nz s)) g) = S16RA.rad γ g / ‖s‖ := by
    filter_upwards [S16RA.ae_rad hγ hW] with g hg s hs
    rw [S16RA.nz_eq hs]; exact hg s hs
  obtain ⟨f, hf, hfl, hfa⟩ := exists_sample (μ := (coneField γ (4 - γ ^ 2)).prod (lawC γ)) (act := actC γ) (r := fun p => S16RA.rad γ p.1) (measurable_actC γ)
    (fun a b ha hb p => Prod.ext (by
      show chg γ ⊤ _ (chg γ ⊤ _ p.1) = chg γ ⊤ _ p.1
      rw [S16RA.nz_eq ha, S16RA.nz_eq hb, S16RA.nz_eq (mul_ne_zero ha hb), chg_chg γ ha hb]) (mvC_mvC ha hb p.2))
    (fun p => Prod.ext (by show chg γ ⊤ _ p.1 = p.1; rw [S16RA.nz_eq one_ne_zero, chg_one]) (mvC_one p.2))
    (S16RA.measurable_rad.comp measurable_fst) (fun p => S16RA.rad_pos _)
    (Measure.quasiMeasurePreserving_fst.ae hrad)
    (S := fun x => (h x, toC (ξ x))) (hC.meas.prodMk hcm) fun D hD hi =>
      law_inv hC.meas hC.field hj (fun s hs => lawC_mv hγ hs) hD fun s hs g y => by
        have := hi s hs (g, y)
        unfold actC at this
        rwa [S16RA.nz_eq hs] at this
  have hl1 : HasLawOn (P.prod (volume : Measure I)) (fun q => (f q).1) (coneField γ (4 - γ ^ 2)) := by
    refine ⟨(measurable_fst.comp hf).aemeasurable, ?_⟩
    show (P.prod volume).map (Prod.fst ∘ f) = _
    rw [← Measure.map_map measurable_fst hf, hfl, Measure.map_fst_prod, measure_univ, one_smul]
  have hl2 : (P.prod (volume : Measure I)).map (fun q => (f q).2) = lawC γ := by
    show (P.prod volume).map (Prod.snd ∘ f) = _
    rw [← Measure.map_map measurable_snd hf, hfl, Measure.map_snd_prod, measure_univ, one_smul]
  have hback : (lawC γ).map ofC = curveLaw γ := by
    unfold lawC
    rw [Measure.map_map measurable_ofC measurable_toC]
    have e : (ofC ∘ toC) =ᵐ[curveLaw γ] id := (ae_Md hγ).mono fun c hc => ofC_toC hc.1.1.1.1
    rw [Measure.map_congr e, Measure.map_id]
  have hs2 : Measurable fun q => (f q).2 := measurable_snd.comp hf
  have hl3 : HasLawOn (P.prod (volume : Measure I)) (fun q => ofC (f q).2) (curveLaw γ) := by
    refine ⟨(measurable_ofC.comp hs2).aemeasurable, ?_⟩
    show (P.prod volume).map (ofC ∘ fun q => (f q).2) = _
    rw [← Measure.map_map measurable_ofC hs2, hl2, hback]
  have hi : IndepFun (fun q => (f q).1) (fun q => (f q).2) (P.prod (volume : Measure I)) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hl1.1 hs2.aemeasurable, hl1.2, hl2]; exact hfl
  refine ⟨fun q => (f q).1, fun q => ofC (f q).2, ⟨inferInstance, hl1, hl3, hi.comp measurable_id measurable_ofC⟩, ?_⟩
  have hM : ∀ᵐ q ∂P.prod (volume : Measure I), ofC (f q).2 ∈ Md := by
    refine ae_of_ae_map (p := fun c => c ∈ Md) hl3.1 ?_
    rw [hl3.2]; exact ae_Md hγ
  have hM' : ∀ᵐ x ∂P, ξ x ∈ Md := by
    refine ae_of_ae_map (p := fun c => c ∈ Md) hC.curve.1 ?_
    rw [hC.curve.2]; exact ae_Md hγ
  filter_upwards [hfa, hM, ae_add hM'] with q ⟨a, ha, e⟩ h1 h2
  refine ⟨a⁻¹, inv_ne_zero ha, ?_, h1, ?_⟩
  · have := congrArg Prod.fst e
    rw [inv_inv]
    refine this.trans ?_
    show chg γ ⊤ (mulChart (S16RA.nz a)) _ = _
    rw [S16RA.nz_eq ha]; rfl
  · have h3 := congrArg Prod.snd e
    rw [clocked_dilate h1 (inv_ne_zero ha), ← ofC_toC h2.1.1.1.1]
    refine congrArg Contour.mk (funext fun t => ?_)
    have h4 : toC (ξ q.1) t = mvC a (f q).2 t := congrArg (fun c : C(ℝ, ℂ) => c t) h3
    refine h4.trans ?_
    show (S16RA.nz a)⁻¹ * (f q).2 (‖S16RA.nz a‖ ^ 2 * t) = a⁻¹ * (f q).2 ((‖a⁻¹‖ ^ 2)⁻¹ * t)
    rw [S16RA.nz_eq ha, norm_inv, inv_pow, inv_inv]

end MoT.Full
