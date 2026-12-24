import MoT.S26TRAC
import MoT.S17BR

/-!
# 26.Tr1, part D: the decoder of one duration, forwards at all scales, and the reversed order

* Forwards at the scale `c` (`right_case`): by `SkB.n17_7` with the constant `b = (2/γ) log c` the sample with lengths multiplied by `c` is `s x` times a
  new coupling; records do not see the similarity (`recAt_dilate`), nor does the path of lengths (`lengthPair_similar`), although the factor `s x`
  is random and `lengthPair` is read from walks which are defined for almost every curve only.
* Backwards: the reversed curve is again a coupling (`rev_coupled`), and its path is the exchanged one (`S19BRB.n19_7_moves`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S26TRA

open MoT.Sfc IGBlueprint.Lib

variable {Ω : Type} [MeasurableSpace Ω] {γ : ℝ} {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour}

/-- An independent variable can be added to the space (as in `SkBJoin`, which is a join file). -/
theorem coupled_prod (hC : Coupled γ P h ξ) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    Coupled γ (P.prod ν) (fun q => h q.1) (fun q => ξ q.1) ∧ IndepFun (fun q : Ω × ℝ => q.2) (fun q => (h q.1, ξ q.1)) (P.prod ν) := by
  have := hC.prob
  have hf : MeasurePreserving (Prod.fst : Ω × ℝ → Ω) (P.prod ν) P := measurePreserving_fst
  have hl {X : Type} [MeasurableSpace X] {F : Ω → X} {μ : Measure X} (H : HasLawOn P F μ) : HasLawOn (P.prod ν) (fun q => F q.1) μ := by
    refine ⟨H.1.comp_quasiMeasurePreserving hf.quasiMeasurePreserving, ?_⟩
    have h1 : AEMeasurable F ((P.prod ν).map Prod.fst) := by rw [hf.map_eq]; exact H.1
    have h2 := AEMeasurable.map_map_of_aemeasurable h1 measurable_fst.aemeasurable
    rw [hf.map_eq, H.2] at h2
    exact h2.symm
  have hp : AEMeasurable (fun x => (h x, ξ x)) P := hC.field.1.prodMk hC.curve.1
  have hpl : P.map (fun x => (h x, ξ x)) = (P.map h).prod (P.map ξ) :=
    (indepFun_iff_map_prod_eq_prod_map_map hC.field.1 hC.curve.1).1 hC.indep
  refine ⟨⟨inferInstance, hl hC.field, hl hC.curve, ?_⟩, (indepFun_prod₀ (μ := P) (ν := ν) (X := fun x => (h x, ξ x)) (Y := id) hp aemeasurable_id).symm⟩
  rw [indepFun_iff_map_prod_eq_prod_map_map (hl hC.field).1 (hl hC.curve).1, (hl (μ := P.map fun x => (h x, ξ x)) ⟨hp, rfl⟩).2, hpl,
    (hl hC.field).2, (hl hC.curve).2, hC.field.2, hC.curve.2]

theorem ac_gauss : (volume : Measure ℝ) ≪ gaussianReal 0 1 := gaussianReal_absolutelyContinuous' 0 one_ne_zero

/-! ### The sample is good at almost every time -/

theorem ae_eqv_time (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) (κ : ℝ) :
    ∀ᵐ x ∂P, ∀ᵐ t : ℝ, Eqv (γ ^ 2) (clocked volume (reroot (quantumCurve γ (h x) (ξ x)) (κ * t))) := by
  have := hC.prob
  obtain ⟨hC1, hi⟩ := coupled_prod hC (gaussianReal 0 1)
  have hm : Measurable fun t : ℝ => κ * t := measurable_const_mul κ
  have h1 := MoT.S17BR.n17_6_curve_check γ hγ _ _ _ hC1 (fun q => κ * q.2) (hm.comp measurable_snd).aemeasurable
    (hi.comp (φ := fun t => κ * t) (ψ := id) hm measurable_id) (Eqv (γ ^ 2)) (ae_eqv hγ)
  filter_upwards [Measure.ae_ae_of_ae_prod h1] with x hx using ac_gauss.ae_le hx

theorem ae_eqv_zero (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) :
    ∀ᵐ x ∂P, Eqv (γ ^ 2) (clocked volume (reroot (quantumCurve γ (h x) (ξ x)) 0)) := by
  have := hC.prob
  exact MoT.S17BR.n17_6_curve_check γ hγ P h ξ hC (fun _ => 0) aemeasurable_const (indepFun_const_left _ _) (Eqv (γ ^ 2)) (ae_eqv hγ)

theorem ae_clockable (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) :
    ∀ᵐ x ∂P, ∀ u, Clockable (reroot (quantumCurve γ (h x) (ξ x)) u) := by
  have h1 : ∀ᵐ x ∂P, (ξ x).areaTime := by
    refine ae_of_ae_map (p := fun c : Contour => c.areaTime) hC.curve.1 ?_
    rw [hC.curve.2]; exact (curveLaw_good hγ).mono fun c hc => hc.1.2.2
  filter_upwards [h1, MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC] with x h2 h3 u
  obtain ⟨-, -, -, -, -, τ, -, -, h4⟩ := h3
  exact clockable_reroot h2 τ h4 u

theorem ae_goodWalks (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) :
    ∀ᵐ x ∂P, ∀ᵐ t : ℝ, ∃ S : Set ℝ, (0 : ℝ) ∈ S ∧ t ∈ S ∧ GoodWalks γ (h x) (quantumCurve γ (h x) (ξ x)) S := by
  have h1 := (MoT.Sfc.lemma18_1 γ hγ P h ξ hC (fun _ => 0) (fun _ => 0) 1).1
  have h2 := ((volume_preserving_funUnique (Fin 1) ℝ).symm _).quasiMeasurePreserving
  filter_upwards [h1] with x hx
  filter_upwards [h2.ae hx] with t ht
  exact ⟨_, Or.inl (Or.inr ⟨0, rfl⟩), Or.inr ⟨0, rfl⟩, ht⟩

/-! ### The path of lengths does not see a random similarity -/

/-- If the curve of a coupling, with the clock multiplied by `κ`, and a field `g` are the similarity by the random factor `s` of another coupling, the
paths of lengths are the same. -/
theorem lengthPair_similar (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) {h' : Ω → PlaneField} {ξ' : Ω → Contour} (hC' : Coupled γ P h' ξ')
    {κ : ℝ} (hκ : 0 < κ) {s : Ω → ℝ} (hs : ∀ x, 0 < s x) {g : Ω → PlaneField}
    (H : ∀ᵐ x ∂P, (g x, retime (quantumCurve γ (h x) (ξ x)) fun t => κ * t) =
      similar γ (s x : ℂ) (h' x, quantumCurve γ (h' x) (ξ' x))) :
    ∀ᵐ x ∂P, lengthPair γ (g x) (retime (quantumCurve γ (h x) (ξ x)) fun t => κ * t) =
      lengthPair γ (h' x) (quantumCurve γ (h' x) (ξ' x)) := by
  filter_upwards [H, ae_eqv_time hγ hC κ, ae_eqv_zero hγ hC, ae_clockable hγ hC, ae_eqv_time hγ hC' 1, ae_eqv_zero hγ hC', ae_clockable hγ hC',
    ae_goodWalks hγ hC'] with x h0 a1 a2 a3 b1 b2 b3 b4
  have hg : g x = chg γ ⊤ (fun z => (s x : ℂ)⁻¹ * z) (h' x) := congrArg Prod.fst h0
  have hc : (retime (quantumCurve γ (h x) (ξ x)) fun t => κ * t) = dilate (s x) (quantumCurve γ (h' x) (ξ' x)) := congrArg Prod.snd h0
  have key : ∀ᵐ t : ℝ, ∀ i, increment γ (g x) (retime (quantumCurve γ (h x) (ξ x)) fun t => κ * t) i 0 t =
      increment γ (h' x) (quantumCurve γ (h' x) (ξ' x)) i 0 t := by
    filter_upwards [a1, b1, b4, Measure.ae_ne volume (0 : ℝ)] with t c1 c2 c3 c4 i
    obtain ⟨S, h0S, htS, hG⟩ := c3
    rw [one_mul] at c2
    rw [hg]
    exact increment_dilate hκ (hs x) hc hG h0S htS c4 a3 b3 a2 b2 c1 c2 i
  have e : IsPair γ (g x) (retime (quantumCurve γ (h x) (ξ x)) fun t => κ * t) = IsPair γ (h' x) (quantumCurve γ (h' x) (ξ' x)) := by
    funext z
    refine propext (and_congr_right fun _ => ⟨fun h1 => ?_, fun h1 => ?_⟩)
    · filter_upwards [h1, key] with t c1 c2 i using (c1 i).trans (c2 i)
    · filter_upwards [h1, key] with t c1 c2 i using (c1 i).trans (c2 i).symm
  unfold lengthPair
  rw [e]

end MoT.S26TRA
