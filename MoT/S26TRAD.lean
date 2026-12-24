import MoT.S19BRB

/-!
# 26.Tr1, part D: the decoder of one duration, forwards at all scales, and the reversed order

* Forwards at the scale `c` (`right_case`): by `S17BS.n17_7_check` with the constant `b = (2/γ) log c` the sample with lengths multiplied by `c` is `s x` times a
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
  have h1 := (MoT.Pf.S18_main.lemma18_1 γ hγ P h ξ hC (fun _ => 0) (fun _ => 0) 1).1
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

/-! ### The two orders -/

/-- The property of the decoder of the duration `d`: the conclusion of `S21BS.n23_T8_at_check`. -/
def Decodes (γ d : ℝ) (Φ : C(ℝ, ℝ × ℝ) → (ℚ × ℚ × ℚ → OnePoint ℂ)) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
    ∀ τ : Ω → ℝ, AEMeasurable τ P → IndepFun τ (fun x => (h x, ξ x)) P → ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ z : C(ℝ, ℝ × ℝ), ⇑z = lengthPair γ (h x) η → SkB.recAt (τ x) d η.η = Φ (SkB.incAt (τ x) d z)

/-- The decoder at almost every start. -/
theorem decodes_ae {d : ℝ} {Φ : C(ℝ, ℝ × ℝ) → (ℚ × ℚ × ℚ → OnePoint ℂ)} (H : Decodes γ d Φ) (hC : Coupled γ P h ξ) :
    ∀ᵐ p ∂P.prod volume, let η := quantumCurve γ (h p.1) (ξ p.1)
      ∀ z : C(ℝ, ℝ × ℝ), ⇑z = lengthPair γ (h p.1) η → SkB.recAt p.2 d η.η = Φ (SkB.incAt p.2 d z) := by
  have := hC.prob
  obtain ⟨hC1, hi⟩ := coupled_prod hC (gaussianReal 0 1)
  exact (Measure.AbsolutelyContinuous.rfl.prod ac_gauss).ae_le (H _ _ _ hC1 (fun q => q.2) measurable_snd.aemeasurable hi)

/-- **Forwards, at the scale `c`.** -/
theorem right_case (hγ : γ ∈ Ioo 0 2) {d : ℝ} {Φ : C(ℝ, ℝ × ℝ) → (ℚ × ℚ × ℚ → OnePoint ℂ)} (H : Decodes γ d Φ) (hC : Coupled γ P h ξ)
    {c : ℝ} (hc : 0 < c) :
    ∀ᵐ p ∂P.prod volume, let η := quantumCurve γ (h p.1) (ξ p.1)
      ∀ Z : C(ℝ, ℝ × ℝ), (∀ t, Z t = c • lengthPair γ (h p.1) η (t / c ^ 2)) →
        SkB.recAt p.2 d (retime η fun t => t / c ^ 2).η = Φ (SkB.incAt p.2 d Z) := by
  have := hC.prob
  set b : ℝ := 2 / γ * Real.log c with hb
  have hγ0 : γ ≠ 0 := hγ.1.ne'
  have e1 : γ * b = 2 * Real.log c := by rw [hb]; field_simp
  have e2 : Real.exp (-(γ * b)) = (c ^ 2)⁻¹ := by
    rw [Real.exp_neg, e1, two_mul, Real.exp_add, Real.exp_log hc, pow_two]
  have e3 : Real.exp (γ * b / 2) = c := by rw [e1, mul_div_cancel_left₀ _ two_ne_zero, Real.exp_log hc]
  obtain ⟨h', ξ', s, hC', -, hs, -, h1⟩ := MoT.S17BS.n17_7_check γ hγ P h ξ hC (fun _ => b) aemeasurable_const (indepFun_const_left _ _)
  have h2 : ∀ᵐ x ∂P, (shift (h x) b, retime (quantumCurve γ (h x) (ξ x)) fun t => Real.exp (-(γ * b)) * t) =
      similar γ (s x : ℂ) (h' x, quantumCurve γ (h' x) (ξ' x)) := h1.mono fun x hx => by rw [← hx.1]; exact hx.2
  have h3 := lengthPair_similar hγ hC hC' (Real.exp_pos _) hs h2
  have h4 : ∀ᵐ x ∂P, dilate (s x) (quantumCurve γ (h' x) (ξ' x)) = (retime (quantumCurve γ (h x) (ξ x)) fun t => t / c ^ 2) ∧
      lengthPair γ (h' x) (quantumCurve γ (h' x) (ξ' x)) = fun t => c • lengthPair γ (h x) (quantumCurve γ (h x) (ξ x)) (t / c ^ 2) := by
    filter_upwards [h1, h2, h3, MoT.S19BRB.n19_7_moves γ hγ P h ξ hC b 1 one_ne_zero] with x k1 k2 k3 k4
    refine ⟨(congrArg Prod.snd k2).symm.trans ?_, ?_⟩
    · refine congrArg (retime _) (funext fun t => ?_)
      rw [e2, div_eq_inv_mul]
    · rw [← k3, ← k1.1, k4.2.2.1, e3, e2]
      funext t
      rw [div_eq_inv_mul]
  filter_upwards [decodes_ae H hC', Measure.quasiMeasurePreserving_fst.ae h4] with p k1 k2
  dsimp only
  intro Z hZ
  rw [← k2.1, recAt_dilate _ _ (ne_of (hs p.1))]
  exact k1 Z (by rw [k2.2]; exact funext hZ)

/-- The reversed curve is again a coupling, and its quantum curve is the reversed one. -/
theorem rev_coupled (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) :
    Coupled γ P h (fun x => retime (ξ x) fun t => -t) ∧
      ∀ᵐ x ∂P, quantumCurve γ (h x) (retime (ξ x) fun t => -t) = retime (quantumCurve γ (h x) (ξ x)) fun t => -t := by
  obtain ⟨r1, r2⟩ := MoT.Pf.S17_N17_2.curveLaw_reverse γ hγ
  have r1' : AEMeasurable (fun c : Contour => retime c fun t => -t) (P.map ξ) := by rw [hC.curve.2]; exact r1
  refine ⟨⟨hC.prob, hC.field, ⟨r1'.comp_aemeasurable hC.curve.1, ?_⟩, ?_⟩, ?_⟩
  · have h1 := AEMeasurable.map_map_of_aemeasurable r1' hC.curve.1
    rw [hC.curve.2, r2] at h1
    exact h1.symm
  · exact hC.indep.comp₀ hC.field.1 hC.curve.1 aemeasurable_id r1'
  · filter_upwards [MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC] with x hx
    obtain ⟨h1, -, -, -, -, τ, -, h2, h3⟩ := hx
    have h1 : MeasureTime (planeArea γ (h x)) (quantumCurve γ (h x) (ξ x)) := h1
    have h3 : ξ x = retime (quantumCurve γ (h x) (ξ x)) τ := h3
    set η := quantumCurve γ (h x) (ξ x) with hη
    have h4 : MeasureTime (planeArea γ (h x)) (retime η fun t => -t) := by
      intro a b hab
      have e : (retime η fun t => -t).interval a b = η.interval (-b) (-a) := by
        show (η.η ∘ fun t => -t) '' Icc a b = η.η '' Icc (-b) (-a)
        rw [image_comp]; congr 1
        exact image_neg_Icc a b
      rw [e, h1 _ _ (neg_le_neg hab)]
      congr 1; ring
    let σ : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective (fun t => -τ (-t)) (fun a b hab => neg_lt_neg (τ.strictMono (neg_lt_neg hab)))
      fun t => ⟨-τ.symm (-t), by simp⟩
    have hσ : ∀ t, σ t = -τ (-t) := fun _ => rfl
    refine clocked_unique h4 σ (by rw [hσ, neg_zero, h2, neg_zero]) ?_
    rw [h3]
    refine congrArg Contour.mk (funext fun t => ?_)
    show η.η (τ (-t)) = η.η (-σ t)
    rw [hσ, neg_neg]

end MoT.S26TRA
