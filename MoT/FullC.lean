import MoT.Sk22Join

/-!
# Items 1.9, 1.11, 1.12 and the numbers 19.2, 19.3, 23.3 of the text: all times at once, the clock, one map for all couplings

"Determines" is meant for the law of the pair (field, curve). So the Borel maps are chosen here before the probability space.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Full

variable {Ω : Type} [MeasurableSpace Ω]

open MoT.Sfc

/-- The law of the pair (field, curve) is one law. -/
theorem coupled_law {γ : ℝ} {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} (hC : Coupled γ P h ξ) :
    HasLawOn P (fun x => (h x, ξ x)) ((coneField γ (4 - γ ^ 2)).prod (curveLaw γ)) := by
  have := hC.prob
  exact ⟨hC.field.1.prodMk hC.curve.1, by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hC.field.1 hC.curve.1).1 hC.indep, hC.field.2, hC.curve.2]⟩

/-- The product space is a coupling. -/
theorem coupled_prod {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : Coupled γ ((coneField γ (4 - γ ^ 2)).prod (curveLaw γ)) Prod.fst Prod.snd := by
  obtain ⟨P, hC⟩ := exists_coupled hγ
  have h := (coupled_law hC).2
  rw [show (fun x : PlaneField × Contour => (x.1, x.2)) = id from rfl, Measure.map_id] at h
  rwa [← h]

/-- What holds almost surely on the product space holds almost surely in every coupling. -/
theorem every_coupling {γ : ℝ} {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} (hC : Coupled γ P h ξ)
    {N : PlaneField × Contour → Prop} (H : ∀ᵐ y ∂(coneField γ (4 - γ ^ 2)).prod (curveLaw γ), N y) : ∀ᵐ x ∂P, N (h x, ξ x) :=
  ae_of_ae_map (coupled_law hC).1 ((coupled_law hC).2.symm ▸ H)

/-! ### Item 1.9 -/

/-- **The clock of item 1.9**: the curve is the sampled one with an increasing change of clock which fixes `0`. -/
theorem item1_9_clock (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      MeasureTime (planeArea γ (h x)) η ∧ η.proper ∧ η.η 0 = 0 ∧ ∃ τ : ℝ ≃o ℝ, τ 0 = 0 ∧ ξ x = retime η τ := by
  filter_upwards [MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC] with x hx
  obtain ⟨h1, h2, -, -, h5, τ, -, h7, h8⟩ := hx
  exact ⟨h1, h2, h5, τ, h7, h8⟩

/-- **Item 1.9, "defined for all `t`"**: on one event, for all pairs of times, the two frontier walks of one colour run together from the lengths `u` and
`v` on, and `u - v` is the increment; the two walks are the frontier at every time. -/
theorem item1_9_all_times (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      let Z := fun i t => coord i (lengthPair γ (h x) η t)
      (∀ i s t, ∃ u ≥ 0, ∃ v ≥ 0, u - v = Z i t - Z i s ∧ ∀ w ≥ 0, lengthWalk η.η (Z i) t (u + w) = lengthWalk η.η (Z i) s (v + w)) ∧
        ∀ t, Sfc.cut η t = ⋃ i, lengthWalk η.η (Z i) t '' Ici 0 := by
  filter_upwards [MoT.JNH.thm20_1 γ hγ P h ξ hC (TopologicalSpace.denseSeq ℂ) (TopologicalSpace.denseRange_denseSeq ℂ)] with x hx
  refine ⟨fun i s t => ?_, hx.2⟩
  obtain ⟨u, hu, v, hv, h1, -, h3⟩ := (hx.1 i).merge s t
  exact ⟨u, hu, v, hv, h1, h3⟩

/-- **Item 1.9**, all clauses: the covariance; the clock is an increasing change of the clock of the sampled curve; invariance of the decorated surface
under a shift; the independent halves; the net lengths of the frontiers at all times at once. -/
theorem item1_9 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    (kappa' γ ∈ Ioc 4 8 → BrownianLengths γ) ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
      let η := fun x => quantumCurve γ (h x) (ξ x)
      (∀ᵐ x ∂P, MeasureTime (planeArea γ (h x)) (η x) ∧ (η x).proper ∧ (η x).η 0 = 0 ∧ ∃ τ : ℝ ≃o ℝ, τ 0 = 0 ∧ ξ x = retime (η x) τ) ∧
      (∀ t : ℝ, let X := fun x => onSphere₁ γ (h x) (η x)
        let Y := fun x => onSphere₁ γ (rerootField γ (h x) (η x) t) (reroot (η x) t)
        AEMeasurable X P ∧ AEMeasurable Y P ∧ P.map X = P.map Y) ∧
      (∃ r : Side → Ω → RawChain (Dec hWin 1), (∀ e, AEMeasurable (r e) P) ∧
        (∀ᵐ x ∂P, ∀ e, IsHalf γ (h x) (η x) 0 e (r e x)) ∧
        P.map (fun x => (plainBeads γ (forget (r .left x)), plainBeads γ (forget (r .right x)))) =
          (wedge γ (2 - γ ^ 2 / 2)).prod (wedge γ (2 - γ ^ 2 / 2)) ∧
        P.map (fun x => (beads γ (r .left x), beads γ (r .right x))) = (halfLaw γ).prod (halfLaw γ)) ∧
      ∀ᵐ x ∂P, let Z := fun i t => coord i (lengthPair γ (h x) (η x) t)
        (∀ i s t, ∃ u ≥ 0, ∃ v ≥ 0, u - v = Z i t - Z i s ∧
          ∀ w ≥ 0, lengthWalk (η x).η (Z i) t (u + w) = lengthWalk (η x).η (Z i) s (v + w)) ∧
          ∀ t, Sfc.cut (η x) t = ⋃ i, lengthWalk (η x).η (Z i) t '' Ici 0 :=
  ⟨(MoT.Sk22.join1_9 γ hγ).1, fun P h ξ hC => ⟨item1_9_clock γ hγ P h ξ hC, ((MoT.Sk22.join1_9 γ hγ).2 P h ξ hC).2.1, ((MoT.Sk22.join1_9 γ hγ).2 P h ξ hC).2.2,
    item1_9_all_times γ hγ P h ξ hC⟩⟩

/-! ### One map for all couplings -/

/-- **Item 1.11**: one Borel function `G` gives field and curve, up to a rotation, from the pair of lengths, in every coupling. -/
theorem item1_11 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    ∃ G : (ℝ → ℝ × ℝ) → PlaneField × Contour, Measurable G ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
        let η := fun x => quantumCurve γ (h x) (ξ x)
        ∀ᵐ x ∂P, ∃ θ : ℝ, (h x, η x) = similar γ (cis θ) (G (lengthPair γ (h x) (η x))) := by
  obtain ⟨G, hG, H⟩ := MoT.Pf.SfcItem9.item1_11 γ hγ _ _ _ (coupled_prod hγ)
  exact ⟨G, hG, fun P h ξ hC => every_coupling hC H⟩

/-- **Item 1.12**: for every bounded Borel test `f` the functions `g n` of the observations at the times `j/n` are chosen before the coupling. -/
theorem item1_12_mesh (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (f : DSphere γ 1 → ℝ) (hf : Measurable f) (hb : ∃ M, ∀ y, |f y| ≤ M) :
    ∃ g : ℕ → (ℤ → ℝ × ℝ) → ℝ, (∀ n, Measurable (g n)) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
        let η := fun x => quantumCurve γ (h x) (ξ x)
        let Z := fun x => lengthPair γ (h x) (η x)
        Tendsto (fun n : ℕ => eLpNorm (fun x => f (onSphere₁ γ (h x) (η x)) - g n fun j => Z x (j / n)) 2 P) atTop (𝓝 0) := by
  have h0 := coupled_prod hγ
  obtain ⟨g, hg, H⟩ := MoT.Pf.SfcItem12.item1_12_mesh γ hγ _ _ _ h0 f hf hb
  refine ⟨g, hg, fun P h ξ hC => ?_⟩
  obtain ⟨σ, r, -, -, H3⟩ := MoT.SkB.thm19_3 γ hγ
  refine H.congr fun n => ?_
  let D : PlaneField × Contour → ℝ := fun y => f (onSphere₁ γ y.1 (quantumCurve γ y.1 y.2)) -
    g n fun j => lengthPair γ y.1 (quantumCurve γ y.1 y.2) (j / n)
  have hD : AEMeasurable D ((coneField γ (4 - γ ^ 2)).prod (curveLaw γ)) :=
    (hf.comp_aemeasurable (MoT.SkB.thm17_1 γ hγ _ _ _ h0 0).1).sub ((hg n).comp_aemeasurable (aemeasurable_pi_iff.2 fun j => (H3 _ _ _ h0).1.meas _))
  have e := coupled_law hC
  rw [← e.2] at hD
  have := eLpNorm_map_measure (p := 2) hD.aestronglyMeasurable e.1
  rw [e.2] at this
  exact this

/-- **Lemma 19.2**: for a fixed side and a fixed distance of time one Borel function gives the two increments from the half, in every coupling. -/
theorem lemma19_2 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (a : ℝ) (e : Side) (u : ℝ) (hu : 0 ≤ u) :
    ∃ g : Chain (DBead γ 1) → ℝ × ℝ, Measurable g ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
        ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
          ∀ r, IsHalf γ (h x) η a e r → ∀ i, coord i (g (beads γ r)) = increment γ (h x) η i a (a + e.sign * u) := by
  obtain ⟨g, hg, H⟩ := MoT.SkB.lemma19_2 γ hγ _ _ _ (coupled_prod hγ) a e u hu
  exact ⟨g, hg, fun P h ξ hC => every_coupling hC H⟩

/-- **Theorem 19.3, last clause**: one Borel function gives the path of the increments from the half, in every coupling. -/
theorem thm19_3_half (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (a : ℝ) (e : Side) :
    ∃ g : Chain (DBead γ 1) → ℝ → ℝ × ℝ, Measurable g ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
        let η := fun x => quantumCurve γ (h x) (ξ x)
        let Z := fun x => lengthPair γ (h x) (η x)
        ∀ᵐ x ∂P, ∀ r, IsHalf γ (h x) (η x) a e r → ∀ u, 0 ≤ u → g (beads γ r) u = Z x (a + e.sign * u) - Z x a := by
  obtain ⟨σ, r, -, -, H⟩ := MoT.SkB.thm19_3 γ hγ
  obtain ⟨g, hg, H⟩ := (H _ _ _ (coupled_prod hγ)).2.2.2 a e
  exact ⟨g, hg, fun P h ξ hC => every_coupling hC H⟩

/-- **Theorem 23.3**: the three Borel functions are chosen before the coupling. -/
theorem thm23_3 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    (∃ G : (ℝ → ℝ × ℝ) → PlaneField × Contour, Measurable G ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
        let η := fun x => quantumCurve γ (h x) (ξ x)
        let Z := fun x => lengthPair γ (h x) (η x)
        ∀ᵐ x ∂P, ∃ θ : ℝ, (h x, η x) = similar γ (cis θ) (G (Z x))) ∧
    (∃ G : (ℝ → ℝ × ℝ) → PlaneField × Contour, Measurable G ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
        let η := fun x => quantumCurve γ (h x) (ξ x)
        let Z := fun x => lengthPair γ (h x) (η x)
        ∀ᵐ x ∂P, ∃ r, HasCap ((η x).interval (-1) 1) r ∧
          ∃ θ : ℝ, similar γ ((r⁻¹ : ℝ) : ℂ) (h x, η x) = similar γ (cis θ) (G (Z x))) ∧
    ∀ (a : ℝ) (e : Side), ∃ G : (ℝ → ℝ × ℝ) → Chain (DBead γ 1), Measurable G ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
        let η := fun x => quantumCurve γ (h x) (ξ x)
        let Z := fun x => lengthPair γ (h x) (η x)
        ∀ᵐ x ∂P, ∀ r, IsHalf γ (h x) (η x) a e r →
          beads γ r = G (fun u => if 0 ≤ u then Z x (a + e.sign * u) - Z x a else 0) := by
  obtain ⟨⟨G, hG, H⟩, ⟨G', hG', H'⟩, H''⟩ := MoT.Pf.S23_3.thm23_3 γ hγ _ _ _ (coupled_prod hγ)
  refine ⟨⟨G, hG, fun P h ξ hC => every_coupling hC H⟩, ⟨G', hG', fun P h ξ hC => every_coupling hC H'⟩, fun a e => ?_⟩
  obtain ⟨g, hg, H⟩ := H'' a e
  exact ⟨g, hg, fun P h ξ hC => every_coupling hC H⟩

end MoT.Full
