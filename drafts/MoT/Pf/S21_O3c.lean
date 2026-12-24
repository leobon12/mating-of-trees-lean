import MoT.Pf.S18_N6a

/-!
# 21.O3, the walks of the contour law

The walks of the drawn contour, read on the plane field which builds it: they are the limit lines of the canonical rays,
and these have the local form, merge, avoid the other points and follow the meeting rules (18.1). `ae_exists_field`
brings an almost sure fact about the plane field to any space which carries a contour of the contour law.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N32_1Fin
open MoT.Pf.S17_N17_2 MoT.Pf.S23_P1 MoT.Pf.S17_N17_2b MoT.Sfc

namespace MoT.Pf.S21_O3c

/-- The contour built from a plane field. -/
def built (γ : ℝ) (h : PlaneField) : Contour := planeContour (γ ^ 2) (reduceField (period (γ ^ 2)) h)

/-- **The walks at countably many points, read on the plane field.** -/
theorem ae_walks (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (zs : ℕ → ℂ) :
    ∀ᵐ h ∂plaw (sd (γ ^ 2)), ∀ i : Side, (∀ n n', zs n ≠ zs n' ∨ n = n') → ∃ (x : ℕ → ℝ → ℂ) (a : ℕ → Passage),
      (∀ n, walk (γ ^ 2) (built γ h) ((built γ h).through (zs n)) i = crv (x n) (zs n)) ∧
      (∀ n, Ridge (x n) (zs n)) ∧ (∀ n n', n ≠ n' → Mrg (x n) (x n')) ∧
      (∀ n n', n ≠ n' → ∀ s, x n s ≠ zs n') ∧ (∀ n, (a n).pos = x n) ∧ (∀ n n', (a n).offset = (a n').offset) ∧
      (∀ n s, (a n).localArc s) ∧
      ∀ n n' s t, (a n).pos s = (a n').pos t → (a n).matchedOut (a n') (γ ^ 2) s t ∨
        ((a n).rule (a n') (γ ^ 2) s t ∧
          ∀ e d, (a n).signed (a n') (γ ^ 2) s t e d → ∃ m : ℤ, d = m * (period (γ ^ 2) / 2)) := by
  have hk : flowing (γ ^ 2) := flowing_sq hγ
  have : Countable Side :=
    Function.Injective.countable (f := fun i : Side => decide (i = .left)) fun a b h => by
      cases a <;> cases b <;> simp_all
  obtain ⟨hG, ⟨F, hF⟩, -⟩ := graph28_3 IGBlueprint.n27_5 IGBlueprint.n28_2 hk
  choose S _ hS hS' using fun q : ℕ × Side => exists_ray_sample hk hF (colourAngle q.2) (zs q.1)
  have hfam : WalkFamily (γ ^ 2) (plaw (sd (γ ^ 2))) zs id (fun h q => S q h) :=
    ⟨hk, fits_plane hk, isProb_plaw (good hk), ⟨aemeasurable_id, Measure.map_id⟩, hS⟩
  have h1 : ∀ᵐ h ∂plaw (sd (γ ^ 2)), ∀ q : ℕ × Side,
      walk (γ ^ 2) (built γ h) ((built γ h).through (zs q.1)) q.2 = Ray.limitPath ⊤ (zs q.1) (S q h) :=
    ae_all_iff.2 fun q => MoT.Pf.S18_N6.walk_read hk hF (zs q.1) q.2 (S q) (hS' q)
  have h2 : ∀ᵐ h ∂plaw (sd (γ ^ 2)), ∀ q : ℕ × Side,
      ∃ j : ℤ, S q h = ((ray F (colourAngle q.2) (zs q.1) h).addIndex j).sequence := ae_all_iff.2 hS'
  have h3 : ∀ᵐ h ∂plaw (sd (γ ^ 2)), ∀ q : ℕ × Side, Nice (ray F (colourAngle q.2) (zs q.1) h) :=
    ae_all_iff.2 fun q => ae_ray hk hF (colourAngle q.2) (zs q.1)
  have h4 : ∀ᵐ h ∂plaw (sd (γ ^ 2)), ∀ (i : Side) (n n' : ℕ),
      Mrg (ln F (colourAngle i) (zs n) h) (ln F (colourAngle i) (zs n') h) :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun n => ae_all_iff.2 fun n' =>
      ae_mrg @IGBlueprint.n27_1 @IGBlueprint.n27_5 @IGBlueprint.n28_2 hk hG hF (colourAngle i) (zs n) (zs n')
  have h5 : ∀ᵐ h ∂plaw (sd (γ ^ 2)), ∀ (i : Side) (n n' : ℕ), zs n ≠ zs n' →
      ∀ s, ln F (colourAngle i) (zs n) h s ≠ zs n' := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun n => ae_all_iff.2 fun n' => ?_
    by_cases h : zs n = zs n'
    · exact Eventually.of_forall fun _ h' => absurd h h'
    · exact (ae_ne hk hF (colourAngle i) h).mono fun _ hx _ => hx
  filter_upwards [h1, h2, h3, h4, h5, MoT.Pf.S18_N1.n18_1 γ hγ (plaw (sd (γ ^ 2))) zs id _ hfam]
    with h e1 e2 e3 e4 e5 e6 i hsep
  have hsep' : ∀ n n', n ≠ n' → zs n ≠ zs n' := fun n n' hnn => (hsep n n').resolve_right hnn
  set a : ℕ → Passage := fun n => walkPass (γ ^ 2) (zs n) i (S (n, i) h) with ha
  have hpos : ∀ n, (a n).pos = ln F (colourAngle i) (zs n) h := by
    intro n
    obtain ⟨j, hj⟩ := e2 (n, i)
    funext t
    simp only [ha, walkPass]
    rw [hj]
    exact (e3 (n, i)).pos_eq t
  refine ⟨fun n => ln F (colourAngle i) (zs n) h, a, fun n => ?_, fun n => (e3 (n, i)).ridge (zs n),
    fun n n' _ => e4 i n n', fun n n' hnn => e5 i n n' (hsep' n n' hnn), hpos, fun n n' => rfl,
    fun n s => e6.1 (n, i) s, fun n n' s t hst => ?_⟩
  · obtain ⟨j, hj⟩ := e2 (n, i)
    rw [e1 (n, i)]
    dsimp only
    rw [hj]
    exact (e3 (n, i)).limitPath j (zs n)
  · exact (e6.2 (n, i) (n', i) s t hst).imp id fun h => ⟨h.1, h.2.1⟩

/-- **From the plane field to any space carrying the contour.** The contour law is the law of the built contour, so a
contour of that law is, conditionally on itself, built from a plane field of the conditional law. -/
theorem ae_exists_field {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {ξ : Ω → Contour}
    (hξ : HasLawOn P ξ (curveLaw γ)) {Q : PlaneField → Prop} (hQ : ∀ᵐ h ∂plaw (sd (γ ^ 2)), Q h) :
    ∀ᵐ x ∂P, ∃ h, ξ x = built γ h ∧ Q h := by
  have hk : flowing (γ ^ 2) := flowing_sq hγ
  have : IsProbabilityMeasure (plaw (sd (γ ^ 2))) := isProb_plaw (good hk)
  have hf : Measurable (built γ) := (contour_preserving hk).measurable
  have hlaw : (plaw (sd (γ ^ 2))).map (built γ) = curveLaw γ := (contour_preserving hk).map_eq
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hQ)
  have : IsProbabilityMeasure (curveLaw γ) := hlaw ▸ (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  have hcont : ∀ᵐ c ∂curveLaw γ, Continuous c.η := (curveLaw_good hγ).mono fun c h => h.1.1.1
  have hcm : MeasurableSet {c : Contour | Continuous c.η} :=
    ⟨Prod.snd ⁻¹' {true}, measurable_snd (measurableSet_singleton _), by ext c; simp⟩
  have hev : ∀ q : ℚ, Measurable fun c : Contour => c.η (q : ℝ) := fun q =>
    (measurable_pi_apply (q : ℝ)).comp (measurable_fst.comp (comap_measurable _))
  set E : Set (Contour × PlaneField) := {p | Continuous p.1.η ∧ Continuous (built γ p.2).η ∧
    (∀ q : ℚ, p.1.η q = (built γ p.2).η q) ∧ p.2 ∉ N} with hEdef
  have hE : MeasurableSet E := by
    have h3 : MeasurableSet {p : Contour × PlaneField | ∀ q : ℚ, p.1.η q = (built γ p.2).η q} := by
      rw [ofPred_forall]
      exact MeasurableSet.iInter fun q =>
        measurableSet_eq_fun ((hev q).comp measurable_fst) ((hev q).comp (hf.comp measurable_snd))
    exact (measurable_fst hcm).inter (((hf.comp measurable_snd) hcm).inter (h3.inter (measurable_snd hNm).compl))
  set κ := condDistrib (id : PlaneField → PlaneField) (built γ) (plaw (sd (γ ^ 2))) with hκ
  have hjoint : curveLaw γ ⊗ₘ κ = (plaw (sd (γ ^ 2))).map (fun h => (built γ h, h)) := by
    rw [← hlaw]
    exact compProd_map_condDistrib hf.aemeasurable aemeasurable_id
  have h1 : ∀ᵐ p ∂(curveLaw γ ⊗ₘ κ), p ∈ E := by
    have hm : Measurable fun h => (built γ h, h) := hf.prodMk measurable_id
    rw [hjoint]
    refine (ae_map_iff hm.aemeasurable hE).2 ?_
    have hc' : ∀ᵐ h ∂plaw (sd (γ ^ 2)), Continuous (built γ h).η := ae_of_ae_map hf.aemeasurable (hlaw ▸ hcont)
    filter_upwards [hc', compl_mem_ae_iff.2 hN0] with h h2 h3
    exact ⟨h2, h2, fun q => rfl, h3⟩
  have h2 := Measure.ae_ae_of_ae_compProd h1
  rw [← hξ.2] at h2
  filter_upwards [ae_of_ae_map hξ.1 h2] with x hx
  obtain ⟨h, c1, c2, c3, c4⟩ := hx.exists
  refine ⟨h, ?_, not_not.1 fun hq => c4 (hN hq)⟩
  have : (ξ x).η = (built γ h).η :=
    Continuous.ext_on Rat.denseRange_cast c1 c2 (by rintro _ ⟨q, rfl⟩; exact c3 q)
  calc ξ x = ⟨(ξ x).η⟩ := rfl
    _ = ⟨(built γ h).η⟩ := by rw [this]
    _ = built γ h := rfl

end MoT.Pf.S21_O3c
