import MoT.Num.N23_5l_Good
import MoT.Num.N23_5l_Class
import MoT.Num.N23_5_length
import MoT.Num.N23_5_energy
import MoT.Num.N23_5e_Laws

/-! # Lemma 23.5: both sentences with the constant of `n23_5`

`StepAt γ c` is the statement `n23_5` with the constant `c`, and `IsChordContent γ m` says that `m` is the content of almost every chord. From these
two: the first sentence with the content measure in the conclusion (`existsAt_of_step`), and the second sentence (`localAt_of`, and
`local_good` with the good event of the chaos). For the second one the good event holds for the plane field (`good_plane`), where the limits of the length exist by the coupling with the field of
the wedge (`ae_edgeRule`); it then passes to every field of the class. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT.Anc

namespace MoT.N23.Local

/-- **The content measure in the conclusion**: it exists for almost every chord. -/
theorem existsAt_of_step {γ : ℝ} {c : ℝ≥0} (h : StepAt γ c)
    (hm : ∃ m : Curve → Measure ℝ, ∀ᵐ A ∂adjLaw (γ ^ 2) 0 0, IsContentMeasure (dim γ) A (m A)) : ExistsAt γ c := by
  obtain ⟨m, hm⟩ := hm
  intro Ω _ P _ g A φ hg hA hi hφ
  filter_upwards [h Ω P g A φ hg hA hi hφ, ae_of_ae_map hA.1 (hA.2.symm ▸ hm)] with x h1 h2
  exact ⟨m (A x), h2, h1 _ h2⟩

/-- In almost every plane field with an independent chord the length exists as a limit in every shore chart. -/
theorem ae_edgeRule {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    ∀ᵐ y ∂planeGFF.prod (adjLaw (γ ^ 2) 0 0), ∀ i F J u, Sfc.ShoreChart y.2 i F J u →
      EdgeRule γ hWin J (chg γ hWin (localCoord F) y.1) := by
  have : IsProbabilityMeasure (adjLaw (γ ^ 2) 0 0) := ChordChaos.prob_chord hγ
  have : IsProbabilityMeasure planeGFF := by unfold planeGFF; infer_instance
  obtain ⟨Z, _, ρ, _, W, hW, hdiff⟩ := Piece.n23_5_lenC γ hγ
  set μg := planeGFF with hμg
  set μc := adjLaw (γ ^ 2) 0 0 with hμc
  set W' := hW.1.mk W with hW'
  have hW'm : Measurable W' := hW.1.measurable_mk
  have hmap : ((μg.prod ρ).prod μc).map (Prod.map W' id) = (thickField γ 4).prod μc := by
    rw [← Measure.map_prod_map _ _ hW'm measurable_id, Measure.map_id, ← Measure.map_congr hW.1.ae_eq_mk, hW.2]
  have h1 : ∀ᵐ p ∂(μg.prod ρ).prod μc, ∃ ν : Measure ℝ, HalfLength γ (W' p.1) p.2 ν :=
    ae_of_ae_map (hW'm.prodMap measurable_id).aemeasurable (hmap.symm ▸ Piece.n23_5_lenA γ hγ)
  have h2 : ∀ᵐ p ∂(μg.prod ρ).prod μc, OpenChord p.2 := Measure.quasiMeasurePreserving_snd.ae (Piece.ae_openChord γ hγ)
  have h3' : ∀ᵐ q ∂μg.prod ρ, ∃ φ : ℂ → ℝ, ContinuousOn φ IGBlueprint.H ∧ restrictField hWin q.1 = W' q + regular hWin φ := by
    filter_upwards [hdiff, hW.1.ae_eq_mk] with q hq he
    rw [show W' q = W q from he.symm]
    exact hq
  have h3 := (Measure.quasiMeasurePreserving_fst (μ := μg.prod ρ) (ν := μc)).ae h3'
  have key : ∀ᵐ p ∂(μg.prod ρ).prod μc, ∀ i F J u, Sfc.ShoreChart p.2 i F J u →
      EdgeRule γ hWin J (chg γ hWin (localCoord F) p.1.1) := by
    filter_upwards [h1, h2, h3] with p ⟨ν, hν⟩ hin ⟨φ, hφ, hG⟩ i F J u hF
    exact Piece.n23_5_lenD_edge γ p.2 hin (Piece.n23_5_lenB p.2 hin) (W' p.1) p.1.1 φ hφ hG ν hν i F J u hF
  have hmp : MeasurePreserving (fun q : (PlaneField × Curve) × Z => ((q.1.1, q.2), q.1.2))
      ((μg.prod μc).prod ρ) ((μg.prod ρ).prod μc) :=
    ((measurePreserving_prodAssoc μg ρ μc).symm _).comp
      (((MeasurePreserving.id μg).prod (Measure.measurePreserving_swap (μ := μc) (ν := ρ))).comp
        (measurePreserving_prodAssoc μg μc ρ))
  have h4 := ae_of_ae_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ key)
  filter_upwards [Measure.ae_ae_of_ae_prod h4] with y hy
  obtain ⟨_, hz⟩ := hy.exists
  exact hz

/-- The good event holds almost surely for the plane field on `ℍ` and an independent chord, with the constant of `n23_5`. -/
theorem good_plane {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {c : ℝ≥0} (h5 : StepAt γ c)
    {m : Curve → Measure ℝ} (hm : IsChordContent γ m) :
    ∀ᵐ y ∂planeGFF.prod (adjLaw (γ ^ 2) 0 0), Good γ c m hWin (restrictField hWin y.1) y.2 := by
  have : IsProbabilityMeasure (adjLaw (γ ^ 2) 0 0) := ChordChaos.prob_chord hγ
  have : IsProbabilityMeasure planeGFF := by unfold planeGFF; infer_instance
  obtain ⟨ρ, hρ, hρm⟩ := Piece.measurable_content_image γ m hm.1 hm.2.1
  have hE : ∀ᵐ a ∂adjLaw (γ ^ 2) 0 0, ∃ p, γ ^ 2 / 4 < p ∧ HasFiniteEnergy (ρ a) p := by
    filter_upwards [Piece.n23_5_energy γ hγ m hm, hρm] with a h1 h2
    exact ⟨1, by nlinarith [hγ.1, hγ.2], h2 ▸ h1 1 one_pos (by unfold dim; nlinarith [pow_pos hγ.1 2])⟩
  have h1 := h5 _ (planeGFF.prod (adjLaw (γ ^ 2) 0 0)) Prod.fst Prod.snd (fun _ _ => 0)
    ⟨measurable_fst.aemeasurable, Measure.map_fst_prod.trans (by simp)⟩ ⟨measurable_snd.aemeasurable, Measure.map_snd_prod.trans (by simp)⟩
    (indepFun_prod measurable_id measurable_id) fun _ => continuous_const
  have h2 := (Measure.quasiMeasurePreserving_snd (μ := planeGFF) (ν := adjLaw (γ ^ 2) 0 0)).ae
    ((hρm.and hm.2.1).and (Piece.ae_openChord γ hγ))
  filter_upwards [h1, h2, ChordChaos.plane_good hγ ρ hρ hE, ae_edgeRule hγ] with y h1 ⟨⟨hr, hc⟩, hA⟩ ⟨M, hM⟩ hR
  obtain ⟨M', ν, a1, a2, a3⟩ := h1 (m y.2) hc
  rw [IGBlueprint.Lib.N25_2.regular_zero, add_zero] at a1 a2
  rw [hr] at hM
  rw [chaosSeq_eq] at a1
  have e : M = M' := S03A2.Vg.unique hWin.isOpen hM.lim a1
  have hs : ν.restrict (Ioo 0 1) = ν := Measure.restrict_eq_self_of_ae_mem
    (ae_iff.2 (measure_mono_null (compl_subset_compl.2 (Sfc.seen_subset y.2 .left)) (a2 .left).1))
  exact ⟨hA, M, ν, hM, IsLengthIn.of_plane hA a2 hR, by rw [e, a3, hs]⟩

/-- **The second sentence of 23.5 in a stronger form**, with the constant of `n23_5`: the chaos comes with its good event `ChaosGood`, to which
the rule for a change of chart (`chaos_chart`) applies directly. -/
theorem local_good {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {c : ℝ≥0} (h5 : StepAt γ c) {m : Curve → Measure ℝ} (hm : IsChordContent γ m)
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (V : Window) (k : Ω → Fld V) (A : Ω → Curve)
    (hV : V ≤ hWin) (hk : AEMeasurable k P) (hμ : LocGFF V (P.map k)) (hA : HasLawOn P A (adjLaw (γ ^ 2) 0 0)) (hi : IndepFun k A P) :
    ∀ᵐ x ∂P, IsContentMeasure (dim γ) (A x) (m (A x)) ∧ ∀ (W : Window) (φ : ℂ → ℝ), W ≤ V → ContinuousOn φ (points W) →
      ∃ (M : Measure ℂ) (ν : Measure ℝ), ChaosGood γ (restrictField W (k x) + regular W φ) ((m (A x)).map (point (A x))) M ∧
        IsLengthIn γ (restrictField W (k x) + regular W φ) (A x) ν ∧ M = (c : ℝ≥0∞) • ν.map (point (A x)) := by
  have : IsProbabilityMeasure (adjLaw (γ ^ 2) 0 0) := ChordChaos.prob_chord hγ
  have : IsProbabilityMeasure (P.map k) := (Measure.isProbabilityMeasure_map_iff hk).2 inferInstance
  have h1 := class_of_plane (adjLaw (γ ^ 2) 0 0) (Good γ c m) (fun V k A u hu h => good_add V k A u hu h) good_restrict good_glue
    (good_plane hγ h5 hm) V hV (P.map k) hμ
  filter_upwards [of_law hk hA hi h1, ae_of_ae_map hA.1 (hA.2.symm ▸ hm.2.1)] with x hx hc
  exact ⟨hc, fun W φ hW hφ => (good_add W _ _ φ hφ (good_restrict W V _ _ hW hx)).2⟩

/-- **The second sentence of 23.5**, with the constant of `n23_5`. -/
theorem localAt_of {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {c : ℝ≥0} (h5 : StepAt γ c)
    {m : Curve → Measure ℝ} (hm : IsChordContent γ m) : LocalAt γ c := by
  intro Ω _ P _ V k A hV hk hμ hA hi
  filter_upwards [local_good hγ h5 hm Ω P V k A hV hk hμ hA hi] with x ⟨hc, h⟩
  refine ⟨m (A x), hc, fun W φ hW hφ => ?_⟩
  obtain ⟨M, ν, b1, b2, b3⟩ := h W φ hW hφ
  exact ⟨M, ν, b1.lim, b2, b3⟩

end MoT.N23.Local
