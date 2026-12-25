import MoT.Num.N23_5_lenA
import MoT.Num.N23_5_lenB
import MoT.Num.N23_5_lenC
import MoT.Num.N23_5_lenD
import MoT.S12G
import MoT.S12NC
import MoT.S13GM
import MoT.Pf.S18_N4base

/-! # 23.5, d: the chord has a common quantum length, from the four steps -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT.Sfc MoT.Anc

namespace MoT.N23.Piece

/-- Almost every chord `SLE_{γ²}` from `0` to `∞` stays in `ℍ` between its ends. -/
theorem ae_openChord (γ : ℝ) (hγ : γ ∈ Ioo 0 2) : ∀ᵐ A ∂adjLaw (γ ^ 2) 0 0, OpenChord A := by
  have hk := S13F.flowing_sq hγ
  filter_upwards [(S12G.chord_geometry hk (by norm_num : (-2 : ℝ) < 0) (by norm_num : (-2 : ℝ) < 0)).1] with c hc
  have hav : ∀ s : Side, avoid (γ ^ 2) ≤ s.select (0 : ℝ) 0 := by
    intro s
    have h4 : γ ^ 2 ≤ 4 := by nlinarith [hγ.1, hγ.2]
    have : avoid (γ ^ 2) ≤ 0 := by unfold avoid; linarith
    cases s <;> simpa [Side.select] using this
  have h0 : c.start = pt 0 := hc.chord.1
  have h1 : c.finish = pole := hc.chord.2.1
  refine ⟨hc.simple, h0, h1, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have htI : t ∈ unitInterval := ⟨ht.1.le, ht.2.le⟩
  have hmem : c.run t ∈ c.trace := ⟨t, htI, rfl⟩
  have hne1 : c.run t ≠ pole := fun h => by
    have := hc.simple htI (show (1 : ℝ) ∈ unitInterval from ⟨zero_le_one, le_rfl⟩) (h.trans h1.symm)
    exact ht.2.ne this
  have hne0 : c.run t ≠ pt 0 := fun h => by
    have := hc.simple htI (show (0 : ℝ) ∈ unitInterval from ⟨le_rfl, zero_le_one⟩) (h.trans h0.symm)
    exact ht.1.ne' this
  obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 hne1
  have hz' : c.run t = pt z := hz.symm
  have hcl : z ∈ closure IGBlueprint.H := by
    have h2 : pt z ∈ closure (pt '' IGBlueprint.H) := hz' ▸ hc.chord.2.2 hmem
    have e : Topology.IsEmbedding (pt : ℂ → Sph) := OnePoint.isOpenEmbedding_coe.isEmbedding
    rw [e.closure_eq_preimage_closure_image]
    exact h2
  have him : 0 ≤ z.im := by
    have hsub : closure IGBlueprint.H ⊆ {w : ℂ | 0 ≤ w.im} :=
      closure_minimal (fun w (hw : 0 < w.im) => show 0 ≤ w.im from hw.le) (isClosed_le continuous_const Complex.continuous_im)
    exact hsub hcl
  refine hz' ▸ ⟨z, ?_, rfl⟩
  rcases him.lt_or_eq with h | h
  · exact h
  exfalso
  have hzr : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa using h.symm)
  have hx : z.re ≠ 0 := fun hx => hne0 (by rw [hz', hzr, hx]; rfl)
  have key : ∀ s : Side, z.re ∈ s.ray → False := fun s hs =>
    Set.disjoint_left.1 (hc.one s (hav s)).1 hmem ⟨z.re, hs, by rw [hz']; exact congrArg pt hzr.symm⟩
  rcases hx.lt_or_gt with h' | h'
  · exact key .left (show 0 < Side.sign .left * z.re by simp [Side.sign, h'])
  · exact key .right (show 0 < Side.sign .right * z.re by simp [Side.sign, h'])

/-- The common length and the rule of the length in every shore chart, together. -/
theorem n23_5_length_and_edge (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (g : Ω → PlaneField) (A : Ω → Curve)
    (hg : HasLawOn P g planeGFF) (hA : HasLawOn P A (adjLaw (γ ^ 2) 0 0)) (hi : IndepFun g A P) :
    ∀ᵐ x ∂P, (∃ ν : Measure ℝ, Sfc.IsCommonLength γ (g x) (A x) ν) ∧ MoT.Pf.S18_N4.Edge γ (g x) (A x) := by
  have hlaw : P.map (fun x => (g x, A x)) = planeGFF.prod (adjLaw (γ ^ 2) 0 0) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hg.1 hA.1).1 hi, hg.2, hA.2]
  have : IsProbabilityMeasure planeGFF := hg.2 ▸ (Measure.isProbabilityMeasure_map_iff hg.1).2 inferInstance
  have : IsProbabilityMeasure (adjLaw (γ ^ 2) 0 0) := hA.2 ▸ (Measure.isProbabilityMeasure_map_iff hA.1).2 inferInstance
  obtain ⟨Z, _, ρ, _, W, hW, hdiff⟩ := n23_5_lenC γ hγ
  set μg := planeGFF with hμg
  set μc := adjLaw (γ ^ 2) 0 0 with hμc
  have key : ∀ᵐ p ∂(μg.prod ρ).prod μc,
      (∃ ν : Measure ℝ, Sfc.IsCommonLength γ p.1.1 p.2 ν) ∧ MoT.Pf.S18_N4.Edge γ p.1.1 p.2 := by
    set W' := hW.1.mk W with hW'
    have hW'm : Measurable W' := hW.1.measurable_mk
    have hmap : ((μg.prod ρ).prod μc).map (Prod.map W' id) = (thickField γ 4).prod μc := by
      rw [← Measure.map_prod_map _ _ hW'm measurable_id, Measure.map_id, ← Measure.map_congr hW.1.ae_eq_mk, hW.2]
    have h1 : ∀ᵐ p ∂(μg.prod ρ).prod μc, ∃ ν : Measure ℝ, HalfLength γ (W' p.1) p.2 ν :=
      ae_of_ae_map (hW'm.prodMap measurable_id).aemeasurable (hmap.symm ▸ n23_5_lenA γ hγ)
    have h2 : ∀ᵐ p ∂(μg.prod ρ).prod μc, OpenChord p.2 := Measure.quasiMeasurePreserving_snd.ae (ae_openChord γ hγ)
    have h3' : ∀ᵐ q ∂μg.prod ρ,
        ∃ φ : ℂ → ℝ, ContinuousOn φ IGBlueprint.H ∧ restrictField hWin q.1 = W' q + regular hWin φ := by
      filter_upwards [hdiff, hW.1.ae_eq_mk] with q hq he
      rw [show W' q = W q from he.symm]
      exact hq
    have h3 : ∀ᵐ p ∂(μg.prod ρ).prod μc,
        ∃ φ : ℂ → ℝ, ContinuousOn φ IGBlueprint.H ∧ restrictField hWin p.1.1 = W' p.1 + regular hWin φ :=
      (Measure.quasiMeasurePreserving_fst (μ := μg.prod ρ) (ν := μc)).ae h3'
    filter_upwards [h1, h2, h3] with p ⟨ν, hν⟩ hin ⟨φ, hφ, hG⟩
    exact ⟨n23_5_lenD γ hγ p.2 hin (n23_5_lenB p.2 hin) (W' p.1) p.1.1 φ hφ hG ν hν,
      fun i F J u hF => n23_5_lenD_edge γ p.2 hin (n23_5_lenB p.2 hin) (W' p.1) p.1.1 φ hφ hG ν hν i F J u hF⟩
  have hfin : ∀ᵐ y ∂μg.prod μc,
      (∃ ν : Measure ℝ, Sfc.IsCommonLength γ y.1 y.2 ν) ∧ MoT.Pf.S18_N4.Edge γ y.1 y.2 := by
    have hmp : MeasurePreserving (fun q : (PlaneField × Curve) × Z => ((q.1.1, q.2), q.1.2))
        ((μg.prod μc).prod ρ) ((μg.prod ρ).prod μc) :=
      ((measurePreserving_prodAssoc μg ρ μc).symm _).comp
        (((MeasurePreserving.id μg).prod (Measure.measurePreserving_swap (μ := μc) (ν := ρ))).comp
          (measurePreserving_prodAssoc μg μc ρ))
    have h4 : ∀ᵐ q ∂(μg.prod μc).prod ρ,
        (∃ ν : Measure ℝ, Sfc.IsCommonLength γ q.1.1 q.1.2 ν) ∧ MoT.Pf.S18_N4.Edge γ q.1.1 q.1.2 :=
      ae_of_ae_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ key)
    filter_upwards [Measure.ae_ae_of_ae_prod h4] with y hy
    obtain ⟨_, hz⟩ := hy.exists
    exact hz
  exact ae_of_ae_map (hg.1.prodMk hA.1) (hlaw.symm ▸ hfin)

/-- **23.5, d.** The chord has a common quantum length (one measure which is the length from both sides). -/
theorem n23_5_length (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (g : Ω → PlaneField) (A : Ω → Curve)
    (hg : HasLawOn P g planeGFF) (hA : HasLawOn P A (adjLaw (γ ^ 2) 0 0)) (hi : IndepFun g A P) :
    ∀ᵐ x ∂P, ∃ ν : Measure ℝ, Sfc.IsCommonLength γ (g x) (A x) ν :=
  (n23_5_length_and_edge γ hγ Ω P g A hg hA hi).mono fun _ h => h.1

/-- The rule of the length in every shore chart of the chord, for the plane field and an independent chord. -/
theorem n23_5_edge (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (g : Ω → PlaneField) (A : Ω → Curve)
    (hg : HasLawOn P g planeGFF) (hA : HasLawOn P A (adjLaw (γ ^ 2) 0 0)) (hi : IndepFun g A P) :
    ∀ᵐ x ∂P, MoT.Pf.S18_N4.Edge γ (g x) (A x) :=
  (n23_5_length_and_edge γ hγ Ω P g A hg hA hi).mono fun _ h => h.2

end MoT.N23.Piece
