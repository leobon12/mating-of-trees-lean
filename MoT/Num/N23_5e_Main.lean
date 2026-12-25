import MoT.Num.N23_5e_Wedge
import MoT.Num.N23_5e_ChaosPos
import MoT.Num.N23_5e_PlaneLength
import MoT.Num.N23_5e_PlaneArcs
import MoT.Num.N23_5_length

/-! # 23.5, step e: the chaos on the chord is a multiple of its length

From the wedge to the plane. The plane field and an independent chord are coupled with the field of the wedge (`n23_5_lenC`), which differs
from the plane field on `ℍ` by a continuous function. The result on the wedge (`wedge_proportional`) then gives the equality in the plane, with
a constant `C ≠ ∞`; and `C ≠ 0`, because the chaos of the plane field on the chord is not zero (`chaos_ne_zero`). `proportional_of` is the
statement; it rests on the zipper `n23_zip` and on the coupling `n23_5_lenC`, which are its hypotheses. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.N23.ChordChaos

/-- **For the plane field and an independent chord**, on the product space. The zipper and the coupling of the plane field with the field
of the wedge are hypotheses. -/
theorem plane_proportional {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (hz : type_of% @n23_zip) (hlenC : type_of% @Piece.n23_5_lenC)
    {m : Curve → Measure ℝ} (hm : IsChordContent γ m) :
    ∀ᵐ y ∂planeGFF.prod (adjLaw (γ ^ 2) 0 0), ∀ M : Measure ℂ,
      QuantumZipper.IsVagueLimitOn IGBlueprint.H (chaosSeq γ y.1 ((m y.2).map (point y.2))) M →
      ∀ ν : Measure ℝ, Sfc.IsCommonLength γ y.1 y.2 ν →
        ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ∞ ∧ M = C • (ν.restrict (Ioo 0 1)).map (point y.2) := by
  have : IsProbabilityMeasure (adjLaw (γ ^ 2) 0 0) := prob_chord hγ
  obtain ⟨Z, _, ρ, _, W, hW, hdiff⟩ := hlenC γ hγ
  set μg := planeGFF with hμg
  set μc := adjLaw (γ ^ 2) 0 0 with hμc
  have hsf : SFinite μg := by rw [hμg]; unfold planeGFF; infer_instance
  set W' := hW.1.mk W with hW'
  have hW'm : Measurable W' := hW.1.measurable_mk
  have hmap : ((μg.prod ρ).prod μc).map (Prod.map W' id) = (thickField γ 4).prod μc := by
    rw [← Measure.map_prod_map _ _ hW'm measurable_id, Measure.map_id, ← Measure.map_congr hW.1.ae_eq_mk, hW.2]
  have hae := (hW'm.prodMap measurable_id).aemeasurable (μ := (μg.prod ρ).prod μc)
  have hL' := wedge_proportional hγ hz hm
  rw [wedgeChord_eq] at hL'
  have h0 := ae_of_ae_map hae (hmap.symm ▸ hL')
  have h1 := ae_of_ae_map hae (hmap.symm ▸ Piece.n23_5_lenA γ hγ)
  have h2 : ∀ᵐ p ∂(μg.prod ρ).prod μc, OpenChord p.2 ∧ IsContentMeasure (dim γ) p.2 (m p.2) :=
    Measure.quasiMeasurePreserving_snd.ae ((Piece.ae_openChord γ hγ).and hm.2.1)
  have h3' : ∀ᵐ q ∂μg.prod ρ, ∃ φ : ℂ → ℝ, ContinuousOn φ IGBlueprint.H ∧ restrictField hWin q.1 = W' q + regular hWin φ := by
    filter_upwards [hdiff, hW.1.ae_eq_mk] with q hq he
    rw [show W' q = W q from he.symm]
    exact hq
  have h3 : ∀ᵐ p ∂(μg.prod ρ).prod μc,
      ∃ φ : ℂ → ℝ, ContinuousOn φ IGBlueprint.H ∧ restrictField hWin p.1.1 = W' p.1 + regular hWin φ :=
    (Measure.quasiMeasurePreserving_fst (μ := μg.prod ρ) (ν := μc)).ae h3'
  have key : ∀ᵐ p ∂(μg.prod ρ).prod μc, ∀ M : Measure ℂ,
      QuantumZipper.IsVagueLimitOn IGBlueprint.H (chaosSeq γ p.1.1 ((m p.2).map (point p.2))) M →
      ∀ ν : Measure ℝ, Sfc.IsCommonLength γ p.1.1 p.2 ν →
        ∃ C : ℝ≥0∞, C ≠ ∞ ∧ M = C • (ν.restrict (Ioo 0 1)).map (point p.2) := by
    filter_upwards [h0, h1, h2, h3] with p ⟨hF, τ, M₀, C, hτ, hr, hC, hMC⟩ ⟨ν₀, hν₀⟩ ⟨hin, hc⟩ ⟨φ, hφ, hG⟩ M hM ν hν
    have hl := plane_length hin (Piece.n23_5_lenB p.2 hin) hφ hG hν₀
    have e : ν = _ := (Sfc.wallLen_eq hν).symm.trans (Sfc.wallLen_eq hl)
    exact ⟨C, hC, assemble (x := (W' p.1, p.2)) hF hin hφ hG hc.supp hτ hr hC hMC (fun _ _ => clock_length hF hτ hν₀) e hM⟩
  have hmp : MeasurePreserving (fun q : (PlaneField × Curve) × Z => ((q.1.1, q.2), q.1.2)) ((μg.prod μc).prod ρ) ((μg.prod ρ).prod μc) :=
    ((measurePreserving_prodAssoc μg ρ μc).symm _).comp
      (((MeasurePreserving.id μg).prod (Measure.measurePreserving_swap (μ := μc) (ν := ρ))).comp
        (measurePreserving_prodAssoc μg μc ρ))
  have h4 := ae_of_ae_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ key)
  filter_upwards [Measure.ae_ae_of_ae_prod h4, chaos_ne_zero hγ hm] with y hy hpos M hM ν hν
  obtain ⟨_, hz⟩ := hy.exists
  obtain ⟨C, hC, e⟩ := hz M hM ν hν
  refine ⟨C, fun h => hpos M hM ?_, hC, e⟩
  rw [e, h, zero_smul]

/-- **Step e of 23.5 from the zipper and the coupling**: the statement of `Piece.n23_5_proportional`, with the two statements it rests on as
hypotheses. The change of chart for the content is not a hypothesis, since it is proved. -/
theorem proportional_of (hz : type_of% @n23_zip) (hlenC : type_of% @Piece.n23_5_lenC) (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (Ω : Type)
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (g : Ω → PlaneField) (A : Ω → Curve) (hg : HasLawOn P g planeGFF)
    (hA : HasLawOn P A (adjLaw (γ ^ 2) 0 0)) (hi : IndepFun g A P) (m : Curve → Measure ℝ) (hm : IsChordContent γ m) :
    ∀ᵐ x ∂P, ∀ M : Measure ℂ,
      QuantumZipper.IsVagueLimitOn IGBlueprint.H (chaosSeq γ (g x) ((m (A x)).map (point (A x)))) M →
      ∀ ν : Measure ℝ, Sfc.IsCommonLength γ (g x) (A x) ν →
        ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ∞ ∧ M = C • (ν.restrict (Ioo 0 1)).map (point (A x)) := by
  have hlaw : P.map (fun x => (g x, A x)) = planeGFF.prod (adjLaw (γ ^ 2) 0 0) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hg.1 hA.1).1 hi, hg.2, hA.2]
  exact ae_of_ae_map (hg.1.prodMk hA.1) (hlaw.symm ▸ plane_proportional hγ hz hlenC hm)

end MoT.N23.ChordChaos
