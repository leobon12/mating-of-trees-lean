import MoT.Num.N23_5_lenA
import MoT.Num.N23_5_lenB
import MoT.Num.N23_5_lenC
import MoT.Num.N23_5_lenD
import MoT.Num.N23_5_length
import MoT.Pf.S18_N4base

/-! # 23.6: the rule of the length for the free field of the plane in the shore charts of a chord

The product argument of 23.5, d, with the edge rule (`n23_5_lenD_edge`) in place of the common length: for almost every chord, almost
every free field of the plane has the rule of the length in every shore chart of the chord. The step 23.5, lenC, enters as a
hypothesis. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT MoT.Sfc MoT.Anc

namespace MoT.N23.Piece

/-- For almost every chord, almost every free field of the plane has the edge rule in every shore chart, given 23.5, lenC. -/
theorem edge_ae_of (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (hC : type_of% (n23_5_lenC γ hγ)) :
    ∀ᵐ A ∂adjLaw (γ ^ 2) 0 0, ∀ᵐ g ∂planeGFF, MoT.Pf.S18_N4.Edge γ g A := by
  have : IsProbabilityMeasure (adjLaw (γ ^ 2) 0 0) := S12N.prob_adj (S13F.flowing_sq hγ) (by norm_num) (by norm_num)
  have : IsProbabilityMeasure planeGFF := by unfold planeGFF; infer_instance
  obtain ⟨Z, _, ρ, _, W, hW, hdiff⟩ := hC
  set μg := planeGFF with hμg
  set μc := adjLaw (γ ^ 2) 0 0 with hμc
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
  have key : ∀ᵐ p ∂(μg.prod ρ).prod μc, MoT.Pf.S18_N4.Edge γ p.1.1 p.2 := by
    filter_upwards [h1, h2, h3] with p ⟨ν, hν⟩ hin ⟨φ, hφ, hG⟩
    exact fun i F J u hF => n23_5_lenD_edge γ p.2 hin (n23_5_lenB p.2 hin) (W' p.1) p.1.1 φ hφ hG ν hν i F J u hF
  have hsw : MeasurePreserving (Prod.swap : Curve × (PlaneField × Z) → (PlaneField × Z) × Curve) (μc.prod (μg.prod ρ))
      ((μg.prod ρ).prod μc) := Measure.measurePreserving_swap
  have h4 : ∀ᵐ q ∂μc.prod (μg.prod ρ), MoT.Pf.S18_N4.Edge γ q.2.1 q.1 :=
    ae_of_ae_map hsw.measurable.aemeasurable (hsw.map_eq.symm ▸ key)
  filter_upwards [Measure.ae_ae_of_ae_prod h4] with A hA
  filter_upwards [Measure.ae_ae_of_ae_prod hA] with g hg
  exact hg.exists.choose_spec

end MoT.N23.Piece
