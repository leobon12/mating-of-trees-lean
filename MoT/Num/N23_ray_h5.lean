import MoT.Num.N23_5
import MoT.S12NC
import MoT.SfcCurve

/-! # 23.6, the local comparison: 23.5 for one fixed chord and every continuous addition

23.5 quantifies over a probability space on which the addition is arbitrary, not assumed measurable. So an addition chosen
at each point where one fails shows that, for almost every chord and almost every field, all continuous additions work. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.N23.Piece

open MoT.N23

/-- The conclusion of 23.5 for the field `g`, the chord `A` and the constant `c`. -/
def ChaosLength (γ : ℝ) (c : ℝ≥0) (g : PlaneField) (A : Curve) (φ : ℂ → ℝ) : Prop :=
  ∀ m : Measure ℝ, IsContentMeasure (dim γ) A m →
    ∃ (M : Measure ℂ) (ν : Measure ℝ),
      QuantumZipper.IsVagueLimitOn IGBlueprint.H (chaosSeq γ (g + regular ⊤ φ) (m.map (point A))) M ∧
      Sfc.IsCommonLength γ (g + regular ⊤ φ) A ν ∧
      M = (c : ℝ≥0∞) • (ν.restrict (Ioo 0 1)).map (point A)

theorem ray_h5 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (h5 : type_of% (n23_5 γ hγ)) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ᵐ A ∂adjLaw (γ ^ 2) 0 0, ∀ᵐ g ∂planeGFF, ∀ φ : ℂ → ℝ, Continuous φ → ChaosLength γ c g A φ := by
  obtain ⟨c, hc, H⟩ := h5
  refine ⟨c, hc, ?_⟩
  have : IsProbabilityMeasure (adjLaw (γ ^ 2) 0 0) :=
    MoT.S12N.prob_adj (MoT.Sfc.flowing_sq hγ) (by norm_num) (by norm_num)
  have : IsProbabilityMeasure planeGFF := by unfold planeGFF; infer_instance
  set P := (adjLaw (γ ^ 2) 0 0).prod planeGFF with hP
  let bad : Curve × PlaneField → (ℂ → ℝ) → Prop := fun x φ => Continuous φ ∧ ¬ ChaosLength γ c x.2 x.1 φ
  let φ : Curve × PlaneField → ℂ → ℝ := fun x => if h : ∃ φ, bad x φ then h.choose else 0
  have hφ : ∀ x, Continuous (φ x) := by
    intro x
    simp only [φ]
    split_ifs with h
    · exact h.choose_spec.1
    · exact continuous_const
  have key : ∀ᵐ x ∂P, ChaosLength γ c x.2 x.1 (φ x) :=
    H (Curve × PlaneField) P Prod.snd Prod.fst φ ⟨measurable_snd.aemeasurable, measurePreserving_snd.map_eq⟩
      ⟨measurable_fst.aemeasurable, measurePreserving_fst.map_eq⟩
      (indepFun_prod (μ := adjLaw (γ ^ 2) 0 0) (ν := planeGFF) measurable_id measurable_id).symm hφ
  have all : ∀ᵐ x ∂P, ∀ ψ : ℂ → ℝ, Continuous ψ → ChaosLength γ c x.2 x.1 ψ := by
    filter_upwards [key] with x hx ψ hψ
    by_contra hn
    have h : ∃ φ, bad x φ := ⟨ψ, hψ, hn⟩
    have e : φ x = h.choose := dif_pos h
    rw [e] at hx
    exact h.choose_spec.2 hx
  exact Measure.ae_ae_of_ae_prod all

end MoT.N23.Piece
