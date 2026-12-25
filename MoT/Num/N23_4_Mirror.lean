import MoT.Num.N23_4_TurnRel
import MoT.S26J3

/-!
# Proposition 23.4: rotation and reflection of the contour

The reflection of the plane in `23.4` is `z ↦ z̄`, which is the reflection `z ↦ -z̄` followed by the rotation by `π`. The
reflection `z ↦ -z̄` keeps the law of the contour and exchanges the two processes of lengths, hence the two relations.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Classical

namespace MoT.N23.Turn

open MoT MoT.Sfc IGBlueprint.Lib

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour}

theorem other_eq_opp (i : Side) : other i = i.opp := by cases i <;> rfl

theorem rotate_mirror (θ : ℝ) (c : Contour) :
    Sfc.rotate θ (mirror c) = Sfc.rotate (θ + Real.pi) (MoT.S26J3.mc c) := by
  refine congrArg Contour.mk (funext fun t => ?_)
  have e : cis (θ + Real.pi) = -cis θ := by
    unfold cis
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  show cis θ * (starRingEnd ℂ) (c.η t) = cis (θ + Real.pi) * -star (c.η t)
  rw [e, neg_mul_neg]
  rfl

/-- The relations of the reflected pair, with the colours exchanged. -/
theorem areaRel_mir (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) :
    ∀ᵐ x ∂P, ∀ i, areaRel γ i (MoT.S26J3.pm (h x)) (MoT.S26J3.mc (ξ x)) = areaRel γ (other i) (h x) (ξ x) := by
  filter_upwards [MoT.S26J3.pair_mir hγ hC] with x L i
  have htime : ∀ t, quantumTime γ (MoT.S26J3.pm (h x)) (MoT.S26J3.mc (ξ x)) t = quantumTime γ (h x) (ξ x) t := by
    intro t
    unfold quantumTime MoT.Sfc.clock
    simp only [MoT.S26J3.planeArea_pm, MoT.S26J3.map_interval]
  have e : (fun u => coord i (lengthPair γ (MoT.S26J3.pm (h x))
      (quantumCurve γ (MoT.S26J3.pm (h x)) (MoT.S26J3.mc (ξ x))) u)) =
      fun u => coord (other i) (lengthPair γ (h x) (quantumCurve γ (h x) (ξ x)) u) := by
    funext u
    rw [MoT.S26J3.quantumCurve_mir, L u, MoT.S26J3.coord_swap, other_eq_opp]
  unfold areaRel
  simp only [htime, e]

/-- **The reflection `z ↦ -z̄` exchanges the two relations.** -/
theorem n23_4_reflect_rel (hγ : γ ∈ Ioo 0 2) (A : Contour → ℝ → ℝ × ℝ)
    (hA : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour),
      Sfc.Coupled γ P h ξ → ∀ᵐ x ∂P, ∀ i, areaRel γ i (h x) (ξ x) = relOf A i (ξ x)) :
    ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, relOf A i (MoT.S26J3.mc c) = relOf A (other i) c := by
  have : IsProbabilityMeasure (curveLaw γ) := MoT.Pf.S17_N17_3b.curve_prob hγ
  set P := (coneField γ (4 - γ ^ 2)).prod (curveLaw γ) with hP
  have hC : Coupled γ P Prod.fst Prod.snd := by
    refine ⟨by infer_instance, ⟨measurable_fst.aemeasurable, ?_⟩, ⟨measurable_snd.aemeasurable, ?_⟩,
      indepFun_prod measurable_id measurable_id⟩
    · show P.map Prod.fst = _
      rw [hP]; simp
    · show P.map Prod.snd = _
      rw [hP]; simp
  have key : ∀ᵐ p ∂P, ∀ i, relOf A i (MoT.S26J3.mc p.2) = relOf A (other i) p.2 := by
    filter_upwards [hA _ P _ _ hC, hA _ P _ _ (MoT.S26J3.coupled_mir hγ hC), areaRel_mir hγ hC] with p h1 h2 h3 i
    exact (h2 i).symm.trans ((h3 i).trans (h1 (other i)))
  obtain ⟨g, hg⟩ := (Measure.ae_ae_of_ae_prod (p := fun p : PlaneField × Contour =>
    ∀ i, relOf A i (MoT.S26J3.mc p.2) = relOf A (other i) p.2) key).exists
  exact hg

end MoT.N23.Turn

namespace MoT.N23

open MoT MoT.Sfc IGBlueprint.Lib

variable (γ : ℝ) (hγ : γ ∈ Ioo 0 2)

include hγ

variable (A : Contour → ℝ → ℝ × ℝ) (hAm : Measurable A) (hAc : ∀ c, Continuous (A c))
  (hA : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour),
    Sfc.Coupled γ P h ξ → ∀ᵐ x ∂P, ∀ i, areaRel γ i (h x) (ξ x) = relOf A i (ξ x))

include hAm hAc hA

/-- (b) Rotation keeps `E`; reflection and rotation exchange its two labels. Both keep the law of `ξ`. -/
theorem n23_4_equivariant (θ : ℝ) :
    ((Sfc.curveLaw γ).map (Sfc.rotate θ) = Sfc.curveLaw γ ∧
      ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, relOf A i (Sfc.rotate θ c) = relOf A i c) ∧
    ((Sfc.curveLaw γ).map (fun c => Sfc.rotate θ (mirror c)) = Sfc.curveLaw γ ∧
      ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, relOf A i (Sfc.rotate θ (mirror c)) = relOf A (other i) c) := by
  have hm := MoT.S26J3.curveLaw_reflect γ hγ
  have hm2 : (Sfc.curveLaw γ).map MoT.S26J3.mc = Sfc.curveLaw γ := hm.2
  refine ⟨⟨Turn.n23_4_rotate_law hγ θ, Turn.n23_4_rotate_rel hγ A hA θ⟩, ?_, ?_⟩
  · simp only [Turn.rotate_mirror]
    have e := AEMeasurable.map_map_of_aemeasurable (f := MoT.S26J3.mc) (g := Sfc.rotate (θ + Real.pi))
      (Turn.measurable_rotate _).aemeasurable hm.1
    refine e.symm.trans ?_
    rw [hm2]
    exact Turn.n23_4_rotate_law hγ _
  · have h1 : ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, relOf A i (Sfc.rotate (θ + Real.pi) (MoT.S26J3.mc c)) =
        relOf A i (MoT.S26J3.mc c) := by
      refine ae_of_ae_map (p := fun c => ∀ i, relOf A i (Sfc.rotate (θ + Real.pi) c) = relOf A i c) hm.1 ?_
      show ∀ᵐ c ∂(Sfc.curveLaw γ).map MoT.S26J3.mc, _
      rw [hm2]
      exact Turn.n23_4_rotate_rel hγ A hA _
    filter_upwards [h1, Turn.n23_4_reflect_rel hγ A hA] with c a b i
    rw [Turn.rotate_mirror]
    exact (a i).trans (b i)

end MoT.N23
