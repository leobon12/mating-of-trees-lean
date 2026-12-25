import MoT.Num.N23_4Pieces
import MoT.Num.N23_4_Clock
import MoT.Pf.S17_N17_3b
import MoT.Pf.S21_H4

/-! # 23.4 (a): the two relations generate the time fibres of the curve

On the product of the cone law and the curve law, 21.2 describes the fibres of the quantum curve by chains of links of
the two length processes. The change of clock carries them to the fibres of `ξ` and to chains of links of `A`. The
statement depends on the curve only, so the field can be fixed afterwards. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint
open MoT.Pf.S21_H4 (link linkRel mem_linkRel)

namespace MoT.N23

/-- The pull back of an equivalence closure along a surjective injective map. -/
lemma eqvGen_comap {α β : Type*} {r : α → α → Prop} {r' : β → β → Prop} (f : α → β) (hf : Function.Injective f)
    (hs : Function.Surjective f) (h : ∀ a b, r a b ↔ r' (f a) (f b)) (a b : α) :
    Relation.EqvGen r a b ↔ Relation.EqvGen r' (f a) (f b) := by
  constructor
  · intro hab
    induction hab with
    | rel x y hxy => exact .rel _ _ ((h x y).1 hxy)
    | refl x => exact .refl _
    | symm x y _ ih => exact .symm _ _ ih
    | trans x y z _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2
  · intro hab
    have key : ∀ x y, Relation.EqvGen r' x y → ∀ a b, f a = x → f b = y → Relation.EqvGen r a b := by
      intro x y hxy
      induction hxy with
      | rel x y hxy =>
        rintro a b rfl rfl
        exact .rel _ _ ((h a b).2 hxy)
      | refl x =>
        intro a b ha hb
        obtain rfl := hf (ha.trans hb.symm)
        exact .refl _
      | symm x y _ ih => exact fun a b ha hb => .symm _ _ (ih b a hb ha)
      | trans x y z _ _ ih1 ih2 =>
        intro a b ha hb
        obtain ⟨m, hm⟩ := hs y
        exact .trans _ _ _ (ih1 a m ha hm) (ih2 m b hm hb)
    exact key _ _ hab a b rfl rfl

variable (γ : ℝ) (hγ : γ ∈ Ioo 0 2)

include hγ

variable (A : Contour → ℝ → ℝ × ℝ) (hAm : Measurable A) (hAc : ∀ c, Continuous (A c))
  (hA : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour),
    Sfc.Coupled γ P h ξ → ∀ᵐ x ∂P, ∀ i, areaRel γ i (h x) (ξ x) = relOf A i (ξ x))

include hAm hAc hA

/-- (a) Time fibres (from 21.2): the two relations generate `ξ s = ξ t`. -/
theorem n23_4_fibres : ∀ᵐ c ∂Sfc.curveLaw γ, ∀ s t : ℝ,
    c.η s = c.η t ↔ (s, t) ∈ MoT.Pf.S21_H4.linkRel ⟨A c, hAc c⟩ univ := by
  have : IsProbabilityMeasure (Sfc.curveLaw γ) := MoT.Pf.S17_N17_3b.curve_prob hγ
  set μ := coneField γ (4 - γ ^ 2) with hμ
  have hC : Sfc.Coupled γ (μ.prod (Sfc.curveLaw γ)) Prod.fst Prod.snd := by
    refine ⟨inferInstance, ⟨measurable_fst.aemeasurable, ?_⟩, ⟨measurable_snd.aemeasurable, ?_⟩,
      indepFun_prod measurable_id measurable_id⟩
    · simp [Measure.map_fst_prod, μ]
    · simp [Measure.map_snd_prod]
  have key : ∀ᵐ x ∂μ.prod (Sfc.curveLaw γ), ∀ s t : ℝ,
      x.2.η s = x.2.η t ↔ (s, t) ∈ linkRel ⟨A x.2, hAc x.2⟩ univ := by
    filter_upwards [n23_4_clock γ hγ _ _ _ _ hC,
      MoT.Pf.S21_main.thm21_2 γ hγ _ _ _ hC (fun _ => 0), hA _ _ _ _ hC] with x hx hz hr s t
    obtain ⟨⟨hmono, -, hsurj, hη⟩, -⟩ := hx
    obtain ⟨z, hz, hlink, -⟩ := hz
    set τ := quantumTime γ x.1 x.2 with hτ
    have hl : ∀ u v : ℝ, (u, v) ∈ link ⟨A x.2, hAc x.2⟩ univ ↔ (τ u, τ v) ∈ link z univ := by
      intro u v
      have e : ∀ i, (u, v) ∈ relOf A i x.2 ↔ (τ u, τ v) ∈ Sfc.treeRel (fun w => Sfc.coord i (z w)) := by
        intro i
        rw [← hr i, hz]
        rfl
      simp only [link, mem_ofPred_eq, mem_univ, true_and]
      exact exists_congr e
    rw [← hη s, ← hη t, hlink, mem_linkRel, mem_linkRel]
    simp only [mem_univ, true_and]
    exact (eqvGen_comap τ hmono.injective hsurj hl s t).symm
  obtain ⟨h, hh⟩ := (Measure.ae_ae_of_ae_prod key).exists
  exact hh

end MoT.N23
