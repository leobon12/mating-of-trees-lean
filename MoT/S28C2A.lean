import IGBlueprint.S17Reversal
import IGBlueprint.Lib.N7_4Disintegrate
import MoT.S28C1Def

/-!
# Piece 28.C2, part A: exchange of the ends of the second wall given the first

`turn_wall`: if `μ` is the law of the second wall given the first wall `A` on the side `s`, then the reversed law is the law of the second
wall given `changeEnds A`, on the other side, with the two weights exchanged. `turn_conditional`: the same for conditional laws.
Text 42-general.tex, lines 91 to 97 ("Reverse these simple walks and their component order").
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S28C2

open MoT.For MoT.S28C1

variable {k a b : ℝ} {s : Side} {A : Curve} {μ : Measure Curve}

theorem opp_opp (s : Side) : s.opp.opp = s := by cases s <;> rfl

theorem exchange_image_image (X : Set Sph) : exchange '' (exchange '' X) = X := by
  rw [image_image]; simp [N3_2.exchange_exchange]

/-- A pocket of the turned first wall comes from a pocket of the first wall, and the branches in the two are exchanged. -/
theorem pocket_back (hA : A.Simple) (hc : halfChord A) (hp : ∀ᵐ y ∂μ, Pasted A y s) {q : Pocket}
    (hq : q.ofChord (changeEnds A)) (hs : q.side = s.opp) :
    ∃ p : Pocket, p.ofChord A ∧ p.side = s ∧ exchange '' onSphere p.dom = onSphere q.dom ∧
      ∀ᵐ y ∂μ, q.branch (changeEnds y) = changeEnds (p.branch y) := by
  obtain ⟨p, h1, h2, h3, h4⟩ := N6_5.exists_exchange_pocket (N6_6Pocket.simple_changeEnds hA) (N6_5.halfChord_changeEnds hc) hq
  rw [N6_5.changeEnds_changeEnds] at h1
  have h2' : p.side = s := by rw [h2, hs, opp_opp]
  have h3' : exchange '' onSphere p.dom = onSphere q.dom := by rw [← h3, exchange_image_image]
  have h4' : EqOn q.chart (exchange ∘ p.chart ∘ exchange) (closure half) := by
    intro z hz
    have h := congrArg exchange (h4 (N6_5.exchange_mapsTo_closure_half hz))
    simp only [Function.comp_apply, N3_2.exchange_exchange] at h
    exact h.symm
  exact ⟨p, h1, h2', h3', hp.mono fun y hy =>
    N6_5.branch_changeEnds_of_chart hA hy.2.1 h1 hq h3' h4' (hy.2.2.2.1 p h1 h2')⟩

theorem dom_inj {U V : Window} (h : onSphere U = onSphere V) : U = V :=
  TopologicalSpace.Opens.ext (OnePoint.coe_injective.image_injective h)

/-- **The second wall read from the other end.** -/
theorem turn_wall (hk : flowing k) (ha : -2 < a) (hb : -2 < b) (hA : A.Simple) (hc : halfChord A)
    (h : SecondWall k a b s A μ) : SecondWall k b a s.opp (changeEnds A) (reverseLaw μ) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hm := N17_2Rev.measurable_changeEnds
  have key : ∀ q : Pocket, q.ofChord (changeEnds A) → q.side = s.opp →
      HasLawOn (reverseLaw μ) q.branch (adjLaw k b a) := by
    intro q hq hs
    obtain ⟨p, hp, hps, -, hbr⟩ := pocket_back hA hc h2 hq hs
    have hl := h3 p hp hps
    have hq0 : AEMeasurable (q.branch ∘ changeEnds) μ := (hm.comp_aemeasurable hl.1).congr (hbr.mono fun _ h => h.symm)
    have hqm : AEMeasurable q.branch (reverseLaw μ) := by
      have h5 : AEMeasurable (q.branch ∘ changeEnds) ((reverseLaw μ).map changeEnds) := by
        change AEMeasurable _ (reverseLaw (reverseLaw μ)); rwa [N6_5.reverseLaw_reverseLaw]
      refine (h5.comp_aemeasurable hm.aemeasurable).congr (ae_of_all _ fun y => ?_)
      simp only [Function.comp_apply, N6_5.changeEnds_changeEnds]
    refine ⟨hqm, ?_⟩
    unfold reverseLaw at hqm ⊢
    rw [AEMeasurable.map_map_of_aemeasurable hqm hm.aemeasurable, Measure.map_congr (f := q.branch ∘ changeEnds) (g := changeEnds ∘ p.branch) hbr,
      ← AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hl.1, hl.2]
    exact N6_5.reverseLaw_adjLaw (n3_2 k a b hk ha hb)
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 h1,
    N1_1.ae_map_invol hm N6_5.changeEnds_changeEnds (h2.mono fun y hy => N6_5.pasted_changeEnds hA hc hy), key, ?_⟩
  intro n q hq hinj
  choose p hp hps hdom hbr using fun i => pocket_back hA hc h2 (hq i).1 (hq i).2
  have hpinj : Function.Injective (Pocket.dom ∘ p) := by
    intro i j hij
    refine hinj (dom_inj ?_)
    change onSphere (q i).dom = onSphere (q j).dom
    rw [← hdom i, ← hdom j, show (p i).dom = (p j).dom from hij]
  exact N3_2.across_factor hm (fun i => (key (q i) (hq i).1 (hq i).2).1)
    ((h4 n p (fun i => ⟨hp i, hps i⟩) hpinj).comp (fun _ => changeEnds) (fun _ => hm))
    (fun i => (hbr i).mono fun _ h => h.symm)

/-- Conditional laws read from the other end. -/
theorem turn_conditional {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {F G : Ω → Curve} (hk : flowing k) (ha : -2 < a) (hb : -2 < b)
    (hF : ∀ᵐ ω ∂P, (F ω).Simple ∧ halfChord (F ω))
    (h : Conditional P (fun ω => changeEnds (F ω)) (fun ω => changeEnds (G ω)) (SecondWall k a b s)) :
    Conditional P F G (SecondWall k b a s.opp) := by
  obtain ⟨K, hK, hR⟩ := h
  have hm := N17_2Rev.measurable_changeEnds
  have hFm : AEMeasurable F P := (hm.comp_aemeasurable hK.1).congr (ae_of_all _ fun ω => N6_5.changeEnds_changeEnds (F ω))
  have hmap : P.map (fun ω => changeEnds (F ω)) = (P.map F).map changeEnds :=
    (AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hFm).symm
  have h1 : Given P F (changeEnds ∘ G) (K ∘ changeEnds) := by
    refine ⟨hFm, hK.2.1, ?_, ?_, fun S B hS hB => ?_⟩
    · have := hK.2.2.1; rw [hmap] at this
      exact this.comp_aemeasurable hm.aemeasurable
    · have := hK.2.2.2.1; rw [hmap] at this
      exact ae_of_ae_map hm.aemeasurable this
    · have h2 := hK.2.2.2.2 (changeEnds ⁻¹' S) B (hm hS) hB
      simpa only [preimage, mem_ofPred_eq, N6_5.changeEnds_changeEnds, Function.comp_apply] using h2
  refine ⟨_, N7_4.given_map_invol hm N6_5.changeEnds_changeEnds h1, ?_⟩
  have h2 : ∀ᵐ x ∂P.map F, SecondWall k a b s (changeEnds x) (K (changeEnds x)) := by
    rw [hmap] at hR; exact ae_of_ae_map hm.aemeasurable hR
  have h3 : ∀ᵐ x ∂P.map F, x.Simple ∧ halfChord x := (ae_map_iff hFm N5_3.measurable_simple_halfChord).2 hF
  filter_upwards [h2, h3] with x hx hx'
  have h4 := turn_wall hk ha hb (N6_6Pocket.simple_changeEnds hx'.1) (N6_5.halfChord_changeEnds hx'.2) hx
  rwa [N6_5.changeEnds_changeEnds] at h4

/-- An unconditional law read from the other end. -/
theorem turn_law {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {F : Ω → Curve} (hk : flowing k) (ha : -2 < a) (hb : -2 < b)
    (h : HasLawOn P (fun ω => changeEnds (F ω)) (adjLaw k a b)) : HasLawOn P F (adjLaw k b a) := by
  have hm := N17_2Rev.measurable_changeEnds
  have e : changeEnds ∘ (fun ω => changeEnds (F ω)) = F := funext fun ω => N6_5.changeEnds_changeEnds (F ω)
  refine ⟨e ▸ hm.comp_aemeasurable h.1, ?_⟩
  rw [← N6_5.reverseLaw_adjLaw (n3_2 k a b hk ha hb), ← h.2, reverseLaw, AEMeasurable.map_map_of_aemeasurable hm.aemeasurable h.1, e]

end MoT.S28C2
