import MoT.Pf.S19_N19_3f
import MoT.Pf.S19_N19_3h

/-!
# Proposition 19.1 at time `t` from its form at time `0`

The field and curve re-rooted at `t` and dilated are again a coupling (Theorem 17.1). The filled halves of that
coupling at time `0` are the filled halves of the first one at time `t`, with the same chains of surfaces.
-/

open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint OnePoint
open MoT.Sfc
open scoped unitInterval

namespace MoT.Pf.S19_N19_3

/-- Proposition 19.1 at time `0`, for every coupling. -/
def LawZero (γ : ℝ) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
    ∃ r : Side → Ω → MoT.RawChain (MoT.Dec hWin 1), (∀ e, AEMeasurable (r e) P) ∧
      (∀ᵐ x ∂P, ∀ e, IsHalf γ (h x) (quantumCurve γ (h x) (ξ x)) 0 e (r e x)) ∧
      P.map (fun x => (MoT.beads γ (r .left x), MoT.beads γ (r .right x))) = (halfLaw γ).prod (halfLaw γ)

/-- Proposition 19.1 at time `t`. `hm` is (3.1), `harea`, `hclock` and `hfacts` are 17.N17.3, `hpair` is the
conclusion of 17.N17.6 at the time `t`, and `h0` is the statement at time `0`. -/
theorem prop19_1_of_zero {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField}
    {ξ : Ω → Contour} (hC : Coupled γ P h ξ)
    (hm : Measurable (qArea γ : Fld deletedPlane → Measure ℂ))
    (harea : ∀ᵐ c ∂curveLaw γ, c.atArea)
    (hclock : ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      MeasureTime (planeArea γ (h x)) η ∧ η.proper ∧ Function.Surjective η.η ∧ η.atMark 0 ∧ η.η 0 = 0 ∧
        ∃ τ : ℝ ≃o ℝ, (∀ t, τ t = clock (planeArea γ (h x)) (ξ x) t) ∧ τ 0 = 0 ∧ ξ x = retime η τ)
    (hfacts : ∀ᵐ x ∂P, MoT.ContourFacts (quantumCurve γ (h x) (ξ x)))
    (t : ℝ)
    (hpair : let Z := fun x => (h x, quantumCurve γ (h x) (ξ x))
      AEMeasurable Z P ∧ ∃ a : PlaneField × Contour → ℝ, Measurable a ∧ (∀ p, 0 < a p) ∧
        MeasurePreserving
          (fun p => (MoT.chg γ ⊤ (fun z => (a p : ℂ) * z) (rerootField γ p.1 p.2 t),
            dilate ((a p : ℂ)⁻¹) (reroot p.2 t))) (P.map Z) (P.map Z))
    (h0 : LawZero γ) :
    ∃ r : Side → Ω → MoT.RawChain (MoT.Dec hWin 1), (∀ e, AEMeasurable (r e) P) ∧
      (∀ᵐ x ∂P, ∀ e, IsHalf γ (h x) (quantumCurve γ (h x) (ξ x)) t e (r e x)) ∧
      P.map (fun x => (MoT.beads γ (r .left x), MoT.beads γ (r .right x))) = (halfLaw γ).prod (halfLaw γ) := by
  obtain ⟨h', ξ', a, hC', hη'm, hae⟩ := coupled_reroot_meas hC hm harea hclock t hpair
  obtain ⟨r', hr'm, hr', hlaw⟩ := h0 Ω P h' ξ' hC'
  set η := fun x => quantumCurve γ (h x) (ξ x) with hη
  set η' := fun x => quantumCurve γ (h' x) (ξ' x) with hη'
  have hηm : AEMeasurable η P := measurable_snd.comp_aemeasurable hpair.1
  have hpr : ∀ᵐ x ∂P, (η x).proper := hclock.mono fun x hx => hx.2.1
  have hpr' : ∀ᵐ x ∂P, (η' x).proper := by
    filter_upwards [hpr, hae] with x hc hx
    have e : η' x = dilate ((a x : ℂ)⁻¹) (reroot (η x) t) := hx.2.2
    rw [e]
    exact proper_dilate_reroot hc hx.1 t
  choose p hpm hp using fun e : Side => aemeasurable_outRaw hηm hpr t e
  choose p' hp'm hp' using fun e : Side => aemeasurable_outRaw hη'm hpr' 0 e
  set r := fun e x => relabel (theta (p e x) (p' e x)) (r' e x) with hrdef
  have key : ∀ᵐ x ∂P, ∀ e, IsHalf γ (h x) (η x) t e (r e x) ∧ MoT.beads γ (r e x) = MoT.beads γ (r' e x) := by
    have : Countable Side := Function.Surjective.countable (f := fun b : Bool => if b then Side.left else Side.right)
      (fun e => by cases e; exacts [⟨true, rfl⟩, ⟨false, rfl⟩])
    have hpa := ae_all_iff.2 hp
    have hp'a := ae_all_iff.2 hp'
    filter_upwards [hclock, hfacts, hae, hr', hpr', hpa, hp'a] with x hc hF hx hhalf hc' h1 h2
    intro e
    obtain ⟨-, hpro, hsurj, -⟩ := hc
    have eη : η' x = dilate ((a x : ℂ)⁻¹) (reroot (η x) t) := hx.2.2
    have h3 := hhalf e
    have h4 : h' x = MoT.chg γ ⊤ (fun z => (a x : ℂ) * z) (rerootField γ (h x) (η x) t) := hx.2.1
    change IsHalf γ (h' x) (η' x) 0 e (r' e x) at h3
    rw [h4, eη] at h3
    have e1 : p e x = outRaw (η x) hpro t e := h1 e hpro
    have e2 : p' e x = outRaw (dilate ((a x : ℂ)⁻¹) (reroot (η x) t)) (proper_dilate_reroot hpro hx.1 t) 0 e := by
      rw [h2 e hc']
      ext u : 1
      show MoT.Pf.S19_N19_U.outFun (η' x) 0 e u = MoT.Pf.S19_N19_U.outFun _ 0 e u
      rw [eη]
    have := isHalf_reroot hpro hsurj hF t hx.1 e h3
    rw [← e1, ← e2] at this
    exact this
  refine ⟨r, fun e => aemeasurable_relabel (hpm e) (hp'm e) (hr'm e), key.mono fun x hx e => (hx e).1, ?_⟩
  rw [← hlaw]
  exact Measure.map_congr (key.mono fun x hx => Prod.ext (hx .left).2 (hx .right).2)

end MoT.Pf.S19_N19_3
