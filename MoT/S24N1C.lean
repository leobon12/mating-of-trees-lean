import MoT.S24N1CB
import MoT.S24N1CC
import MoT.Sk24b
import MoT.S22C1

/-!
# 24.N1b1: the beads of the future half are the gaps of the simultaneous records

Text 34-potential 42-64.
No law is used, only paths.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT.Lev MoT.Sfc
open scoped NNReal ENNReal

namespace MoT.S24N1C

open scoped Real in
/-- **24.N1b1. -/
theorem beads_gaps : ∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (hthin : 2 < γ ^ 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Sfc.Coupled γ P h ξ) {Z : ℝ≥0 → Ω → ℝ × ℝ} (hZ : MoT.Sk24.IsFuture γ P h ξ Z) {𝓕 : Filtration ℝ≥0 mΩ} (h𝓕 : IsIncrFilt 𝓕 Z P)
    {β : ℝ} (hβ : 0 < β ∧ β ≤ 1) {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 (fun x => simMin (path Z x)) Z β ℓ P),
    ∀ᵐ x ∂P, ∀ r₀, Sfc.IsHalf γ (h x) (Sfc.quantumCurve γ (h x) (ξ x)) 0 .right r₀ →
      ∃ f : ℕ → ℝ, MoT.Sk24.Lists γ (path ℓ x) (path Z x) (fun n => (r₀ n).map fun p => (f n, p.2)) ∧
        MoT.Sk24.Blocks γ (h x) (Sfc.quantumCurve γ (h x) (ξ x)) (path ℓ x) (fun n => (r₀ n).map fun p => (f n, p.2)) ∧
        ∀ n m, (r₀ n).isSome → (r₀ m).isSome → (lab r₀ n < lab r₀ m ↔ f n < f m) := by
  intro Ω mΩ γ hγ hthin P h ξ hC Z hZ 𝓕 h𝓕 β hβ ℓ hℓ
  have hcone : ∀ᵐ x ∂P, Sk03.AreaGood γ (restrictField deletedPlane (h x)) := by
    refine ae_of_ae_map (p := fun k => Sk03.AreaGood γ (restrictField deletedPlane k)) hC.field.1 ?_
    rw [hC.field.2]
    exact good_cone hγ _
  filter_upwards [MoT.S22C1.c22_1 γ hγ hthin P h ξ hC, MoT.S22C1.c22_1_pinch γ hγ hthin P h ξ hC, Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC,
    Pf.S17_N17_3.n17_3_area γ hγ P h ξ hC, hcone, hℓ.clock, Pf.S02_B6b.ae_invR_zero hℓ, hℓ.levy.zero, hZ] with
    x a1 a2 a3 a4 a5 a6 a7 a8 a9 r₀ hr
  have e0 : lengthPair γ (h x) (quantumCurve γ (h x) (ξ x)) 0 = 0 := by
    have k1 := congrArg Prod.snd a8
    simp only [a7] at k1
    have k2 := a9 0
    rw [NNReal.coe_zero] at k2
    rw [← k2]; exact k1
  have ez : (fun u : ℝ≥0 => lengthPair γ (h x) (quantumCurve γ (h x) (ξ x)) (((0 : ℚ) : ℝ) + Side.right.sign * u) -
      lengthPair γ (h x) (quantumCurve γ (h x) (ξ x)) ((0 : ℚ) : ℝ)) = path Z x := by
    funext u
    rw [Rat.cast_zero, e0, sub_zero, zero_add, show Side.right.sign = 1 from rfl, one_mul]
    exact (a9 u).symm
  have b1 := a1 0 .right
  have b2 := a2 0 .right
  simp only [ez] at b1 b2
  have eS : ∀ V : Region, {u : ℝ≥0 | pt ((quantumCurve γ (h x) (ξ x)).η (((0 : ℚ) : ℝ) + Side.right.sign * u)) ∈ V} =
      Tm (quantumCurve γ (h x) (ξ x)) V := fun V => by
    ext u
    show pt (_) ∈ V ↔ pt (_) ∈ V
    rw [Rat.cast_zero, zero_add, show Side.right.sign = 1 from rfl, one_mul]
  have eH : onSphere (win (halfImage (quantumCurve γ (h x) (ξ x)) ((0 : ℚ) : ℝ) .right)) = Half (quantumCurve γ (h x) (ξ x)) := by
    rw [Rat.cast_zero]; rfl
  simp only [eS, eH] at b1 b2
  have hz' : ∀ t : ℝ≥0, lengthPair γ (h x) (quantumCurve γ (h x) (ξ x)) (((0 : ℚ) : ℝ) + Side.right.sign * t) -
      lengthPair γ (h x) (quantumCurve γ (h x) (ξ x)) ((0 : ℚ) : ℝ) = path Z x t := fun t => congrFun ez t
  simp only [hz'] at b2
  rw [Rat.cast_zero] at b2
  obtain ⟨c1, c2, c3, -, -⟩ := b1
  have G : Frame (quantumCurve γ (h x) (ξ x)) (simMin (path Z x)) := by
    refine ⟨a3.2.1, a4.2.1, ?_, c1, c2, c3⟩
    have k := a4.2.2.2 0
    have hcut : MeasurableSet (Sfc.cut (quantumCurve γ (h x) (ξ x)) (0 : ℝ)) := by
      rw [a4.2.1.cut_future 0]; exact isClosed_frontier.measurableSet
    rwa [a4.1, Measure.map_apply a3.2.1.1.measurable hcut] at k
  refine Path.main ⟨G, fun V hV p hb => area_block hγ G a3.2.2.2.2.1 a4.1 a5 hV hb, fun p hp t ht i => ?_⟩ a6 a7 hr
  obtain ⟨k1, k2⟩ := b2.2 p hp t ht i
  refine ⟨k1, k2.trans ?_⟩
  refine (Equiv.subtypeEquivRight fun V => and_congr Iff.rfl ?_).tsum_eq
    (fun V : {V : Region // IsComp (Half (quantumCurve γ (h x) (ξ x))) V ∧ sSup (Tm (quantumCurve γ (h x) (ξ x)) V) ≤ t} => bankTotal γ (p V.1).1 i)
  rw [← eS V, Rat.cast_zero]

end MoT.S24N1C
