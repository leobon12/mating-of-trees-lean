import MoT.Sec19N4
import MoT.AncLen
import MoT.SfcConeDef

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S19_N5ro

open MoT MoT.Sfc MoT.Anc MoT.S19

theorem n19_5_arco (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    ∃ A : Side → Curve × ℝ → Curve,
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
        ∀ a : ℝ, ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
          ∀ (e : Side) (V : Region) (f : SphereMap) (b : Curve), IsComp (onSphere (win (halfImage η a e))) V →
            BlockChart (outward η a e) V f b → ∀ i : Side,
            ∀ᵐ s : ℝ, 0 < s → pt (η.η (a + e.sign * s)) ∈ V →
              ∀ u ∈ unitInterval, ∀ z ∈ half, b.run u = z → f z = pt (η.η (a + e.sign * s)) →
                let B := walk (γ ^ 2) η (a + e.sign * s) i
                let m := B.merger (walk (γ ^ 2) η a i)
                ∃ α : Curve, α = A (chartSide e i) (b, u) ∧ α.trace ⊆ closure half ∧ α.map f = B.part 0 m.1 := by
  sorry

theorem n19_5_lengtho (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    ∃ Λ : HField → Curve → ℝ≥0∞,
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
        ∀ a : ℝ, ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
          ∀ (e : Side) (V : Region) (f : SphereMap) (b : Curve), IsComp (onSphere (win (halfImage η a e))) V →
            BlockChart (outward η a e) V f b → ∀ i : Side,
            ∀ᵐ s : ℝ, 0 < s → pt (η.η (a + e.sign * s)) ∈ V →
              let B := walk (γ ^ 2) η (a + e.sign * s) i
              let m := B.merger (walk (γ ^ 2) η a i)
              ∀ α : Curve, α.trace ⊆ closure half → α.map f = B.part 0 m.1 →
                wallLen γ (h x) B (Icc 0 m.1) = Λ (chg γ hWin (localCoord f) (h x)) α := by
  sorry

theorem n19_5_banko (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
      ∀ (a : ℝ) (e : Side), ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
        ∀ r, IsHalf γ (h x) η a e r → ∀ (n : ℕ) (l : ℝ) (p : Dec hWin 1) (V : Region), r n = some (l, p) →
          IsComp (onSphere (win (halfImage η a e))) V → l = (outward η a e).firstIn V →
          ∀ (f : SphereMap) (b : Curve), BlockChart (outward η a e) V f b → ∀ i : Side,
          ∀ᵐ s : ℝ, 0 < s → pt (η.η (a + e.sign * s)) ∈ V →
            ∀ u ∈ unitInterval, ∀ z ∈ half, b.run u = z → f z = pt (η.η (a + e.sign * s)) →
              let B := walk (γ ^ 2) η (a + e.sign * s) i
              let B₀ := walk (γ ^ 2) η a i
              let m := B.merger B₀
              let σ := chartSide e i
              let own := bankLen γ (chg γ hWin (localCoord f) (h x)) σ (Ioc 0 (axisEnd b u σ))
              B ≠ B₀ ∧ prefixLen γ (forget r) σ n ≠ ⊤ ∧ own ≠ ⊤ ∧
                wallLen γ (h x) B₀ (Icc 0 m.2) = prefixLen γ (forget r) σ n + own := by
  sorry

end MoT.Pf.S19_N5ro
