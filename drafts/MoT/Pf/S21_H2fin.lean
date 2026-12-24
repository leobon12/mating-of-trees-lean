import MoT.Pf.S21_H2bk
import MoT.Pf.S21_H2cut
import MoT.Pf.S21_H2ray
import MoT.Pf.S19_N1z
import MoT.Pf.S19_N19_3l
import MoT.Pf.S19_N19_8fill
import MoT.Pf.S19_N19_8g
import MoT.Pf.S21_H2so
import MoT.Pf.S21_H2ord

/-!
# 21.H2, the banks of the blocks at listed times

`h21_2_banks_of` reduces the banks to four facts at every fixed time, all proved: the filled cut
(`MoT.Pf.S21_H2cut.filledCut`, whose inputs at time `0`, the half cut and the marks of the charts, are discharged here),
the ray clause (`MoT.Pf.S21_H2ray.rayAt`), the shores (`MoT.Pf.S21_H2so.shoresAt_of`, from the order of the pieces at
time `0`, `MoT.Pf.S19_N1.n19_1_order`) and the order (`MoT.Pf.S21_H2ord.orderAt`). `h21_2_banks` is the statement of
`MoT.Sec21H.h21_2_banks`; `MoT.Pf.S21_H2.h21_2_record` and `h21_2_onto` use it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open MoT MoT.Sfc MoT.Srf MoT.Anc MoT.S19 MoT.Sec21H
open scoped NNReal ENNReal unitInterval

namespace MoT.Pf.S21_H2fin

/-- **The cut of a half at time `0`**: there is a half cut, and the sets of its pieces are components of the half. -/
theorem halfCut_zero (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
    (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ e : Side, ∃ d, IsHalfCut γ (rootWalls γ (h x) η) e d ∧
        ∀ m, (d.out m).isSome → IsComp (onSphere (win (halfImage η 0 e))) (d.piece m).U := by
  filter_upwards [MoT.Pf.S19_N19_3.halfCuts γ hγ P h ξ hC, MoT.Pf.S19_N1.root_pieceCharts γ hγ P h ξ hC]
    with x hd ha
  intro η e
  obtain ⟨d, hd⟩ := hd e
  refine ⟨d, hd, fun m hm => (ha e _).2 ⟨d.piece m, ?_, rfl⟩⟩
  obtain ⟨⟨l', g⟩, hg'⟩ := Option.isSome_iff_exists.1 hm
  obtain ⟨l, h', c, hr, hp, -⟩ := hd.1 m l' g hg'
  simp only [RawChain.single] at hr
  split_ifs at hr
  have h3 : (rootWalls γ (h x) η).2 = c := congrArg Prod.snd (Prod.mk.inj (Option.some.inj hr)).2
  rw [h3]
  exact hp

/-- **The marks of a chart at time `0`** (19.N19.8): a chart of the outward curve at a piece is the chart of the piece
up to a dilation. -/
theorem marks_zero (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
    (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ (e : Side) (p : Piece) (f : SphereMap) (b : Curve),
        IsPiece planeRegion (fun s => walk (γ ^ 2) η 0 (e.select s.opp s)) p →
        IsComp (onSphere (win (halfImage η 0 e))) p.U → MoT.Sec21H.BlockChart (outward η 0 e) p.U f b →
        ∃ a : ℝ, 0 < a ∧ EqOn f (p.F ∘ dilation a) (closure half) := by
  have hA := MoT.Pf.S19_N1.root_pieceCharts γ hγ P h ξ hC
  exact MoT.Pf.S19_N19_8.n19_8_marks_of_charts γ hγ P h ξ hC hA (MoT.Pf.S19_N19_3.halfCuts γ hγ P h ξ hC)
    (MoT.Pf.S19_N1o.wallOrder_of γ P h ξ (MoT.Pf.S19_N1q.rootGood γ hγ P h ξ hC)
      (MoT.Pf.S19_N1.sameOrder γ hγ P h ξ hC) (MoT.Pf.S19_N1q.fullLength γ hγ P h ξ hC hA))
    (MoT.Pf.S19_N19_8fill.n19_8_filling γ hγ P h ξ hC)

/-- **The banks at a time**: the statement of `MoT.Sec21H.h21_2_banks`. -/
theorem h21_2_banks (γ : ℝ) (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (T : ℕ → ℝ) :
    ∀ᵐ x ∂P, ∀ a ∈ range T ∪ range ((↑) : ℚ → ℝ), ∀ (e : Side),
      let η := quantumCurve γ (h x) (ξ x)
      let W := onSphere (win (halfImage η a e))
      (∀ V, IsComp W V → ∃ f b, MoT.Sec21H.BlockChart (outward η a e) V f b) ∧
      ∀ F : Region → SphereMap, (∀ V, IsComp W V → ∃ b, MoT.Sec21H.BlockChart (outward η a e) V (F V) b) → ∀ i : Side,
        (∀ V, IsComp W V → BankChart γ (h x) η a e i F V) ∧
        ∀ᵐ l : ℝ, 0 < l → ∃ V, IsComp W V ∧ ∃ r > 0, ENNReal.ofReal l =
          bankBefore γ (h x) η a e F (MoT.Sec21H.chartSide e i) V +
            bankLen γ (chg γ hWin (localCoord (F V)) (h x)) (MoT.Sec21H.chartSide e i) (Ioc 0 r) :=
  MoT.Pf.S21_H2b.h21_2_banks_of γ hγ P h ξ hC
    (fun t => MoT.Pf.S21_H2cut.filledCut γ hγ P h ξ hC t (halfCut_zero γ hγ) (marks_zero γ hγ))
    (fun t => MoT.Pf.S21_H2ray.rayAt γ hγ P h ξ hC t)
    (fun t => MoT.Pf.S21_H2so.shoresAt_of γ hγ
      (fun _ _ P h ξ hC => MoT.Pf.S19_N1.n19_1_order γ hγ P h ξ hC) P h ξ hC t)
    (fun t => MoT.Pf.S21_H2ord.orderAt γ hγ P h ξ hC t) T

end MoT.Pf.S21_H2fin
