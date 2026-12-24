import MoT.Pf.S21_H2sob
import MoT.Pf.S21_H2bo
import MoT.Pf.S19_N1f
import MoT.Pf.S18_N4
import MoT.Pf.S17_N17_3
import MoT.Pf.S18_main

/-!
# The shores of the pieces at every quantum time

`ShoresAt`, one of the premises of `h21_2_banks_of`. It is 19.N19.1 at the time `t`: the facts on the lengths hold at every
fixed time at which the walks are good and satisfy the edge rule, and the two facts on the curve alone are carried from the
time `0` by re-rooting.

One statement is a premise: in each half the pieces come in the same order on the two walls, at the time `0`, for every
coupled system. These are the words of the statement of 19.N19.1 on the order of the pieces.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint OnePoint
open scoped unitInterval

namespace MoT.Pf.S21_H2so

open MoT MoT.Sfc MoT.Anc MoT.S19 MoT.Sec21H MoT.Pf.S19_N1 MoT.Pf.S19_N1p

/-- **The shores of the pieces at every quantum time.** -/
theorem shoresAt_of (γ : ℝ) (hγ : γ ∈ Ioo 0 2)
    (hord : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
      ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x); let q := rootWalls γ (h x) η
        ∀ (e : Side) (p p' : Piece), IsPiece planeRegion (halfWalls e q.2) p → IsPiece planeRegion (halfWalls e q.2) p' →
          IsComp (onSphere (win (halfImage η 0 e))) p.U → IsComp (onSphere (win (halfImage η 0 e))) p'.U →
          p.U ≠ p'.U → p.a .left < p'.a .left → p.a .right < p'.a .right)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ)
    (t : ℝ) : ShoresAt γ P h ξ t := by
  have hzero : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour),
      Coupled γ P h ξ → ∀ᵐ x ∂P, CurveAt γ (quantumCurve γ (h x) (ξ x)) 0 := by
    intro Ω _ P h ξ hC
    have htau : ∀ᵐ x ∂P, ∃ τ : ℝ ≃o ℝ, τ 0 = 0 ∧ ξ x = retime (quantumCurve γ (h x) (ξ x)) τ := by
      filter_upwards [MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC] with x hx
      obtain ⟨-, -, -, -, -, τ, -, h0, hτ⟩ := hx
      exact ⟨τ, h0, hτ⟩
    filter_upwards [MoT.Pf.S19_N1.pieceCharts_of γ hγ P h ξ hC (MoT.Pf.S19_N1q.rootGood γ hγ P h ξ hC)
      (MoT.Pf.S19_N1q.rootClock γ hγ P h ξ hC) htau, hord Ω P h ξ hC] with x hA hc
    have hw : ∀ e, halfWalls e (rootWalls γ (h x) (quantumCurve γ (h x) (ξ x))).2 =
        fun s => walk (γ ^ 2) (quantumCurve γ (h x) (ξ x)) 0 (e.select s.opp s) := fun e =>
      halfWalls_wallsAt γ (h x) _ 0 e
    refine ⟨fun e U => ?_, fun e p p' hp hp' => ?_⟩
    swap
    · rw [← hw e] at hp hp'
      exact hc e p p' hp hp'
    have := hA e U
    rwa [hw e] at this
  have hreg : ∀ᵐ x ∂P, ∀ e : Side, halfImage (quantumCurve γ (h x) (ξ x)) t e =
      closure (interior (halfImage (quantumCurve γ (h x) (ξ x)) t e)) := by
    have h1 := MoT.Pf.S17_N1.n17_1_balls γ hγ
    rw [← hC.curve.2] at h1
    filter_upwards [MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC, ae_of_ae_map hC.curve.1 h1] with x hx hr
    intro e
    obtain ⟨-, -, -, -, -, τ, -, -, hτ⟩ := hx
    have hsh : ∀ c : Contour, halfImage (retime c τ) (τ.symm t) e = halfImage c t e := by
      intro c
      cases e
      · show (c.η ∘ τ) '' Iic (τ.symm t) = c.η '' Iic t
        rw [image_comp, τ.image_Iic, τ.apply_symm_apply]
      · show (c.η ∘ τ) '' Ici (τ.symm t) = c.η '' Ici t
        rw [image_comp, τ.image_Ici, τ.apply_symm_apply]
    have key : halfImage (ξ x) (τ.symm t) e = halfImage (quantumCurve γ (h x) (ξ x)) t e :=
      (congrArg (fun c => halfImage c (τ.symm t) e) hτ).trans (hsh _)
    rw [← key]
    exact hr.2.2 _ e
  have h18 := (MoT.Pf.S18_main.lemma18_1 γ hγ P h ξ hC (fun _ => 0) (fun _ => t) 0).1
  filter_upwards [h18, MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC, curveAt_time γ hγ hzero P h ξ hC t, hreg,
    MoT.Pf.S18_N8.n18_8 γ hγ P h ξ hC (fun _ => 0) (fun _ => t) 0,
    MoT.Pf.S18_N4.n18_4_edge γ hγ P h ξ hC (fun _ => 0) (fun _ => t)] with x hg hk hA hr hl he
  obtain ⟨s, hs⟩ := hg.exists
  obtain ⟨s', hs'⟩ := hl.exists
  have ht : t ∈ range (fun _ : ℕ => t) := ⟨0, rfl⟩
  intro η q e d hd
  exact facts_at γ (h x) η t (Or.inl (Or.inr ht)) hs hk.1 hk.2.1 hk.2.2.1 hA.1 hA.2 hr
    (fun i => hs' t (Or.inl (Or.inr ht)) i) (fun i => he.1 t (Or.inr ht) i) e d hd

end MoT.Pf.S21_H2so
