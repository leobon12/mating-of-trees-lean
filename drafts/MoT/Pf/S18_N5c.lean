import MoT.SfcCone
import MoT.Anc3Def
import IGBlueprint.CommonGate

/-!
# 18.N18.5, the reference statement

`GateNullChart γ` is the one input about two lines of one field: in a gate pair, the contacts of the two lines before either
of them returns to the real line have no quantum length, in every chart of the half plane which runs along the first line,
for the samples at which the chart has the rule of the length.
Here it is a definition only. The rule is asked on an open edge `J₀` which contains `J`, so that the statement can be used on
a part of an edge.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT.Sfc MoT.Anc

namespace MoT.Pf.S18_N5

/-- Contacts whose two past arcs lie in the open half-plane. -/
def gateVisits (a b : Passage) : Set ℝ :=
  {s ∈ Ioo (0 : ℝ) 1 | MapsTo a.pos (Ioc 0 s) IGBlueprint.H ∧
    ∃ t ∈ Ioo (0 : ℝ) 1, MapsTo b.pos (Ioc 0 t) IGBlueprint.H ∧ a.pos s = b.pos t}

/-- **The reference statement.** `F` is any conformal map of `ℍ`, and near each point of `J` it stays off the image under `ψ`
of an arc of the first line about the point read there. -/
def GateNullChart (γ : ℝ) : Prop :=
  ∀ (e : Side) (g : GatePair), g.ordered (γ ^ 2) e → ∀ᵐ H ∂g.steps.law,
    ∀ (V : Window) (ψ : ℂ → ℂ), Conf ψ V ⊤ →
      ∀ (F : ℂ → ℂ) (J : Set ℝ) (u : ℝ → ℝ),
        DifferentiableOn ℂ F IGBlueprint.H → InjOn F IGBlueprint.H →
        ContinuousOn F (IGBlueprint.H ∪ (fun x : ℝ => (x : ℂ)) '' J) →
        IsOpen J → J.OrdConnected → ContinuousOn u J → InjOn u J → MapsTo u J (Ioo 0 1) →
        (∀ x ∈ J, (g.first (γ ^ 2) H).pos (u x) ∈ points V ∧ F x = ψ ((g.first (γ ^ 2) H).pos (u x))) →
        (∀ x ∈ J, ∃ N ∈ 𝓝 (x : ℂ), ∃ I ∈ 𝓝 (u x), ∀ z ∈ N ∩ IGBlueprint.H,
          F z ∉ ψ '' ((g.first (γ ^ 2) H).pos '' I ∩ points V)) →
        ∀ J₀ : Set ℝ, IsOpen J₀ → J ⊆ J₀ →
          ∀ᵐ h ∂coneField γ (4 - γ ^ 2), EdgeRule γ hWin J₀ (chg γ hWin F h) →
            qLenOn γ J (chg γ hWin F h) (J ∩ u ⁻¹' gateVisits (g.first (γ ^ 2) H) (g.second (γ ^ 2) H)) = 0

end MoT.Pf.S18_N5
