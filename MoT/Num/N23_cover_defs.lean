import MoT.Num.N23_6_rays
import IGBlueprint.S28Returns

/-! # 23.6 (the rays), the covering by chord pieces: what the proof is made of

`MoT.N23.Cover.PieceAt S A s`: near the traversal time `s` the curve `A` is a conformal image of a piece of a curve of `S`.
The covering of the root (`MoT.N23.Rays.Covered`) is this at every time of `(0, 1)`. The four statements below are what the
proof is assembled from; none is proved in this file.

* `FreshPieces k`: in a bounded window, every piece of first visits of a flow line is covered. This is the local absolute
  continuity of a flow line with respect to the chord.
* `Traversal k`: the frontier walk of the whole plane is a change of clock of the passage of its ray.
* `LowPieces k`: the covering itself for `k ≤ 8/3`, where the ray does not touch itself.
* `Stationary γ`: the law of the space-filling curve is invariant under moving the root in time. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.N23.Cover

/-- Near the traversal time `s`, the curve `A` is a conformal image of a piece of a curve of `S`. -/
def PieceAt (S : Set Curve) (A : Curve) (s : ℝ) : Prop :=
  ∃ (C : Curve) (a b : ℝ) (σ : ℝ ≃o ℝ) (U : Set ℂ) (f : ℂ → ℂ),
    C ∈ S ∧ 0 < a ∧ a < s ∧ s < b ∧ b < 1 ∧ 0 < σ a ∧ σ b < 1 ∧
      IsOpen U ∧ DifferentiableOn ℂ f U ∧ InjOn f U ∧ (∀ z ∈ U, deriv f z ≠ 0) ∧
      InjOn (point C) (Icc (σ a) (σ b)) ∧
      (∀ u ∈ Icc (σ a) (σ b), C.run u = pt (point C u) ∧ point C u ∈ U) ∧
      ∀ r ∈ Icc a b, A.run r = pt (f (point C (σ r)))

/-- Local absolute continuity of the first visits of a flow line, in a bounded window: almost surely every fresh interval of
the passage is covered at each of its interior times. -/
def FreshPieces (k : ℝ) : Prop :=
  ∀ S : Set Curve, (∀ᵐ C ∂adjLaw k 0 0, C ∈ S) →
    typicalHelper k (fun V w θ => {y | IsCompact (closure (points V)) → ∀ u v, (Passage.ray V w y.1 k θ).freshInterval u v →
      ∀ s ∈ Ioo (0 : ℝ) 1, PieceAt S ((Passage.ray V w y.1 k θ).piece u v) s})

/-- The frontier walk of the whole plane runs through the passage of its ray, in the same order and without rest. -/
def Traversal (k : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (L : Ω → Ray) (θ : ℝ), IsProbabilityMeasure P →
    ordinarySample P (.plane (period k)) k 0 θ h L →
    ∀ᵐ x ∂P, let a := Passage.ray ⊤ 0 (L x) k θ
      a.I.OrdConnected ∧ (∀ σ ∈ a.I, a.localArc σ) ∧
      ∃ τ : ℝ → ℝ, StrictMonoOn τ a.I ∧ ContinuousOn τ a.I ∧ Ioo (0 : ℝ) 1 ⊆ τ '' a.I ∧
        ∀ σ ∈ a.I, τ σ ∈ Ioo (0 : ℝ) 1 ∧ (planeBranch 0 (L x)).run (τ σ) = pt (a.pos σ)

/-- The covering of the frontier ray of the whole plane for `k ≤ 8/3`. -/
def LowPieces (k : ℝ) : Prop :=
  k ≤ 8 / 3 → ∀ S : Set Curve, (∀ᵐ C ∂adjLaw k 0 0, C ∈ S) →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (L : Ω → Ray) (θ : ℝ), IsProbabilityMeasure P →
      ordinarySample P (.plane (period k)) k 0 θ h L →
      ∀ᵐ x ∂P, ∀ s ∈ Ioo (0 : ℝ) 1, PieceAt S (planeBranch 0 (L x)) s

/-- Moving the root in time keeps the law of the space-filling curve. -/
def Stationary (γ : ℝ) : Prop :=
  ∀ t : ℝ, IGBlueprint.HasLawOn (Sfc.curveLaw γ) (fun c => Sfc.reroot c t) (Sfc.curveLaw γ)

end MoT.N23.Cover
