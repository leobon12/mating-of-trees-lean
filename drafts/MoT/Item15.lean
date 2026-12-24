import MoT.SrfFan

/-! # DMS 1.5 (welding and cutting for quantum cones) -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT

/-- A competing realization of the welded cone: a continuous path `p` on the sphere from `0` to `∞`,
in the common clock of the two banks, and conformal maps `G m` of the input disks onto *distinct*
components of its complement, such that for a dense set of times both bank points land on `p` at the
prescribed time. Text, Theorem 16.2, "Uniqueness even with a competing continuous curve". -/
structure ConeCompetitor (d : CutData) (p : ℝ → Sph) (G : ℕ → SphereMap) : Prop where
  cont : ContinuousOn p unitInterval
  start : p 0 = pt 0
  finish : p 1 = pole
  conf : ∀ m, (d.out m).isSome →
    ∃ U, IsComp (p '' unitInterval)ᶜ U ∧ IsUniformization (G m) half U
  distinct : ∀ m m', (d.out m).isSome → (d.out m').isSome → G m '' half = G m' '' half → m = m'
  land : ∃ T ⊆ Ioo (0 : ℝ) 1, Ioo (0 : ℝ) 1 ⊆ closure T ∧
    ∀ s m x, (d.out m).isSome → 0 < x → (d.piece m).u s x ∈ T →
      Tendsto (G m) (𝓝[half] realPt (s.sign * x)) (𝓝 (p ((d.piece m).u s x)))

/-- **DMS 1.5**, text Theorem 16.2. "For every `w > 0`, cutting the weight-`w` cone by the independent
outward whole-plane `SLE_k(w-2)` gives `W_w`, with its ordered doubly marked components. Welding its
banks by length recovers the cone and the directed curve almost surely."
1. Law of the cut, on ordered chains (thin for `W < k/2`).
2. The left and the right bank of the cut are matched by quantum length.
3. The ordered cut determines the cone with its directed curve, modulo rotation and dilation.
4. Uniqueness of the conformal realization, also with a competing continuous curve.
5. The area exists and the curve has none, and the field is the only extension in `H^{-1/8}_loc`. -/
theorem item1_5 (γ W : ℝ) (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) :
    HasLawOn (coneSlit γ W) (coneCut γ) (wedge γ W) ∧
    (∀ᵐ q ∂coneSlit γ W, ∀ d : CutData, d.Of γ planeRegion slitWalls (RawChain.single q) →
      Matched γ d .left d .right) ∧
    Recovers (coneSlit γ W) (coneCut γ) (DSphere.mk γ) ∧
    (∀ᵐ q ∂coneSlit γ W, ∀ d : CutData, d.Of γ planeRegion slitWalls (RawChain.single q) →
      ∀ p G, ConeCompetitor d p G →
        ∃ a : ℂ, a ≠ 0 ∧ (∀ u ∈ unitInterval, p u = atInfinity (mulChart a) ((q.2 0).run u)) ∧
          ∀ m, (d.out m).isSome → EqOn (G m) (atInfinity (mulChart a) ∘ (d.piece m).F) half) ∧
    ∀ᵐ q ∂coneSlit γ W,
      QuantumZipper.IsVagueLimitOn (points deletedPlane) (areaSeq γ (restrictField deletedPlane q.1))
        (planeArea γ q.1) ∧
      planeArea γ q.1 (q.2 0).finiteTrace = 0 ∧ NegSobolev (1 / 8) q.1 ∧
      ∀ h' : PlaneField, NegSobolev (1 / 8) h' →
        restrictField (win ((q.2 0).finiteTrace)ᶜ) h' =
          restrictField (win ((q.2 0).finiteTrace)ᶜ) q.1 → h' = q.1 := by
  sorry

end MoT
