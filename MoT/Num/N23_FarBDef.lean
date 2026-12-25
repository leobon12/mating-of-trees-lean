import QuantumZipper.Proofs.Thm11.FrozenMartingales
import QuantumZipper.Proofs.Thm11.ForwardClock

/-! # Definitions for the two-point bound of the chord with a small loss

`κ ∈ (0,4)`, `λ = 1 - κ/8`, `a = 8/κ - 1`. For two points `z`, `w` of the upper half-plane let `Z`, `W` be their images under the
centred Loewner flow and let `ℓ_z`, `ℓ_w` be the logarithms of `Im Z / |g'(z)|`, `Im W / |g'(w)|`, half the conformal radii of the
two points in the complement of the hull. Both points are driven by one Brownian motion. The function `farF` below is, for
`0 < η < λ` and `η ≤ (4 - κ)/2`, a positive supermartingale of the state `((Z, ℓ_z), (W, ℓ_w))`. -/

set_option autoImplicit false
noncomputable section

open scoped ComplexConjugate

namespace MoT.N23

open QuantumZipper QuantumZipper.FrozenMart

/-! ### The state -/

/-- The drift of the state `(Z, ℓ)` of one point: `dZ = 2/Z dt - √κ dB`, `dℓ = -4 (Im Z)² / |Z|⁴ dt`. The noise direction is
`FrozenMart.fzNoise κ = (-√κ, 0)`. -/
def farDrift1 (x : ℂ × ℝ) : ℂ × ℝ := (2 / x.1, -4 * x.1.im ^ 2 / ‖x.1‖ ^ 4)

/-- The drift of the state of two points; the noise direction is `FrozenMart.fzNoise2 κ`. -/
def farDrift (x : E2) : E2 := (farDrift1 x.1, farDrift1 x.2)

/-- The state of the points `z`, `w` at time `t` for the driving function `U`. -/
def farState (U : ℝ → ℝ) (z w : ℂ) (t : ℝ) : E2 :=
  ((fwdMap U t z, FwdClock.fwdLogCR U t z), (fwdMap U t w, FwdClock.fwdLogCR U t w))

/-- Let `f` map the open set `D` conformally onto the upper half-plane. In `D` the curve is the preimage under `f` of the curve
driven by `U`; this is half the conformal radius of `z` in what is left of `D` at time `t`. For `D` the upper half-plane and `f`
the identity it is `exp ℓ_z`, and `Im z` at `t = 0`. -/
def slitRad (f : ℂ → ℂ) (U : ℝ → ℝ) (z : ℂ) (t : ℝ) : ℝ := Real.exp (FwdClock.fwdLogCR U t (f z)) / ‖deriv f z‖

/-- The preimage under `f` of the curve driven by `U` meets the disc `B(z,e)`, inside `D`. -/
def Hits (D : Set ℂ) (f : ℂ → ℂ) (U : ℝ → ℝ) (z : ℂ) (e : ℝ) : Prop :=
  (f '' (Metric.ball z e ∩ D) ∩ trace U '' Set.Ici 0).Nonempty

/-! ### The two invariants -/

/-- The sine of the argument. -/
def sine (z : ℂ) : ℝ := z.im / ‖z‖

/-- `Im z Im w / (|z - w| |z - w̄|)`. With `ρ = |z - w| / |z - w̄|` it is `(1 - ρ²) / (4ρ)`. -/
def pairR (z w : ℂ) : ℝ := z.im * w.im / (‖z - w‖ * ‖z - conj w‖)

/-- The conformal invariant `ρ = |z - w| / |z - w̄|` of two points of the upper half-plane. -/
def pairRho (z w : ℂ) : ℝ := ‖z - w‖ / ‖z - conj w‖

/-! ### The constants -/

/-- The exponent `p = a - 4η/κ`. -/
def farP (κ η : ℝ) : ℝ := 8 / κ - 1 - 4 * η / κ

/-- The constant `C₁ = 6/(4 - κ)`. -/
def farC1 (κ : ℝ) : ℝ := 6 / (4 - κ)

/-- The constant `C₂ = 6 · 2^p / η`. -/
def farC2 (κ η : ℝ) : ℝ := 6 * (2 : ℝ) ^ farP κ η / η

/-- The constant `N = κ (C₁ + p C₂)²`. -/
def farN (κ η : ℝ) : ℝ := κ * (farC1 κ + farP κ η * farC2 κ η) ^ 2

/-- The constant `M = N^{1+a} (4N³)^λ / (8η)`. -/
def farM (κ η : ℝ) : ℝ := farN κ η ^ (8 / κ) * (4 * farN κ η ^ 3) ^ (1 - κ / 8) / (8 * η)

/-! ### The supermartingale -/

/-- `φ(S) = 1 + C₁ S + C₂ S^p`. -/
def farPhi (κ η S : ℝ) : ℝ := 1 + farC1 κ * S + farC2 κ η * S ^ farP κ η

/-- The two-point term `(S_z S_w)^{a/2} R^λ`. -/
def farPair (κ : ℝ) (z w : ℂ) : ℝ := (sine z * sine w) ^ ((8 / κ - 1) / 2) * pairR z w ^ (1 - κ / 8)

/-- `h = φ(S_z) φ(S_w) + M (S_z S_w)^{a/2} R^λ`. -/
def farH (κ η : ℝ) (z w : ℂ) : ℝ := farPhi κ η (sine z) * farPhi κ η (sine w) + farM κ η * farPair κ z w

/-- `F = exp(-(λ - η)(ℓ_z + ℓ_w)) h(Z, W)`. -/
def farF (κ η : ℝ) (x : E2) : ℝ := Real.exp (-(1 - κ / 8 - η) * (x.1.2 + x.2.2)) * farH κ η x.1.1 x.2.1

/-- The range of the loss `η`. -/
def FarRange (κ η : ℝ) : Prop := 0 < κ ∧ κ < 4 ∧ 0 < η ∧ η < 1 - κ / 8 ∧ η ≤ (4 - κ) / 2

end MoT.N23
