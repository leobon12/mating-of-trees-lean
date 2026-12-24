import IGBlueprint.Lib.N76_1FinRefl
import LQGMetric.Papers.CONF.S3D112M2
import LQGMetric.Papers.CONF.S3D127A1
import MoT.ForBase
import MoT.ZipCut

/-!
# Piece 29.N1, words: the area met by the contour, and the domains which the chord leaves in peace

The contour time is recognized by the area of the disks whose jumps it has passed: `discArea` reads it from the forests, `sweptArea` from the field and
the chord. Both are Borel functions.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal

namespace MoT.S29N1

open MoT.For MoT.Zip

/-- The total area of a field, read from all charts of `(ℍ; ∞)` at once (essential supremum over the affine maps `z ↦ e^p z + q`), so that it is a
Borel function and does not depend on the chart for *every* field. -/
def affArea (γ : ℝ) (h : HField) : ℝ≥0∞ := essSup (fun p : ℝ × ℝ => qArea γ (chg γ hWin (affChart (Real.exp p.1) p.2) h) univ) volume

/-- The area of the disks of the jumps before the contour time `u`. -/
def discArea {γ : ℝ} {s : Side} (F : Forest γ s) (u : ℝ≥0) : ℝ≥0∞ := ∑' v : Lev.jumps F.path, if (v : ℝ≥0) < u then affArea γ (F.disk v).rep else 0

/-- What the chord visits from the time `T` on, in the plane. -/
def lateTrace (c : Curve) (T : ℝ≥0) : Set ℂ := (capOf c).η '' Ici T

/-- The points off the chord whose component of the complement of `lateTrace c T` lies in `ℍ` and is not met by the chord at all: the disks whose
boundary is visited after the time `T` only. For `T = 0` these are all disks of the two forests. -/
def lateDom (c : Curve) (T : ℝ≥0) : Set ℂ :=
  {z | z ∉ lateTrace c T ∧ connectedComponentIn (lateTrace c T)ᶜ z ⊆ H \ range (capOf c).η}

/-- The area of the disks with a part of the boundary which is visited before the time `T` and never again. -/
def sweptArea (γ : ℝ) (x : HField × Curve) (T : ℝ≥0) : ℝ≥0∞ := qArea γ x.1 (lateDom x.2 0 \ lateDom x.2 T)

end MoT.S29N1
