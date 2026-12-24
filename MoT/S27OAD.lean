import MoT.S31B3F

/-!
# Piece 27.O1, part D: charts of a disk which keep the root (deterministic)

An automorphism of the half-plane which tends to `∞` at `∞` is `z ↦ a z + b` with `a > 0` (`affine_of_tendsto`); such a map keeps the order of the
boundary points by length (`dir_of`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint MeasureTheory
open scoped NNReal ENNReal Classical
open QuantumZipper.CA (realMobius)

namespace MoT.S27OA

open MoT.For MoT.S27F6

/-! ## The direction on the boundary -/

variable {ν : Measure ℝ} {l a b u u' v w w' : ℝ}

theorem move (H : Loop ν l) (hv : v ∈ Ioo 0 l) (hw : w ∈ Icc 0 l) (h : atInfinity (affChart a b) (bp ν v) = bp ν w) :
    ∃ y, cdf ν y = v ∧ cdf ν (a * y + b) = w := by
  obtain ⟨y, rfl⟩ := H.exists_cdf hv
  rw [H.bp_cdf, S31B3.aff_pt] at h
  refine ⟨y, rfl, ?_⟩
  rcases H.bp_cases hw with (rfl | rfl) | ⟨x, h1, h2⟩
  · rw [bp_zero] at h; exact absurd h (realPt_ne _)
  · rw [H.bp_end] at h; exact absurd h (realPt_ne _)
  · rw [h2] at h
    rw [realPt_inj h, h1]

/-- Heights `u < u'` on a circle, moved by `z ↦ a z + b`. -/
theorem dir_of (H : Loop ν l) (ha : 0 < a) (s : Side) (h0 : 0 < u) (h1 : u < u') (h2 : u' < l) (hw : w ∈ Icc 0 l) (hw' : w' ∈ Icc 0 l)
    (h : atInfinity (affChart a b) (bp ν (s.select (l - u) u)) = bp ν (s.select (l - w) w))
    (h' : atInfinity (affChart a b) (bp ν (s.select (l - u') u')) = bp ν (s.select (l - w') w')) : w < w' := by
  have key : ∀ {y y' : ℝ}, cdf ν y < cdf ν y' → cdf ν (a * y + b) < cdf ν (a * y' + b) := fun h => by
    have h3 := H.strict.lt_iff_lt.1 h
    exact H.strict (by nlinarith)
  cases s
  · change atInfinity _ (bp ν (l - u)) = bp ν (l - w) at h
    change atInfinity _ (bp ν (l - u')) = bp ν (l - w') at h'
    obtain ⟨y, h3, h4⟩ := move H ⟨by linarith, by linarith⟩ ⟨by linarith [hw.2], by linarith [hw.1]⟩ h
    obtain ⟨y', h3', h4'⟩ := move H ⟨by linarith, by linarith⟩ ⟨by linarith [hw'.2], by linarith [hw'.1]⟩ h'
    have := key (show cdf ν y' < cdf ν y by rw [h3, h3']; linarith)
    rw [h4, h4'] at this
    linarith
  · change atInfinity _ (bp ν u) = bp ν w at h
    change atInfinity _ (bp ν u') = bp ν w' at h'
    obtain ⟨y, h3, h4⟩ := move H ⟨h0, h1.trans h2⟩ hw h
    obtain ⟨y', h3', h4'⟩ := move H ⟨h0.trans h1, h2⟩ hw' h'
    have := key (show cdf ν y < cdf ν y' by rwa [h3, h3'])
    rwa [h4, h4'] at this

end MoT.S27OA
