import IGBlueprint.Lib.N72_7FinKsiFil
import IGBlueprint.Lib.N9_3_OneLaunch

/-!
# 26.Tr2: records seen in the disk (`39-transfer` 94-109)

The disk map is `φ = G ∘ cayley⁻¹`. The interior of `η [s,t]` is contained in the
component, because the component is the interior of `η [a,b]`; the chart sends the boundary outside the component (`chart_outside`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric IGBlueprint
open scoped NNReal

namespace MoT.S26TR2

/-- The finite points of the closed half-plane. -/
theorem im_nonneg {z : ℂ} (h : pt z ∈ closure half) : 0 ≤ z.im := by
  by_contra hz
  have ho : IsOpen (pt '' {w : ℂ | w.im < 0}) := OnePoint.isOpenMap_coe _ (isOpen_lt Complex.continuous_im continuous_const)
  obtain ⟨_, ⟨w, hw, rfl⟩, w', hw', h'⟩ := mem_closure_iff.1 h _ ho ⟨z, not_le.1 hz, rfl⟩
  have : w' = w := OnePoint.coe_injective h'
  subst this
  exact lt_asymm (show w'.im < 0 from hw) (show 0 < w'.im from hw')

theorem cayley_mem_closedBall {p : Sph} (h : p ∈ closure half) : cayley p ∈ closedBall (0 : ℂ) 1 := by
  induction p using OnePoint.rec with
  | infty => simp [cayley]
  | coe z => exact QuantumZipper.CA.cayley_mem_closedBall (z := z) (im_nonneg h)

/-- A point of the closed half-plane whose Cayley image is in the open disk is in the open half-plane. -/
theorem mem_half {p : Sph} (h : p ∈ closure half) (hp : cayley p ∈ ball (0 : ℂ) 1) :
    p ∈ half ∧ pt (QuantumZipper.CA.cayleyInv (cayley p)) = p := by
  induction p using OnePoint.rec with
  | infty => simp [cayley] at hp
  | coe z =>
    have h1 : QuantumZipper.CA.cayleyInv (cayley (pt z)) = z :=
      QuantumZipper.CA.cayleyInv_cayley (QuantumZipper.CA.add_I_ne_zero_of_im_nonneg (im_nonneg h))
    have h2 : z ∈ QuantumZipper.H := h1 ▸ QuantumZipper.CA.cayleyInv_mem_H hp
    exact ⟨mem_image_of_mem pt h2, congrArg pt h1⟩

theorem cayley_mem_ball {p : Sph} (h : p ∈ half) : cayley p ∈ ball (0 : ℂ) 1 := by
  obtain ⟨z, hz, rfl⟩ := h
  exact QuantumZipper.CA.cayley_mem_ball hz

end MoT.S26TR2
