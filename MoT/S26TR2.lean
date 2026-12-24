import MoT.S26TR2A
import MoT.Sk26Def
import MoT.Pf.S19_N19_Ub

/-!
# 26.Tr2: records seen in the disk (`39-transfer` 94-109)

The disk map is `φ = G ∘ cayley⁻¹`. The interior of `η [s,t]` is contained in the
component, because the component is the interior of `η [a,b]`; the chart sends the boundary outside the component (`chart_outside`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric IGBlueprint
open MoT.Sfc MoT.Sk26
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

/-- **26.Tr2, records seen in the disk** (`39-transfer` 94-109). For `[s,t]` inside the traversal interval `[a,b]` of a component or bead the
record of the plane curve is the record of the curve in the closed disk, with labels and times counted from `a`. -/
theorem n26_Tr2 (γ : ℝ) (h : PlaneField) (η : Contour) (a b : ℝ) (q : TDisk) (H : IsTimedDisk γ h η a b q) {ι : Type} (lab : ι → ℝ) (s t : ℝ)
    (hs : a ≤ s) (ht : t ≤ b) :
    Sec23.intervalRec lab s t η.η = Sec23.intervalRec (fun i => lab i - a) (s - a) (t - a) q.curve := by
  obtain ⟨G, hG, -, hq⟩ := H.chart
  set V : Set ℂ := points (win (η.interval a b)) with hV
  have hVi : V = interior (η.η '' Icc a b) := rfl
  have hpole : pole ∉ onSphere (win (η.interval a b)) := by
    rintro ⟨z, -, hz⟩
    exact OnePoint.coe_ne_infty z hz
  have hmem : ∀ z, pt z ∈ onSphere (win (η.interval a b)) ↔ z ∈ V := fun z => OnePoint.coe_injective.mem_set_image
  have hconf := IGBlueprint.Lib.N13_1Fin.cc_conformal hpole (⟨hG, rfl, rfl⟩ : ChordChart G _ (G (pt 0)) (G pole))
  have hU : {w | pt w ∈ onSphere (win (η.interval a b))} = V := ext hmem
  rw [hU] at hconf
  have hc : BijOn QuantumZipper.CA.cayleyInv (ball (0 : ℂ) 1) QuantumZipper.H := QuantumZipper.K3.bijOn_cayleyInv_ball_m7d
  have hcd : DifferentiableOn ℂ QuantumZipper.CA.cayleyInv (ball (0 : ℂ) 1) := fun w hw =>
    (QuantumZipper.CA.differentiableAt_cayleyInv (by rintro rfl; simp at hw)).differentiableWithinAt
  have hb : BijOn (localCoord G ∘ QuantumZipper.CA.cayleyInv) (ball 0 1) V := hconf.2.comp hc
  -- the curve at the time `u` of `[s,t]`
  have key : ∀ u ∈ Icc s t, q.2 (u - a).toNNReal ∈ closure half ∧ G (q.2 (u - a).toNNReal) = pt (η.η u) := by
    intro u hu
    have h0 : ((u - a).toNNReal : ℝ) = u - a := Real.coe_toNNReal _ (by linarith [hu.1])
    have h1 : ((u - a).toNNReal : ℝ) ≤ b - a := by rw [h0]; linarith [hu.2]
    refine ⟨H.onto ▸ mem_image_of_mem q.2 h1, ?_⟩
    rw [hq _ h1, h0, add_sub_cancel]
  rw [← intervalRec_shift]
  refine intervalRec_of_univalent (hconf.1.comp hcd hc.mapsTo) hb.injOn (fun u hu => cayley_mem_closedBall (key u hu).1)
    (fun u hu hu' => ?_) (fun u hu hu' hV' => ?_) ?_ lab
  · have h1 := (mem_half (key u hu).1 hu').2
    show η.η u = value (G (pt (QuantumZipper.CA.cayleyInv (cayley (q.2 (u - a).toNNReal)))))
    rw [h1, (key u hu).2]
    rfl
  · rw [hb.image_eq] at hV'
    refine Pf.S19_N19_U.chart_outside hG hpole (key u hu).1 (fun h' => hu' (cayley_mem_ball h')) ?_
    rw [(key u hu).2]
    exact (hmem _).2 hV'
  · rw [hb.image_eq, hVi]
    exact interior_mono (image_mono (Icc_subset_Icc hs ht))

end MoT.S26TR2
