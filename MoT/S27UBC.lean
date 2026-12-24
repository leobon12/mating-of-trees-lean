import IGBlueprint.S36Jordan
import IGBlueprint.S76Quantum
import IGBlueprint.S77Ordered
import MoT.S34J1G
import MoT.Sk26Def
import MoT.SkBDef

/-!
# 27.U2, part C: field and curve seen from a time

`Seen`: `(h', c')` is `(h, c)` seen from the time `r`, up to a similarity. Timed disks of intervals, components of the past and their
traversal intervals are carried along (`Seen.timed`, `Seen.openHalf`, `Seen.beadTimes`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S27UB

open MoT.Srf MoT.Sfc MoT.SkB MoT.Sk26

/-- `(h', c')` is `(h, c)` re-rooted at the time `r` and divided by `s`. -/
structure Seen (γ : ℝ) (h : PlaneField) (c : Contour) (r : ℝ) (s : ℂ) (h' : PlaneField) (c' : Contour) : Prop where
  ne : s ≠ 0
  field : rerootField γ h c r = chg γ ⊤ (fun z => s⁻¹ * z) h'
  curve : reroot c r = dilate s c'

/-- The map `z ↦ s⁻¹ (z - w)` of the sphere. -/
def ah (s w : ℂ) (hs : s ≠ 0) : Sph ≃ₜ Sph := ((Homeomorph.subRight w).trans (Homeomorph.mulLeft₀ s⁻¹ (inv_ne_zero hs))).onePointCongr

theorem ah_pt {s w : ℂ} (hs : s ≠ 0) (z : ℂ) : ah s w hs (pt z) = pt (s⁻¹ * (z - w)) := rfl

theorem ah_pole {s w : ℂ} (hs : s ≠ 0) : ah s w hs pole = pole := rfl

variable {γ : ℝ} {h h' : PlaneField} {c c' : Contour} {r : ℝ} {s : ℂ}

theorem Seen.curve_eq (H : Seen γ h c r s h' c') (u : ℝ) : c'.η u = s⁻¹ * (c.η (r + u) - c.η r) := by
  have h1 : c.η (r + u) - c.η r = s * c'.η u := congrFun (congrArg Contour.η H.curve) u
  rw [h1, inv_mul_cancel_left₀ H.ne]

theorem conf_aff {s : ℂ} (hs : s ≠ 0) (w : ℂ) : Conf (fun z => s * z + w) ⊤ ⊤ :=
  ⟨((differentiable_id.const_mul s).add_const w).differentiableOn, fun _ _ _ _ e => mul_left_cancel₀ hs (add_right_cancel e), fun _ _ => trivial⟩

theorem Seen.field_eq (H : Seen γ h c r s h' c') : h' = chg γ ⊤ (fun z => s * z + c.η r) h := by
  have c1 : Conf (fun z : ℂ => s⁻¹ * z) ⊤ ⊤ := by simpa using conf_aff (inv_ne_zero H.ne) 0
  have c2 : Conf (fun z : ℂ => s * z) ⊤ ⊤ := by simpa using conf_aff H.ne 0
  have c3 : Conf (fun z : ℂ => z + c.η r) ⊤ ⊤ := by simpa using conf_aff one_ne_zero (c.η r)
  have e := congrArg (chg γ ⊤ (fun z : ℂ => s * z)) H.field
  rw [chg_comp γ c1 c2, rerootField, chg_comp γ c3 c2] at e
  rw [show (fun z : ℂ => s⁻¹ * z) ∘ (fun z => s * z) = id from funext fun z => inv_mul_cancel_left₀ H.ne z, chg_id] at e
  exact e.symm

theorem image_aff (H : Seen γ h c r s h' c') (S : Set ℝ) : c'.η '' S = (fun z => s⁻¹ * (z - c.η r)) '' (c.η '' ((fun u => r + u) '' S)) := by
  rw [image_image, image_image]
  exact image_congr fun u _ => H.curve_eq u

/-- The interior of a carried set. -/
theorem onSphere_aff {s : ℂ} (hs : s ≠ 0) (w : ℂ) (S : Set ℂ) :
    onSphere (win ((fun z => s⁻¹ * (z - w)) '' S)) = ah s w hs '' onSphere (win S) := by
  have h1 : interior ((fun z => s⁻¹ * (z - w)) '' S) = (fun z => s⁻¹ * (z - w)) '' interior S :=
    (((Homeomorph.subRight w).trans (Homeomorph.mulLeft₀ s⁻¹ (inv_ne_zero hs))).image_interior S).symm
  show pt '' interior _ = _ '' (pt '' interior S)
  rw [h1, image_image, image_image]
  rfl

theorem Seen.interval (H : Seen γ h c r s h' c') (a b : ℝ) :
    onSphere (win (c'.interval (a - r) (b - r))) = ah s (c.η r) H.ne '' onSphere (win (c.interval a b)) := by
  rw [← onSphere_aff]
  have : c'.interval (a - r) (b - r) = (fun z => s⁻¹ * (z - c.η r)) '' c.interval a b := by
    show c'.η '' Icc _ _ = _ '' (c.η '' Icc a b)
    rw [image_aff H, image_const_add_Icc, add_sub_cancel, add_sub_cancel]
  rw [this]

theorem Seen.openHalf (H : Seen γ h c r s h' c') : openHalf c' 0 .left = ah s (c.η r) H.ne '' openHalf c r .left := by
  show onSphere (win (c'.η '' Iic 0)) = _ '' onSphere (win (c.η '' Iic r))
  rw [← onSphere_aff, image_aff H, image_const_add_Iic, add_zero]

theorem Seen.outPath (H : Seen γ h c r s h' c') (u : ℝ) : outPath c' 0 .left u = ah s (c.η r) H.ne (outPath c r .left u) := by
  show pt _ = ah s _ H.ne (pt _)
  rw [ah_pt, H.curve_eq]
  congr 5
  ring

theorem Seen.beadTimes (H : Seen γ h c r s h' c') (E : Region) :
    beadTimes c' 0 .left (ah s (c.η r) H.ne '' E) = beadTimes c r .left E := by
  refine congrArg closure ?_
  ext u
  show MoT.SkB.outPath c' 0 .left u ∈ ah s (c.η r) H.ne '' E ↔ MoT.SkB.outPath c r .left u ∈ E
  rw [H.outPath]
  exact (ah s (c.η r) H.ne).injective.mem_set_image

theorem comp_image (e : Sph ≃ₜ Sph) {A U : Region} (h : IsComp A U) : IsComp (e '' A) (e '' U) := by
  obtain ⟨z, hz, rfl⟩ := h
  exact ⟨e z, mem_image_of_mem _ hz, e.image_connectedComponentIn hz⟩

/-- The timed disk of an interval does not see the change. -/
theorem Seen.timed (H : Seen γ h c r s h' c') {a b : ℝ} {q : TDisk} (T : IsTimedDisk γ h c a b q) :
    IsTimedDisk γ h' c' (a - r) (b - r) q := by
  have hba : b - r - (a - r) = b - a := by ring
  refine ⟨by linarith [T.lt], ?_, T.start, by rw [hba]; exact T.stop, by rw [hba]; exact T.onto, by rw [hba]; exact T.last, T.area, T.centred,
    by rw [hba]; exact T.occ, by rw [hba]; exact T.bdry⟩
  obtain ⟨G, hG, hf, hc⟩ := T.chart
  set A := ah s (c.η r) H.ne with hA
  have hG1 : Extended G half (pt '' points (win (c.interval a b))) := hG
  obtain ⟨k, l⟩ := S34J1.chart_local hG1
  have hloc : ∀ z ∈ IGBlueprint.H, localCoord (A ∘ G) z = s⁻¹ * (localCoord G z - c.η r) := fun z hz => by
    show value (A (G (pt z))) = _
    rw [l z hz]; rfl
  have hDo : IsRegion (onSphere (win (c'.interval (a - r) (b - r)))) := by
    rw [H.interval]
    exact ⟨A.isOpenMap _ hG.1.2.1.1, hG.1.2.1.2.image _ A.continuous.continuousOn⟩
  refine ⟨A ∘ G, ⟨⟨hG.1.1, hDo, ?_, A.continuous.comp_continuousOn hG.1.2.2.2.1, fun z hz _ => ?_⟩, A.continuous.comp_continuousOn hG.2⟩, ?_, fun u hu => ?_⟩
  · rw [H.interval]
    exact (A.injective.injOn.bijOn_image).comp hG.1.2.2.1
  · obtain ⟨w, hw, e⟩ := hz
    obtain rfl : w = z := OnePoint.coe_injective e
    have h1 : localCoord (A ∘ G) =ᶠ[𝓝 w] fun z => s⁻¹ * (localCoord G z - c.η r) :=
      Filter.eventuallyEq_of_mem (hWin.isOpen.mem_nhds hw) fun z hz => hloc z hz
    refine DifferentiableAt.congr_of_eventuallyEq ?_ h1
    exact ((k.1.differentiableAt (hWin.isOpen.mem_nhds hw)).sub_const _).const_mul _
  · have hgc : Conf (localCoord (A ∘ G)) hWin ⊤ := by
      refine ⟨DifferentiableOn.congr ((k.1.sub_const (c.η r)).const_mul s⁻¹) fun z hz => hloc z hz, fun z hz w hw e => ?_, fun _ _ => trivial⟩
      rw [hloc z hz, hloc w hw] at e
      exact k.2.injOn hz hw (sub_left_injective (mul_left_cancel₀ (inv_ne_zero H.ne) e))
    rw [hf, H.field_eq, chg_comp γ (conf_aff H.ne _) hgc]
    have he : EqOn (localCoord G) ((fun z => s * z + c.η r) ∘ localCoord (A ∘ G)) (points hWin) := fun z hz => by
      show _ = s * localCoord (A ∘ G) z + c.η r
      rw [hloc z hz, mul_inv_cancel_left₀ H.ne, sub_add_cancel]
    have hd := he.deriv hWin.isOpen
    exact N21_2Fin.pullAdd_congr_window h he fun z hz => by simp only [corr, hd hz]
  · rw [hba] at hu
    show A (G (q.2 u)) = _
    rw [hc u hu, H.curve_eq]
    rw [show r + (a - r + (u : ℝ)) = a + u by ring]
    rfl

end MoT.S27UB
