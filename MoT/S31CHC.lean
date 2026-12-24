import IGBlueprint.Lib.N11_4SriLan
import MoT.S31CHDef
import MoT.S27CBD
import MoT.S27UBC

/-!
# 31.B1c, part C: beads and marked disks seen from another time

`Seen.back`: if `(h', c')` is `(h, c)` seen from the time `r`, then `(h, c)` is `(h', c')` seen from the time `-r`. `seen_abs`: a bead in absolute
time is carried along, with the same block and the same timed curve. `mark_seen`: so are the marked disks.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S31CH

open MoT.Srf MoT.Sfc MoT.SkB MoT.Sk26 MoT.S27UB

variable {γ : ℝ} {h h' : PlaneField} {c c' : Contour} {r : ℝ} {s : ℂ}

/-- Seen back from the root. -/
theorem seen_back (H : Seen γ h c r s h' c') (h0 : c.η 0 = 0) : Seen γ h' c' (-r) s⁻¹ h c := by
  have hs := H.ne
  have e0 : c'.η (-r) = s⁻¹ * (0 - c.η r) := by rw [H.curve_eq, add_neg_cancel, h0]
  refine ⟨inv_ne_zero hs, ?_, ?_⟩
  · have c3 : Conf (fun z : ℂ => z + c'.η (-r)) ⊤ ⊤ := by simpa using conf_aff one_ne_zero (c'.η (-r))
    rw [rerootField, H.field_eq, chg_comp γ (conf_aff hs _) c3, inv_inv]
    congr 1
    funext z
    show s * (z + c'.η (-r)) + c.η r = s * z
    rw [e0, mul_add, mul_inv_cancel_left₀ hs]; ring
  · refine congrArg Contour.mk (funext fun u => ?_)
    show c'.η (-r + u) - c'.η (-r) = s⁻¹ * c.η u
    rw [H.curve_eq, H.curve_eq, add_neg_cancel_left, add_neg_cancel, h0]; ring

theorem seen_openHalf (H : Seen γ h c r s h' c') (a : ℝ) :
    Sk25.openHalf c' (a - r) = ah s (c.η r) H.ne '' Sk25.openHalf c a := by
  show onSphere (win (c'.η '' Ici (a - r))) = _ '' onSphere (win (c.η '' Ici a))
  rw [← onSphere_aff, image_aff H, image_const_add_Ici, add_sub_cancel]

/-- **A bead in absolute time, seen from another time.** -/
theorem seen_abs (H : Seen γ h c r s h' c') {A B : ℝ} {D : Region} {p : Dec hWin 1} {F : SphereMap} {β : ℝ → Sph}
    (T : AbsBead γ h c A B D p F β) :
    AbsBead γ h' c' (A - r) (B - r) (ah s (c.η r) H.ne '' D) p (ah s (c.η r) H.ne ∘ F) fun t => β (t + r) := by
  set M := ah s (c.η r) H.ne with hM
  have hpole : pole ∉ D := by
    obtain ⟨a, -, z, -, rfl⟩ := T.comp
    intro hm
    obtain ⟨w, -, hw⟩ := connectedComponentIn_subset _ _ hm
    exact OnePoint.coe_ne_infty w hw
  have hpt : ∀ t, pt (c'.η t) = M (pt (c.η (t + r))) := fun t => by
    rw [hM, ah_pt, H.curve_eq, add_comm r t]
  have hF : ∀ z ∈ half, F z = pt (value (F z)) := fun z hz =>
    (N17_2Chart.pt_value fun e => hpole (e ▸ T.chart.1.2.2.1.mapsTo hz)).symm
  have hloc : ∀ z ∈ half, value (M (F z)) = s⁻¹ * (value (F z) - c.η r) := fun z hz => by
    conv_lhs => rw [hF z hz]
    rfl
  refine ⟨by linarith [T.lt], ?_, ⟨⟨T.chart.1.1, ⟨M.isOpenMap _ T.chart.1.2.1.1, T.chart.1.2.1.2.image _ M.continuous.continuousOn⟩,
    (M.injective.injOn.bijOn_image).comp T.chart.1.2.2.1, M.continuous.comp_continuousOn T.chart.1.2.2.2.1, fun z hz _ => ?_⟩,
    M.continuous.comp_continuousOn T.chart.2⟩, ?_, ?_, T.cont.comp (by fun_prop), fun t ht => T.before _ (by linarith),
    fun t ht => T.after _ (by linarith), fun t => T.inside _, fun t ht => ?_, ?_, T.chord⟩
  · obtain ⟨a, ha, hD⟩ := T.comp
    exact ⟨a - r, by linarith, by rw [seen_openHalf H]; exact comp_image M hD⟩
  · have h1 : localCoord (M ∘ F) =ᶠ[𝓝 z] fun z => s⁻¹ * (localCoord F z - c.η r) :=
      Filter.eventuallyEq_of_mem ((T.chart.1.1.1.preimage OnePoint.continuous_coe).mem_nhds hz) fun w hw => hloc _ hw
    refine DifferentiableAt.congr_of_eventuallyEq ?_ h1
    exact ((T.chart.1.2.2.2.2 z hz fun e => hpole (e ▸ T.chart.1.2.2.1.mapsTo hz)).sub_const _).const_mul _
  · have hex : ∀ z ∈ points hWin, exchange (pt z) ∈ half := fun z hz => S27CB.ext_exchange.1.2.2.1.mapsTo ⟨z, hz, rfl⟩
    have hE : Extended (F ∘ exchange) half D := by
      have := S27CB.ext_comp T.chart hpole S27CB.ext_exchange subset_rfl
      rwa [T.chart.1.2.2.1.image_eq] at this
    have k := (S27CB.conf_of_ext (U := ⊤) hE hpole fun _ _ => trivial).1
    have hl : ∀ z ∈ points hWin, localCoord ((M ∘ F) ∘ exchange) z = s⁻¹ * (localCoord (F ∘ exchange) z - c.η r) := fun z hz => hloc _ (hex z hz)
    have hgc : Conf (localCoord ((M ∘ F) ∘ exchange)) hWin ⊤ := by
      refine ⟨DifferentiableOn.congr ((k.1.sub_const (c.η r)).const_mul s⁻¹) hl, fun z hz w hw e => ?_, fun _ _ => trivial⟩
      rw [hl z hz, hl w hw] at e
      exact k.2 hz hw (sub_left_injective (mul_left_cancel₀ (inv_ne_zero H.ne) e))
    rw [T.field, H.field_eq, chg_comp γ (conf_aff H.ne _) hgc]
    refine S27CB.chg_congr (fun z hz => ?_) h
    show _ = s * localCoord ((M ∘ F) ∘ exchange) z + c.η r
    rw [hl z hz, mul_inv_cancel_left₀ H.ne, sub_add_cancel]
  · have h2 : {t : ℝ | pt (c'.η t) ∈ M '' D} = (Homeomorph.addRight r) ⁻¹' {u : ℝ | pt (c.η u) ∈ D} := by
      ext t
      show pt (c'.η t) ∈ M '' D ↔ pt (c.η (t + r)) ∈ D
      rw [hpt]; exact M.injective.mem_set_image
    rw [h2, ← Homeomorph.preimage_closure, T.times]
    ext t
    show _ ≤ t + r ∧ t + r ≤ _ ↔ _
    constructor
    · rintro ⟨h3, h4⟩; exact ⟨by linarith, by linarith⟩
    · rintro ⟨h3, h4⟩; exact ⟨by linarith, by linarith⟩
  · show M (F (β (t + r))) = _
    rw [T.lift _ ⟨by linarith [ht.1], by linarith [ht.2]⟩, hpt]
  · rw [T.fill]
    refine congrArg Curve.ofFun (funext fun s => ?_)
    congr 1; ring

/-- **The marked disk of an interval, seen from another time.** -/
theorem mark_seen (H : Seen γ h c r s h' c') (h0 : c.η 0 = 0) (A B : ℝ) : mark γ h' c' A B = mark γ h c (r + A) (r + B) := by
  unfold mark
  congr 2
  funext q
  refine propext ⟨fun T => ?_, fun T => ?_⟩
  · have := (seen_back H h0).timed T
    rwa [sub_neg_eq_add, sub_neg_eq_add, add_comm A, add_comm B] at this
  · have := H.timed T
    rwa [add_sub_cancel_left, add_sub_cancel_left] at this

end MoT.S31CH
