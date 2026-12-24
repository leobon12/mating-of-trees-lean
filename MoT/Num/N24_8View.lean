import MoT.Num.N24_8Cases
import MoT.Num.N24_8Def
import IGBlueprint.Lib.N49_2FinTgrPhy
import IGBlueprint.Lib.N72_0FinJrj

/-!
# 24.8: a disk seen from the half-plane

`Vw Φ Ψ β c`: `Φ` is a chart of the unit disk from the half-plane, one to one on the closure, `Ψ` its inverse, `β + c` a continuous argument of `Ψ'`. `Rd k W Ψ β h x`: the field `x` of the
window `W` of the disk is the field `h` of the half-plane read with `Ψ` and `β`. Two readings of one field `x` give the relation `Corr` of `N24_8Rays` (`Vw.corr`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical
open IGBlueprint.Lib.N43_1Fin

namespace MoT.Num.N24_8

/-- A chart of the disk from the half-plane, its inverse, and an argument of the derivative of the inverse up to the constant `c`. -/
structure Vw (Φ : SphereMap) (Ψ : ℂ → ℂ) (β : ℂ → ℝ) (c : ℝ) : Prop where
  ext : Extended Φ half (onSphere dWin)
  inj : InjOn Φ (closure half)
  inv : ∀ z ∈ H, Ψ (localCoord Φ z) = z
  cont : ContinuousOn β (points dWin)
  arg : ∀ z ∈ points dWin, ArgOf (β z + c) (deriv Ψ z)

/-- The field `x` of the window `W` is `h` read in the chart. -/
def Rd (k : ℝ) (W : Window) (Ψ : ℂ → ℂ) (β : ℂ → ℝ) (h : HField) (x : Fld W) : Prop := x = pullAdd W Ψ (fun v => -chi k * β v) h

variable {Φ Φ₁ Φ₂ : SphereMap} {Ψ Ψ₁ Ψ₂ : ℂ → ℂ} {β β₁ β₂ : ℂ → ℝ} {c k : ℝ} {W : Window}

namespace Vw

theorem fd (h : Vw Φ Ψ β c) : DifferentiableOn ℂ (localCoord Φ) H := (N49_2Fin.chart_ext h.ext).1
theorem fb (h : Vw Φ Ψ β c) : BijOn (localCoord Φ) H (points dWin) := (N49_2Fin.chart_ext h.ext).2.1
theorem val (h : Vw Φ Ψ β c) {z : ℂ} (hz : z ∈ H) : Φ (pt z) = pt (localCoord Φ z) := (N49_2Fin.chart_ext h.ext).2.2.2.2.2 z hz

theorem eqn (h : Vw Φ Ψ β c) : EqOn Ψ (localCoord (InverseOn Φ half)) (points dWin) := fun w hw => by
  obtain ⟨z, hz, rfl⟩ := h.fb.surjOn hw
  rw [h.inv z hz, (N49_2Fin.chart_ext h.ext).2.2.2.2.1 z hz]

theorem gd (h : Vw Φ Ψ β c) : DifferentiableOn ℂ Ψ (points dWin) := (N49_2Fin.chart_ext h.ext).2.2.1.congr h.eqn
theorem gb (h : Vw Φ Ψ β c) : BijOn Ψ (points dWin) H := (N49_2Fin.chart_ext h.ext).2.2.2.1.congr h.eqn.symm

theorem back (h : Vw Φ Ψ β c) {w : ℂ} (hw : w ∈ points dWin) : localCoord Φ (Ψ w) = w := by
  obtain ⟨z, hz, rfl⟩ := h.fb.surjOn hw
  rw [h.inv z hz]

theorem up (h : Vw Φ Ψ β c) {w : ℂ} (hw : w ∈ points dWin) : Φ (pt (Ψ w)) = pt w := by
  rw [h.val (h.gb.mapsTo hw), h.back hw]

end Vw

/-- The window of the half-plane which is seen as `W`. -/
def low (Φ : SphereMap) (W : Window) : Window := win (H ∩ localCoord Φ ⁻¹' points W)

theorem low_open (h : Vw Φ Ψ β c) (W : Window) : IsOpen (H ∩ localCoord Φ ⁻¹' points W) := h.fd.continuousOn.isOpen_inter_preimage hWin.isOpen W.isOpen

theorem low_pts (h : Vw Φ Ψ β c) (W : Window) : points (low Φ W) = H ∩ localCoord Φ ⁻¹' points W := (low_open h W).interior_eq

theorem low_le (h : Vw Φ Ψ β c) (W : Window) : low Φ W ≤ hWin := fun z hz => by
  have h1 : z ∈ points (low Φ W) := hz
  rw [low_pts h] at h1; exact h1.1

theorem low_bij (h : Vw Φ Ψ β c) (hW : W ≤ dWin) : BijOn (localCoord Φ) (points (low Φ W)) (points W) := by
  rw [low_pts h]
  refine ⟨fun z hz => hz.2, h.fb.injOn.mono inter_subset_left, fun w hw => ?_⟩
  obtain ⟨z, hz, rfl⟩ := h.fb.surjOn (hW hw)
  exact ⟨z, ⟨hz, hw⟩, rfl⟩

theorem low_mem (h : Vw Φ Ψ β c) (hW : W ≤ dWin) {w : ℂ} (hw : w ∈ points W) : Ψ w ∈ points (low Φ W) := by
  rw [low_pts h]; exact ⟨h.gb.mapsTo (hW hw), by show localCoord Φ (Ψ w) ∈ points W; rw [h.back (hW hw)]; exact hw⟩

theorem low_sc (h : Vw Φ Ψ β c) (hW : W ≤ dWin) (hsc : N24_3Fin.SC (points W)) : N24_3Fin.SC (points (low Φ W)) := by
  obtain ⟨φ, h1, h2⟩ := hsc
  refine ⟨Ψ ∘ φ, (h.gd.mono hW).comp h1 h2.mapsTo, BijOn.comp ⟨fun w hw => low_mem h hW hw, h.gb.injOn.mono hW, fun z hz => ?_⟩ h2⟩
  rw [low_pts h] at hz
  exact ⟨localCoord Φ z, hz.2, h.inv z hz.1⟩

theorem argOf_div {a b : ℝ} {x y : ℂ} (hx : ArgOf a x) (hy : ArgOf b y) : ArgOf (a - b) (x / y) := by
  refine ⟨div_ne_zero hx.1 hy.1, ?_⟩
  have h1 : cis (a - b) = cis a / cis b := by unfold cis; rw [← Complex.exp_sub]; congr 1; push_cast; ring
  rw [h1, norm_div]
  conv_lhs => rw [hx.2, hy.2]
  push_cast
  rw [mul_div_mul_comm]

/-- **The change of the plane between two views.** -/
theorem Vw.conf (h₁ : Vw Φ₁ Ψ₁ β₁ c) (h₂ : Vw Φ₂ Ψ₂ β₂ c) (hW : W ≤ dWin) (hsc : N24_3Fin.SC (points W)) {F : ℂ → ℂ} (hF : EqOn F (Ψ₁ ∘ localCoord Φ₂) H) :
    IGBlueprint.Lib.N43_1Fin.Conf (low Φ₂ W) (low Φ₁ W) F (Ψ₂ ∘ localCoord Φ₁) (fun v => β₁ (localCoord Φ₂ v) - β₂ (localCoord Φ₂ v)) := by
  have s₂ : points (low Φ₂ W) ⊆ H := by rw [low_pts h₂]; exact inter_subset_left
  have s₁ : points (low Φ₁ W) ⊆ H := by rw [low_pts h₁]; exact inter_subset_left
  have hF' : EqOn F (Ψ₁ ∘ localCoord Φ₂) (points (low Φ₂ W)) := hF.mono s₂
  have hm₂ : MapsTo (localCoord Φ₂) (points (low Φ₂ W)) (points dWin) := h₂.fb.mapsTo.mono_left s₂
  refine ⟨low_sc h₂ hW hsc, low_sc h₁ hW hsc, ((h₁.gd.comp (h₂.fd.mono s₂) hm₂)).congr hF', ?_, ⟨fun z hz => ?_, fun z hz => ?_⟩,
    (h₁.cont.comp (h₂.fd.continuousOn.mono s₂) hm₂).sub (h₂.cont.comp (h₂.fd.continuousOn.mono s₂) hm₂), fun z hz => ?_⟩
  · refine BijOn.congr (BijOn.comp (t := points W) ⟨fun w hw => low_mem h₁ hW hw, h₁.gb.injOn.mono hW, fun z hz => ?_⟩ (low_bij h₂ hW)) hF'.symm
    rw [low_pts h₁] at hz
    exact ⟨localCoord Φ₁ z, hz.2, h₁.inv z hz.1⟩
  · show Ψ₂ (localCoord Φ₁ (F z)) = z
    rw [hF' hz]
    show Ψ₂ (localCoord Φ₁ (Ψ₁ (localCoord Φ₂ z))) = z
    rw [h₁.back (hm₂ hz), h₂.inv z (s₂ hz)]
  · have h1 : localCoord Φ₁ z ∈ points W := (low_bij h₁ hW).mapsTo hz
    have h2 := low_mem h₂ hW h1
    show F (Ψ₂ (localCoord Φ₁ z)) = z
    rw [hF' h2]
    show Ψ₁ (localCoord Φ₂ (Ψ₂ (localCoord Φ₁ z))) = z
    rw [h₂.back (hW h1), h₁.inv z (s₁ hz)]
  · have hw := hm₂ hz
    have h1 : HasDerivAt (localCoord Φ₂) (deriv (localCoord Φ₂) z) z := ((h₂.fd z (s₂ hz)).differentiableAt (hWin.isOpen.mem_nhds (s₂ hz))).hasDerivAt
    have h2 : HasDerivAt Ψ₁ (deriv Ψ₁ (localCoord Φ₂ z)) (localCoord Φ₂ z) := ((h₁.gd _ hw).differentiableAt (dWin.isOpen.mem_nhds hw)).hasDerivAt
    have h3 : HasDerivAt Ψ₂ (deriv Ψ₂ (localCoord Φ₂ z)) (localCoord Φ₂ z) := ((h₂.gd _ hw).differentiableAt (dWin.isOpen.mem_nhds hw)).hasDerivAt
    have h4 : deriv Ψ₂ (localCoord Φ₂ z) * deriv (localCoord Φ₂) z = 1 := by
      have h5 : HasDerivAt (Ψ₂ ∘ localCoord Φ₂) 1 z := (hasDerivAt_id z).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hWin.isOpen.mem_nhds (s₂ hz)) fun v hv => h₂.inv v hv)
      exact (h3.comp z h1).unique h5
    have h6 : deriv F z = deriv Ψ₁ (localCoord Φ₂ z) / deriv Ψ₂ (localCoord Φ₂ z) := by
      have h7 : F =ᶠ[𝓝 z] Ψ₁ ∘ localCoord Φ₂ := Filter.eventuallyEq_of_mem ((low Φ₂ W).isOpen.mem_nhds hz) hF'
      rw [h7.deriv_eq, (h2.comp z h1).deriv, div_eq_mul_inv, ← eq_inv_of_mul_eq_one_right h4]
    rw [h6]
    have := argOf_div (h₁.arg _ hw) (h₂.arg _ hw)
    rwa [show β₁ (localCoord Φ₂ z) + c - (β₂ (localCoord Φ₂ z) + c) = β₁ (localCoord Φ₂ z) - β₂ (localCoord Φ₂ z) by ring] at this

/-- A field read in the disk and read back. -/
theorem Rd.back (hv : Vw Φ Ψ β c) (hW : W ≤ dWin) {h : HField} {x : Fld W} (hx : Rd k W Ψ β h x) {O : Window} (hO : O ≤ low Φ W) :
    restrictField O h = pullAdd O (localCoord Φ) (fun v => chi k * β (localCoord Φ v)) x := by
  have s : points O ⊆ H := fun z hz => low_le hv W (hO hz)
  have hm : MapsTo (localCoord Φ) (points O) (points W) := (low_bij hv hW).mapsTo.mono_left hO
  have hc : ContinuousOn (localCoord Φ) (points O) := hv.fd.continuousOn.mono s
  rw [hx, N4_6FieldCompose.pullAdd_comp (U := hWin) (a := fun v => -chi k * β v) (b := fun v => chi k * β (localCoord Φ v)) (hv.gd.mono hW) (hv.gb.injOn.mono hW) (hv.gb.mapsTo.mono_left hW) (continuousOn_const.mul (hv.cont.mono hW))
    (hv.fd.mono s) (hv.fb.injOn.mono s) hm (continuousOn_const.mul ((hv.cont.mono hW).comp hc hm)) h, ← N27_3Fin.pullAdd_self (U := hWin) (fun z hz => s hz) h]
  exact N14_1.pullAdd_congrOn (fun z hz => (hv.inv z (s hz)).symm) (fun z _ => by ring) h

/-- **Two readings of one field.** -/
theorem Vw.corr (h₁ : Vw Φ₁ Ψ₁ β₁ c) (h₂ : Vw Φ₂ Ψ₂ β₂ c) (hW : W ≤ dWin) {F : ℂ → ℂ} (hF : EqOn F (Ψ₁ ∘ localCoord Φ₂) H) {g₁ g₂ : HField} {x : Fld W}
    (r₁ : Rd k W Ψ₁ β₁ g₁ x) (r₂ : Rd k W Ψ₂ β₂ g₂ x) {O : Window} (hO : O ≤ low Φ₂ W) :
    restrictField O g₂ = pullAdd O F (fun v => -chi k * (β₁ (localCoord Φ₂ v) - β₂ (localCoord Φ₂ v))) g₁ := by
  have s : points O ⊆ H := fun z hz => low_le h₂ W (hO hz)
  have hm : MapsTo (localCoord Φ₂) (points O) (points W) := (low_bij h₂ hW).mapsTo.mono_left hO
  have hc : ContinuousOn (localCoord Φ₂) (points O) := h₂.fd.continuousOn.mono s
  rw [r₂.back h₂ hW hO, r₁, N4_6FieldCompose.pullAdd_comp (U := hWin) (a := fun v => -chi k * β₁ v) (b := fun v => chi k * β₂ (localCoord Φ₂ v)) (h₁.gd.mono hW) (h₁.gb.injOn.mono hW) (h₁.gb.mapsTo.mono_left hW) (continuousOn_const.mul (h₁.cont.mono hW))
    (h₂.fd.mono s) (h₂.fb.injOn.mono s) hm (continuousOn_const.mul ((h₂.cont.mono hW).comp hc hm)) g₁]
  exact N14_1.pullAdd_congrOn (fun z hz => (hF (s hz)).symm) (fun z _ => by ring) g₁

end MoT.Num.N24_8
