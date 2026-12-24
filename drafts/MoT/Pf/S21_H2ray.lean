import MoT.Pf.S21_H2bo
import MoT.SfcInverse
import MoT.Pf.S17_N17_3
import MoT.Pf.S19_AtTime
import MoT.Pf.S19_AtTimeZ

/-!
# The ray clause at time `0`, and its transfer to another time

`rayAt_zero` is `RayAt` at the time `0`, from 20.1. `ray_transfer` is the step which carries the ray clause from a walk at
the time `0` of the field and curve re-rooted at `t` and rescaled, to the walk at the time `t`. `rayAt` is `RayAt` at
every time: the field and curve seen from time `t` are again a coupling (`MoT.Pf.S19_AtTime.exists_moved`).
-/

set_option autoImplicit false

namespace MoT.Pf.S21_H2ray

open MeasureTheory Set Filter Topology MoT MoT.Sfc IGBlueprint TopologicalSpace
open scoped unitInterval ENNReal

/-- **The ray at the time `0`**: 20.1 with a dense list of marks which contains `0`. -/
theorem rayAt_zero (γ : ℝ) (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) : MoT.Sec21H.RayAt γ P h ξ 0 := by
  let z : ℕ → ℂ := fun n => Nat.casesOn n 0 (denseSeq ℂ)
  have hz : DenseRange z := by
    refine Dense.mono ?_ (denseRange_denseSeq ℂ)
    rintro w ⟨n, rfl⟩
    exact ⟨n + 1, rfl⟩
  filter_upwards [thm20_1 γ hγ P h ξ hC z hz, MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC]
    with x hx hq
  intro η i A r hr
  obtain ⟨-, -, -, hat, h0, -⟩ := hq
  have h0' : η.through (z 0) = 0 := by
    have hm : (0 : ℝ) ∈ η.η ⁻¹' {(0 : ℂ)} := h0
    rw [hat] at hm
    exact (mem_singleton_iff.1 hm).symm
  exact (hx.1 i).ray 0 ⟨0, h0'⟩ r hr

/-- **The ray clause moves with the plane and the clock.** `η'` is `η` re-rooted at `t` and rescaled, `z'` is `z`
re-rooted at `t` up to a constant, and the walk `A` is the image of the walk `A'` under the similarity, with its lengths. -/
theorem ray_transfer {η η' : ℝ → ℂ} {z z' : ℝ → ℝ} {t c : ℝ} {a : ℂ} (ha : a ≠ 0)
    (hη : ∀ s, η' s = a⁻¹ * (η (t + s) - η t)) (hz : ∀ s, z' s = z (t + s) - c)
    {A A' : Curve} {Φ : Sph → Sph} (hΦ : ∀ w, Φ (pt w) = pt (a * w + η t))
    (e : ℝ ≃o ℝ) (e0 : e 0 = 0) (e1 : e 1 = 1) (hrun : ∀ r, A.run (e r) = Φ (A'.run r))
    {ν ν' : Measure ℝ} (hlen : ν = ν'.map e)
    (h0 : ∀ r ∈ Ico (0 : ℝ) 1, A'.run r = pt (lengthWalk η' z' 0 (ν' (Icc 0 r)).toReal))
    (hfin : ∀ b < 1, ν' (Iic b) < ⊤) (hend : A'.run 1 = pole)
    (hcont : Continuous A'.run) :
    ∀ r ∈ Ico (0 : ℝ) 1, A.run r = pt (lengthWalk η z t (ν (Icc 0 r)).toReal) := by
  intro r hr
  set q := e.symm r with hq
  have hrq : r = e q := (e.apply_symm_apply r).symm
  have hq0 : 0 ≤ q := by
    rw [← e.le_iff_le, e0, ← hrq]
    exact hr.1
  have hq1 : q < 1 := by
    rw [← e.lt_iff_lt, e1, ← hrq]
    exact hr.2
  have hu : ν (Icc 0 r) = ν' (Icc 0 q) := by
    rw [hlen, Measure.map_apply e.continuous.measurable measurableSet_Icc, e.preimage_Icc,
      show e.symm 0 = 0 by rw [e.symm_apply_eq, e0]]
  -- a later point of the walk which is not its start
  obtain ⟨q', ⟨hne, hqq'⟩, hq'1⟩ : ∃ q', (A'.run q' ≠ pt 0 ∧ q < q') ∧ q' < 1 := by
    have h1 : ∀ᶠ s in 𝓝 (1 : ℝ), A'.run s ≠ pt 0 ∧ q < s := by
      refine (hcont.continuousAt.eventually_ne ?_).and (eventually_gt_nhds hq1)
      rw [hend]
      exact (OnePoint.coe_ne_infty (0 : ℂ)).symm
    exact ((h1.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Iio (1 : ℝ)))).exists
  set u := (ν' (Icc 0 q)).toReal with hudef
  set u' := (ν' (Icc 0 q')).toReal with hu'def
  have huu' : u ≤ u' :=
    ENNReal.toReal_mono ((measure_mono Icc_subset_Iic_self).trans_lt (hfin q' hq'1)).ne
      (measure_mono (Icc_subset_Icc_right hqq'.le))
  set S : ℝ → Set ℝ := fun v => {s | s ≤ 0 ∧ z' s ≤ z' 0 - v} with hS
  have hne' : (S u').Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro hemp
    have hL : lastTime z' 0 u' = 0 := by
      show sSup (S u') = 0
      rw [hemp, Real.sSup_empty]
    have := h0 q' ⟨hq0.trans hqq'.le, hq'1⟩
    rw [← hu'def] at this
    unfold lengthWalk at this
    rw [hL, hη, add_zero, sub_self, mul_zero] at this
    exact hne this
  have hneu : (S u).Nonempty := hne'.mono fun s hs => ⟨hs.1, hs.2.trans (by linarith)⟩
  have hlast : lastTime z t u = t + lastTime z' 0 u := by
    have himage : {s | s ≤ t ∧ z s ≤ z t - u} = OrderIso.addLeft t '' S u := by
      ext s
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨s - t, ⟨by linarith, ?_⟩, by simp⟩
        rw [hz, hz, add_zero, add_sub_cancel]
        linarith
      · rintro ⟨w, ⟨h1, h2⟩, rfl⟩
        rw [hz, hz, add_zero] at h2
        simp only [OrderIso.addLeft_apply, mem_ofPred_eq]
        exact ⟨by linarith, by linarith⟩
    unfold lastTime
    rw [himage]
    exact ((OrderIso.addLeft t).map_csSup' hneu ⟨0, fun s hs => hs.1⟩).symm
  rw [hu, ← hudef, hrq, hrun, h0 q ⟨hq0, hq1⟩, ← hudef]
  unfold lengthWalk
  rw [hΦ, hlast, hη, mul_inv_cancel_left₀ ha, sub_add_cancel]

/-- **The ray at a fixed quantum time.** -/
theorem rayAt (γ : ℝ) (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (t : ℝ) : MoT.Sec21H.RayAt γ P h ξ t := by
  obtain ⟨h', ξ', a, hC', -, M⟩ := MoT.Pf.S19_AtTime.exists_moved hγ hC t
  filter_upwards [M, rayAt_zero γ hγ P h' ξ' hC', MoT.Pf.S19_AtTime.walk_fixed hγ hC hC' M 0,
    MoT.Pf.S19_AtTime.wallLen_fixed hγ hC hC' M 0, MoT.Pf.S19_AtTime.lengthPair_moved hγ hC hC' M,
    (MoT.Pf.S18_N4.atTime_all γ hγ P h' ξ' hC').1 0] with x m ray w len pair good
  intro η i A r hr
  obtain ⟨e, H, -, hlen⟩ := len i
  have hw := w i
  rw [add_zero] at hw hlen
  have ha : ((a x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 m.pos.ne'
  refine ray_transfer (η := η.η) (η' := (quantumCurve γ (h' x) (ξ' x)).η)
    (z := fun s => coord i (lengthPair γ (h x) η s))
    (z' := fun s => coord i (lengthPair γ (h' x) (quantumCurve γ (h' x) (ξ' x)) s))
    (c := coord i (lengthPair γ (h x) η t)) ha (fun s => ?_) (fun s => ?_)
    (fun v => MoT.Pf.S19_AtTime.moveMap_pt m.pos (η.η t) v) e H.zero H.one (fun u => ?_) hlen
    (ray i) (good i).1.2.1.2.2.2.1 (good i).1.1.2.1 (MoT.Pf.S18_N4.continuous_run _) r hr
  · rw [← m.point s, add_sub_cancel_right, inv_mul_cancel_left₀ ha]
  · show coord i (lengthPair γ (h' x) (quantumCurve γ (h' x) (ξ' x)) s) =
      coord i (lengthPair γ (h x) η (t + s)) - coord i (lengthPair γ (h x) η t)
    rw [pair s]
    cases i <;> rfl
  · show (walk (γ ^ 2) η t i).run (e u) = _
    rw [hw]
    exact H.run u

end MoT.Pf.S21_H2ray
