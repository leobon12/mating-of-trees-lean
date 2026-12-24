import IGBlueprint.Lib.N11_4StageChart
import MoT.Sec23Records
import MoT.Sec25Comp

/-!
# 25.Fl4, the deterministic part

Text 39-transfer 94-109, 41-unforest 123-143. One bead, one chart, one component `V` of the chord.

* `mem_block`: (a), the curve is in `V` only in the open filling interval.
* `retained`: (c). `Curve.born` says that the boundary of `V` is traced by the chord up to the birth. At the first time `s` of a flat of the clock
  `T` the filling is at the point `T s` of the chord. So a boundary point is visited at such a first time, inwards before the block, and
  the first time of a flat is in no open block.
* `plane_open`, `plane_visits`, `plane_front`: (d), read in the plane by the chart `F`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal

namespace MoT.S25FL4

open MoT.Sec25Comp

/-! ## The timed path -/

/-- **(a)** The visits of an open set with one block are in the open filling interval. -/
theorem mem_block {β : ℝ → Sph} {V : Region} (hc : Continuous β) (hV : IsOpen V) (hB : IsBlock β V) {u : ℝ} (hu : β u ∈ V) :
    u ∈ Ioo (fillStart β V) (fillEnd β V) := by
  have h1 : β ⁻¹' V ⊆ interior (Icc (fillStart β V) (fillEnd β V)) :=
    interior_maximal (hB.dense ▸ subset_closure) (hV.preimage hc)
  rw [interior_Icc] at h1
  exact h1 hu

/-- Every value of an erasure clock has a first time, and this time is not inside a flat. -/
theorem first_time {T : ℝ → ℝ} (hT : erasureClock T) {x : ℝ} (hx : x ∈ unitInterval) :
    ∃ s ∈ unitInterval, T s = x ∧ (∀ r ∈ unitInterval, T r = x → s ≤ r) ∧ ¬ flatInterior T s := by
  obtain ⟨hc, hm, hs⟩ := hT
  have hK : IsCompact (unitInterval ∩ T ⁻¹' {x}) :=
    isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  have hne : (unitInterval ∩ T ⁻¹' {x}).Nonempty := by
    obtain ⟨s, h1, h2⟩ := hs.symm ▸ hx
    exact ⟨s, h1, h2⟩
  obtain ⟨s, ⟨h1, h2⟩, h3⟩ := hK.exists_isLeast hne
  refine ⟨s, h1, h2, fun r hr e => h3 ⟨hr, e⟩, ?_⟩
  rintro ⟨r, hr, v, hv, hrs, hsv, e⟩
  have h4 : T r = x := le_antisymm (h2 ▸ hm hr h1 hrs.le) (by rw [e, ← show T s = x from h2]; exact hm h1 hv hsv.le)
  exact (h3 ⟨hr, h4⟩).not_gt hrs

/-- **(c)** Every boundary point of a component is visited after its block, at a time in no open block. -/
theorem retained {Γ A : Curve} {β : ℝ → Sph} {o e : ℝ} (hoe : o < e) (hc : Continuous β) (h0 : ∀ u ≤ o, β u = pole)
    (h1 : ∀ u, e ≤ u → β u = pt 0) (hA : A = Curve.ofFun fun s => β (e - s * (e - o))) {T : ℝ → ℝ} (hT : A.collapse half pole Γ T)
    (hb : ∀ V ∈ Γ.faces, ∃ t, Γ.born V t ∧ ∀ s ∈ unitInterval, T s = t ↔ s ∈ Icc (A.firstIn V) (A.lastIn V))
    (hB : ∀ V ∈ Γ.faces, IsBlock β V) {V : Region} (hV : V ∈ Γ.faces) {y : Sph} (hy : y ∈ frontier V) :
    ∃ u ∈ Icc (fillEnd β V) e, β u = y ∧ ∀ W ∈ Γ.faces, u ∉ Ioo (fillStart β W) (fillEnd β W) := by
  have hd : 0 < e - o := sub_pos.2 hoe
  -- a component lies in the open half-plane, so its visits are in `(o, e)`
  have hsub : ∀ W ∈ Γ.faces, W ⊆ half \ Γ.trace := by
    rintro _ ⟨x, -, rfl⟩; exact connectedComponentIn_subset _ _
  have hin : ∀ W ∈ Γ.faces, ∀ v, β v ∈ W → v ∈ Icc o e := fun W hW v hv => by
    refine ⟨not_lt.1 fun h => ?_, not_lt.1 fun h => ?_⟩
    · rw [h0 v h.le] at hv
      exact N17_2Comp.pole_not_mem_half (hsub W hW hv).1
    · rw [h1 v h.le] at hv
      obtain ⟨z, hz, e'⟩ := (hsub W hW hv).1
      have : z = 0 := OnePoint.coe_injective e'
      rw [this] at hz
      exact absurd (show (0 : ℝ) < (0 : ℂ).im from hz) (by simp)
  -- the clock of the curve `A`
  obtain ⟨φ, φm, φI, φs, -, φr⟩ := N59_2Fin.exists_clock (F := fun s => β (e - s * (e - o)))
    (hc.comp (by fun_prop)).continuousOn
  rw [← hA] at φr
  -- outward time to inward time
  have hback : ∀ v ∈ Icc o e, ∃ s ∈ unitInterval, v = e - s * (e - o) := fun v hv =>
    ⟨(e - v) / (e - o), ⟨div_nonneg (by linarith [hv.2]) hd.le, (div_le_one hd).2 (by linarith [hv.1])⟩, by
      rw [div_mul_cancel₀ _ hd.ne']; ring⟩
  -- visits of a component are in its flat
  have hvis : ∀ W ∈ Γ.faces, ∀ s ∈ unitInterval, β (e - s * (e - o)) ∈ W → A.run (φ s) ∈ W ∧ φ s ∈ Icc (A.firstIn W) (A.lastIn W) := by
    intro W _ s hs h
    have h2 : A.run (φ s) ∈ W := by rw [φr s hs]; exact h
    have h3 : φ s ∈ A.inRegion W := ⟨φI hs, h2⟩
    exact ⟨h2, csInf_le (bddBelow_Icc.mono fun _ h => h.1) h3, le_csSup (bddAbove_Icc.mono fun _ h => h.1) h3⟩
  obtain ⟨t, ht, hflat⟩ := hb V hV
  -- the chord is at `y` at a time `x ≤ t`
  have hy' := ht.2.2.2.2.1 hy
  rw [N49_3Fin.trace_part Γ ⟨ht.1.1.le, ht.1.2.le⟩] at hy'
  obtain ⟨x, hx, rfl⟩ := hy'
  have hxI : x ∈ unitInterval := ⟨hx.1, hx.2.trans ht.1.2.le⟩
  obtain ⟨s, hs, hsx, hmin, hnf⟩ := first_time hT.1 hxI
  have hrun : A.run s = Γ.run x := by rw [(hT.2.2.2 s hs).2.1 hnf, hsx]
  obtain ⟨r, hr, hrs⟩ := φs hs
  have hβ : β (e - r * (e - o)) = Γ.run x := by rw [← hrun, ← hrs]; exact (φr r hr).symm
  have hyV : Γ.run x ∉ V := by
    have := hy; rw [(N49_3Fin.face_open hV).frontier_eq] at this; exact this.2
  refine ⟨e - r * (e - o), ⟨?_, by nlinarith [hr.1]⟩, hβ, fun W hW hu => ?_⟩
  · refine csSup_le (hB V hV).nonempty fun v hv => ?_
    obtain ⟨q, hq, rfl⟩ := hback v (hin V hV v hv)
    have h2 := hvis V hV q hq hv
    -- the block begins, inwards, not before `s`
    have h3 : s ≤ φ q := by
      have h4 : T (φ q) = t := (hflat _ (φI hq)).2 h2.2
      by_contra h5
      push Not at h5
      have h6 : T (φ q) ≤ T s := hT.1.2.1 (φI hq) hs h5.le
      have h7 : x = t := le_antisymm hx.2 (by rw [← h4, ← hsx]; exact h6)
      exact h5.not_ge (hmin _ (φI hq) (h4.trans h7.symm))
    have h4 : r ≤ q := by
      by_contra h5
      push Not at h5
      have h6 : φ q = s := le_antisymm (hrs ▸ φm hq hr h5.le) h3
      exact hyV (by rw [← hrun, ← h6]; exact h2.1)
    nlinarith
  · obtain ⟨t', -, hfl⟩ := hb W hW
    obtain ⟨v₁, hv₁, h2⟩ := exists_lt_of_csInf_lt (hB W hW).nonempty hu.1
    obtain ⟨v₂, hv₂, h3⟩ := exists_lt_of_lt_csSup (hB W hW).nonempty hu.2
    obtain ⟨q₁, hq₁, rfl⟩ := hback v₁ (hin W hW v₁ hv₁)
    obtain ⟨q₂, hq₂, rfl⟩ := hback v₂ (hin W hW v₂ hv₂)
    have k₁ := hvis W hW q₁ hq₁ hv₁
    have k₂ := hvis W hW q₂ hq₂ hv₂
    have l₁ : s ≤ φ q₁ := hrs ▸ φm hr hq₁ (by nlinarith)
    have l₂ : φ q₂ ≤ s := hrs ▸ φm hq₂ hr (by nlinarith)
    have h4 : T s = t' := (hfl s hs).2 ⟨k₂.2.1.trans l₂, l₁.trans k₁.2.2⟩
    have h5 : T (φ q₂) = t' := (hfl _ (φI hq₂)).2 k₂.2
    have h6 : φ q₂ = s := le_antisymm l₂ (hmin _ (φI hq₂) (h5.trans (h4.symm.trans hsx)))
    have h7 : Γ.run x ∈ W := by rw [← hrun, ← h6]; exact k₂.1
    exact (hsub W hW h7).2 ⟨x, hxI, rfl⟩

/-! ## The plane -/

/-- The chart is injective on an open part of the half-plane, and its image is open. -/
theorem plane_open {F : SphereMap} {D V : Region} (hF : Extended F half D) (hD : pole ∉ D) (hV : V ⊆ half) (ho : IsOpen V) :
    InjOn F V ∧ IsOpen (F '' V) := by
  have hi := hF.1.2.2.1.injOn
  have hf : ∀ x ∈ half, F x ≠ pole := fun x hx h => hD (h ▸ hF.1.2.2.1.mapsTo hx)
  exact ⟨hi.mono hV, N11_4.isOpen_image_sub_half hi hf (fun z hz => hF.1.2.2.2.2 z ⟨z, hz, rfl⟩ (hf _ ⟨z, hz, rfl⟩)) hV ho⟩

/-- **(d), visits.** The curve is in the image of a component only inside its filling interval. -/
theorem plane_visits {F : SphereMap} {D V : Region} (hF : Extended F half D) (hV : V ⊆ half) {β : ℝ → Sph} {u : ℝ}
    (hu : β u ∈ closure half) (h : F (β u) ∈ F '' V) : β u ∈ V := by
  obtain ⟨v, hv, e⟩ := h
  have h1 : β u ∈ half := by
    by_contra h2
    exact N77_3Fin.Sup.ext_out hF hu h2 (e ▸ hF.1.2.2.1.mapsTo (hV hv))
  rwa [← hF.1.2.2.1.injOn (hV hv) h1 e]

/-- **(d), boundary.** A boundary point of the image is the image of a boundary point. -/
theorem plane_front {F : SphereMap} {D V : Region} (hF : Extended F half D) (hV : V ⊆ half) (ho : IsOpen V) (ho' : IsOpen (F '' V))
    {y : Sph} (hy : y ∈ frontier (F '' V)) : ∃ x ∈ frontier V, F x = y := by
  rw [ho'.frontier_eq] at hy
  have hK : IsCompact (F '' closure V) := isClosed_closure.isCompact.image_of_continuousOn (hF.2.mono (closure_mono hV))
  obtain ⟨x, hx, rfl⟩ := closure_minimal (image_mono subset_closure) hK.isClosed hy.1
  refine ⟨x, ?_, rfl⟩
  rw [ho.frontier_eq]
  exact ⟨hx, fun h => hy.2 ⟨x, h, rfl⟩⟩

end MoT.S25FL4
