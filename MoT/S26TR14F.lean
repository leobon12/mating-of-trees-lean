import IGBlueprint.Lib.N11_4LineValues
import IGBlueprint.Lib.N11_4StageChart
import IGBlueprint.Lib.N72_7FinKsiFil
import IGBlueprint.Lib.N76_1FinRefl
import IGBlueprint.Lib.N79_1RingUnique
import IGBlueprint.Lib.N9_3_OneLaunch
import LQGMetric.Papers.CONF.S3D112M2
import LQGMetric.Papers.CONF.S3D127A1
import MoT.S25FL10A
import MoT.S25FL11A

/-!
# 26.Tr14, part F: the visits of a boundary point by the chord, and the order of two visits (deterministic)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real

namespace MoT.S26TR14

open MoT.Sfc MoT.Lev MoT.Sec25Comp

/-- **The chord is at the point `β τ` once.** `θ` is the outward clock of the chord on the set `A` of ancestor-free times (25.Fl10). -/
theorem chord_once {Γ : Curve} {β : ℝ → Sph} {A : Set ℝ≥0} (hA : IsClosed A) {o e : ℝ≥0} (ho : o ∈ A) (he : e ∈ A) (hoe : o ≤ e) {θ : ℝ → ℝ}
    (hc : ContinuousOn θ (Icc o e)) (h1 : θ o = 1) (h0 : θ e = 0) (hr : ∀ u ∈ A, o ≤ u → u ≤ e → β u = Γ.run (θ u))
    (hg : ∀ u v : ℝ≥0, o ≤ u → u < v → v ≤ e → (θ u = θ v ↔ ∃ c d, IsGap A c d ∧ c ≤ u ∧ v ≤ d)) {τ : ℝ≥0}
    (huniq : ∀ u ∈ A, o ≤ u → u ≤ e → β u = β τ → u = τ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hy : Γ.run s = β τ) : s = θ τ := by
  obtain ⟨u, hu, rfl⟩ : s ∈ θ '' Icc (o : ℝ) e := by
    have := intermediate_value_Icc' (NNReal.coe_le_coe.2 hoe) hc
    rw [h1, h0] at this
    exact this hs
  lift u to ℝ≥0 using o.2.trans hu.1
  have hou : o ≤ u := NNReal.coe_le_coe.1 hu.1
  have hue : u ≤ e := NNReal.coe_le_coe.1 hu.2
  by_cases huA : u ∈ A
  · rw [huniq u huA hou hue ((hr u huA hou hue).trans hy)]
  · have hue' : u < e := lt_of_le_of_ne hue fun h => huA (h ▸ he)
    obtain ⟨v₀, hv₀, hsub⟩ := exists_Ico_subset_of_mem_nhds (hA.isOpen_compl.mem_nhds huA) ⟨e, hue'⟩
    obtain ⟨v, hv1, hv2⟩ := exists_between (lt_min hv₀ hue')
    have hve : v ≤ e := hv2.le.trans (min_le_right _ _)
    obtain ⟨c, d, hcd, hcu, hvd⟩ := S25FL10.exists_gap hA ho he hou hv1 hve fun w hw =>
      hsub ⟨hw.1.le, hw.2.trans (hv2.trans_le (min_le_left _ _))⟩
    have hcu' : c < u := lt_of_le_of_ne hcu fun h => huA (h ▸ hcd.left)
    have hoc : o ≤ c := by
      by_contra h
      exact hcd.empty o ⟨not_le.1 h, lt_of_le_of_lt hou (hv1.trans_le hvd)⟩ ho
    have e1 : θ c = θ u := (hg c u hoc hcu' hue).2 ⟨c, d, hcd, le_rfl, hv1.le.trans hvd⟩
    rw [← huniq c hcd.left hoc (hcu.trans hue) ((hr c hcd.left hoc (hcu.trans hue)).trans (e1 ▸ hy)), e1]

/-- The same for the chord until the birth of a component with the point on its boundary. -/
theorem part_once {Γ : Curve} {V : Region} {t : ℝ} (ht : Γ.born V t) {y : Sph} (hy : y ∈ frontier V) {s₀ : ℝ}
    (hu : ∀ s ∈ Icc (0 : ℝ) 1, Γ.run s = y → s = s₀) :
    s₀ / t ∈ (Γ.part 0 t).times y ∧ ∀ s ∈ (Γ.part 0 t).times y, s = s₀ / t := by
  have hI : t ∈ unitInterval := Ioo_subset_Icc_self ht.1
  have key : ∀ s ∈ (Γ.part 0 t).times y, s = s₀ / t := by
    rintro s ⟨h1, h2⟩
    rw [N17_1Fin.part_run Γ hI h1] at h2
    rw [eq_div_iff ht.1.1.ne', mul_comm]
    exact hu _ ⟨mul_nonneg hI.1 h1.1, (mul_le_of_le_one_right hI.1 h1.2).trans hI.2⟩ h2
  obtain ⟨s, h1, h2⟩ := ht.2.2.2.2.1 hy
  exact ⟨key s ⟨h1, h2⟩ ▸ ⟨h1, h2⟩, key⟩

/-- **The order of two single visits.** -/
theorem part_order {Γ : Curve} {V : Region} {t : ℝ} (ht : Γ.born V t) {y y' : Sph} (hy : y ∈ frontier V) (hy' : y' ∈ frontier V) {s₀ s₁ : ℝ}
    (hu : ∀ s ∈ Icc (0 : ℝ) 1, Γ.run s = y → s = s₀) (hu' : ∀ s ∈ Icc (0 : ℝ) 1, Γ.run s = y' → s = s₁) (hle : s₀ ≤ s₁) :
    (∃! s, s ∈ (Γ.part 0 t).times y) ∧ (∃! s, s ∈ (Γ.part 0 t).times y') ∧ (Γ.part 0 t).precedes y y' := by
  obtain ⟨h1, h2⟩ := part_once ht hy hu
  obtain ⟨h1', h2'⟩ := part_once ht hy' hu'
  have e1 : ∃! s, s ∈ (Γ.part 0 t).times y := ⟨_, h1, h2⟩
  have e2 : ∃! s, s ∈ (Γ.part 0 t).times y' := ⟨_, h1', h2'⟩
  refine ⟨e1, e2, ⟨_, h1.1, h1.2⟩, ⟨_, h1'.1, h1'.2⟩, ?_⟩
  rw [S25FL11.firstTime_unique e1 h1, S25FL11.firstTime_unique e2 h1']
  exact (div_le_div_iff_of_pos_right ht.1.1).2 hle

/-- **The side from two points.** If the chord goes round `V` as the side `s` says, and visits two points once in the order of the side `j`, then `s = j`. -/
theorem turns_of_two {Γ : Curve} {φ : SphereMap} {s j : Side} (h : s.select (GoesCw Γ φ) (GoesCcw Γ φ)) {X X' : ℝ}
    (hne : φ (realPt X) ≠ φ (realPt X')) (h1 : ∃! t, t ∈ Γ.times (φ (realPt X))) (h2 : ∃! t, t ∈ Γ.times (φ (realPt X')))
    (hp : Γ.precedes (φ (realPt X)) (φ (realPt X'))) (hj : j.select (X' ≤ X) (X ≤ X')) : Turns j Γ φ := by
  have hX : X ≠ X' := fun e => hne (by rw [e])
  -- the opposite order is impossible
  have hno : ¬ Γ.precedes (φ (realPt X')) (φ (realPt X)) := fun hq => by
    obtain ⟨t, ht, ht'⟩ := h1
    obtain ⟨u, hu, hu'⟩ := h2
    have e := le_antisymm hp.2.2 hq.2.2
    rw [S25FL11.firstTime_unique ⟨t, ht, ht'⟩ ht, S25FL11.firstTime_unique ⟨u, hu, hu'⟩ hu] at e
    exact hne (by rw [← ht.2, ← hu.2, e])
  cases j
  · have hlt : X' < X := lt_of_le_of_ne hj hX.symm
    refine ⟨⟨X', X, hlt, h2, h1⟩, ?_⟩
    cases s
    · exact h
    · exact absurd (h X' X hlt h2 h1) hno
  · have hlt : X < X' := lt_of_le_of_ne hj hX
    refine ⟨⟨X, X', hlt, h1, h2⟩, ?_⟩
    cases s
    · exact absurd (h X X' hlt h1 h2) hno
    · exact h

end MoT.S26TR14
