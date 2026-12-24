import MoT.S22G6BA
import MoT.Sk22Def
import MoT.S06P9A

/-!
# 22.G6b, part B: the capacity time of the chord and the quantum clock

`Timed γ h₀ a b`: `b` is the chord of the stage `a` in the clock of the quantum area of `h₀`. The hull at the capacity time `s` is then the set visited by
`b` up to a time `u`, which is its area, and `s` is the `chordTime` of `u`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal
open QuantumZipper (fwdHull swallowTime)
open IGBlueprint.Lib.N16_1Fin (Nice)
open IGBlueprint.Lib.N33_1FinHo (Full gm gm_zero clocked clock_zero)

namespace MoT.S22G6B

/-- The chord of `a` in the clock of the area of `h₀`: `b` on `[0, ∞)`. -/
structure Timed (γ : ℝ) (h₀ : HField) (a : Stage) (b : ℝ → Sph) : Prop where
  cont : ContinuousOn b (Ici 0)
  off : ∀ u, 0 ≤ u → b u ≠ pole
  zero : b 0 = pt 0
  start : a.path.run 0 = pt 0
  area : qArea γ h₀ = (volume.restrict (Ici 0)).map fun u => value (b u)
  time : ∃ τ : ℝ → ℝ, StrictMonoOn τ (Ioo 0 1) ∧ τ '' Ioo 0 1 = Ioi 0 ∧ ∀ s ∈ Ioo (0 : ℝ) 1, a.path.run s = b (τ s)
  once : ∀ᵐ v, 0 ≤ v → ∀ w, 0 ≤ w → b w = b v → w = v

variable {γ : ℝ} {h₀ : HField} {a : Stage} {b : ℝ → Sph}

theorem image_time {τ : ℝ → ℝ} (h1 : StrictMonoOn τ (Ioo 0 1)) (h2 : τ '' Ioo 0 1 = Ioi 0) {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    τ '' Ioc 0 ρ = Ioc 0 (τ ρ) := by
  ext v
  constructor
  · rintro ⟨r, hr, rfl⟩
    have hr' : r ∈ Ioo (0 : ℝ) 1 := ⟨hr.1, hr.2.trans_lt hρ.2⟩
    exact ⟨h2.subset ⟨r, hr', rfl⟩, (h1.le_iff_le hr' hρ).2 hr.2⟩
  · rintro ⟨h3, h4⟩
    obtain ⟨r, hr, rfl⟩ := h2.superset h3
    exact ⟨r, ⟨hr.1, (h1.le_iff_le hr hρ).1 h4⟩, rfl⟩

theorem image_cons {X : Type} (f : ℝ → X) {t : ℝ} (ht : 0 ≤ t) : f '' Icc 0 t = insert (f 0) (f '' Ioc 0 t) := by
  rw [← Ioc_insert_left ht, image_insert_eq]

namespace Timed

variable (H : Timed γ h₀ a b)
include H

theorem run_time {τ : ℝ → ℝ} (h1 : StrictMonoOn τ (Ioo 0 1)) (h2 : τ '' Ioo 0 1 = Ioi 0) (h3 : ∀ s ∈ Ioo (0 : ℝ) 1, a.path.run s = b (τ s))
    {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) : a.path.run '' Icc 0 ρ = b '' Icc 0 (τ ρ) := by
  have h4 : 0 < τ ρ := h2.subset ⟨ρ, hρ, rfl⟩
  rw [image_cons _ hρ.1.le, image_cons _ h4.le, H.start, H.zero, ← image_time h1 h2 hρ, image_image]
  congr 1
  exact image_congr fun s hs => h3 s ⟨hs.1, hs.2.trans_lt hρ.2⟩

theorem image_zero : a.path.run '' Icc 0 0 = b '' Icc 0 0 := by
  rw [Icc_self, image_singleton, image_singleton, H.start, H.zero]

/-- The set visited by `b` up to `u` is the set visited up to some capacity time. -/
theorem to_cap (h : Nice a) {u : ℝ} (hu : 0 ≤ u) : ∃ s : ℝ≥0, b '' Icc 0 u = pt '' (gm a '' Icc 0 (s : ℝ)) := by
  obtain ⟨τ, h1, h2, h3⟩ := H.time
  have key : ∃ ρ ∈ Ico (0 : ℝ) 1, a.path.run '' Icc 0 ρ = b '' Icc 0 u := by
    rcases hu.eq_or_lt with rfl | h0
    · exact ⟨0, ⟨le_rfl, one_pos⟩, H.image_zero⟩
    · obtain ⟨ρ, hρ, rfl⟩ := h2.superset h0
      exact ⟨ρ, ⟨hρ.1.le, hρ.2⟩, H.run_time h1 h2 h3 hρ⟩
  obtain ⟨ρ, hρ, e⟩ := key
  obtain ⟨T, hT, e'⟩ := N33_1FinHo.past h hρ
  exact ⟨⟨T, hT⟩, e.symm.trans e'⟩

/-- And conversely. -/
theorem of_cap (h : Nice a) (s : ℝ≥0) : ∃ u : ℝ, 0 ≤ u ∧ b '' Icc 0 u = pt '' (gm a '' Icc 0 (s : ℝ)) := by
  obtain ⟨τ, h1, h2, h3⟩ := H.time
  obtain ⟨φ, hφ⟩ := clocked h
  have hs0 : (0 : ℝ) ≤ (s : ℝ) := s.coe_nonneg
  have hs := N36_2Fin.usr_mem hs0
  have h0 : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have hI : a.path.run '' Icc 0 (φ (N36_2Fin.usr s)) = pt '' (gm a '' Icc 0 (s : ℝ)) := by
    have g1 := hφ.image h0 hs.1 hs.1.1
    have g2 := hφ.image' h0 hs.1
    rw [clock_zero hφ] at g1 g2
    rw [g1.antisymm g2, N33_1FinHo.from_image le_rfl hs.1.1 hs.2, zero_div, N36_2Fin.usr_inv hs0]
  have hφ1 : φ (N36_2Fin.usr s) < 1 := by
    refine lt_of_le_of_ne (hφ.maps hs.1).2 fun e => ?_
    have g1 : a.path.run 1 ∈ a.path.run '' Icc 0 (φ (N36_2Fin.usr s)) := ⟨1, ⟨zero_le_one, e.ge⟩, rfl⟩
    rw [hI, ← N33_1FinHo.clock_one hφ, hφ.run 1 ⟨zero_le_one, le_rfl⟩, N33_1FinHo.from_one h] at g1
    obtain ⟨z, -, hz⟩ := g1
    exact OnePoint.coe_ne_infty _ hz
  rcases (hφ.maps hs.1).1.eq_or_lt with e | h4
  · rw [← e, H.image_zero] at hI
    exact ⟨0, le_rfl, hI⟩
  · have hρ : φ (N36_2Fin.usr s) ∈ Ioo (0 : ℝ) 1 := ⟨h4, hφ1⟩
    exact ⟨τ (φ (N36_2Fin.usr s)), (h2.subset ⟨_, hρ, rfl⟩ : (0 : ℝ) < _).le, (H.run_time h1 h2 h3 hρ).symm.trans hI⟩

/-- **The area visited up to `u` is `u`.** -/
theorem area_visited {u : ℝ} (_hu : 0 ≤ u) : qArea γ h₀ (pt ⁻¹' (b '' Icc 0 u)) = ENNReal.ofReal u := by
  have hv : ContinuousOn (fun u => value (b u)) (Ici 0) :=
    (N10_8Fin.Wc.value_cont (K := {p | p ≠ pole}) fun h => h rfl).comp H.cont H.off
  have hm : AEMeasurable (fun u => value (b u)) (volume.restrict (Ici 0)) := hv.aemeasurable measurableSet_Ici
  have hc : IsClosed (b '' Icc 0 u) := (isCompact_Icc.image_of_continuousOn (H.cont.mono Icc_subset_Ici_self)).isClosed
  have hS : MeasurableSet (pt ⁻¹' (b '' Icc 0 u)) := (hc.preimage OnePoint.continuous_coe).measurableSet
  have hpt : ∀ v, 0 ≤ v → pt (value (b v)) = b v := fun v hv => by
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 (H.off v hv)
    rw [← hz]; rfl
  rw [H.area, Measure.map_apply_of_aemeasurable hm hS, Measure.restrict_apply₀ (hm.nullMeasurable hS)]
  rw [show ENNReal.ofReal u = volume (Icc 0 u) by rw [Real.volume_Icc, sub_zero]]
  refine measure_congr ?_
  filter_upwards [H.once] with v hv
  refine propext ⟨?_, ?_⟩
  · rintro ⟨⟨w, hw, he⟩, h0⟩
    have h0 : 0 ≤ v := h0
    rw [hpt v h0] at he
    rw [← hv h0 w hw.1 he]; exact hw
  · intro h1
    exact ⟨⟨v, h1, (hpt v h1.1).symm⟩, h1.1⟩

/-- **The hull at the time which corresponds to `u` has area `u`.** -/
theorem area_hull (h : Full a) {u : ℝ} (hu : 0 ≤ u) {s : ℝ≥0} (e : b '' Icc 0 u = pt '' (gm a '' Icc 0 (s : ℝ))) :
    qArea γ h₀ (a.toDrive.hull s) = ENNReal.ofReal u := by
  have hp : pt ⁻¹' (pt '' (gm a '' Icc 0 (s : ℝ))) = gm a '' Icc 0 (s : ℝ) := preimage_image_eq _ OnePoint.coe_injective
  rw [← H.area_visited hu, e, hp]
  refine le_antisymm (measure_mono fun z hz => (h.hull_iff s.2 hz.1).1 hz) ?_
  have h1 : gm a '' Icc 0 (s : ℝ) ⊆ a.toDrive.hull s ∪ (points hWin)ᶜ := fun z hz => by
    by_cases h2 : 0 < z.im
    · exact Or.inl ((h.hull_iff s.2 h2).2 hz)
    · exact Or.inr h2
  refine (measure_mono h1).trans ((measure_union_le _ _).trans ?_)
  rw [S06P9.qArea_compl, add_zero]

/-- **`chordTime` is this time.** -/
theorem time_eq (h : Full a) {u : ℝ} (hu : 0 ≤ u) {s : ℝ≥0} (e : b '' Icc 0 u = pt '' (gm a '' Icc 0 (s : ℝ))) :
    Sk22.chordTime γ h₀ a.toDrive u = s := by
  refine IsLeast.csInf_eq ⟨(H.area_hull h hu e).ge, fun t ht => ?_⟩
  obtain ⟨v, hv, e'⟩ := H.of_cap h.nice t
  have h1 : ENNReal.ofReal u ≤ qArea γ h₀ (a.toDrive.hull t) := ht
  rw [H.area_hull h hv e', ENNReal.ofReal_le_ofReal_iff hv] at h1
  have h2 : pt '' (gm a '' Icc 0 (s : ℝ)) ⊆ pt '' (gm a '' Icc 0 (t : ℝ)) := by
    rw [← e, ← e']; exact image_mono (Icc_subset_Icc_right h1)
  exact NNReal.coe_le_coe.1 (time_le h.nice t.2 ((image_subset_image_iff OnePoint.coe_injective).1 h2))

/-- **Swallowed is visited, in the quantum clock.** -/
theorem alive_chord (h : Full a) {u : ℝ} (hu : 0 ≤ u) {y : ℝ} (hy : y ≠ 0) :
    ((Sk22.chordTime γ h₀ a.toDrive u : ℝ≥0) : ℝ≥0∞) < swallowTime a.realDriver (y : ℂ) ↔ realPt y ∉ b '' Icc 0 u := by
  obtain ⟨s, e⟩ := H.to_cap h.nice hu
  rw [H.time_eq h hu e, alive_iff h hy, e]
  exact not_congr (OnePoint.coe_injective.mem_set_image).symm

/-- The quantum hull has the right area. -/
theorem area_quantum (h : Full a) {u : ℝ} (hu : 0 ≤ u) :
    qArea γ h₀ (Sk22.quantumHull γ h₀ a.toDrive u) = ENNReal.ofReal u := by
  obtain ⟨s, e⟩ := H.to_cap h.nice hu
  unfold Sk22.quantumHull
  rw [H.time_eq h hu e]
  exact H.area_hull h hu e

/-- Visits farther out are later. -/
theorem visited_mono (h : Full a) {i : Side} {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) {u : ℝ} (hu : 0 ≤ u)
    (hy : realPt (i.sign * y) ∈ b '' Icc 0 u) : realPt (i.sign * x) ∈ b '' Icc 0 u := by
  obtain ⟨s, e⟩ := H.to_cap h.nice hu
  rw [e] at hy ⊢
  exact (OnePoint.coe_injective.mem_set_image).2 (S22G6B.visited_mono h hx hxy s.2 ((OnePoint.coe_injective.mem_set_image).1 hy))

/-- A point with one visit of the curve has one visit in the quantum clock. -/
theorem unique {y : ℝ} (hy : y ≠ 0) (h1 : a.path.visits (realPt y) = 1) {v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w)
    (ev : b v = realPt y) (ew : b w = realPt y) : v = w := by
  obtain ⟨τ, -, t2, t3⟩ := H.time
  have key : ∀ v, 0 ≤ v → b v = realPt y → ∃ s ∈ a.path.times (realPt y), τ s = v := fun v hv ev => by
    have h0 : 0 < v := lt_of_le_of_ne hv fun e => hy (by
      rw [← e, H.zero] at ev
      exact_mod_cast (OnePoint.coe_injective ev).symm)
    obtain ⟨s, hs, rfl⟩ := t2.superset h0
    exact ⟨s, ⟨⟨hs.1.le, hs.2.le⟩, (t3 s hs).trans ev⟩, rfl⟩
  obtain ⟨s, hs, rfl⟩ := key v hv ev
  obtain ⟨t, ht, rfl⟩ := key w hw ew
  obtain ⟨z, hz⟩ := encard_eq_one.1 h1
  rw [hz] at hs ht
  rw [mem_singleton_iff.1 hs, mem_singleton_iff.1 ht]

end Timed

end MoT.S22G6B
