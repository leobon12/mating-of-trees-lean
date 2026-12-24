import MoT.Sk26Exp
import MoT.S26TR2

/-!
# 26.TrH, part A: tools for one curve

* `late_curve`, `late_links`: the curve of a bead which begins at the time `s` is a curve of the closed disk on `[0,ζ]`, and keeps the bound (F).
* `curve_zero`, `curve_const`, `curve_null`: the root, the constant ends, and the null set of boundary times of a timed disk.
* `mark_apply`, `exp_apply`: the paths `e` and `e_n`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint Metric
open scoped NNReal ENNReal Real Classical

namespace MoT.S26TRH

open MoT.Sfc MoT.Lev MoT.Sk26

/-! ## A curve which begins later -/

/-- A curve on `[0,L]`, constant before and after, run from the time `s` on. -/
theorem late_curve {L ζ s t : ℝ} {f : ℝ → ℂ} (H : DiskCurve L 0 L f) (h0 : ∀ u ≤ 0, f u = f 0) (h1 : ∀ u, L ≤ u → f u = f L) (hs : 0 ≤ s)
    (ht : t = s + L) (hle : t ≤ ζ) : DiskCurve ζ s t fun u => f (u - s) := by
  subst ht
  have hL : 0 < L := H.lt
  have hc : Continuous f := by
    have h2 : Continuous fun u => f (max 0 (min L u)) :=
      H.cont.comp_continuous (by fun_prop) fun u => ⟨le_max_left _ _, max_le hL.le (min_le_left _ _)⟩
    refine h2.congr fun u => ?_
    rcases le_total u 0 with h | h
    · rw [min_eq_right (h.trans hL.le), max_eq_left h, h0 u h]
    · rcases le_total u L with h' | h'
      · rw [min_eq_right h', max_eq_right h]
      · rw [min_eq_left h', max_eq_right hL.le, h1 u h']
  have e : ∀ u, u ∈ Icc s (s + L) ↔ u - s ∈ Icc 0 L := fun u => by
    simp only [mem_Icc]; constructor <;> rintro ⟨h2, h3⟩ <;> constructor <;> linarith
  refine ⟨hs, by linarith, hle, (hc.comp (by fun_prop)).continuousOn, ?_, fun u hu => ?_, fun u hu => ?_, ?_, ?_, ?_, ?_⟩
  · rw [← H.onto]
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩; exact ⟨u - s, (e u).1 hu, rfl⟩
    · rintro ⟨u, hu, rfl⟩; exact ⟨u + s, (e _).2 (by simpa using hu), by simp⟩
  · rw [h0 _ (by linarith [hu.2]), sub_self]
  · rw [h1 _ (by linarith [hu.1]), add_sub_cancel_left]
  · rw [sub_self]; exact H.first
  · rw [add_sub_cancel_left]; exact H.last
  · have h2 := (measurePreserving_sub_right volume s).quasiMeasurePreserving.ae H.once
    filter_upwards [h2] with u hu hu' v hv hvu
    have := hu ((e u).1 hu') (v - s) ((e v).1 hv) hvu
    linarith
  · intro u hu
    have h2 := H.dense ((e u).1 hu)
    rw [Metric.mem_closure_iff] at h2 ⊢
    intro ε hε
    obtain ⟨v, hv, hd⟩ := h2 ε hε
    refine ⟨v + s, ⟨(e _).2 (by simpa using hv.1), by simpa using hv.2⟩, ?_⟩
    rw [Real.dist_eq] at hd ⊢
    rwa [show u - (v + s) = u - s - v by ring]

/-- The bound (F) for the curve which begins later, for a path which differs by a constant. -/
theorem late_links {M : ℕ} {L s t : ℝ} {f : ℝ → ℂ} {e e' : ℝ → ℝ × ℝ} (H : FibreBound M e 0 L f) (ht : t = s + L) (k : ℝ × ℝ)
    (he : ∀ v ∈ Icc s t, e' v = e (v - s) + k) : FibreBound M e' s t fun u => f (u - s) := by
  subst ht
  have E : ∀ u, u ∈ Icc s (s + L) ↔ u - s ∈ Icc 0 L := fun u => by
    simp only [mem_Icc]; constructor <;> rintro ⟨h2, h3⟩ <;> constructor <;> linarith
  have hk : ∀ c (p : ℝ × ℝ), coord c (p + k) = coord c p + coord c k := fun c p => by cases c <;> rfl
  intro u hu v hv huv hn
  obtain ⟨m, hm, p, p0, p1, pI, pl⟩ := H _ ((E u).1 hu) _ ((E v).1 hv) huv hn
  have hI : ∀ i ≤ m, p i + s ∈ Icc s (s + L) := fun i hi => (E _).2 (by simpa using pI i hi)
  refine ⟨m, hm, fun i => p i + s, by simp [p0], by simp [p1], hI, fun i hi => ?_⟩
  obtain ⟨c, h1, h2⟩ := pl i hi
  have a1 := hI i hi.le
  have a2 := hI (i + 1) hi
  refine ⟨c, ?_, fun r hr => ?_⟩
  · dsimp only at h1 ⊢
    rw [he _ a1, he _ a2, hk, hk]
    simpa using h1
  · dsimp only at h2 hr ⊢
    have hr' : r ∈ Icc s (s + L) := ordConnected_Icc.uIcc_subset a1 a2 hr
    rw [he _ a1, he _ hr', hk, hk, add_sub_cancel_right]
    refine add_le_add_left (h2 (r - s) ?_) _
    rw [mem_uIcc] at hr ⊢
    rcases hr with h | h
    · left; constructor <;> linarith [h.1, h.2]
    · right; constructor <;> linarith [h.1, h.2]

/-! ## Timed disks -/

section Disk

variable {γ : ℝ} {h : PlaneField} {η : Contour} {a b : ℝ} {q : TDisk}

theorem cayley_pole : cayley pole = 1 := rfl

theorem curve_zero (H : IsTimedDisk γ h η a b q) (u : ℝ) (hu : u ≤ 0) : q.curve u = 1 := by
  rw [TDisk.curve, Real.toNNReal_of_nonpos hu, H.start, cayley_pole]

theorem curve_const (H : IsTimedDisk γ h η a b q) (u : ℝ) (hu : b - a ≤ u) : q.curve u = q.curve (b - a) := by
  have h0 : 0 < b - a := sub_pos.2 H.lt
  rw [TDisk.curve, TDisk.curve, H.stop _ (by rwa [Real.coe_toNNReal _ (h0.le.trans hu)])]

theorem curve_null (H : IsTimedDisk γ h η a b q) : volume {t ∈ Icc 0 (b - a) | ‖q.curve t‖ = 1} = 0 := by
  have h1 := H.bdry
  rw [leb] at h1
  have h2 := le_antisymm ((Measure.le_map_apply measurable_real_toNNReal.aemeasurable _).trans h1.le) zero_le
  have h3 := le_antisymm ((Measure.le_restrict_apply _ _).trans h2.le) zero_le
  refine measure_mono_null (t := Real.toNNReal ⁻¹' {u : ℝ≥0 | (u : ℝ) ≤ b - a ∧ q.2 u ∉ half} ∩ Ici 0) (fun t ht => ⟨⟨?_, fun hm => ?_⟩, ht.1.1⟩) h3
  · rw [Real.coe_toNNReal _ ht.1.1]; exact ht.1.2
  · have := mem_ball_zero_iff.1 (S26TR2.cayley_mem_ball hm)
    exact this.ne ht.2

end Disk

/-! ## The paths -/

theorem coord_sub (j : Side) (p q : ℝ × ℝ) : coord j (p - q) = coord j p - coord j q := by cases j <;> rfl

theorem mark_apply {ℓ : ℝ≥0 → ℝ≥0} {z : ℝ≥0 → ℝ × ℝ} (hz : Continuous z) (v : ℝ≥0) {u : ℝ≥0} (hu : u ≤ invR ℓ v - invL ℓ v) :
    (gapMark ℓ z v).1 u = z (invL ℓ v + u) - z (invL ℓ v) := by
  have hc : Continuous (piece z (invL ℓ v) (invR ℓ v)) := by unfold piece; fun_prop
  show toC (piece z (invL ℓ v) (invR ℓ v)) u = _
  rw [toC, dite_eq_left hc]
  show piece z _ _ u = _
  rw [piece, min_eq_left hu]

theorem continuous_exp {Ω : Type} {Z : ℝ≥0 → Ω → ℝ × ℝ} {q : Exper Ω} (hz : Continuous (path Z q.1.1)) (R : ℝ≥0) : Continuous (expPath Z R q) := by
  have h1 : Continuous fun u : ℝ≥0 => path Z q.1.1 (q.1.2 - R ^ 2 * u) := hz.comp (by fun_prop)
  exact (continuous_swap.comp (h1.sub continuous_const)).const_smul (R : ℝ)⁻¹

end MoT.S26TRH
