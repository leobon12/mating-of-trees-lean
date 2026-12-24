import MoT.S19BRAB

/-!
# S19BRA, part E: what the timed curve of one bead does

`Good` collects what is known almost surely about the curve and its half; the clauses of `HalfRead` for one bead follow.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory IGBlueprint IGBlueprint.Lib
open scoped unitInterval Real

namespace MoT.S19BRA

open MoT.Sfc MoT.SkB MoT.Pf.S19_N19_U

/-- What is used of the curve `c`, in area time, and of its half of side `e` at `a`. -/
structure Good (γ : ℝ) (h : PlaneField) (c : Contour) (a : ℝ) (e : Side) : Prop where
  proper : c.proper
  surj : Function.Surjective c.η
  facts : ContourFacts c
  once : ∀ s, c.η s = c.η a → s = a
  area : planeArea γ h = volume.map c.η
  multiple : planeArea γ h {z | (c.η ⁻¹' {z}).Nontrivial} = 0
  cutNull : planeArea γ h (MoT.Sfc.cut c a) = 0
  single : ∀ U, IsComp (openHalf c a e) U → (outward c a e).singleBlock U
  rule : ∀ (F : SphereMap) (V : Region), Extended F half V → pole ∉ V → pt (c.η a) ∉ V → ∀ B ⊆ points hWin, MeasurableSet B →
    qArea γ (chg γ hWin (localCoord F) h) B = volume {t : ℝ | c.η (a + t) ∈ localCoord F '' B}

variable {γ : ℝ} {h : PlaneField} {c : Contour} {a : ℝ} {e : Side} {V : Region} {p : Dec hWin 1} {F : SphereMap} {b : ℝ → Sph}
  {ρ : ℝ → I} {T : I → ℝ}

theorem Good.cont (G : Good γ h c a e) : Continuous c.η := G.proper.1

theorem Good.timed (G : Good γ h c a e) (L : BeadLift γ h c a e V p F b) : ∃ ρ T, Timed c a e V F (p.2 0) ρ T := by
  obtain ⟨x, y, hF⟩ := L.chart
  exact exists_timed G.proper G.surj G.facts.balls G.facts L.comp (G.single V L.comp) hF.1 L.trace L.block

theorem out_mp (e : Side) (a : ℝ) : MeasurePreserving (fun u : ℝ => a + e.sign * u) volume volume := by
  cases e with
  | left =>
    have : (fun u : ℝ => a + Side.left.sign * u) = fun u => a - u := by funext u; simp [Side.sign, sub_eq_add_neg]
    rw [this]; exact Measure.measurePreserving_sub_left volume a
  | right =>
    have : (fun u : ℝ => a + Side.right.sign * u) = fun u => a + u := by funext u; simp [Side.sign]
    rw [this]; exact measurePreserving_add_left volume a

theorem out_equiv (e : Side) (a : ℝ) : MeasurableEmbedding (fun u : ℝ => a + e.sign * u) := by
  have hs : (e.sign : ℝ) ≠ 0 := by cases e <;> simp [Side.sign]
  exact ((Homeomorph.mulLeft₀ (e.sign : ℝ) hs).trans (Homeomorph.addLeft a)).measurableEmbedding

/-- Volume in outward time. -/
theorem out_vol (e : Side) (a : ℝ) (S : Set ℝ) : volume {u : ℝ | a + e.sign * u ∈ S} = volume S :=
  (out_mp e a).measure_preimage_emb (out_equiv e a) S

theorem Good.null_out (G : Good γ h c a e) {N : Set ℂ} (hN : planeArea γ h N = 0) : volume {u : ℝ | c.η (a + e.sign * u) ∈ N} = 0 := by
  have h1 : volume (c.η ⁻¹' N) = 0 := by
    rw [G.area] at hN
    exact Measure.preimage_null_of_map_null G.cont.aemeasurable hN
  rw [← out_vol e a] at h1
  exact h1

/-! ## Times -/

section bead

variable (G : Good γ h c a e) (L : BeadLift γ h c a e V p F b) (H : Timed c a e V F (p.2 0) ρ T)
include H

theorem T_rho {u : ℝ} (hu : u ∈ beadTimes c a e V) (h1 : ρ u < 1) : T (ρ u) = u :=
  H.mono.injOn (H.inv _ h1).1 hu (H.inv _ h1).2

theorem T_zero_least : IsLeast (beadTimes c a e V) (T 0) := by
  refine ⟨(H.inv 0 zero_lt_one).1, fun u hu => ?_⟩
  by_contra hn
  have := H.mono hu (H.inv 0 zero_lt_one).1 (not_le.1 hn)
  rw [(H.inv 0 zero_lt_one).2] at this
  exact absurd (ρ u).2.1 (not_le.2 this)

theorem least_iff {u : ℝ} (hu : u ∈ beadTimes c a e V) : IsLeast (beadTimes c a e V) u ↔ ρ u = 0 := by
  have h0 := T_zero_least H
  constructor
  · intro h1; rw [h1.unique h0, (H.inv 0 zero_lt_one).2]
  · intro h1
    have := T_rho H hu (by rw [h1]; exact zero_lt_one)
    rw [← this, h1]; exact h0

theorem greatest_iff {u : ℝ} (hu : u ∈ beadTimes c a e V) : IsGreatest (beadTimes c a e V) u ↔ ρ u = 1 := by
  constructor
  · intro h1
    rcases H.shape with ⟨o, d, -, hod, hB, hd⟩ | ⟨o, -, hB, -, -⟩
    · rw [hB] at h1; rw [h1.unique (isGreatest_Icc hod.le), hd]
    · rw [hB] at h1
      have := h1.2 (show u + 1 ∈ Ici o from (show o ≤ u from h1.1).trans (by linarith))
      linarith
  · intro h1
    refine ⟨hu, fun v hv => ?_⟩
    by_contra hn
    have := H.mono hu hv (not_le.1 hn)
    rw [h1] at this
    exact absurd (ρ v).2.2 (not_le.2 this)

omit H in
theorem measurable_times : MeasurableSet (beadTimes c a e V) := isClosed_closure.measurableSet

theorem times_nonneg {u : ℝ} (hu : u ∈ beadTimes c a e V) : 0 ≤ u := by
  rcases H.shape with ⟨o, d, h0, -, hB, -⟩ | ⟨o, h0, hB, -, -⟩ <;> rw [hB] at hu
  · exact h0.trans hu.1
  · exact h0.trans hu

include L

omit H in
theorem rep_one : (p.2 0).rep 1 = pole := by rw [← run_rep]; exact L.finish
omit H in
theorem rep_zero : (p.2 0).rep 0 = pt 0 := by rw [← run_rep]; exact L.start

omit H L in
theorem out_ne_pole (u : ℝ) : outPath c a e u ≠ pole := OnePoint.coe_ne_infty _

/-- `HalfRead.untimed`. -/
theorem bead_untimed : ∃ τ : ℝ → ℝ, StrictMonoOn τ (Ioo 0 1) ∧ ContinuousOn τ (Ioo 0 1) ∧
    τ '' Ioo 0 1 = interior (beadTimes c a e V) ∧ ∀ s ∈ Ioo (0 : ℝ) 1, (p.2 0).run s = b (τ s) := by
  have hb := lift_eq L H
  have hpr : ∀ s (hs : s ∈ Ioo (0 : ℝ) 1), projIcc 0 1 zero_le_one s = (⟨s, hs.1.le, hs.2.le⟩ : I) := fun s hs =>
    projIcc_of_mem zero_le_one _
  have hlt : ∀ s (hs : s ∈ Ioo (0 : ℝ) 1), (⟨s, hs.1.le, hs.2.le⟩ : I) < 1 := fun s hs => hs.2
  have hleast := T_zero_least H
  refine ⟨fun s => T (projIcc 0 1 zero_le_one s), fun s hs t ht hst => ?_, ?_, ?_, fun s hs => ?_⟩
  · simp only [hpr s hs, hpr t ht]
    by_contra hn
    have := H.mono.monotoneOn (H.inv _ (hlt t ht)).1 (H.inv _ (hlt s hs)).1 (not_lt.1 hn)
    rw [(H.inv _ (hlt t ht)).2, (H.inv _ (hlt s hs)).2] at this
    exact absurd hst (not_lt.2 this)
  · exact H.contT.comp continuous_projIcc.continuousOn fun s hs => by
      show projIcc 0 1 zero_le_one s < 1
      rw [hpr s hs]; exact hlt s hs
  · have hin : ∀ u, u ∈ interior (beadTimes c a e V) ↔ u ∈ beadTimes c a e V ∧ ρ u ≠ 0 ∧ ρ u ≠ 1 := by
      intro u
      have h1 : u ∈ interior (beadTimes c a e V) → u ∈ beadTimes c a e V := fun h => interior_subset h
      rcases H.shape with ⟨o, d, -, hod, hB, hd⟩ | ⟨o, -, hB, h1', -⟩
      · constructor
        · intro hu
          refine ⟨h1 hu, fun h0 => ?_, fun h0 => ?_⟩
          · have h2 := (least_iff H (h1 hu)).2 h0
            rw [hB] at h2 hu
            rw [interior_Icc] at hu
            exact hu.1.ne' (h2.unique (isLeast_Icc hod.le))
          · have h2 := (greatest_iff H (h1 hu)).2 h0
            rw [hB] at h2 hu
            rw [interior_Icc] at hu
            exact hu.2.ne (h2.unique (isGreatest_Icc hod.le))
        · rintro ⟨hu, h0, h2⟩
          have h0' := mt (least_iff H hu).1 h0
          have h2' := mt (greatest_iff H hu).1 h2
          rw [hB] at h0' h2' hu ⊢
          rw [interior_Icc]
          exact ⟨lt_of_le_of_ne hu.1 fun h => h0' (h ▸ isLeast_Icc hod.le), lt_of_le_of_ne hu.2 fun h => h2' (by rw [h]; exact isGreatest_Icc hod.le)⟩
      · constructor
        · intro hu
          refine ⟨h1 hu, fun h0 => ?_, (h1' u (h1 hu)).ne⟩
          have h2 := (least_iff H (h1 hu)).2 h0
          rw [hB] at h2 hu
          rw [interior_Ici] at hu
          exact (ne_of_gt hu) (h2.unique isLeast_Ici)
        · rintro ⟨hu, h0, h2⟩
          have h0' := mt (least_iff H hu).1 h0
          rw [hB] at h0' hu ⊢
          rw [interior_Ici]
          exact lt_of_le_of_ne (show o ≤ u from hu) fun h => h0' (by rw [← h]; exact isLeast_Ici)
    ext u
    rw [hin]
    constructor
    · rintro ⟨s, hs, rfl⟩
      simp only [hpr s hs]
      refine ⟨(H.inv _ (hlt s hs)).1, ?_, ?_⟩ <;> rw [(H.inv _ (hlt s hs)).2]
      · exact fun h => hs.1.ne' (congrArg Subtype.val h)
      · exact fun h => hs.2.ne (congrArg Subtype.val h)
    · rintro ⟨hu, h0, h2⟩
      have h3 : ((ρ u : I) : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne (ρ u).2.1 fun h => h0 (Subtype.ext h.symm),
        lt_of_le_of_ne (ρ u).2.2 fun h => h2 (Subtype.ext h)⟩
      refine ⟨ρ u, h3, ?_⟩
      show T (projIcc 0 1 zero_le_one (ρ u : ℝ)) = u
      rw [hpr _ h3]
      exact T_rho H hu (lt_of_le_of_ne (ρ u).2.2 h2)
  · simp only [hpr s hs]
    rw [hb _ (H.inv _ (hlt s hs)).1, (H.inv _ (hlt s hs)).2]
    exact run_rep _ ⟨s, hs.1.le, hs.2.le⟩

/-- `HalfRead.full`. -/
theorem bead_full : insert pole (b '' beadTimes c a e V) = closure half := by
  have hb := lift_eq L H
  refine Subset.antisymm (insert_subset N1_1.pole_mem_closure_half ?_) fun z hz => ?_
  · rintro _ ⟨u, hu, rfl⟩; exact (L.maps u hu).1
  · rw [← L.trace] at hz
    obtain ⟨s, hs, rfl⟩ := hz
    rcases lt_or_eq_of_le hs.2 with h1 | h1
    · refine Or.inr ⟨T ⟨s, hs⟩, (H.inv ⟨s, hs⟩ h1).1, ?_⟩
      rw [hb _ (H.inv ⟨s, hs⟩ h1).1, (H.inv ⟨s, hs⟩ h1).2]
      exact (run_rep _ ⟨s, hs⟩).symm
    · left; rw [h1]; exact L.finish

/-- `HalfRead.image`. -/
theorem bead_image (G : Good γ h c a e) : outPath c a e '' beadTimes c a e V = closure V \ {pole} := by
  obtain ⟨x, y, hF⟩ := L.chart
  refine Subset.antisymm ?_ fun z hz => ?_
  · rintro _ ⟨u, hu, rfl⟩
    exact ⟨map_mem_closure (continuous_outPath G.proper) hu fun _ h => h, out_ne_pole u⟩
  · have h1 : closure V ⊆ F '' closure half := by
      refine closure_minimal ?_ (isClosed_closure.isCompact.image_of_continuousOn hF.1.2).isClosed
      rw [← hF.1.1.2.2.1.image_eq]
      exact image_mono subset_closure
    obtain ⟨w, hw, rfl⟩ := h1 hz.1
    rw [← bead_full L H] at hw
    rcases hw with rfl | ⟨u, hu, rfl⟩
    · rcases H.shape with ⟨o, d, -, hod, hB, hd⟩ | ⟨o, -, -, -, h1⟩
      · have hdB : d ∈ beadTimes c a e V := by rw [hB]; exact ⟨hod.le, le_rfl⟩
        have h2 := H.lifts d hdB
        rw [hd, rep_one L] at h2
        exact ⟨d, hdB, h2.symm⟩
      · rw [rep_one L] at h1; exact absurd h1 hz.2
    · exact ⟨u, hu, ((L.maps u hu).2).symm⟩

end bead

end MoT.S19BRA
