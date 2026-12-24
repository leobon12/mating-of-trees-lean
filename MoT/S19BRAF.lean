import MoT.S19BRAE
import MoT.S19BRAC

/-!
# S19BRA, part F: the marks, the clock and the local time of one bead
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory IGBlueprint IGBlueprint.Lib
open scoped unitInterval Real

namespace MoT.S19BRA

open MoT.Sfc MoT.SkB MoT.Pf.S19_N19_U

variable {γ : ℝ} {h : PlaneField} {c : Contour} {a : ℝ} {e : Side} {V : Region} {p : Dec hWin 1} {F : SphereMap} {b : ℝ → Sph}
  {ρ : ℝ → I} {T : I → ℝ}

/-- `HalfRead.visits`. -/
theorem bead_visits (G : Good γ h c a e) (hV : IsComp (openHalf c a e) V) : outPath c a e ⁻¹' V ⊆ interior (beadTimes c a e V) :=
  interior_maximal subset_closure ((comp_open hV).preimage (continuous_outPath G.proper))

/-- The time of an interval at which the curve is not in the open bead is at the cut. -/
theorem cut_of_not_mem (G : Good γ h c a e) (hV : IsComp (openHalf c a e) V) {u : ℝ} (h0 : 0 ≤ u) (hu : u ∈ beadTimes c a e V)
    (hn : outPath c a e u ∉ V) : c.η (a + e.sign * u) ∈ MoT.Sfc.cut c a := by
  have h1 : outPath c a e u ∈ closure V := map_mem_closure (continuous_outPath G.proper) hu fun _ h => h
  have h2 : outPath c a e u ∉ openHalf c a e := fun h => hn (comp_closed hV h1 h)
  have h3 : c.η (a + e.sign * u) ∉ interior (halfImage c a e) := fun h => h2 ⟨_, h, rfl⟩
  have h4 : c.η (a + e.sign * u) ∈ halfImage c a e := by
    cases e with
    | left => exact ⟨_, by simp only [Side.sign, mem_Iic]; linarith, rfl⟩
    | right => exact ⟨_, by simp only [Side.sign, mem_Ici]; linarith, rfl⟩
  cases e with
  | left => rw [G.facts.cut_past]; exact ⟨subset_closure h4, h3⟩
  | right => rw [G.facts.cut_future]; exact ⟨subset_closure h4, h3⟩

section bead

variable (G : Good γ h c a e) (L : BeadLift γ h c a e V p F b) (H : Timed c a e V F (p.2 0) ρ T)
include G L H

/-- `HalfRead.inside`. -/
theorem bead_inside : volume (beadTimes c a e V \ outPath c a e ⁻¹' V) = 0 :=
  measure_mono_null (fun _ hu => cut_of_not_mem G L.comp (times_nonneg H hu.1) hu.1 hu.2) (G.null_out G.cutNull)

/-- `HalfRead.opening`. In the thick case the start is at the time zero. -/
theorem bead_opening (hE : Ends (p.2 0) ∨ T 0 = 0) {u : ℝ} (hu : u ∈ beadTimes c a e V) :
    b u = pt 0 ↔ IsLeast (beadTimes c a e V) u := by
  rw [least_iff H hu, lift_eq L H u hu]
  refine ⟨fun h1 => ?_, fun h1 => by rw [h1, rep_zero L]⟩
  rcases hE with hE | hE
  · have h2 : ((ρ u : I) : ℝ) ∈ (p.2 0).times (pt 0) := ⟨(ρ u).2, by rw [run_rep]; exact h1⟩
    rw [hE.1] at h2
    exact Subtype.ext h2
  · have h0 := T_zero_least H
    have h2 := H.lifts u hu
    have h3 := H.lifts _ h0.1
    rw [(H.inv 0 zero_lt_one).2, rep_zero L, ← h1, h2, hE] at h3
    have h4 : c.η (a + e.sign * u) = c.η (a + e.sign * 0) := OnePoint.coe_injective h3
    rw [mul_zero, add_zero] at h4
    have h5 := G.once _ h4
    have hs : (e.sign : ℝ) ≠ 0 := by cases e <;> simp [Side.sign]
    have h6 : u = 0 := by
      have : (e.sign : ℝ) * u = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hs
    rw [← least_iff H hu, h6, ← hE]
    exact h0

omit G in
/-- `HalfRead.closing`. In the thick case there is no last time. -/
theorem bead_closing (hE : Ends (p.2 0) ∨ beadTimes c a e V = Ici 0) {u : ℝ} (hu : u ∈ beadTimes c a e V) :
    b u = pole ↔ IsGreatest (beadTimes c a e V) u := by
  rw [greatest_iff H hu, lift_eq L H u hu]
  refine ⟨fun h1 => ?_, fun h1 => by rw [h1, rep_one L]⟩
  rcases hE with hE | hE
  · have h2 : ((ρ u : I) : ℝ) ∈ (p.2 0).times pole := ⟨(ρ u).2, by rw [run_rep]; exact h1⟩
    rw [hE.2] at h2
    exact Subtype.ext h2
  · exfalso
    have h2 := H.lifts u hu
    rcases H.shape with ⟨o, d, -, hod, hB, -⟩ | ⟨o, -, -, -, h3⟩
    · have : max d 0 + 1 ∈ Icc o d := by rw [← hB, hE]; exact (by positivity : (0 : ℝ) ≤ max d 0 + 1)
      linarith [this.2, le_max_left d 0]
    · rw [h1, ← rep_one L, h3] at h2
      exact out_ne_pole u h2.symm

/-- `HalfRead.clock`. -/
theorem bead_clock : qArea γ p.1 = (volume.restrict (beadTimes c a e V)).map fun u => value (b u) := by
  obtain ⟨x, y, hF⟩ := L.chart
  have hpole := comp_pole L.comp
  have ha : pt (c.η a) ∉ V := fun h1 => by
    have : outPath c a e 0 ∈ V := by unfold outPath; rw [mul_zero, add_zero]; exact h1
    exact lt_irrefl _ (pos_of_mem G.facts L.comp this)
  have hconf := N13_1Fin.cc_conformal hpole hF
  set ψ := localCoord F with hψ
  have hpts : points hWin = QuantumZipper.H := rfl
  have hinj : InjOn ψ QuantumZipper.H := hconf.2.2.1
  have hψV : ∀ z ∈ QuantumZipper.H, pt (ψ z) ∈ V := hconf.2.1
  have hmB := measurable_times (c := c) (a := a) (e := e) (V := V)
  have hvm : Measurable (value : Sph → ℂ) := N1_1.measurable_value
  have hg : AEMeasurable (fun u => value (b u)) (volume.restrict (beadTimes c a e V)) :=
    hvm.comp_aemeasurable (L.cont.aemeasurable hmB)
  -- in the open bead
  have key : ∀ u, outPath c a e u ∈ V → value (b u) ∈ QuantumZipper.H ∧ ψ (value (b u)) = c.η (a + e.sign * u) := by
    intro u hu
    have huB : u ∈ beadTimes c a e V := subset_closure hu
    have hm := L.maps u huB
    have h1 : b u ∈ half := by
      by_contra hn
      exact chart_outside hF.1 hpole hm.1 hn (by rw [hm.2]; exact hu)
    obtain ⟨w, hw, hwb⟩ := h1
    have h2 : value (b u) = w := by rw [← hwb]; rfl
    rw [h2]
    refine ⟨hw, ?_⟩
    show value (F (pt w)) = _
    rw [hwb, hm.2]; rfl
  ext M hM
  rw [Measure.map_apply_of_aemeasurable hg hM]
  have h1 : qArea γ p.1 M = qArea γ p.1 (M ∩ points hWin) := by
    refine le_antisymm ?_ (measure_mono inter_subset_left)
    refine (measure_mono (fun z hz => ?_ : M ⊆ (M ∩ points hWin) ∪ (points hWin)ᶜ)).trans ((measure_union_le _ _).trans ?_)
    · by_cases hz' : z ∈ points hWin
      · exact Or.inl ⟨hz, hz'⟩
      · exact Or.inr hz'
    · rw [MoT.Pf.S17_N17_3b.qArea_compl, add_zero]
  have hHm : MeasurableSet (points hWin) := by rw [hpts]; exact QuantumZipper.isOpen_H.measurableSet
  rw [h1, L.field, G.rule F V hF.1 hpole ha _ inter_subset_right (hM.inter hHm)]
  have h2 : volume {t : ℝ | c.η (a + t) ∈ ψ '' (M ∩ points hWin)} =
      volume {u : ℝ | c.η (a + e.sign * u) ∈ ψ '' (M ∩ points hWin)} := by
    have h3 := out_vol e a {s | c.η s ∈ ψ '' (M ∩ points hWin)}
    have h4 := out_vol .right a {s | c.η s ∈ ψ '' (M ∩ points hWin)}
    simp only [Side.sign, one_mul] at h4
    exact h4.trans h3.symm
  rw [h2, Measure.restrict_apply₀' hmB.nullMeasurableSet]
  -- the two sets differ by a null set
  have h5 : ∀ u, outPath c a e u ∈ V → (c.η (a + e.sign * u) ∈ ψ '' (M ∩ points hWin) ↔ value (b u) ∈ M) := by
    intro u hu
    obtain ⟨k1, k2⟩ := key u hu
    rw [← k2]
    exact ⟨fun ⟨w, hw, hwe⟩ => hinj hw.2 k1 hwe ▸ hw.1, fun h => ⟨_, ⟨h, k1⟩, rfl⟩⟩
  refine le_antisymm (measure_mono fun u hu => ?_) ?_
  · have hu' : outPath c a e u ∈ V := by
      obtain ⟨w, hw, hwe⟩ := hu
      show pt _ ∈ V
      rw [← hwe]; exact hψV w hw.2
    exact ⟨(h5 u hu').1 hu, subset_closure hu'⟩
  · refine (measure_mono (fun u hu => ?_ : _ ⊆ {u : ℝ | c.η (a + e.sign * u) ∈ ψ '' (M ∩ points hWin)} ∪
      (beadTimes c a e V \ outPath c a e ⁻¹' V))).trans ((measure_union_le _ _).trans ?_)
    · by_cases hu' : outPath c a e u ∈ V
      · exact Or.inl ((h5 u hu').2 hu.1)
      · exact Or.inr ⟨hu.2, hu'⟩
    · rw [bead_inside G L H, add_zero]

/-- `HalfRead.local'`. -/
theorem bead_local {u : ℝ} (hu : u ∈ beadTimes c a e V) : filledIn γ h c a e V u = u - sInf (beadTimes c a e V) := by
  have h0 := T_zero_least H
  have hc := G.cont
  have hco : Continuous fun s => c.η (a + e.sign * s) := hc.comp (continuous_const.add (continuous_const.mul continuous_id))
  set K : Set ℂ := (fun s => c.η (a + e.sign * s)) '' Icc 0 u with hK
  have hKm : MeasurableSet K := (isCompact_Icc.image hco).isClosed.measurableSet
  have hVm : MeasurableSet (pt ⁻¹' V : Set ℂ) := ((comp_open L.comp).preimage OnePoint.continuous_coe).measurableSet
  have hsub : Icc (T 0) u ⊆ beadTimes c a e V := by
    rcases H.shape with ⟨o, d, -, hod, hB, -⟩ | ⟨o, -, hB, -, -⟩
    · rw [hB] at h0 hu ⊢
      rw [h0.unique (isLeast_Icc hod.le)]; exact Icc_subset_Icc_right hu.2
    · rw [hB] at h0 ⊢
      rw [h0.unique isLeast_Ici]; exact Icc_subset_Ici_self
  have h1 : planeArea γ h (pt ⁻¹' V ∩ K) = ENNReal.ofReal (u - T 0) := by
    have e1 : planeArea γ h (pt ⁻¹' V ∩ K) = volume (c.η ⁻¹' (pt ⁻¹' V ∩ K)) := by
      conv_lhs => rw [G.area]
      exact Measure.map_apply hc.measurable (hVm.inter hKm)
    rw [e1, ← out_vol e a, ← Real.volume_Icc]
    refine le_antisymm ?_ ?_
    · refine (measure_mono (fun v hv => ?_ : _ ⊆ Icc (T 0) u ∪ {v : ℝ | c.η (a + e.sign * v) ∈ {z | (c.η ⁻¹' {z}).Nontrivial}})).trans
        ((measure_union_le _ _).trans ?_)
      · have hvV : outPath c a e v ∈ V := hv.1
        obtain ⟨w, hw, hwe⟩ := hv.2
        have hwe : c.η (a + e.sign * w) = c.η (a + e.sign * v) := hwe
        by_cases hvw : a + e.sign * w = a + e.sign * v
        · have hs : (e.sign : ℝ) ≠ 0 := by cases e <;> simp [Side.sign]
          have : w = v := mul_left_cancel₀ hs (add_left_cancel hvw)
          exact Or.inl ⟨h0.2 (subset_closure hvV), this ▸ hw.2⟩
        · exact Or.inr ⟨_, hwe, _, rfl, hvw⟩
      · rw [G.null_out G.multiple, add_zero]
    · refine (measure_mono (fun v hv => ?_ : _ ⊆ {v : ℝ | a + e.sign * v ∈ c.η ⁻¹' (pt ⁻¹' V ∩ K)} ∪
        (beadTimes c a e V \ outPath c a e ⁻¹' V))).trans ((measure_union_le _ _).trans ?_)
      · by_cases hv' : outPath c a e v ∈ V
        · exact Or.inl ⟨hv', v, ⟨times_nonneg H (hsub hv), hv.2⟩, rfl⟩
        · exact Or.inr ⟨hsub hv, hv'⟩
      · rw [bead_inside G L H, add_zero]
  unfold filledIn
  rw [h1, ENNReal.toReal_ofReal (sub_nonneg.2 (h0.2 hu)), h0.csInf_eq]

end bead

end MoT.S19BRA
