import MoT.S26DAF
import MoT.Sk26Exp

/-!
# 26.D, part H: the centred chart is a timed disk, its curve is a disk curve
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S26DA

open MoT.Sfc MoT.Sk26 IGBlueprint.Lib
open MoT.Pf.S24_N10 (chart medIm medRe medianChart IsHalfArea IsBalanced)

variable {γ : ℝ} {h : PlaneField} {η : Contour} {ψ : SphereMap} {κ : ℝ → Sph}

/-- **The median chart** of a `Raw` whose area is an area of 24.N10. -/
theorem Raw.centre {a b : ℝ} (R : Raw γ h η a b ψ κ) (hγ : γ ∈ Ioo 0 2) (hg : Sk03.AreaGood γ (restrictField deletedPlane h))
    (hη : Continuous η.η) (hm : IsHalfArea (qArea γ (chg γ hWin (localCoord ψ) h))) :
    ∃ ψ' κ', Raw γ h η a b ψ' κ' ∧ IsHalfArea (qArea γ (chg γ hWin (localCoord ψ') h)) ∧
      IsBalanced (qArea γ (chg γ hWin (localCoord ψ') h)) := by
  set m := qArea γ (chg γ hWin (localCoord ψ) h) with hmd
  obtain ⟨h1, h2, -⟩ := Pf.S24_N10.existsUnique_chart m hm
  set r := (medIm m)⁻¹ with hr
  set t := -(medRe m) / medIm m with ht
  have hr0 : 0 < r := inv_pos.2 h1
  have R' := R.aff t hr0
  have hc := conf_chart (-t / r) (inv_pos.2 hr0)
  have e1 : chg γ hWin (localCoord (ψ ∘ atInfinity (chart r⁻¹ (-t / r)))) h = chg γ hWin (chart r⁻¹ (-t / r)) (chg γ hWin (localCoord ψ) h) := by
    rw [← S03S2.chg_rest γ R.conf le_top, chg_comp γ R.conf hc, S03S2.chg_rest γ (R.conf.comp hc) le_top]
    rfl
  have e2 : qArea γ (chg γ hWin (localCoord (ψ ∘ atInfinity (chart r⁻¹ (-t / r)))) h) = m.map (chart r t) := by
    rw [e1, area_aff hγ (R.area hγ hg hη).1 (-t / r) (inv_pos.2 hr0), inv_inv]
    congr 2
    field_simp
  refine ⟨_, _, R', ?_, ?_⟩
  · rw [e2]; exact Pf.S24_N10.isHalfArea_map hm hr0
  · rw [e2]; exact h2

theorem pole_front : pole ∈ frontier half := by
  rw [Pf.S19_N19_U.isOpen_half.frontier_eq]
  exact ⟨N1_1.pole_mem_closure_half, N17_2Comp.pole_not_mem_half⟩

/-- **A centred `Raw` is the timed disk of the interval**, with both ends at the root. -/
theorem Raw.timed {a b : ℝ≥0} (R : Raw γ h η a b ψ κ) (hγ : γ ∈ Ioo 0 2) (hg : Sk03.AreaGood γ (restrictField deletedPlane h))
    (hη : Continuous η.η) (hm : IsHalfArea (qArea γ (chg γ hWin (localCoord ψ) h))) (hb : IsBalanced (qArea γ (chg γ hWin (localCoord ψ) h))) :
    ∃ q : TDisk, IsTimedDisk γ h η a b q ∧ q.2 (b - a) = pole ∧ ∀ u : ℝ≥0, (u : ℝ) ≤ b - a → q.2 u = κ (a + u) := by
  have hab : (a : ℝ) < b := R.lt
  have hle : a ≤ b := NNReal.coe_le_coe.1 hab.le
  have hI : ∀ u : ℝ≥0, (a : ℝ) + min (u : ℝ) (b - a) ∈ Icc (a : ℝ) b := fun u =>
    ⟨le_add_of_nonneg_right (le_min u.2 (sub_nonneg.2 hab.le)), by linarith [min_le_right (u : ℝ) (b - a)]⟩
  have hc : Continuous fun u : ℝ≥0 => κ ((a : ℝ) + min (u : ℝ) (b - a)) :=
    R.cont.comp_continuous (by fun_prop) hI
  let f : C(ℝ≥0, Sph) := ⟨_, hc⟩
  have hf : ∀ u : ℝ≥0, (u : ℝ) ≤ b - a → f u = κ (a + u) := fun u hu => by
    show κ ((a : ℝ) + min (u : ℝ) (b - a)) = _
    rw [min_eq_left hu]
  have hf' : ∀ u : ℝ≥0, (b : ℝ) - a ≤ u → f u = pole := fun u hu => by
    show κ ((a : ℝ) + min (u : ℝ) (b - a)) = _
    rw [min_eq_right hu, add_sub_cancel, R.right]
  have hin : ∀ u : ℝ≥0, (u : ℝ) ≤ b - a → (a + u : ℝ) ∈ Icc (a : ℝ) b := fun u hu => ⟨le_add_of_nonneg_right u.2, by linarith⟩
  have hend : f ((b : ℝ) - a).toNNReal = pole := hf' _ (Real.le_coe_toNNReal _)
  refine ⟨(chg γ hWin (localCoord ψ) h, f), ⟨hab, ⟨ψ, R.ext, rfl, fun u hu => ?_⟩, ?_, fun u hu => ?_, ?_, ?_, hm, hb, fun B hB hBm => ?_, ?_⟩,
    hf' _ (by rw [NNReal.coe_sub hle]), hf⟩
  · show ψ (f u) = _
    rw [hf u hu]; exact R.lift _ (hin u hu)
  · show f 0 = pole
    rw [hf 0 (by simpa using hab.le), NNReal.coe_zero, add_zero, R.left]
  · show f u = f _
    rw [hf' u hu, hend]
  · show f '' _ = _
    rw [← R.onto]
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [hf u hu]; exact mem_image_of_mem κ (hin u hu)
    · rintro ⟨s, hs, rfl⟩
      have h0 : 0 ≤ s - a := sub_nonneg.2 hs.1
      refine ⟨⟨s - a, h0⟩, show s - a ≤ b - a from sub_le_sub_right hs.2 _, ?_⟩
      rw [hf ⟨s - a, h0⟩ (show s - a ≤ b - a from sub_le_sub_right hs.2 _)]
      show κ (a + (s - a)) = _
      rw [add_sub_cancel]
  · show f _ ∈ _
    rw [hend]; exact pole_front
  · rw [(R.area hγ hg hη).2 B hB hBm]
    refine leb_eq a b (hη.measurable (R.meas hB hBm)) fun u => and_congr_right fun hu => ?_
    show f u ∈ _ ↔ _
    rw [hf u hu]; exact R.mem_iff hB (hin u hu)
  · rw [← R.null hη]
    refine leb_eq a b (hη.measurable (R.ext.1.2.1.1.preimage OnePoint.continuous_coe).measurableSet.compl) fun u => and_congr_right fun hu => ?_
    show f u ∉ half ↔ _
    rw [hf u hu]; exact not_congr (R.half_iff (hin u hu))

theorem curve_eq (q : TDisk) (u : ℝ) : q.curve u = N5_3Fin.toRound (q.2 u.toNNReal) := rfl

/-- **The curve in the unit disk.** -/
theorem Raw.disk {a b : ℝ≥0} (R : Raw γ h η a b ψ κ) (hη : Continuous η.η) (hμ : planeArea γ h = volume.map η.η)
    (hmul : planeArea γ h {z | (η.η ⁻¹' {z}).Nontrivial} = 0) {q : TDisk} (hq : ∀ u : ℝ≥0, (u : ℝ) ≤ b - a → q.2 u = κ (a + u)) :
    DiskCurve (b - a) 0 (b - a) q.curve := by
  have hab : (a : ℝ) < b := R.lt
  have hcl : ∀ u ∈ Icc (0 : ℝ) (b - a), (a + u : ℝ) ∈ Icc (a : ℝ) b := fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hm : ∀ u ∈ Icc (a : ℝ) b, κ u ∈ closure half := fun u hu => R.onto ▸ mem_image_of_mem κ hu
  have hv : ∀ u ∈ Icc (0 : ℝ) (b - a), q.curve u = N5_3Fin.toRound (κ (a + u)) := fun u hu => by
    have e : ((u.toNNReal : ℝ≥0) : ℝ) = u := Real.coe_toNNReal u hu.1
    rw [curve_eq, hq _ (by rw [e]; exact hu.2), e]
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) (b - a) := ⟨le_rfl, (sub_pos.2 hab).le⟩
  have h1 : (b - a : ℝ) ∈ Icc (0 : ℝ) (b - a) := ⟨(sub_pos.2 hab).le, le_rfl⟩
  have hpole : ‖N5_3Fin.toRound pole‖ = 1 := by rw [N5_3Fin.toRound_pole, norm_one]
  have hη0 : volume (η.η ⁻¹' {z | (η.η ⁻¹' {z}).Nontrivial}) = 0 := Measure.preimage_null_of_map_null hη.aemeasurable (hμ ▸ hmul)
  refine ⟨le_rfl, sub_pos.2 hab, le_rfl, ?_, ?_, fun t ht => ?_, fun t ht => ?_, ?_, ?_, ?_, fun t ht => ?_⟩
  · exact (N5_3Fin.continuousOn_toRound.comp (R.cont.comp (by fun_prop) hcl) fun u hu => hm _ (hcl u hu)).congr hv
  · ext z
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [hv u hu]; exact mem_closedBall_zero_iff.2 (N5_3Fin.norm_toRound (hm _ (hcl u hu)))
    · intro hz
      obtain ⟨s, hs, e⟩ : N5_3Fin.ofRound z ∈ κ '' Icc (a : ℝ) b := R.onto ▸ N5_3Fin.ofRound_mem (mem_closedBall_zero_iff.1 hz)
      have hs' : s - a ∈ Icc (0 : ℝ) (b - a) := ⟨sub_nonneg.2 hs.1, sub_le_sub_right hs.2 _⟩
      exact ⟨s - a, hs', by rw [hv _ hs', add_sub_cancel, e, N5_3Fin.toRound_ofRound]⟩
  · rw [le_antisymm ht.2 ht.1]
  · rw [le_antisymm ht.2 ht.1]
  · rw [hv 0 h0, add_zero, R.left, hpole]
  · rw [hv _ h1, add_sub_cancel, R.right, hpole]
  · have h2 : ∀ᵐ t : ℝ, t ∉ η.η ⁻¹' {z | (η.η ⁻¹' {z}).Nontrivial} := measure_eq_zero_iff_ae_notMem.1 hη0
    filter_upwards [(measurePreserving_add_left (volume : Measure ℝ) (a : ℝ)).quasiMeasurePreserving.ae h2] with t ht hti s hs hst
    by_contra hne
    rw [hv s hs, hv t hti] at hst
    have h3 := N5_3Fin.injOn_toRound (hm _ (hcl s hs)) (hm _ (hcl t hti)) hst
    have h4 : η.η (a + s) = η.η (a + t) :=
      OnePoint.coe_injective ((R.lift _ (hcl s hs)).symm.trans ((congrArg ψ h3).trans (R.lift _ (hcl t hti))))
    exact ht ⟨a + s, h4, a + t, rfl, fun e => hne (add_left_cancel e)⟩
  · have h2 := map_mem_closure (f := fun u : ℝ => u - a) (by fun_prop) (R.dense (hcl t ht))
      (t := {t ∈ Icc (0 : ℝ) (b - a) | ‖q.curve t‖ < 1}) fun u hu => by
        have hu' : u - a ∈ Icc (0 : ℝ) (b - a) := ⟨sub_nonneg.2 hu.1.1, sub_le_sub_right hu.1.2 _⟩
        refine ⟨hu', ?_⟩
        rw [hv _ hu', add_sub_cancel]
        exact mem_ball_zero_iff.1 (N5_3Fin.toRound_mem_ball hu.2)
    simpa using h2

end MoT.S26DA
