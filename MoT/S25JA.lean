import MoT.Sk25Def

/-!
# 25.J1 and 25.J2, common part: the clock between the timed curve and the untimed filling; components under dilations

* `exists_clock`: `β u = A.run (ψ u)` for all `u`, with `ψ` continuous, antitone, onto `[0,1]` (`A = readIn p`).
* `leftOver_eq`: the domain left over is the survivor of `A` at the time `ψ u`.
* `faces_dil`: the components of a dilated curve.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal Real Classical

namespace MoT.S25J

open MoT.Sfc MoT.Sk25 IGBlueprint.Lib

/-! ## Dilations -/

theorem dil_cont {c : ℝ} (hc : 0 < c) : Continuous (dilation c) := N17_2Rev.continuous_dilation hc

theorem dil_inj {c : ℝ} (hc : 0 < c) : Function.Injective (dilation c) := N6_5.dilation_inj hc.ne'

theorem dil_half {c : ℝ} (hc : 0 < c) : dilation c '' half = half := by
  refine Subset.antisymm (N6_5.dilation_mapsTo_half hc).image_subset ?_
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨pt ((c⁻¹ : ℝ) * z), ⟨_, ?_, rfl⟩, ?_⟩
  · show 0 < (((c⁻¹ : ℝ) : ℂ) * z).im
    rw [Complex.im_ofReal_mul]; exact mul_pos (inv_pos.2 hc) hz
  · rw [N6_5.dilation_pt, Complex.ofReal_inv, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 hc.ne')]

/-- The components of a dilated curve are the dilated components. -/
theorem faces_dil {c : ℝ} (hc : 0 < c) (Γ : Curve) (V : Region) :
    V ∈ Γ.faces ↔ dilation c '' V ∈ (Γ.map (dilation c)).faces := by
  have hS : half \ (Γ.map (dilation c)).trace = dilation c '' (half \ Γ.trace) := by
    rw [N6_5.trace_map_dilation Γ hc, image_sdiff (dil_inj hc), dil_half hc]
  have key : ∀ z ∈ half \ Γ.trace, connectedComponentIn (dilation c '' (half \ Γ.trace)) (dilation c z) =
      dilation c '' connectedComponentIn (half \ Γ.trace) z := fun z hz =>
    N36_2Fin.Phy.comp_map (dil_cont hc).continuousOn (dil_inj hc).injOn sdiff_subset hz
  unfold Curve.faces componentsOf IsComp
  rw [hS]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, mem_image_of_mem _ hz, (key z hz).symm⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, e⟩
    exact ⟨z, hz, (dil_inj hc).image_injective (e.trans (key z hz))⟩

/-! ## The clock -/

variable {γ : ℝ} {h : PlaneField} {c : Contour} {a : ℝ} {D : Region} {p : Dec hWin 1} {F : SphereMap} {o e : ℝ≥0} {β : ℝ → Sph}

theorem mem_closure (H : BeadPath γ h c a D p F o e β) (u : ℝ) : β u ∈ closure half := H.inside ▸ mem_range_self u

/-- The timed curve is the untimed filling, read backwards on a clock which need not be strict. -/
theorem exists_clock (H : BeadPath γ h c a D p F o e β) : ∃ ψ : ℝ → ℝ, Continuous ψ ∧ Antitone ψ ∧ (∀ u, ψ u ∈ unitInterval) ∧
    SurjOn ψ (Icc (o : ℝ) e) unitInterval ∧ ∀ u, (readIn p).run (ψ u) = β u := by
  have hoe : (0 : ℝ) < e - o := sub_pos.2 (NNReal.coe_lt_coe.2 H.lt)
  have hq : Continuous fun s : ℝ => β (e - s * (e - o)) := H.cont.comp (by fun_prop)
  obtain ⟨φ, h1, h2, h3⟩ := N5_2Fin.exists_clock hq.continuousOn
  rw [← H.fill] at h3
  have hφ : Continuous φ := h1.continuous_of_surjective h2
  refine ⟨fun u => φ (projIcc 0 1 zero_le_one ((e - u) / (e - o))), by fun_prop, fun u v huv => ?_, fun u => (φ _).2, fun r hr => ?_,
    fun u => ?_⟩
  · exact Subtype.coe_le_coe.2 (h1 (monotone_projIcc _ (div_le_div_of_nonneg_right (by linarith) hoe.le)))
  · obtain ⟨s, hs⟩ := h2 ⟨r, hr⟩
    refine ⟨e - s * (e - o), ⟨?_, ?_⟩, ?_⟩
    · nlinarith [s.2.2, s.2.1]
    · nlinarith [s.2.2, s.2.1]
    · have e1 : ((e : ℝ) - (e - s * (e - o))) / (e - o) = s := by field_simp; ring
      simp only [e1, projIcc_val, hs]
  · simp only [h3]
    rcases le_total u o with hu | hu
    · rw [projIcc_of_right_le _ ((one_le_div hoe).2 (by linarith)), H.before u hu]
      simpa using H.before o le_rfl
    rcases le_total (e : ℝ) u with hu' | hu'
    · rw [projIcc_of_le_left _ (div_nonpos_of_nonpos_of_nonneg (by linarith) hoe.le), H.after u hu']
      simpa using H.after e le_rfl
    · rw [projIcc_of_mem _ ⟨div_nonneg (by linarith) hoe.le, (div_le_one hoe).2 (by linarith)⟩]
      congr 1
      field_simp; ring

theorem leftOver_eq {A : Curve} {ψ : ℝ → ℝ} (hm : Antitone ψ) (hI : ∀ u, ψ u ∈ unitInterval)
    (hs : ∀ r ∈ unitInterval, ∃ v, ψ v = r) (hr : ∀ u, A.run (ψ u) = β u) (u : ℝ) :
    leftOver β u = A.survivor half pole (ψ u) := by
  unfold leftOver Curve.survivor
  congr 1
  rw [N15_1.trace_part A le_rfl (hI u).1 (hI u).2]
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨ψ v, ⟨(hI v).1, hm hv⟩, hr v⟩
  · rintro ⟨r, hr', rfl⟩
    obtain ⟨v, rfl⟩ := hs r ⟨hr'.1, hr'.2.trans (hI u).2⟩
    rcases le_total u v with h1 | h1
    · exact ⟨v, h1, (hr v).symm⟩
    · exact ⟨u, mem_Ici.2 le_rfl, by rw [← hr u, le_antisymm (hm h1) hr'.2]⟩

/-- The timed curve is not constant on any interval of the bead. -/
theorem not_const (H : BeadPath γ h c a D p F o e β) (hs : Function.Surjective c.η)
    (hb : ∀ s t, s < t → ∃ z, ∃ r > 0, c.η ⁻¹' Metric.ball z r ⊆ Ioo s t) {u v : ℝ} (hu : (o : ℝ) ≤ u) (huv : u < v) (hv : v ≤ e) :
    ¬∀ w ∈ Icc u v, β w = β u := by
  intro hc
  obtain ⟨z, r, hr, hsub⟩ := hb (a + u) (a + v) (by linarith)
  have key : ∀ y ∈ Metric.ball z r, pt y = F (β u) := fun y hy => by
    obtain ⟨t, rfl⟩ := hs y
    have ht : t ∈ Ioo (a + u) (a + v) := hsub hy
    have h1 := H.lift (t - a) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [add_sub_cancel, hc (t - a) ⟨by linarith [ht.1], by linarith [ht.2]⟩] at h1
    exact h1.symm
  have h1 := key z (Metric.mem_ball_self hr)
  have h2 := key (z + (r / 2 : ℝ)) (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith)
  have h3 : z = z + (r / 2 : ℝ) := OnePoint.coe_injective (h1.trans h2.symm)
  have h4 : ((r / 2 : ℝ) : ℂ) = 0 := by simpa using h3.symm
  have := Complex.ofReal_eq_zero.1 h4
  linarith

end MoT.S25J
