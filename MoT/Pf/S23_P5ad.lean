import MoT.Pf.S23_P5ac

/-!
# The disk fields of a zero-boundary field on a union of disjoint disks
-/

namespace MoT.Pf.S23_P5a

open MeasureTheory ProbabilityTheory Filter Topology Metric Set TopologicalSpace
open LQGMetric QuantumZipper IGBlueprint IGBlueprint.Lib.N21_3

/-- The field `h` near `c` read on the disk of radius six in coordinates `c + t w`. -/
noncomputable def diskRead (c : ℂ) (t : ℝ) (h : DistC) : Fld (ballWin 0 6) :=
  restrictTo (ballWin 0 6) (LQGMetric.affineComp t c h)

lemma points_six : ((ballWin (0 : ℂ) 6 : Opens ℂ) : Set ℂ) = ball 0 6 :=
  isOpen_ball.interior_eq

lemma affOpens_six (c : ℂ) {t : ℝ} (ht : 0 < t) :
    ((affOpens t c (ballWin 0 6) : Opens ℂ) : Set ℂ) = ball c (6 * t) := by
  ext x
  show affMap t c x ∈ ((ballWin (0 : ℂ) 6 : Opens ℂ) : Set ℂ) ↔ x ∈ ball c (6 * t)
  rw [points_six, mem_ball_zero_iff, mem_ball, dist_eq_norm]
  have : ‖affMap t c x‖ = ‖x - c‖ / t := by
    have e : affMap t c x = (x - c) / (t : ℂ) := by
      simp [affMap, div_eq_inv_mul]
      ring
    rw [e, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  rw [this, div_lt_iff₀ ht]

lemma measurable_diskRead (c : ℂ) (t : ℝ) : Measurable (diskRead c t) := by
  refine measurable_comap_iff.2 (Measurable.of_eval fun φ => ?_)
  show Measurable fun h : DistC =>
    (t ^ 2)⁻¹ * h (testAffinePull t c (TestFunction.monoCLM ℝ φ))
  exact (GFFInv.measurable_pair _).const_mul _

section

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {m : ℕ} (c : Fin m → ℂ) {t : ℝ} (ht : 0 < t)
  (hd : Pairwise fun i j => Disjoint (ball (c i) (6 * t)) (ball (c j) (6 * t)))
  (V : Opens ℂ) (hVe : (V : Set ℂ) = ⋃ j, ball (c j) (6 * t)) (hz : Ω → DistC)
  (hZ : IsZeroBoundaryGFF V (fun ω => restrictTo V (hz ω)) P)

include ht hd hVe hZ in
/-- The disk fields are independent zero-boundary fields on the disk of radius six. -/
theorem disk_fields :
    (∀ j, HasLaw (fun ω => diskRead (c j) t (hz ω)) (gffLaw (ballWin 0 6) fun _ => 0) P) ∧
      iIndepFun (fun j ω => diskRead (c j) t (hz ω)) P := by
  have hsub : ∀ j, ((affOpens t (c j) (ballWin 0 6) : Opens ℂ) : Set ℂ) ⊆ V := by
    intro j
    rw [affOpens_six _ ht, hVe]
    exact subset_iUnion (fun j => ball (c j) (6 * t)) j
  let e : ∀ j, TestOn (affOpens t (c j) (ballWin 0 6)) → TestOn V := fun j ψ =>
    ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, ψ.tsupport_subset.trans (hsub j)⟩
  have hrest : ∀ j, IsOpen ((V : Set ℂ) \ (affOpens t (c j) (ballWin 0 6) : Opens ℂ)) := by
    intro j
    have : (V : Set ℂ) \ (affOpens t (c j) (ballWin 0 6) : Opens ℂ) =
        ⋃ k, ⋃ _ : k ≠ j, ball (c k) (6 * t) := by
      rw [affOpens_six _ ht, hVe]
      ext x
      simp only [Set.mem_sdiff, mem_iUnion, exists_prop]
      constructor
      · rintro ⟨⟨k, hk⟩, hj⟩
        exact ⟨k, fun h => hj (h ▸ hk), hk⟩
      · rintro ⟨k, hkj, hk⟩
        exact ⟨⟨k, hk⟩, fun hj => disjoint_left.1 (hd hkj) hk hj⟩
    rw [this]
    exact isOpen_iUnion fun k => isOpen_iUnion fun _ => isOpen_ball
  have hVb : Bornology.IsBounded (V : Set ℂ) := by
    rw [hVe]
    exact Bornology.isBounded_iUnion.2 fun _ => isBounded_ball
  have hV := zbAdmissible_of_isBounded hVb
  have hD : ∀ j ω (φ : TestOn (ballWin 0 6)), diskRead (c j) t (hz ω) φ =
      (t ^ 2)⁻¹ * restrictTo V (hz ω) (e j (zbPull t (c j) ht.ne' φ)) := by
    intro j ω φ
    show (t ^ 2)⁻¹ * hz ω (testAffinePull t (c j) (TestFunction.monoCLM ℝ φ)) =
      (t ^ 2)⁻¹ * hz ω (TestFunction.monoCLM ℝ (e j (zbPull t (c j) ht.ne' φ)))
    congr 2
    ext x
    rw [testAffinePull_apply _ _ ht.ne']
    have h1 : ∀ (U : Opens ℂ) (ψ : TestOn U) (y : ℂ),
        (TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₂ := ⊤) ψ : TestC) y = ψ y := by
      intro U ψ y
      simp [TestFunction.monoCLM]
    rw [h1, h1]
    show φ ((x - c j) / t) = φ (affMap t (c j) x)
    congr 1
    simp [affMap, div_eq_inv_mul]
    ring
  have hmeas : ∀ j, Measurable fun ω => diskRead (c j) t (hz ω) := by
    intro j
    refine measurable_comap_iff.2 (Measurable.of_eval fun φ => ?_)
    have : (fun ω => diskRead (c j) t (hz ω) φ) =
        fun ω => (t ^ 2)⁻¹ * restrictTo V (hz ω) (e j (zbPull t (c j) ht.ne' φ)) :=
      funext fun ω => hD j ω φ
    show Measurable fun ω => diskRead (c j) t (hz ω) φ
    rw [this]
    exact (hZ.process.measurable _).const_mul _
  have hX : ∀ j, IsZBGFFProcess (affOpens t (c j) (ballWin 0 6))
      (fun ψ ω => restrictTo V (hz ω) (e j ψ)) P := by
    intro j
    refine ⟨fun ψ => hZ.process.measurable _, hZ.process.gaussian.comp_right (e j),
      fun ψ => hZ.process.centered _, fun ψ ψ' => ?_⟩
    rw [hZ.process.covariance_eq]
    have carried : ∀ (χ : TestOn (affOpens t (c j) (ballWin 0 6))) (μ : Measure ℂ),
        (μ = testMeasPos χ ∨ μ = testMeasNeg χ) →
          μ ((affOpens t (c j) (ballWin 0 6) : Opens ℂ) : Set ℂ)ᶜ = 0 := by
      intro χ μ h
      rcases h with rfl | rfl
      · exact measure_mono_null (compl_subset_compl.2 χ.tsupport_subset)
          (testMeasPos_compl_tsupport χ)
      · exact measure_mono_null (compl_subset_compl.2 χ.tsupport_subset)
          (testMeasNeg_compl_tsupport χ)
    exact zeroGFFTestCov_piece (affOpens t (c j) (ballWin 0 6)).isOpen (hsub j) (hrest j)
      (carried ψ) (carried ψ')
  have hP : ∀ j, IsZBGFFProcess (ballWin 0 6)
      (fun φ ω => diskRead (c j) t (hz ω) φ) P := by
    intro j
    have := IsZBGFFProcess.affine (z := c j) ht.ne' (hX j)
    have e' : (fun (φ : TestOn (ballWin 0 6)) ω => diskRead (c j) t (hz ω) φ) =
        fun φ ω => (t ^ 2)⁻¹ * restrictTo V (hz ω) (e j (zbPull t (c j) ht.ne' φ)) :=
      funext fun φ => funext fun ω => hD j ω φ
    rw [e']
    exact this
  refine ⟨fun j => ⟨(hmeas j).aemeasurable, ?_⟩, ?_⟩
  · exact IGBlueprint.Lib.N25_2.map_eq_gffLaw_zero
      (zbAdmissible_of_isBounded (by rw [points_six]; exact isBounded_ball)) ⟨hmeas j, hP j⟩
  have joint : IsGaussianProcess
      (fun (p : (_ : Fin m) × TestOn (ballWin 0 6)) ω => diskRead (c p.1) t (hz ω) p.2) P := by
    have := (hZ.process.gaussian.comp_right
      fun p : (_ : Fin m) × TestOn (ballWin 0 6) => e p.1 (zbPull t (c p.1) ht.ne' p.2)).smul
      (fun _ => (t ^ 2)⁻¹)
    have e' : (fun (p : (_ : Fin m) × TestOn (ballWin 0 6)) ω => diskRead (c p.1) t (hz ω) p.2) =
        fun p ω => (t ^ 2)⁻¹ * restrictTo V (hz ω) (e p.1 (zbPull t (c p.1) ht.ne' p.2)) :=
      funext fun p => funext fun ω => hD p.1 ω p.2
    rw [e']
    exact this
  have ind : iIndepFun (fun j ω (φ : TestOn (ballWin 0 6)) => diskRead (c j) t (hz ω) φ) P := by
    refine joint.iIndepFun_of_covariance_eq_zero
      (fun j φ => ((hP j).measurable φ).aemeasurable) fun j k hjk φ ψ => ?_
    have e1 : (fun ω => diskRead (c j) t (hz ω) φ) =
        fun ω => (t ^ 2)⁻¹ * restrictTo V (hz ω) (e j (zbPull t (c j) ht.ne' φ)) :=
      funext fun ω => hD j ω φ
    have e2 : (fun ω => diskRead (c k) t (hz ω) ψ) =
        fun ω => (t ^ 2)⁻¹ * restrictTo V (hz ω) (e k (zbPull t (c k) ht.ne' ψ)) :=
      funext fun ω => hD k ω ψ
    rw [e1, e2, covariance_const_mul_left, covariance_const_mul_right, hZ.process.covariance_eq,
      zeroGFFTestCov_eq_zero_of_pieces hV (affOpens t (c j) (ballWin 0 6)).isOpen (hsub j)
        (hrest j), mul_zero, mul_zero]
    · exact (zbPull t (c j) ht.ne' φ).tsupport_subset
    · refine (zbPull t (c k) ht.ne' ψ).tsupport_subset.trans fun x hx => ⟨hsub k hx, ?_⟩
      intro hxj
      rw [affOpens_six _ ht] at hx hxj
      exact disjoint_left.1 (hd hjk) hxj hx
  rw [iIndepFun_iff_iIndep] at ind ⊢
  have : (fun j => MeasurableSpace.comap (fun ω => diskRead (c j) t (hz ω))
        (inferInstance : MeasurableSpace (Fld (ballWin 0 6)))) =
      fun j => MeasurableSpace.comap
        (fun ω (φ : TestOn (ballWin 0 6)) => diskRead (c j) t (hz ω) φ) MeasurableSpace.pi :=
    funext fun j => MeasurableSpace.comap_comp
  rw [this]
  exact ind

end

end MoT.Pf.S23_P5a
