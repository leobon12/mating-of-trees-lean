import MoT.Num.N23_ray_mom
import MoT.Num.N23_ray_ident
import MoT.Num.N23_ray_arc
import MoT.Num.N23_ray_content

/-! # 23.6, the local comparison, from its parts: the truncated first moment, the identity on rays, the arc between two
marks, and the content measures at the marks. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.N23.Piece

open MoT.N23

private theorem continuous_run' (A : Curve) : Continuous A.run := by
  have e : A.run = fun t => A.rep (projIcc (0 : ℝ) 1 zero_le_one t) := by
    funext t
    unfold Curve.run
    split_ifs with h h0
    · rw [projIcc_of_mem zero_le_one h]
    · rw [projIcc_of_le_left zero_le_one h0.le]; rfl
    · have h1 : 1 ≤ t := by
        by_contra hc
        exact h ⟨not_lt.1 h0, (not_le.1 hc).le⟩
      rw [projIcc_of_right_le zero_le_one h1]; rfl
  rw [e]
  exact A.rep.continuous.comp continuous_projIcc

private theorem continuousOn_point_of_run {A : Curve} {s : Set ℝ} (h : ∀ u ∈ s, A.run u = pt (point A u)) :
    ContinuousOn (point A) s :=
  (OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.continuousOn_iff.2
    ((continuous_run' A).continuousOn.congr fun u hu => (h u hu).symm)

theorem ray_compare_of (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (m : Curve → Measure ℝ) (hm : IsChordContent γ m)
    (hchart : type_of% @content_change_of_chart) (h5 : type_of% (n23_5 γ hγ))
    (hcov : ∀ S : Set Curve, (∀ᵐ C ∂adjLaw (γ ^ 2) 0 0, C ∈ S) → ∀ t : ℝ, ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i,
      MoT.N23.Rays.Covered S (Sfc.walk (γ ^ 2) c t i))
    (hcon : ∀ t : ℝ, ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, MoT.N23.Rays.ContactsNull (dim γ) (Sfc.walk (γ ^ 2) c t i))
    (hrays : ∀ t : ℝ, ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, ∃ μ : Measure ℝ, IsContentMeasure (dim γ) (Sfc.walk (γ ^ 2) c t i) μ)
    (y : ℕ → ℂ) (w : ℂ) (n : ℕ) (hn : 2 ≤ n) :
    ∃ A C : ℝ≥0, ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, ∀ s ∈ Sfc.markTimes c y, ∀ t ∈ Sfc.markTimes c y, c.η '' uIcc s t ⊆ Metric.ball w (1 / 10) →
      rayDist γ c s t i ≤ C * qMean γ w n A c s t i := by
  obtain ⟨A, Km, hmom⟩ := ray_mom γ hγ w n hn
  obtain ⟨Ki, hid⟩ := ray_ident γ hγ m hm hchart h5 hcov hcon y w
  refine ⟨A, Km * Ki, ?_⟩
  filter_upwards [hid, ray_arc γ hγ y, ray_content γ hγ hrays ∅ countable_empty y]
    with c hid harc hcont i s hs t ht hball
  unfold qMean rayDist qDist
  by_cases hAB : Sfc.walk (γ ^ 2) c t i = Sfc.walk (γ ^ 2) c s i
  · simp [hAB]
  simp only [ite_eq_right hAB]
  have hst : s ≠ t := fun h => hAB (by rw [h])
  set E : Set PlaneField := {h | planeArea γ h (Metric.ball 0 n) ≤ A}
  -- one ray up to the merger
  have key : ∀ p ∈ Sfc.markTimes c y, ∀ q ∈ Sfc.markTimes c y, p ≠ q → c.η '' uIcc p q ⊆ Metric.ball w (1 / 10) →
      contentOf γ (Sfc.walk (γ ^ 2) c p i)
          (Icc 0 ((Sfc.walk (γ ^ 2) c p i).merger (Sfc.walk (γ ^ 2) c q i)).1) ≤
        (Km * Ki : ℝ≥0) * ∫⁻ h in E, Sfc.wallLen γ (shiftField γ (patchCentre w) h) (Sfc.walk (γ ^ 2) c p i)
          (Icc 0 ((Sfc.walk (γ ^ 2) c p i).merger (Sfc.walk (γ ^ 2) c q i)).1) ∂coneField γ (4 - γ ^ 2) := by
    intro p hp q hq hpq hb
    obtain ⟨-, hm1, hpts⟩ := harc i p hp q hq hpq
    set P := Sfc.walk (γ ^ 2) c p i with hP
    set v := (P.merger (Sfc.walk (γ ^ 2) c q i)).1 with hv
    have hμ : IsContentMeasure (dim γ) P (contentOf γ P) :=
      Classical.epsilon_spec (hcont i p (Or.inr hp))
    set μ := contentOf γ P
    have piece : ∀ a : ℝ, 0 < a → a ≤ v → μ (Icc a v) ≤ (Km * Ki : ℝ≥0) *
        ∫⁻ h in E, Sfc.wallLen γ (shiftField γ (patchCentre w) h) P (Icc 0 v) ∂coneField γ (4 - γ ^ 2) := by
      intro a ha hav
      have hin : ∀ u ∈ Icc a v, P.run u = pt (point P u) ∧ point P u ∈ Metric.ball w (1 / 10) := by
        intro u hu
        obtain ⟨h1, h2⟩ := hpts u ⟨ha.trans_le hu.1, hu.2⟩
        exact ⟨h1, hb h2⟩
      have hpc : ContinuousOn (point P) (Icc a v) := continuousOn_point_of_run fun u hu => (hin u hu).1
      have hae : AEMeasurable (point P) (μ.restrict (Icc a v)) := hpc.aemeasurable measurableSet_Icc
      set σ := (μ.restrict (Icc a v)).map (point P) with hσ
      have huniv : σ univ = μ (Icc a v) := by
        rw [hσ, Measure.map_apply_of_aemeasurable hae MeasurableSet.univ, preimage_univ,
          Measure.restrict_apply_univ]
      have hsupp : σ (Metric.ball w (1 / 10))ᶜ = 0 := by
        rw [hσ, Measure.map_apply_of_aemeasurable hae Metric.isOpen_ball.measurableSet.compl]
        refine measure_mono_null (t := (Icc a v)ᶜ) (fun u hu h => hu (hin u h).2) ?_
        rw [Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty]
      obtain ⟨hen, hlim⟩ := hid i p hp μ hμ a v ha hav hm1.2 hin
      obtain ⟨M, hM, hle⟩ := hmom σ hsupp hen
      rw [← huniv]
      refine hle.trans ?_
      rw [ENNReal.coe_mul, mul_assoc]
      refine mul_le_mul' le_rfl ?_
      rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
      refine lintegral_mono_ae (ae_restrict_of_ae ?_)
      filter_upwards [hM, hlim] with h hM hlim
      exact (hlim _ hM).trans (mul_le_mul' le_rfl (measure_mono (Icc_subset_Icc_left ha.le)))
    -- exhaustion at the start, which has no content
    rcases hm1.1.eq_or_lt with h0 | h0
    · rw [← h0, Icc_self, hμ.diffuse]; exact zero_le
    have hU : Ioc 0 v = ⋃ k : ℕ, Icc (v / (k + 1)) v := by
      ext u
      simp only [mem_iUnion, mem_Ioc, mem_Icc]
      constructor
      · rintro ⟨hu0, huv⟩
        obtain ⟨k, hk⟩ := exists_nat_gt (v / u)
        refine ⟨k, ?_, huv⟩
        rw [div_le_iff₀ (by positivity)]
        rw [div_lt_iff₀ hu0] at hk
        nlinarith
      · rintro ⟨k, h1, h2⟩
        exact ⟨lt_of_lt_of_le (div_pos h0 (by positivity)) h1, h2⟩
    have hmono : Monotone fun k : ℕ => Icc (v / (k + 1)) v := fun k l hkl =>
      Icc_subset_Icc_left (div_le_div_of_nonneg_left h0.le (by positivity) (by exact_mod_cast Nat.succ_le_succ hkl))
    have h00 : μ (Icc 0 v) = μ (Ioc 0 v) := by
      rw [← Ioc_union_left h0.le]
      exact le_antisymm ((measure_union_le _ _).trans (by rw [hμ.diffuse, add_zero]))
        (measure_mono subset_union_left)
    rw [h00, hU, hmono.measure_iUnion]
    exact iSup_le fun k => piece _ (div_pos h0 (by positivity)) (div_le_self h0.le (by
      have := Nat.cast_nonneg (α := ℝ) k
      linarith))
  have h1 := key t ht s hs hst.symm (by rwa [uIcc_comm])
  have h2 := key s hs t ht hst hball
  have hsw : ((Sfc.walk (γ ^ 2) c s i).merger (Sfc.walk (γ ^ 2) c t i)).1 =
      ((Sfc.walk (γ ^ 2) c t i).merger (Sfc.walk (γ ^ 2) c s i)).2 := by
    rw [(harc i t ht s hs hst.symm).1]; rfl
  rw [hsw] at h2
  refine (add_le_add h1 h2).trans ?_
  rw [← mul_add]
  exact mul_le_mul' le_rfl (le_lintegral_add _ _)

end MoT.N23.Piece
