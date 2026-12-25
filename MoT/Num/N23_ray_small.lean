import MoT.Num.N23_ray_compare
import MoT.Num.N23_ray_quantum
import MoT.Num.N23_ray_triangle
import MoT.Pf.S20_N5

/-! # 23.6: the distances between the rays from the marks are finite and small for near times

From `ray_compare`, `ray_quantum` (on the disks of a countable cover) and `ray_triangle`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.N23.Piece

open MoT.N23

/-- The local form: on each disk of a countable cover, the distances between rays from near times are small. -/
theorem ray_local (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (m : Curve → Measure ℝ) (hm : IsChordContent γ m)
    (hchart : type_of% @content_change_of_chart) (h5 : type_of% (n23_5 γ hγ))
    (hcov : ∀ S : Set Curve, (∀ᵐ C ∂adjLaw (γ ^ 2) 0 0, C ∈ S) → ∀ t : ℝ, ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i,
      MoT.N23.Rays.Covered S (Sfc.walk (γ ^ 2) c t i))
    (hcon : ∀ t : ℝ, ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, MoT.N23.Rays.ContactsNull (dim γ) (Sfc.walk (γ ^ 2) c t i))
    (hrays : ∀ t : ℝ, ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, ∃ μ : Measure ℝ, IsContentMeasure (dim γ) (Sfc.walk (γ ^ 2) c t i) μ)
    (y : ℕ → ℂ) :
    ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, ∀ k : ℕ, ∀ T : ℝ, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Sfc.markTimes c y,
      ∀ t ∈ Sfc.markTimes c y,
      |s| ≤ T → |t| ≤ T → |s - t| < δ → c.η '' uIcc s t ⊆ Metric.ball (TopologicalSpace.denseSeq ℂ k) (1 / 10) →
        rayDist γ c s t i ≤ ENNReal.ofReal ε := by
  set w : ℕ → ℂ := TopologicalSpace.denseSeq ℂ with hw
  choose A C hcmp using fun (k n : ℕ) => ray_compare γ hγ m hm hchart h5 hcov hcon hrays y (w k) (n + 2) (by omega)
  have h1 : ∀ᵐ c ∂Sfc.curveLaw γ, ∀ k n : ℕ, ∀ i, ∀ s ∈ Sfc.markTimes c y, ∀ t ∈ Sfc.markTimes c y,
      c.η '' uIcc s t ⊆ Metric.ball (w k) (1 / 10) →
      rayDist γ c s t i ≤ C k n * qMean γ (w k) (n + 2) (A k n) c s t i :=
    ae_all_iff.2 fun k => ae_all_iff.2 fun n => hcmp k n
  have h2 := ae_all_iff.2 fun k : ℕ => ae_all_iff.2 fun n : ℕ => ray_quantum γ hγ y (w k) (n + 2) (A k n)
  filter_upwards [h1, h2, Sfc.curveLaw_good hγ] with c hc1 hc2 hg i k T ε hε
  have hcont : Continuous c.η := hg.1.1.1
  set z := patchCentre (w k)
  set I := Icc (min (-T) (c.through z)) (max T (c.through z))
  obtain ⟨R, hR⟩ := ((isCompact_Icc.image hcont).isBounded (s := c.η '' I)).subset_ball z
  obtain ⟨n, hn⟩ := exists_nat_gt R
  have hsub : c.η '' I ⊆ Metric.ball z ((n + 2 : ℕ) : ℝ) :=
    hR.trans (Metric.ball_subset_ball (by push_cast; linarith))
  set e : ℝ≥0 := ε.toNNReal / (C k n + 1) with he
  have he0 : 0 < e := div_pos (Real.toNNReal_pos.2 hε) (by positivity)
  obtain ⟨δ, hδ, h⟩ := hc2 k n i T hsub e he0
  refine ⟨δ, hδ, fun s hs t ht hsT htT hst hD => ?_⟩
  refine (hc1 k n i s hs t ht hD).trans ((mul_le_mul_right (h s hs t ht hsT htT hst hD) _).trans ?_)
  rw [← ENNReal.coe_mul, ENNReal.ofReal, ENNReal.coe_le_coe, he, mul_div_assoc']
  refine div_le_of_le_mul₀ zero_le zero_le ?_
  rw [mul_comm]
  gcongr
  exact le_self_add

/-- The distances between the rays from the visits of a dense list of marks are finite, and small for near times. -/
theorem ray_small (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (m : Curve → Measure ℝ) (hm : IsChordContent γ m)
    (hchart : type_of% @content_change_of_chart) (h5 : type_of% (n23_5 γ hγ))
    (hcov : ∀ S : Set Curve, (∀ᵐ C ∂adjLaw (γ ^ 2) 0 0, C ∈ S) → ∀ t : ℝ, ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i,
      MoT.N23.Rays.Covered S (Sfc.walk (γ ^ 2) c t i))
    (hcon : ∀ t : ℝ, ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, MoT.N23.Rays.ContactsNull (dim γ) (Sfc.walk (γ ^ 2) c t i))
    (hrays : ∀ t : ℝ, ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, ∃ μ : Measure ℝ, IsContentMeasure (dim γ) (Sfc.walk (γ ^ 2) c t i) μ)
    (y : ℕ → ℂ) (hy : DenseRange y) : ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, Small γ c i (Sfc.markTimes c y) := by
  filter_upwards [ray_local γ hγ m hm hchart h5 hcov hcon hrays y, ray_triangle γ hγ hrays ∅ countable_empty y,
    Sfc.curveLaw_good hγ] with c hloc htri hg i
  have hcont : Continuous c.η := hg.1.1.1
  have hdense : ∀ a b : ℝ, a < b → ∃ s ∈ Sfc.markTimes c y, s ∈ Ioo a b := fun a b hab => by
    obtain ⟨n, hn⟩ := MoT.Pf.S20_N5.marks_dense _ c hg.1.2.2 hg.1.1 hg.1.2.1 y hy a b hab
    exact ⟨_, ⟨n, rfl⟩, hn⟩
  set S' : Set ℝ := Sfc.markTimes c y with hS'd
  have small : ∀ T : ℝ, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ S', ∀ t ∈ S', |s| ≤ T → |t| ≤ T → |s - t| < δ →
      rayDist γ c s t i ≤ ENNReal.ofReal ε := fun T ε hε => by
    set w : ℕ → ℂ := TopologicalSpace.denseSeq ℂ with hw
    set U : ℕ → Set ℂ := fun k => Metric.ball (w k) (1 / 10) with hU
    have hK : IsCompact (c.η '' Icc (-T) T) := isCompact_Icc.image hcont
    have hcov : c.η '' Icc (-T) T ⊆ ⋃ k, U k := fun z _ => by
      obtain ⟨k, hk⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_dist_lt z (show (0 : ℝ) < 1 / 10 by norm_num)
      exact mem_iUnion.2 ⟨k, hk⟩
    obtain ⟨F, hF⟩ := hK.elim_finite_subcover U (fun _ => Metric.isOpen_ball) hcov
    have hcov' : c.η '' Icc (-T) T ⊆ ⋃ k : F, U k := hF.trans (by
      intro z hz
      obtain ⟨k, hk, h⟩ := mem_iUnion₂.1 hz
      exact mem_iUnion.2 ⟨⟨k, hk⟩, h⟩)
    obtain ⟨r, hr, hleb⟩ := lebesgue_number_lemma_of_metric hK (fun _ : F => Metric.isOpen_ball) hcov'
    obtain ⟨η0, hη0, hunif⟩ := Metric.uniformContinuousOn_iff.1
      (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (-T) T) hcont.continuousOn) r hr
    have hF' : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ k ∈ F, ∀ s ∈ S', ∀ t ∈ S', |s| ≤ T → |t| ≤ T → |s - t| < δ →
        c.η '' uIcc s t ⊆ U k → rayDist γ c s t i ≤ ENNReal.ofReal ε := by
      refine (eventually_all_finset F).2 fun k _ => ?_
      obtain ⟨δ, hδ, h⟩ := hloc i k T ε hε
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hδ)] with d hd s hs t ht hsT htT hst
      exact h s hs t ht hsT htT (hst.trans hd)
    obtain ⟨δ, hδF, hδ0, hδη⟩ := (hF'.and (Ioo_mem_nhdsGT hη0)).exists
    refine ⟨δ, hδ0, fun s hs t ht hsT htT hst => ?_⟩
    have hsI : s ∈ Icc (-T) T := abs_le.1 hsT
    have htI : t ∈ Icc (-T) T := abs_le.1 htT
    obtain ⟨k, hk⟩ := hleb (c.η s) (mem_image_of_mem _ hsI)
    refine hδF k k.2 s hs t ht hsT htT hst ?_
    rintro _ ⟨u, hu, rfl⟩
    refine hk (hunif u (ordConnected_Icc.uIcc_subset hsI htI hu) s hsI ?_)
    rw [Real.dist_eq]
    exact (abs_sub_left_of_mem_uIcc hu).trans_lt (by rw [abs_sub_comm]; exact hst.trans hδη)
  refine ⟨fun a ha b hb => ?_, fun T ε hε => ?_⟩
  · set T := max |a| |b| with hT
    obtain ⟨δ, hδ, h⟩ := small T 1 one_pos
    have chain : ∀ n : ℕ, ∀ a ∈ S', ∀ b ∈ S', |a| ≤ T → |b| ≤ T → |a - b| < n * (δ / 2) → rayDist γ c a b i ≠ ∞ := by
      intro n
      induction n with
      | zero =>
        intro a _ b _ _ _ hab
        rw [Nat.cast_zero, zero_mul] at hab
        exact absurd hab (abs_nonneg _).not_gt
      | succ n ih =>
        intro a ha b hb haT hbT hab
        by_cases hsmall : |a - b| < δ
        · exact ((h a ha b hb haT hbT hsmall).trans_lt ENNReal.ofReal_lt_top).ne
        obtain ⟨q, hqS, hq1, hqI, hqb⟩ : ∃ q ∈ S', |a - q| < δ ∧ q ∈ uIcc a b ∧ |q - b| < n * (δ / 2) := by
          rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul] at hab
          rcases le_total a b with hle | hle
          · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle)] at hsmall hab
            obtain ⟨q, hq, h1, h2⟩ := hdense (a + δ / 2) (a + δ) (by linarith)
            have hqb : q ≤ b := by linarith
            refine ⟨q, hq, ?_, ?_, ?_⟩
            · rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
            · rw [uIcc_of_le hle]; exact ⟨by linarith, hqb⟩
            · rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
          · rw [abs_of_nonneg (sub_nonneg.2 hle)] at hsmall hab
            obtain ⟨q, hq, h1, h2⟩ := hdense (a - δ) (a - δ / 2) (by linarith)
            have hqb : b ≤ q := by linarith
            refine ⟨q, hq, ?_, ?_, ?_⟩
            · rw [abs_of_nonneg (by linarith)]; linarith
            · rw [uIcc_of_ge hle]; exact ⟨hqb, by linarith⟩
            · rw [abs_of_nonneg (by linarith)]; linarith
        have hqT : |q| ≤ T := abs_le.2 (ordConnected_Icc.uIcc_subset (abs_le.1 haT) (abs_le.1 hbT) hqI)
        refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨?_, ?_⟩) (htri i a (Or.inr ha) q (Or.inr hqS) b (Or.inr hb))
        · exact ((h a ha q hqS haT hqT hq1).trans_lt ENNReal.ofReal_lt_top).ne
        · exact ih q hqS b hb hqT hbT hqb
    obtain ⟨n, hn⟩ := exists_nat_gt (|a - b| / (δ / 2))
    exact chain n a ha b hb (le_max_left _ _) (le_max_right _ _)
      ((div_lt_iff₀ (by positivity)).1 hn)
  · obtain ⟨δ, hδ, h⟩ := small T ε hε
    exact ⟨δ, hδ, h⟩

lemma abs_rayNet_le {γ : ℝ} {c : Contour} {s t : ℝ} {i : Side} {ε : ℝ} (hε : 0 ≤ ε)
    (h : rayDist γ c s t i ≤ ENNReal.ofReal ε) : |rayNet γ c s t i| ≤ ε := by
  unfold rayDist at h
  unfold rayNet
  dsimp only at h ⊢
  split_ifs at h ⊢ with hAB
  · simpa using hε
  set a := contentOf γ (Sfc.walk (γ ^ 2) c t i)
    (Icc 0 ((Sfc.walk (γ ^ 2) c t i).merger (Sfc.walk (γ ^ 2) c s i)).1)
  set b := contentOf γ (Sfc.walk (γ ^ 2) c s i)
    (Icc 0 ((Sfc.walk (γ ^ 2) c t i).merger (Sfc.walk (γ ^ 2) c s i)).2)
  have hfin : a + b ≠ ∞ := (h.trans_lt ENNReal.ofReal_lt_top).ne
  obtain ⟨ha, hb⟩ := ENNReal.add_ne_top.1 hfin
  have h2 := ENNReal.toReal_le_of_le_ofReal hε h
  rw [ENNReal.toReal_add ha hb] at h2
  have h3 := ENNReal.toReal_nonneg (a := a)
  have h4 := ENNReal.toReal_nonneg (a := b)
  exact abs_le.2 ⟨by linarith, by linarith⟩

lemma Small.mono {γ : ℝ} {c : Contour} {i : Side} {S S' : Set ℝ} (h : Small γ c i S') (hs : S ⊆ S') : Small γ c i S :=
  ⟨fun s a t b => h.1 s (hs a) t (hs b), fun T ε hε => by
    obtain ⟨δ, hδ, h'⟩ := h.2 T ε hε
    exact ⟨δ, hδ, fun s a t b => h' s (hs a) t (hs b)⟩⟩

lemma rayDist_self (γ : ℝ) (c : Contour) (t : ℝ) (i : Side) : rayDist γ c t t i = 0 := ite_eq_left rfl

end MoT.N23.Piece
