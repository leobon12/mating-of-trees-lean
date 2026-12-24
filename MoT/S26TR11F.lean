import MoT.S26TR11A
import MoT.S26TR11Def

/-!
# 26.Tr11, part F: the curve of the timed disk is the only solution of `Tm`
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric IGBlueprint IGBlueprint.Lib
open scoped ENNReal NNReal unitInterval
open QuantumZipper.CA (realMobius)

namespace MoT.S26TR11

open MoT.Sfc MoT.Sk26 MoT.Lev MoT.Pf.S24_N10

variable {γ : ℝ} {h : PlaneField} {η : Contour} {a b : ℝ} {q : TDisk} {c : C(ℝ, ℂ)} {y : Sol}

theorem out_apply (G : C(HH, ℂ)) (z : HH) : out G z = G z := dite_eq_left z.2

theorem area_occ' (H : IsTimedDisk γ h η a b q) : qArea γ q.1 = S26TR7.occ (b - a).toNNReal q.2 := by
  rw [area_occ H, S26TR7.occ]
  congr 2
  ext u
  exact (Real.le_toNNReal_iff_coe_le (sub_pos.2 H.lt).le).symm

/-- **There is a solution.** -/
theorem exists_tm (H : IsTimedDisk γ h η a b q) (hc : ∀ t, c t = η.η t) : ∃ G, Tm (c, a, b - a) (G, q.2) := by
  obtain ⟨G₀, hG, hf, hl⟩ := H.chart
  have hL : 0 < b - a := sub_pos.2 H.lt
  set U : Set ℂ := points (win (η.interval a b)) with hU
  have hG1 : Extended G₀ half (pt '' U) := hG
  have hpole : pole ∉ pt '' U := by
    rintro ⟨w, -, hw⟩
    exact OnePoint.coe_ne_infty w hw
  obtain ⟨k, l⟩ := S34J1.chart_local hG1
  let G : C(HH, ℂ) := ⟨fun z => localCoord G₀ z, k.1.continuousOn.comp_continuous continuous_subtype_val fun z => z.2⟩
  have hsur : ∀ p ∈ closure half, ∃ u : ℝ≥0, (u : ℝ) ≤ b - a ∧ q.2 u = p := fun p hp => by
    rw [← H.onto] at hp; exact hp
  refine ⟨G, hL, ?_, fun z w hzw => ?_, fun u => ?_, H.start, fun u => ?_, fun n => ?_, fun u z hu hz => ?_, fun u r hr hu hk => ?_, ?_, ?_⟩
  · refine k.1.congr fun z hz => ?_
    exact dite_eq_left (show 0 < z.im from hz)
  · exact Subtype.ext (k.2.injOn z.2 w.2 hzw)
  · rcases le_total (u : ℝ) (b - a) with h3 | h3
    · rw [← H.onto]; exact mem_image_of_mem _ h3
    · show q.2 u ∈ _
      rw [H.stop u h3, ← H.onto]; exact mem_image_of_mem _ (Real.coe_toNNReal _ hL.le).le
  · refine H.stop _ ?_
    show b - a ≤ (((b - a).toNNReal + u : ℝ≥0) : ℝ)
    rw [NNReal.coe_add, Real.coe_toNNReal _ hL.le]
    linarith [u.2]
  · exact hsur _ (subset_closure ⟨_, (TopologicalSpace.denseSeq HH n).2, rfl⟩)
  · refine OnePoint.coe_injective (?_ : pt (localCoord G₀ z) = pt (c (a + u)))
    have hz' : q.2 u = pt (z : ℂ) := hz
    rw [← l z z.2, ← hz', hl u hu, hc]
  · by_contra hn
    have h1 : q.2 u ∈ closure half := by rw [← H.onto]; exact mem_image_of_mem _ hu
    refine Pf.S19_N19_U.chart_outside hG1 hpole h1 hn ?_
    rw [hl u hu]
    refine ⟨_, ?_, rfl⟩
    show η.η (a + u) ∈ interior (η.interval a b)
    refine mem_interior_iff_mem_nhds.2 (mem_of_superset (closedBall_mem_nhds _ hr) fun w hw => ?_)
    have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
    obtain ⟨v, hv⟩ := hk ⟨(w - η.η (a + u)) / r, by
      rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_le_one hr]
      exact mem_closedBall_iff_norm.1 hw⟩
    have hv' : c (a + v * (b - a)) = c (a + u) + r * ((w - η.η (a + u)) / r) := hv
    rw [hc, hc, mul_div_cancel₀ _ hrc, add_sub_cancel] at hv'
    exact ⟨a + v * (b - a), ⟨by nlinarith [v.2.1], by nlinarith [v.2.2]⟩, hv'⟩
  · have h2 := H.bdry
    simp only [← Real.le_toNNReal_iff_coe_le hL.le] at h2
    exact h2
  · show IsBalanced (S26TR7.occ (b - a).toNNReal q.2)
    rw [← area_occ' H]; exact H.centred

/-- The chart of a solution is onto the interior of the image. -/
theorem Tm.chartOn (T : Tm (c, a, b - a) y) (hc : ∀ t, c t = η.η t) : S34J1.ChartOn (out y.1) (points (win (η.interval a b))) := by
  have hL : 0 < b - a := T.pos
  have hinj : InjOn (out y.1) {z | 0 < z.im} := fun z hz w hw e => by
    have := T.inj (a₁ := ⟨z, hz⟩) (a₂ := ⟨w, hw⟩) (by rw [← out_apply, ← out_apply]; exact e)
    exact congrArg Subtype.val this
  -- the curve is onto
  have hall : ∀ z : HH, ∃ u : ℝ≥0, (u : ℝ) ≤ b - a ∧ y.2 u = pt (z : ℂ) := by
    have hK : IsCompact (y.2 '' {u : ℝ≥0 | (u : ℝ) ≤ b - a}) := by
      refine IsCompact.image ?_ y.2.continuous
      have : {u : ℝ≥0 | (u : ℝ) ≤ b - a} = Icc 0 (b - a).toNNReal := by
        ext u; simp [Real.le_toNNReal_iff_coe_le hL.le]
      rw [this]; exact isCompact_Icc
    have cp : Continuous fun z : HH => (pt (z : ℂ) : Sph) := OnePoint.continuous_coe.comp continuous_subtype_val
    have h1 : IsClosed ((fun z : HH => (pt (z : ℂ) : Sph)) ⁻¹' (y.2 '' {u : ℝ≥0 | (u : ℝ) ≤ b - a})) := hK.isClosed.preimage cp
    intro z
    have h2 : closure (range (TopologicalSpace.denseSeq HH)) ⊆ (fun z : HH => (pt (z : ℂ) : Sph)) ⁻¹' (y.2 '' {u : ℝ≥0 | (u : ℝ) ≤ b - a}) :=
      closure_minimal (by rintro _ ⟨n, rfl⟩; exact T.onto n) h1
    exact h2 ((TopologicalSpace.denseRange_denseSeq HH) z)
  have hopen : IsOpen (out y.1 '' {z | 0 < z.im}) :=
    QuantumZipper.CA.isOpen_image_of_injOn' (isOpen_lt continuous_const Complex.continuous_im) T.hol hinj
  refine ⟨T.hol, ?_, hinj, ?_⟩
  · intro z hz
    refine interior_maximal ?_ hopen (mem_image_of_mem _ hz)
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨u, hu, huw⟩ := hall ⟨w, hw⟩
    have h1 := T.lift u ⟨w, hw⟩ hu huw
    rw [← out_apply] at h1
    have h1' : out y.1 w = c (a + u) := h1
    rw [h1', hc]
    exact ⟨a + u, ⟨by linarith [u.2], by linarith⟩, rfl⟩
  · intro w hw
    have hw' : w ∈ interior (η.interval a b) := hw
    obtain ⟨t, ht, htw⟩ := interior_subset hw'
    obtain ⟨r, hr, hrs⟩ := nhds_basis_closedBall.mem_iff.1 (mem_interior_iff_mem_nhds.1 hw')
    have hu : ((t - a).toNNReal : ℝ) = t - a := Real.coe_toNNReal _ (sub_nonneg.2 ht.1)
    have hu' : ((t - a).toNNReal : ℝ) ≤ b - a := by rw [hu]; linarith [ht.2]
    have hcu : c (a + (t - a).toNNReal) = w := by rw [hu, add_sub_cancel, hc, htw]
    obtain ⟨z, hz, hzu⟩ := T.inner (t - a).toNNReal r hr hu' fun k => by
      have h1 : w + r * (k : ℂ) ∈ η.interval a b := hrs (by
        rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
        exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.1 k.2))
      obtain ⟨s, hs, hse⟩ := h1
      refine ⟨⟨(s - a) / (b - a), div_nonneg (sub_nonneg.2 hs.1) hL.le, (div_le_one hL).2 (by linarith [hs.2])⟩, ?_⟩
      show c (a + (s - a) / (b - a) * (b - a)) = c (a + (t - a).toNNReal) + r * k
      rw [div_mul_cancel₀ _ hL.ne', add_sub_cancel, hc, hcu, ← hse]
    refine ⟨z, hz, ?_⟩
    have h2 := T.lift _ ⟨z, hz⟩ hu' hzu.symm
    rw [← out_apply] at h2
    exact h2.trans hcu

/-- **The solution is the curve of the timed disk.** -/
theorem Tm.eq (T : Tm (c, a, b - a) y) (hc : ∀ t, c t = η.η t) (H : IsTimedDisk γ h η a b q) : y.2 = q.2 := by
  obtain ⟨G₀, hG, hf, hl⟩ := H.chart
  have hL : 0 < b - a := sub_pos.2 H.lt
  obtain ⟨k, l⟩ := S34J1.chart_local (U := points (win (η.interval a b))) hG
  have k' := T.chartOn hc
  obtain ⟨p, m, r, s, hdet, hE⟩ := S34J1.mob_between k' k
  obtain ⟨S, hS⟩ := N25_6Land.mob_homeo hdet
  have hM : ∀ z ∈ IGBlueprint.H, realMobius p m r s z ∈ IGBlueprint.H := fun z hz => QuantumZipper.CA.realMobius_mem_H hdet hz
  have hle : ∀ u : ℝ≥0, (u : ℝ) ≤ b - a ↔ u ≤ (b - a).toNNReal := fun u => (Real.le_toNNReal_iff_coe_le hL.le).symm
  have hall : ∀ u : ℝ≥0, (u : ℝ) ≤ b - a → y.2 u = S (q.2 u) := fun u hu => by
    have h1 : leb {u : ℝ≥0 | u ≤ (b - a).toNNReal ∧ u ∉ {u | q.2 u ∈ half ∧ y.2 u ∈ half}} = 0 := by
      have h2 := H.bdry
      simp only [hle] at h2
      refine measure_mono_null (fun u hu => ?_) (measure_union_null h2 T.bdry)
      by_cases h3 : q.2 u ∈ half
      · exact Or.inr ⟨hu.1, fun h4 => hu.2 ⟨h3, h4⟩⟩
      · exact Or.inl ⟨hu.1, h3⟩
    have h2 := S26DU.dense_times (Real.toNNReal_pos.2 hL) h1 ((hle u).1 hu)
    refine closure_minimal (t := {u | y.2 u = S (q.2 u)}) ?_ (isClosed_eq y.2.continuous (S.continuous.comp q.2.continuous)) h2
    rintro w ⟨⟨⟨z, hz, hzw⟩, z', hz', hzw'⟩, hw⟩
    have hw' := (hle w).2 hw
    have h3 := T.lift w ⟨z', hz'⟩ hw' hzw'.symm
    rw [← out_apply] at h3
    have h3 : out y.1 z' = c (a + w) := h3
    have h4 : localCoord G₀ z = c (a + w) := OnePoint.coe_injective (by
      have := hl w hw'
      rw [← hzw, l z hz, ← hc] at this
      exact this)
    have h5 : out y.1 z' = out y.1 (realMobius p m r s z) := by rw [h3, ← h4]; exact hE hz
    have h6 := k'.2.injOn hz' (hM z hz) h5
    show y.2 w = S (q.2 w)
    rw [← hzw, ← hzw', h6]
    exact (hS z hz).symm
  have h0 : S pole = pole := by
    have := hall 0 (by simpa using hL.le)
    rwa [H.start, T.zero, eq_comm] at this
  obtain ⟨c₀, t, hc0, hA⟩ := S26DU.affine_of_pole hdet hS h0
  -- the occupations
  have hoc : S26TR7.occ (b - a).toNNReal y.2 = (S26TR7.occ (b - a).toNNReal q.2).map (chart c₀ t) := by
    unfold S26TR7.occ
    rw [Measure.map_map (continuous_chart_map _ _).measurable (S26TR7.measurable_val q.2)]
    refine Measure.map_congr ?_
    have h2 := H.bdry
    simp only [hle] at h2
    refine (ae_restrict_iff' measurableSet_Iic).2 ((measure_eq_zero_iff_ae_notMem.1 h2).mono fun u hu hle' => ?_)
    obtain ⟨z, hz, hzu⟩ : q.2 u ∈ half := by by_contra hn; exact hu ⟨hle', hn⟩
    show value (y.2 u) = chart c₀ t (value (q.2 u))
    rw [hall u ((hle u).2 hle'), ← hzu]
    exact congrArg value (hA z hz)
  obtain ⟨-, -, huq⟩ := existsUnique_chart _ H.area
  have hid : chart 1 0 = id := funext fun z => by simp [chart]
  have e1 := huq c₀ t hc0 (by rw [area_occ' H, ← hoc]; exact T.bal)
  have e2 := huq 1 0 one_pos (by rw [hid, Measure.map_id]; exact H.centred)
  obtain rfl : c₀ = 1 := e1.1.trans e2.1.symm
  obtain rfl : t = 0 := e1.2.trans e2.2.symm
  rw [hid] at hA
  have hSi : ∀ x ∈ closure half, S x = x := fun x hx => by
    refine closure_minimal ?_ (isClosed_eq S.continuous continuous_id) hx
    rintro _ ⟨z, hz, rfl⟩
    exact hA z hz
  have hI : ∀ u : ℝ≥0, (u : ℝ) ≤ b - a → y.2 u = q.2 u := fun u hu => by
    rw [hall u hu, hSi _ (H.onto ▸ mem_image_of_mem _ hu)]
  refine ContinuousMap.ext fun u => ?_
  rcases le_total (u : ℝ) (b - a) with h3 | h3
  · exact hI u h3
  · have h4 : (b - a).toNNReal ≤ u := Real.toNNReal_le_iff_le_coe.2 h3
    have h5 := T.stop (u - (b - a).toNNReal)
    have h6 : y.2 ((b - a).toNNReal + (u - (b - a).toNNReal)) = y.2 (b - a).toNNReal := h5
    rw [add_tsub_cancel_of_le h4] at h6
    rw [H.stop u h3, h6]
    exact hI _ (Real.coe_toNNReal _ hL.le).le

end MoT.S26TR11
