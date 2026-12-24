import MoT.S29N0Def

/-!
# Piece 29.N0, part A: hulls and the centered chart
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint InteractingSLE
open scoped NNReal ENNReal

namespace MoT.S29N0

variable {a : Stage} {c : Curve}

/-- The driver on the real line. -/
abbrev drv (a : Stage) : ℝ → ℝ := a.toDrive.realDriver

theorem drv_cont (h : Zip.Drives a c) : Continuous (drv a) := h.cont.comp continuous_real_toNNReal

theorem drv_zero (h : Zip.Drives a c) : drv a 0 = 0 := by simp [drv, Drive.realDriver, h.zero]

theorem gen_top (h : Zip.Drives a c) : IsGeneratingTrace a.W ⊤ a.η := h.life ▸ h.gen.1

theorem trc (h : Zip.Drives a c) : IsLoewnerTrace (drv a) (fun s : ℝ => a.η s.toNNReal) :=
  isLoewnerTrace_of_isGeneratingTrace (gen_top h)

theorem eta_cont (h : Zip.Drives a c) : Continuous a.η := Lib.N4_3Start.eta_continuous h.gen

theorem eta_im (h : Zip.Drives a c) (t : ℝ≥0) : 0 ≤ (a.η t).im := h.gen.2.1 t (by rw [h.life]; exact le_top)

theorem eta_zero (h : Zip.Drives a c) : a.η 0 = 0 := h.gen.1.1

theorem track_compact (h : Zip.Drives a c) (t : ℝ≥0) : IsCompact (a.track t) := isCompact_Icc.image (eta_cont h)

theorem track_mono {s t : ℝ≥0} (h : s ≤ t) : a.track s ⊆ a.track t := image_mono (Icc_subset_Icc_right h)

theorem hull_eq (h : Zip.Drives a c) (t : ℝ≥0) : a.toDrive.hull t = fillH (a.track t) :=
  Sec7.SideHeight.fwdHull_eq_fillH_of_isGeneratingTrace (gen_top h) ENNReal.coe_lt_top

theorem rest_subset (a : Stage) (t : ℝ≥0) : rest a t ⊆ IGBlueprint.H := fun _ hz => hz.1

theorem conf (h : Zip.Drives a c) (t : ℝ≥0) : SupercriticalConformalCovariance.IsConformalBijection (a.unzip t) QuantumZipper.H (rest a t) :=
  isConformalBijection_fwdMapInv (drv_cont h) (drv_zero h) t.coe_nonneg

theorem filling (h : Zip.Drives a c) (t : ℝ≥0) : IsFilling (a.toDrive.hull t) (a.track t) := by
  rw [hull_eq h t]; exact isFilling_fillH (track_compact h t)

theorem rest_open (h : Zip.Drives a c) (t : ℝ≥0) : IsOpen (rest a t) :=
  QuantumZipper.FwdHolo.isOpen_compl_fwdHull (drv_cont h) t.coe_nonneg

theorem rest_comp (h : Zip.Drives a c) (t : ℝ≥0) : ∃ z ∈ rest a t, connectedComponentIn (IGBlueprint.H \ a.track t) z = rest a t :=
  (filling h t).1

theorem rest_off (h : Zip.Drives a c) (t : ℝ≥0) : rest a t ⊆ IGBlueprint.H \ a.track t := by
  obtain ⟨z, -, hz⟩ := rest_comp h t
  rw [← hz]; exact connectedComponentIn_subset _ _

theorem rest_conn (h : Zip.Drives a c) (t : ℝ≥0) : IsPreconnected (rest a t) := by
  obtain ⟨z, -, hz⟩ := rest_comp h t
  rw [← hz]; exact isPreconnected_connectedComponentIn

/-- A connected set off the chord before `t` which meets `D_t` lies in `D_t`. -/
theorem conn_subset (h : Zip.Drives a c) {t : ℝ≥0} {S : Set ℂ} (hS : IsPreconnected S) (h1 : S ⊆ IGBlueprint.H \ a.track t)
    {z : ℂ} (hz : z ∈ S) (hz' : z ∈ rest a t) : S ⊆ rest a t := by
  obtain ⟨w, -, hw⟩ := rest_comp h t
  rw [← hw] at hz' ⊢
  rw [connectedComponentIn_eq hz']
  exact hS.subset_connectedComponentIn hz h1

theorem rest_isComp (h : Zip.Drives a c) (t : ℝ≥0) : IsComp (IGBlueprint.H \ a.track t) (rest a t) := by
  obtain ⟨z, h1, h2⟩ := rest_comp h t
  exact ⟨z, rest_off h t h1, h2.symm⟩

theorem other_bounded (h : Zip.Drives a c) (t : ℝ≥0) {U : Set ℂ} (hU : IsComp (IGBlueprint.H \ a.track t) U)
    (hne : U ≠ rest a t) : Bornology.IsBounded U := by
  obtain ⟨z, hz, rfl⟩ := hU
  have h1 : z ∉ rest a t := fun h1 => hne <| by
    obtain ⟨w, -, hw⟩ := rest_comp h t
    rw [← hw] at h1 ⊢
    exact (connectedComponentIn_eq h1).symm
  have h2 : z ∈ a.toDrive.hull t := by by_contra h2; exact h1 ⟨hz.1, h2⟩
  have hcl := (track_compact h t).isClosed.closure_eq
  rw [hull_eq h t] at h2
  obtain ⟨-, h3 | h3⟩ := h2
  · rw [hcl] at h3; exact absurd h3 hz.2
  · rwa [hcl] at h3

theorem rest_ssubset (h : Zip.Drives a c) {s t : ℝ≥0} (hst : s < t) : rest a t ⊂ rest a s := by
  have h1 := QuantumZipper.RS.fwdHull_ssubset (drv_cont h) (drv_zero h) s.coe_nonneg (NNReal.coe_lt_coe.2 hst)
  refine ⟨fun z hz => ⟨hz.1, fun h2 => hz.2 (h1.1 h2)⟩, fun h2 => h1.2 fun z hz => ?_⟩
  by_contra h3
  exact (h2 ⟨(QuantumZipper.fwdHull_mono.2 _ hz), h3⟩).2 hz

theorem rest_anti (h : Zip.Drives a c) {s t : ℝ≥0} (hst : s ≤ t) : rest a t ⊆ rest a s := by
  rcases hst.eq_or_lt with rfl | h1
  · exact Subset.rfl
  · exact (rest_ssubset h h1).1

/-! ## The boundary values -/

theorem cl_eq : {z : ℂ | 0 ≤ z.im} = QuantumZipper.Hbar := rfl

theorem bdry (h : Zip.Drives a c) (t : ℝ≥0) : HasBdryLimits (a.unzip t) :=
  (trc h).hasBdryLimits (drv_cont h) (drv_zero h) t.coe_nonneg

theorem gBar_tendsto (h : Zip.Drives a c) (t : ℝ≥0) {z : ℂ} (hz : 0 ≤ z.im) :
    Tendsto (a.unzip t) (𝓝[IGBlueprint.H] z) (𝓝 (gBar a t z)) := (bdry h t).tendsto hz

theorem gBar_cont (h : Zip.Drives a c) (t : ℝ≥0) : ContinuousOn (gBar a t) {z | 0 ≤ z.im} := (bdry h t).continuousOn

theorem gBar_eq (h : Zip.Drives a c) (t : ℝ≥0) : EqOn (gBar a t) (a.unzip t) IGBlueprint.H := fun _ hz =>
  extendFrom_H_eq (conf h t).1.continuousOn hz

theorem gBar_real (h : Zip.Drives a c) (t : ℝ≥0) {z : ℂ} (hz : z.im = 0) : gBar a t z ∉ rest a t :=
  (trc h).extendFrom_not_mem (drv_cont h) (drv_zero h) t.coe_nonneg hz

theorem unzip_bound (h : Zip.Drives a c) (t : ℝ≥0) : ∃ C : ℝ, ∀ z ∈ IGBlueprint.H, ‖a.unzip t z - z‖ ≤ C :=
  exists_norm_fwdMapInv_sub_le (drv_cont h) (drv_zero h) t.coe_nonneg

theorem mem_clH {z : ℂ} (hz : 0 ≤ z.im) : z ∈ closure IGBlueprint.H := by
  show z ∈ closure QuantumZipper.H
  rw [closure_H]; exact hz

theorem gBar_mem_closure (h : Zip.Drives a c) (t : ℝ≥0) {z : ℂ} (hz : 0 ≤ z.im) : gBar a t z ∈ closure (rest a t) := by
  have : (𝓝[IGBlueprint.H] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (mem_clH hz)
  exact mem_closure_of_tendsto (gBar_tendsto h t hz) (eventually_mem_nhdsWithin.mono fun w hw => (conf h t).2.mapsTo hw)

theorem gBar_bound (h : Zip.Drives a c) (t : ℝ≥0) : ∃ C : ℝ, ∀ z : ℂ, 0 ≤ z.im → ‖gBar a t z - z‖ ≤ C := by
  obtain ⟨C, hC⟩ := unzip_bound h t
  refine ⟨C, fun z hz => ?_⟩
  have : (𝓝[IGBlueprint.H] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (mem_clH hz)
  exact le_of_tendsto ((gBar_tendsto h t hz).sub (tendsto_id.mono_left nhdsWithin_le_nhds)).norm
    (eventually_mem_nhdsWithin.mono fun w hw => hC w hw)

theorem gBar_image (h : Zip.Drives a c) (t : ℝ≥0) : gBar a t '' {z | 0 ≤ z.im} = closure (rest a t) := by
  refine Subset.antisymm (by rintro _ ⟨z, hz, rfl⟩; exact gBar_mem_closure h t hz) fun p hp => ?_
  obtain ⟨C, hC⟩ := unzip_bound h t
  obtain ⟨q, hq, hqp⟩ := mem_closure_iff_seq_limit.1 hp
  choose w hw hwq using fun n => (conf h t).2.surjOn (hq n)
  obtain ⟨R, hR⟩ : BddAbove (range fun n => ‖q n‖) := hqp.norm.bddAbove_range
  have h1 : ∀ n, w n ∈ Metric.closedBall (0 : ℂ) (R + C) ∩ {z | 0 ≤ z.im} := fun n => by
    refine ⟨?_, le_of_lt (show 0 < (w n).im from hw n)⟩
    have h2 := hC _ (hw n)
    rw [hwq n] at h2
    have h3 : ‖q n‖ ≤ R := hR ⟨n, rfl⟩
    rw [mem_closedBall_zero_iff]
    linarith [norm_sub_norm_le (w n) (q n), norm_sub_rev (w n) (q n)]
  have hK : IsCompact (Metric.closedBall (0 : ℂ) (R + C) ∩ {z | 0 ≤ z.im}) :=
    (isCompact_closedBall _ _).inter_right QuantumZipper.isClosed_Hbar
  obtain ⟨z, hz, φ, hφ, hlim⟩ := hK.tendsto_subseq h1
  refine ⟨z, hz.2, tendsto_nhds_unique (((gBar_cont h t) z hz.2).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n => (h1 _).2⟩)) ?_⟩
  refine (hqp.comp hφ.tendsto_atTop).congr fun n => ?_
  show q (φ n) = gBar a t (w (φ n))
  rw [gBar_eq h t (hw _), hwq]

theorem gBar_zero (h : Zip.Drives a c) (t : ℝ≥0) : gBar a t 0 = a.η t := by
  have h1 := (trc h).loewnerTip_eq (drv_cont h) (drv_zero h) t.coe_nonneg
  rw [Real.toNNReal_coe] at h1; exact h1

/-- A point of the closure of `D_t` in the half-plane is in `D_t` or on the chord before `t`. -/
theorem closure_rest (h : Zip.Drives a c) {t : ℝ≥0} {z : ℂ} (hz : z ∈ closure (rest a t)) (hH : z ∈ IGBlueprint.H) :
    z ∈ rest a t ∨ z ∈ a.track t := by
  by_contra hn
  push Not at hn
  have ho : IsOpen (IGBlueprint.H \ a.track t) := QuantumZipper.isOpen_H.sdiff (track_compact h t).isClosed
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 ho z ⟨hH, hn.2⟩
  obtain ⟨w, hw, hwz⟩ := Metric.mem_closure_iff.1 hz ε hε
  refine hn.1 (conn_subset h (convex_ball z ε).isPreconnected hb (z := w) ?_ hw (Metric.mem_ball_self hε))
  rw [Metric.mem_ball, dist_comm]; exact hwz

theorem closure_rest_im (a : Stage) (t : ℝ≥0) {z : ℂ} (hz : z ∈ closure (rest a t)) : 0 ≤ z.im :=
  closure_minimal (t := {z : ℂ | 0 ≤ z.im}) (fun w hw => le_of_lt (show 0 < w.im from hw.1)) QuantumZipper.isClosed_Hbar hz

theorem ctr_unzip (h : Zip.Drives a c) (t : ℝ≥0) {z : ℂ} (hz : z ∈ IGBlueprint.H) : a.centered t (a.unzip t z) = z :=
  QuantumZipper.RS.fwdMap_fwdMapInv (drv_cont h) (drv_zero h) t.coe_nonneg hz

theorem unzip_ctr (h : Zip.Drives a c) (t : ℝ≥0) {z : ℂ} (hz : z ∈ rest a t) : a.unzip t (a.centered t z) = z :=
  QuantumZipper.RS.fwdMapInv_fwdMap (drv_cont h) (drv_zero h) t.coe_nonneg hz

theorem unzip_conf (h : Zip.Drives a c) (t : ℝ≥0) : Conf (a.unzip t) hWin hWin where
  diff := (conf h t).1
  inj := (conf h t).2.injOn
  maps _ hz := ((conf h t).2.mapsTo hz).1

/-- **The centered chart.** -/
theorem chart_all (h : Zip.Drives a c) (t : ℝ≥0) :
    (Conf (a.unzip t) hWin hWin ∧ BijOn (a.unzip t) IGBlueprint.H (rest a t) ∧
      ∃ C : ℝ, ∀ z ∈ IGBlueprint.H, ‖a.unzip t z - z‖ ≤ C) ∧
    (EqOn (gBar a t) (a.unzip t) IGBlueprint.H ∧ ContinuousOn (gBar a t) {z | 0 ≤ z.im} ∧
      (∀ z : ℂ, 0 ≤ z.im → Tendsto (a.unzip t) (𝓝[IGBlueprint.H] z) (𝓝 (gBar a t z))) ∧
      gBar a t '' {z | 0 ≤ z.im} = closure (rest a t)) ∧
    (gBar a t 0 = a.η t ∧ ∀ x : ℝ, gBar a t x ∉ rest a t ∧ (gBar a t x ∈ a.track t ∨ (gBar a t x).im = 0)) ∧
    (∀ z ∈ IGBlueprint.H, a.centered t (a.unzip t z) = z) ∧ ∀ z ∈ rest a t, a.unzip t (a.centered t z) = z := by
  refine ⟨⟨unzip_conf h t, (conf h t).2, unzip_bound h t⟩,
    ⟨gBar_eq h t, gBar_cont h t, fun z hz => gBar_tendsto h t hz, gBar_image h t⟩,
    ⟨gBar_zero h t, fun x => ?_⟩, fun z hz => ctr_unzip h t hz, fun z hz => unzip_ctr h t hz⟩
  have h1 := gBar_real h t (z := (x : ℂ)) (Complex.ofReal_im x)
  have h2 := gBar_mem_closure h t (z := (x : ℂ)) (Complex.ofReal_im x).ge
  refine ⟨h1, ?_⟩
  rcases (closure_rest_im a t h2).eq_or_lt with h3 | h3
  · exact Or.inr h3.symm
  · exact Or.inl ((closure_rest h h2 h3).resolve_left h1)

/-! ## The chord after `t` -/

theorem tail_eta_im (h : Zip.Drives a c) (t u : ℝ≥0) : 0 ≤ ((tail a t).η u).im :=
  ((trc h).extendFrom_shift_tip (drv_cont h) (drv_zero h) t.coe_nonneg u.coe_nonneg).1

theorem gBar_tail (h : Zip.Drives a c) (t u : ℝ≥0) : gBar a t ((tail a t).η u) = a.η (t + u) := by
  have h1 := ((trc h).extendFrom_shift_tip (drv_cont h) (drv_zero h) t.coe_nonneg u.coe_nonneg).2.1
  have h2 : ((t : ℝ) + u).toNNReal = t + u := by rw [← NNReal.coe_add, Real.toNNReal_coe]
  simp only [h2] at h1; exact h1

theorem after_closure (h : Zip.Drives a c) {s t : ℝ≥0} (hst : s ≤ t) : a.η t ∈ closure (rest a s) := by
  rw [← add_tsub_cancel_of_le hst, ← gBar_tail h]
  exact gBar_mem_closure h s (tail_eta_im h s _)

end MoT.S29N0
