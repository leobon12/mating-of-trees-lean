import MoT.S29N0A

/-!
# Piece 29.N0, part B: the continuation, visits, components
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint InteractingSLE
open scoped NNReal ENNReal

namespace MoT.S29N0

variable {a : Stage} {c : Curve}

/-! ## The continuation is a chord in capacity time -/

theorem drv_tail (a : Stage) (t : ℝ≥0) {r : ℝ} (hr : 0 ≤ r) :
    drv (tail a t) r = QuantumZipper.RS.shiftDrive (drv a) t r := by
  have hadd : ((t : ℝ) + r).toNNReal = t + r.toNNReal := by rw [Real.toNNReal_add t.coe_nonneg hr, Real.toNNReal_coe]
  change a.W (t + r.toNNReal) - a.W t = a.W ((t : ℝ) + r).toNNReal - a.W (t : ℝ).toNNReal
  rw [hadd, Real.toNNReal_coe]

theorem tail_W_cont (h : Zip.Drives a c) (t : ℝ≥0) : Continuous (tail a t).W :=
  (h.cont.comp (continuous_const.add continuous_id)).sub continuous_const

theorem tail_W_zero (a : Stage) (t : ℝ≥0) : (tail a t).W 0 = 0 := by
  change a.W (t + 0) - a.W t = 0
  rw [add_zero, sub_self]

theorem tail_eta_cont (h : Zip.Drives a c) (t : ℝ≥0) : Continuous (tail a t).η :=
  ((trc h).isLoewnerTrace_shift_and_extendFrom (drv_cont h) (drv_zero h) t.coe_nonneg).1.2.1.comp_continuous
    NNReal.continuous_coe fun u => u.coe_nonneg

theorem tendsto_pole (η : ℝ≥0 → ℂ) : Tendsto (pt ∘ η) atTop (𝓝 pole) ↔ Tendsto η atTop (cocompact ℂ) := by
  change Tendsto (((↑) : ℂ → OnePoint ℂ) ∘ η) atTop (𝓝 (OnePoint.infty : OnePoint ℂ)) ↔ _
  rw [← tendsto_comap_iff, OnePoint.comap_coe_nhds_infty, Filter.coclosedCompact_eq_cocompact]

theorem tail_gen (h : Zip.Drives a c) (t : ℝ≥0) : (tail a t).generated := by
  have hsh := ((trc h).isLoewnerTrace_shift_and_extendFrom (drv_cont h) (drv_zero h) t.coe_nonneg).1
  have hη := tail_eta_cont h t
  refine ⟨⟨by simpa [tail] using hsh.1, hη.continuousOn, fun u _ => ?_⟩, fun u _ => tail_eta_im h t u,
    fun u hu => absurd hu (not_le.2 ENNReal.coe_lt_top), fun _ => ?_⟩
  · have hhull : QuantumZipper.fwdHull (fun s : ℝ => (tail a t).W s.toNNReal) (u : ℝ) =
        QuantumZipper.fwdHull (QuantumZipper.RS.shiftDrive (drv a) t) (u : ℝ) :=
      fwdHull_eq_of_eqOn u.coe_nonneg (lt_add_one (u : ℝ)) fun r hr => drv_tail a t hr.1
    have himg : loewnerTip (QuantumZipper.RS.shiftDrive (drv a) t) '' Icc 0 (u : ℝ) = (tail a t).η '' Icc 0 u := by
      ext z
      constructor
      · rintro ⟨r, hr, rfl⟩
        refine ⟨r.toNNReal, ⟨zero_le, Real.toNNReal_le_iff_le_coe.2 hr.2⟩, ?_⟩
        change loewnerTip _ ((r.toNNReal : ℝ≥0) : ℝ) = loewnerTip _ r
        rw [Real.coe_toNNReal r hr.1]
      · rintro ⟨v, hv, rfl⟩
        exact ⟨v, ⟨v.coe_nonneg, NNReal.coe_le_coe.2 hv.2⟩, rfl⟩
    rw [hhull, hsh.2.2 u u.coe_nonneg, himg]
    exact isFilling_fillH (isCompact_Icc.image hη)
  · have hS : Tendsto (fun u : ℝ≥0 => a.η (t + u)) atTop (cocompact ℂ) :=
      ((tendsto_pole a.η).1 (h.gen.2.2.2 h.life)).comp
        (tendsto_atTop_mono (fun u : ℝ≥0 => (le_add_self : u ≤ t + u)) tendsto_id)
    refine (tendsto_pole _).2 (hasBasis_cocompact.tendsto_right_iff.2 fun C hC => ?_)
    have himg : IsCompact (gBar a t '' (C ∩ {z | 0 ≤ z.im})) :=
      (hC.inter_right QuantumZipper.isClosed_Hbar).image_of_continuousOn ((gBar_cont h t).mono inter_subset_right)
    filter_upwards [hS himg.compl_mem_cocompact] with u hu huC
    exact hu ⟨(tail a t).η u, ⟨huC, tail_eta_im h t u⟩, gBar_tail h t u⟩

theorem gBar_id (h : Zip.Drives a c) {z : ℂ} (hz : 0 ≤ z.im) : gBar a 0 z = z := by
  have : (𝓝[IGBlueprint.H] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (mem_clH hz)
  refine tendsto_nhds_unique (gBar_tendsto h 0 hz) ((tendsto_id.mono_left nhdsWithin_le_nhds).congr' ?_)
  exact eventually_mem_nhdsWithin.mono fun w hw => (Zip.unzip_zero h hw).symm

theorem tail_zero_eta (h : Zip.Drives a c) : (tail a 0).η = a.η := by
  funext u
  rw [← gBar_id h (tail_eta_im h 0 u), gBar_tail h, zero_add]

theorem drives_tail (h : Zip.Drives a c) (t : ℝ≥0) : Zip.Drives (tail a t) (a.liftedFuture t) where
  gen := tail_gen h t
  life := rfl
  cont := tail_W_cont h t
  zero := tail_W_zero a t
  path := by
    rcases eq_zero_or_pos t with rfl | ht
    · rw [Zip.liftedFuture_zero h, ← h.path]
      have h1 : (tail a 0).fromTime = a.fromTime := by
        have h2 : (tail a 0).endPoint = a.endPoint := by
          unfold Stage.endPoint; rw [ite_eq_left h.life]; exact ite_eq_left rfl
        unfold Stage.fromTime
        rw [tail_zero_eta h, h2]
      unfold Stage.path; rw [h1]
    · exact (Lib.N4_6Lifted.liftedFuture_eq h.gen (tail_gen h t) h.cont (tail_W_cont h t) h.zero (tail_W_zero a t) ht
        (h.life ▸ ENNReal.coe_lt_top) (by rw [h.life]; exact (ENNReal.top_sub_coe).symm) fun _ _ => rfl).symm

/-! ## Charts one after the other -/

theorem unzip_tail (a : Stage) (t u : ℝ≥0) :
    (tail a t).unzip u = QuantumZipper.fwdMapInv (QuantumZipper.RS.shiftDrive (drv a) t) u :=
  fwdMapInv_eq_of_eqOn u.coe_nonneg (lt_add_one (u : ℝ)) fun _ hr => drv_tail a t hr.1

theorem unzip_add (h : Zip.Drives a c) (t u : ℝ≥0) {z : ℂ} (hz : z ∈ IGBlueprint.H) :
    a.unzip (t + u) z = a.unzip t ((tail a t).unzip u z) := by
  rw [unzip_tail]
  have := QuantumZipper.RS.fwdMapInv_add_shift (drv_cont h) (drv_zero h) t.coe_nonneg u.coe_nonneg hz
  rw [← NNReal.coe_add] at this
  exact this

theorem rest_add (h : Zip.Drives a c) (t u : ℝ≥0) : a.unzip t '' rest (tail a t) u = rest a (t + u) := by
  rw [← (conf h (t + u)).2.image_eq, ← (conf (drives_tail h t) u).2.image_eq, image_image]
  exact image_congr fun z hz => (unzip_add h t u hz).symm

/-! ## The chord after `t` in the chart -/

theorem mem_H_of_gBar (h : Zip.Drives a c) (t : ℝ≥0) {z : ℂ} (hz : 0 ≤ z.im) (h1 : gBar a t z ∈ rest a t) : z ∈ IGBlueprint.H := by
  rcases hz.eq_or_lt with h2 | h2
  · exact absurd h1 (gBar_real h t h2.symm)
  · exact h2

theorem image_piece (h : Zip.Drives a c) (t : ℝ≥0) (S : Set ℝ≥0) :
    a.unzip t '' ((tail a t).η '' S ∩ IGBlueprint.H) = a.η '' ((t + ·) '' S) ∩ rest a t := by
  ext z
  constructor
  · rintro ⟨_, ⟨⟨v, hv, rfl⟩, hH⟩, rfl⟩
    refine ⟨⟨t + v, ⟨v, hv, rfl⟩, ?_⟩, (conf h t).2.mapsTo hH⟩
    rw [← gBar_tail h, gBar_eq h t hH]
  · rintro ⟨⟨_, ⟨v, hv, rfl⟩, rfl⟩, hr⟩
    dsimp only at hr ⊢
    rw [← gBar_tail h] at hr ⊢
    have hH := mem_H_of_gBar h t (tail_eta_im h t v) hr
    exact ⟨_, ⟨⟨v, hv, rfl⟩, hH⟩, (gBar_eq h t hH).symm⟩

theorem image_track (h : Zip.Drives a c) (t u : ℝ≥0) :
    a.unzip t '' ((tail a t).track u ∩ IGBlueprint.H) = a.η '' Icc t (t + u) ∩ rest a t := by
  have h1 := image_piece h t (Icc 0 u)
  rw [image_const_add_Icc, add_zero] at h1
  exact h1

theorem image_range (h : Zip.Drives a c) (t : ℝ≥0) :
    a.unzip t '' (range (tail a t).η ∩ IGBlueprint.H) = range a.η ∩ rest a t := by
  have h1 := image_piece h t univ
  rw [image_univ] at h1
  rw [h1]
  ext z
  refine ⟨fun hz => ⟨image_subset_range _ _ hz.1, hz.2⟩, ?_⟩
  rintro ⟨⟨s, rfl⟩, hz⟩
  refine ⟨⟨s, ⟨s - t, trivial, ?_⟩, rfl⟩, hz⟩
  by_contra hn
  have hs : s ≤ t := by
    by_contra hs
    exact hn (add_tsub_cancel_of_le (not_le.1 hs).le)
  exact (rest_off h t hz).2 ⟨s, ⟨zero_le, hs⟩, rfl⟩

/-- In every interval of times after `s` the chord visits `D_s`. -/
theorem visit (h : Zip.Drives a c) {s t : ℝ≥0} (hst : s < t) : ∃ v ∈ Ioo s t, a.η v ∈ rest a s := by
  have hd := drives_tail h s
  obtain ⟨u, hu, hH⟩ := Lib.N4_6LiftDense.exists_interior_between hd.gen hd.cont hd.zero (tsub_pos_of_lt hst)
    (hd.life ▸ ENNReal.coe_lt_top)
  refine ⟨s + u, ⟨lt_add_of_pos_right s hu.1, by simpa [add_comm] using lt_tsub_iff_right.1 hu.2⟩, ?_⟩
  rw [← gBar_tail h, gBar_eq h s hH]
  exact (conf h s).2.mapsTo hH

/-- **Hulls.** -/
theorem hulls_all (h : Zip.Drives a c) :
    (∀ s t, s < t → rest a t ⊂ rest a s) ∧
    (∀ t, IsOpen (rest a t) ∧ IsComp (IGBlueprint.H \ a.track t) (rest a t) ∧ ¬ Bornology.IsBounded (rest a t) ∧
      ∀ U, IsComp (IGBlueprint.H \ a.track t) U → U ≠ rest a t → Bornology.IsBounded U) ∧
    (∀ s t, s < t → ∃ v ∈ Ioo s t, a.η v ∈ rest a s) ∧
    ∀ s t, s ≤ t → a.η t ∈ closure (rest a s) ∧ (a.η t ∈ IGBlueprint.H → a.η t ∈ rest a s ∨ a.η t ∈ a.track s) :=
  ⟨fun _ _ hst => rest_ssubset h hst,
    fun t => ⟨rest_open h t, rest_isComp h t, (filling h t).2, fun _ hU hne => other_bounded h t hU hne⟩,
    fun _ _ hst => visit h hst, fun _ _ hst => ⟨after_closure h hst, fun hH => closure_rest h (after_closure h hst) hH⟩⟩

/-! ## Components -/

theorem ctr_cont (h : Zip.Drives a c) (t : ℝ≥0) : ContinuousOn (a.centered t) (rest a t) :=
  (QuantumZipper.FwdHolo.differentiableOn_fwdMap (drv_cont h) t.coe_nonneg).continuousOn

theorem comp_image (h : Zip.Drives a c) (t : ℝ≥0) {A B : Set ℂ} (hA : A ⊆ IGBlueprint.H) (hB : B ⊆ IGBlueprint.H \ a.track t)
    (hAB : ∀ z ∈ IGBlueprint.H, z ∈ A ↔ a.unzip t z ∈ B) {z : ℂ} (hz : z ∈ A) :
    a.unzip t '' connectedComponentIn A z = connectedComponentIn B (a.unzip t z) := by
  have hsub := connectedComponentIn_subset A z
  have hz' : a.unzip t z ∈ B := (hAB z (hA hz)).1 hz
  refine Subset.antisymm ?_ fun w hw => ?_
  · refine (isPreconnected_connectedComponentIn.image _ ((conf h t).1.continuousOn.mono (hsub.trans hA))
      ).subset_connectedComponentIn (mem_image_of_mem _ (mem_connectedComponentIn hz)) ?_
    rintro _ ⟨w, hw, rfl⟩
    exact (hAB w (hA (hsub hw))).1 (hsub hw)
  · have h1 : connectedComponentIn B (a.unzip t z) ⊆ rest a t := conn_subset h isPreconnected_connectedComponentIn
      ((connectedComponentIn_subset _ _).trans hB) (mem_connectedComponentIn hz') ((conf h t).2.mapsTo (hA hz))
    have h2 : ∀ w ∈ rest a t, a.centered t w ∈ IGBlueprint.H := fun w hw => by
      obtain ⟨v, hv, rfl⟩ := (conf h t).2.surjOn hw
      rwa [ctr_unzip h t hv]
    have h3 : a.centered t '' connectedComponentIn B (a.unzip t z) ⊆ connectedComponentIn A z := by
      refine (isPreconnected_connectedComponentIn.image _ ((ctr_cont h t).mono h1)).subset_connectedComponentIn
        ⟨_, mem_connectedComponentIn hz', ctr_unzip h t (hA hz)⟩ ?_
      rintro _ ⟨v, hv, rfl⟩
      refine (hAB _ (h2 v (h1 hv))).2 ?_
      rw [unzip_ctr h t (h1 hv)]
      exact connectedComponentIn_subset _ _ hv
    exact ⟨_, h3 ⟨w, hw, rfl⟩, unzip_ctr h t (h1 hw)⟩

theorem comp_iff (h : Zip.Drives a c) (t : ℝ≥0) {A B : Set ℂ} (hA : A ⊆ IGBlueprint.H) (hB : B ⊆ IGBlueprint.H \ a.track t)
    (hAB : ∀ z ∈ IGBlueprint.H, z ∈ A ↔ a.unzip t z ∈ B) {U : Set ℂ} (hU : U ⊆ IGBlueprint.H) :
    IsComp A U ↔ IsComp B (a.unzip t '' U) := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, (hAB z (hA hz)).1 hz, comp_image h t hA hB hAB hz⟩
  · rintro ⟨w, hw, he⟩
    obtain ⟨z, hzU, rfl⟩ : w ∈ a.unzip t '' U := by rw [he]; exact mem_connectedComponentIn hw
    have hz : z ∈ A := (hAB z (hU hzU)).2 hw
    refine ⟨z, hz, ?_⟩
    rw [← comp_image h t hA hB hAB hz] at he
    exact ((conf h t).2.injOn.image_eq_image_iff hU ((connectedComponentIn_subset _ _).trans hA)).1 he

theorem off_track (h : Zip.Drives a c) (t u : ℝ≥0) {z : ℂ} (hz : z ∈ IGBlueprint.H) :
    z ∈ IGBlueprint.H \ (tail a t).track u ↔ a.unzip t z ∈ IGBlueprint.H \ a.track (t + u) := by
  have hr : a.unzip t z ∈ rest a t := (conf h t).2.mapsTo hz
  have h1 := image_track h t u
  refine ⟨fun h2 => ⟨hr.1, ?_⟩, fun h2 => ⟨hz, fun h3 => h2.2 ?_⟩⟩
  · rintro ⟨s, hs, he⟩
    rcases le_total s t with hst | hst
    · exact (rest_off h t hr).2 ⟨s, ⟨zero_le, hst⟩, he⟩
    · have h3 : a.unzip t z ∈ a.unzip t '' ((tail a t).track u ∩ IGBlueprint.H) := by
        rw [h1]; exact ⟨⟨s, ⟨hst, hs.2⟩, he⟩, hr⟩
      obtain ⟨w, hw, hwz⟩ := h3
      exact h2.2 ((conf h t).2.injOn hw.2 hz hwz ▸ hw.1)
  · have h4 : a.unzip t z ∈ a.unzip t '' ((tail a t).track u ∩ IGBlueprint.H) := ⟨z, ⟨h3, hz⟩, rfl⟩
    rw [h1] at h4
    exact image_mono (Icc_subset_Icc_left zero_le) h4.1

theorem off_range (h : Zip.Drives a c) (t : ℝ≥0) {z : ℂ} (hz : z ∈ IGBlueprint.H) :
    z ∈ IGBlueprint.H \ range (tail a t).η ↔ a.unzip t z ∈ IGBlueprint.H \ range a.η := by
  have hr : a.unzip t z ∈ rest a t := (conf h t).2.mapsTo hz
  have h1 := image_range h t
  refine ⟨fun h2 => ⟨hr.1, fun h3 => ?_⟩, fun h2 => ⟨hz, fun h3 => h2.2 ?_⟩⟩
  · have h4 : a.unzip t z ∈ a.unzip t '' (range (tail a t).η ∩ IGBlueprint.H) := by rw [h1]; exact ⟨h3, hr⟩
    obtain ⟨w, hw, hwz⟩ := h4
    exact h2.2 ((conf h t).2.injOn hw.2 hz hwz ▸ hw.1)
  · have h4 : a.unzip t z ∈ a.unzip t '' (range (tail a t).η ∩ IGBlueprint.H) := ⟨z, ⟨h3, hz⟩, rfl⟩
    rw [h1] at h4
    exact h4.1

theorem comp_track (h : Zip.Drives a c) (t u : ℝ≥0) {U : Set ℂ} (hU : U ⊆ IGBlueprint.H) :
    IsComp (IGBlueprint.H \ (tail a t).track u) U ↔ IsComp (IGBlueprint.H \ a.track (t + u)) (a.unzip t '' U) :=
  comp_iff h t sdiff_subset (sdiff_subset_sdiff_right (track_mono le_self_add)) (fun _ hz => off_track h t u hz) hU

theorem comp_range (h : Zip.Drives a c) (t : ℝ≥0) {U : Set ℂ} (hU : U ⊆ IGBlueprint.H) :
    IsComp (IGBlueprint.H \ range (tail a t).η) U ↔ IsComp (IGBlueprint.H \ range a.η) (a.unzip t '' U) :=
  comp_iff h t sdiff_subset (sdiff_subset_sdiff_right (image_subset_range _ _)) (fun _ hz => off_range h t hz) hU

end MoT.S29N0
