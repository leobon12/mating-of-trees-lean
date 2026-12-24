import MoT.Num.N24_10Good

/-!
# 24.10: the bound for disks whose ends are far apart

`ae_fat`: almost every filling is a fat path. `fix_unif`: so outside a small event no interval of the filling is thin in any of the round charts with
centre `v`, `|v| = 1`, `im v ≥ c`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric IGBlueprint IGBlueprint.Lib
open scoped Real ENNReal

namespace MoT.Num.N24_10

local notation "I" => unitInterval

theorem rep_run (A : Curve) (u : I) : A.rep u = A.run u := by
  unfold Curve.run
  rw [dite_eq_left u.2]

/-- A curve which fills the half-plane, with dense single visits, covers an open set in each time interval. -/
theorem fat_of {A : Curve} (ht : A.trace = closure half) {z : SeedList} (hz : inHalf z) (hd : A.denseVisits z) : Fat A.rep := by
  intro s t hst
  have h1 : ((s : ℝ) + t) / 2 ∈ I := ⟨by linarith [s.2.1, t.2.1], by linarith [s.2.2, t.2.2]⟩
  have hst' : (s : ℝ) < t := hst
  obtain ⟨x, hx, i, rfl⟩ := mem_closure_iff.1 (hd.2 h1) (Ioo (s : ℝ) t) isOpen_Ioo ⟨by linarith, by linarith⟩
  set τ := A.firstTime {pt (z i)} with hτ
  have hτI : τ ∈ I := ⟨s.2.1.trans hx.1.le, hx.2.le.trans t.2.2⟩
  obtain ⟨t₀, ht₀, huniq⟩ := hd.1 i
  have hτt : τ = t₀ := by
    have hS : {t ∈ I | A.run t ∈ ({pt (z i)} : Set Sph)} = {t₀} := by
      ext y
      exact ⟨fun hy => huniq y hy, fun hy => by rw [mem_singleton_iff.1 hy]; exact ht₀⟩
    show sInf (insert 1 {t ∈ I | A.run t ∈ ({pt (z i)} : Set Sph)}) = t₀
    rw [hS, csInf_pair]
    exact min_eq_right ht₀.1.2
  have hzH : z i ∈ H := hz.1.1 (mem_range_self i)
  -- the rest of the path is away from the seed
  set R : Set Sph := A.run '' (Icc 0 (s : ℝ) ∪ Icc (t : ℝ) 1) with hR
  have hRc : IsClosed R := ((isCompact_Icc.union isCompact_Icc).image (N17_2Window.continuous_run A)).isClosed
  have hzR : pt (z i) ∉ R := by
    rintro ⟨y, hy, e⟩
    have hyI : y ∈ I := hy.elim (fun h => ⟨h.1, h.2.trans s.2.2⟩) fun h => ⟨t.2.1.trans h.1, h.2⟩
    have := huniq y ⟨hyI, e⟩
    rw [← hτt] at this
    rcases hy with h | h
    · linarith [h.2, hx.1]
    · linarith [h.1, hx.2]
  have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  refine ⟨H ∩ pt ⁻¹' Rᶜ, hHo.inter (hRc.isOpen_compl.preimage OnePoint.continuous_coe), ⟨z i, hzH, hzR⟩, inter_subset_left, fun y hy => ?_⟩
  have h2 : pt y ∈ A.trace := by rw [ht]; exact N47_2Fin.mem_chalf.2 (le_of_lt hy.1)
  obtain ⟨x, hxI, e⟩ := h2
  have h3 : x ∈ Icc (s : ℝ) t := by
    by_contra hn
    refine hy.2 ⟨x, ?_, e⟩
    rcases lt_or_ge x s with h | h
    · exact Or.inl ⟨hxI.1, h.le⟩
    · exact Or.inr ⟨le_of_not_ge fun h' => hn ⟨h, h'⟩, hxI.2⟩
  exact ⟨⟨x, hxI⟩, h3, by rw [rep_run]; exact e⟩

variable {K : ℝ}

theorem ae_fat (hK : K ∈ Ioo (4 : ℝ) 8) : ∀ᵐ g ∂Word.bare.field K, (∀ u, (plainFill K g).rep u ∈ closure half) ∧ Fat (plainFill K g).rep := by
  obtain ⟨h1, -⟩ := n36_2 K hK.1
  obtain ⟨z, hz⟩ := N49_2Fin.exists_inHalf
  filter_upwards [h1.1.2.2.1, h1.1.2.2.2.2 z hz] with g hg hd
  exact ⟨fun u => by rw [rep_run, ← hg.2.2.2.1]; exact ⟨u, u.2, rfl⟩, fat_of hg.2.2.2.1 hz hd⟩

theorem measurable_plain (hK : K ∈ Ioo (4 : ℝ) 8) : Measurable (plainFill K) := (n36_2 K hK.1).1.1.1

/-- A thin interval in the round chart is an interval without a disk. -/
theorem not_Gd {c δ r : ℝ} (hc : 0 < c) (hδ : 0 < δ) {A : Curve} (hA : ∀ u, A.rep u ∈ closure half) {v : ℂ} (hv : v ∈ Kc c)
    (h : ThinInterval (A.map (roundIn v)) δ r) : A.rep ∉ Gd c (δ / 2) r := by
  rintro ⟨-, hG⟩
  have hv0 := Kc_mem hc hv
  have htr : A.trace ⊆ closure half := by
    rintro _ ⟨u, hu, rfl⟩
    have := hA ⟨u, hu⟩
    rwa [rep_run] at this
  obtain ⟨S, hS, hd, hb⟩ := thin_iff.1 h
  obtain ⟨S', ⟨s, hs, t, ht, hst, rfl⟩, rfl⟩ := (arc_map ((N47_2Fin.continuousOn_roundIn hv0).mono htr)).1 hS
  have e : pt ⁻¹' (roundIn v '' (A.run '' Icc s t)) = (fun u : I => Hv v (A.rep u)) '' Icc ⟨s, hs⟩ ⟨t, ht⟩ := by
    ext y
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, e⟩
      have huI : u ∈ I := ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩
      refine ⟨⟨u, huI⟩, hu, ?_⟩
      rw [Hv_spec hc hv (htr ⟨u, huI, rfl⟩)] at e
      have := OnePoint.coe_injective e
      show Hv v (A.rep _) = y
      rw [rep_run]; exact this
    · rintro ⟨u, hu, rfl⟩
      refine ⟨A.run u, ⟨u, hu, rfl⟩, ?_⟩
      rw [Hv_spec hc hv (htr ⟨u, u.2, rfl⟩)]
      show _ = pt (Hv v (A.rep u))
      rw [rep_run]
  rw [e] at hd
  have h1 : ∃ u ∈ Icc (⟨s, hs⟩ : I) ⟨t, ht⟩, ∃ w ∈ Icc (⟨s, hs⟩ : I) ⟨t, ht⟩, δ / 2 < dist (Hv v (A.rep u)) (Hv v (A.rep w)) := by
    by_contra! hn
    have : diam ((fun u : I => Hv v (A.rep u)) '' Icc ⟨s, hs⟩ ⟨t, ht⟩) ≤ δ / 2 := by
      refine diam_le_of_forall_dist_le (by positivity) ?_
      rintro _ ⟨u, hu, rfl⟩ _ ⟨w, hw, rfl⟩
      exact hn u hu w hw
    linarith
  obtain ⟨u, hu, w, hw, h2⟩ := h1
  obtain ⟨z, -, hz⟩ := hG v hv _ _ u hu w hw h2
  refine hb z ?_
  rw [e]
  exact fun y hy => hz y hy

/-- **No thin interval for ends far apart, with high probability.** -/
theorem fix_unif (hK : K ∈ Ioo (4 : ℝ) 8) {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ r₀ > 0, ∃ B : Set HField, MeasurableSet B ∧ Word.bare.field K B ≤ ε ∧
      ∀ g ∉ B, ∀ v ∈ Kc c, ¬ ThinInterval ((plainFill K g).map (roundIn v)) δ r₀ := by
  let B : ℕ → Set HField := fun n => {g | (plainFill K g).rep ∉ Gd c (δ / 2) ((n : ℝ) + 1)⁻¹}
  have hm : ∀ n, MeasurableSet (B n) := fun n =>
    ((CurveRepMeasurable.measurable_rep.comp (measurable_plain hK)) (isClosed_Gd hc _ _).measurableSet).compl
  have hP : IsProbabilityMeasure (Word.bare.field K) := inferInstance
  have hanti : Antitone B := fun n k hnk g hg h => hg (Gd_anti (by gcongr) h)
  have h1 := tendsto_measure_iInter_atTop (μ := Word.bare.field K) (fun n => (hm n).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  have h2 : Word.bare.field K (⋂ n, B n) = 0 := by
    refine measure_mono_null (fun g hg => ?_) (ae_iff.1 (ae_fat hK))
    rintro ⟨h3, h4⟩
    obtain ⟨n, hn⟩ := h4.good hc h3 (half_pos hδ)
    exact mem_iInter.1 hg n hn
  rw [h2] at h1
  obtain ⟨N, hN⟩ := (h1.eventually (gt_mem_nhds hε)).exists
  obtain ⟨M, hM, hMm, hM0⟩ := exists_measurable_superset_of_null (ae_iff.1 (ae_fat hK))
  refine ⟨((N : ℝ) + 1)⁻¹, by positivity, B N ∪ M, (hm N).union hMm, ?_, fun g hg v hv h => ?_⟩
  · refine (measure_union_le _ _).trans ?_
    rw [hM0, add_zero]; exact hN.le
  · have hg1 : g ∉ B N := fun h => hg (Or.inl h)
    have hg2 : (∀ u, (plainFill K g).rep u ∈ closure half) ∧ Fat (plainFill K g).rep := by
      by_contra h3; exact hg (Or.inr (hM h3))
    exact hg1 (not_Gd hc hδ hg2.1 hv h)

end MoT.Num.N24_10
