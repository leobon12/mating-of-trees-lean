import MoT.SfcSides
import IGBlueprint.Lib.N32_3FinSi

/-!
# N17.1, the deterministic part

For a proper curve onto the plane, in area time, whose time intervals have non-empty interior: all cuts are null, past and
future are closures of their disjoint interiors and meet in their common boundary, and every time interval contains all visits
of some ball.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT

open Sfc

/-- The facts (a) to (e) of N17.1 on one curve. -/
structure ContourFacts (c : Contour) : Prop where
  /-- (a) -/
  regular : ∀ s t, s < t → c.interval s t = closure (interior (c.interval s t))
  /-- (b) -/
  cover : ∀ t, past c t ∪ future c t = univ
  past_regular : ∀ t, past c t = closure (interior (past c t))
  future_regular : ∀ t, future c t = closure (interior (future c t))
  disjoint : ∀ t, Disjoint (interior (past c t)) (interior (future c t))
  cut_past : ∀ t, cut c t = frontier (past c t)
  cut_future : ∀ t, cut c t = frontier (future c t)
  /-- (c) -/
  diff : ∀ s t, s ≤ t → past c t \ past c s ⊆ c.interval s t
  cut_off : ∀ s t, s ≤ t → cut c s \ c.interval s t = cut c t \ c.interval s t
  /-- (d) -/
  double : ∀ u q v, u < q → q < v → c.η u = c.η v → c.η u ∈ cut c q
  /-- (e) -/
  cut_null : ∀ t, volume (cut c t) = 0
  multiple_null : volume {z | (c.η ⁻¹' {z}).Nontrivial} = 0
  /-- every open time interval contains all visits of some ball -/
  balls : ∀ s t, s < t → ∃ z, ∃ r > 0, c.η ⁻¹' Metric.ball z r ⊆ Ioo s t

end MoT

namespace MoT.Pf.S17_N1

open MoT.Sfc

theorem isClosed_interval {c : Contour} (hc : Continuous c.η) (s t : ℝ) : IsClosed (c.interval s t) :=
  (isCompact_Icc.image hc).isClosed

theorem isClosed_image {c : Contour} (hc : c.proper) {I : Set ℝ} (hI : IsClosed I) : IsClosed (c.η '' I) :=
  IGBlueprint.Lib.N32_3Fin.closed_contour hc I hI

theorem cut_null {c : Contour} (hc : c.atArea) (t : ℝ) : volume (cut c t) = 0 := by
  have hcont : Continuous c.η := hc.1.1
  have h0 : ∀ n m : ℕ, volume (c.interval (t - n) t ∩ c.interval t (t + m)) = 0 := by
    intro n m
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    have hu : c.interval (t - n) t ∪ c.interval t (t + m) = c.interval (t - n) (t + m) := by
      simp only [Contour.interval]
      rw [← image_union, Icc_union_Icc_eq_Icc (by linarith) (by linarith)]
    have h := measure_union_add_inter (μ := volume) (c.interval (t - n) t)
      (isClosed_interval hcont t (t + m)).measurableSet
    rw [hu, hc.2.2 _ _ (by linarith), hc.2.2 _ _ (by linarith), hc.2.2 _ _ (by linarith),
      ← ENNReal.ofReal_add (by linarith) (by linarith)] at h
    have e : t + m - (t - n) = (t - (t - n)) + (t + m - t) := by ring
    rw [e] at h
    exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 (h.trans (add_zero _).symm)
  have hsub : cut c t ⊆ ⋃ n : ℕ, ⋃ m : ℕ, c.interval (t - n) t ∩ c.interval t (t + m) := by
    rintro z ⟨⟨u, hu, rfl⟩, ⟨v, hv, hv'⟩⟩
    have hu : u ≤ t := hu
    have hv : t ≤ v := hv
    obtain ⟨n, hn⟩ := exists_nat_ge (t - u)
    obtain ⟨m, hm⟩ := exists_nat_ge (v - t)
    exact mem_iUnion₂.2 ⟨n, m, ⟨u, ⟨by linarith, hu⟩, rfl⟩, ⟨v, ⟨hv, by linarith⟩, hv'⟩⟩
  exact measure_mono_null hsub (measure_iUnion_null fun n => measure_iUnion_null fun m => h0 n m)

theorem facts {c : Contour} (hc : c.atArea) (ha : ∀ s t, s < t → c.interval s t = closure (interior (c.interval s t))) :
    ContourFacts c := by
  have hcont : Continuous c.η := hc.1.1
  have cP : ∀ t, IsClosed (past c t) := fun t => isClosed_image hc.1 isClosed_Iic
  have cF : ∀ t, IsClosed (future c t) := fun t => isClosed_image hc.1 isClosed_Ici
  have cC : ∀ t, IsClosed (cut c t) := fun t => (cP t).inter (cF t)
  have reg : ∀ (I : Set ℝ) (s t u : ℝ), s < t → u ∈ Icc s t → Icc s t ⊆ I → c.η u ∈ closure (interior (c.η '' I)) := by
    intro I s t u hst hu hI
    have h : c.η u ∈ c.interval s t := mem_image_of_mem _ hu
    rw [ha s t hst] at h
    exact closure_mono (interior_mono (image_mono hI)) h
  have pr : ∀ t, past c t = closure (interior (past c t)) := by
    intro t
    refine Subset.antisymm ?_ (closure_minimal interior_subset (cP t))
    rintro z ⟨u, hu, rfl⟩
    exact reg _ (u - 1) u u (by linarith) ⟨by linarith, le_rfl⟩ fun v hv => le_trans hv.2 hu
  have fr : ∀ t, future c t = closure (interior (future c t)) := by
    intro t
    refine Subset.antisymm ?_ (closure_minimal interior_subset (cF t))
    rintro z ⟨u, hu, rfl⟩
    exact reg _ u (u + 1) u (by linarith) ⟨le_rfl, by linarith⟩ fun v hv => le_trans (show t ≤ u from hu) hv.1
  have nul := cut_null hc
  have dis : ∀ t, Disjoint (interior (past c t)) (interior (future c t)) := by
    intro t
    have h : volume (interior (past c t) ∩ interior (future c t)) = 0 :=
      measure_mono_null (inter_subset_inter interior_subset interior_subset) (nul t)
    rw [disjoint_iff_inter_eq_empty]
    exact (isOpen_interior.inter isOpen_interior).measure_eq_zero_iff volume |>.1 h
  have cov : ∀ t, past c t ∪ future c t = univ := past_union_future hc.2.1
  have cutP : ∀ t, cut c t = frontier (past c t) := by
    intro t
    rw [(cP t).frontier_eq]
    ext z
    refine ⟨fun h => ⟨h.1, fun hi => ?_⟩, fun h => ⟨h.1, ?_⟩⟩
    · have hz : z ∈ closure (interior (future c t)) := fr t ▸ h.2
      obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 hz _ isOpen_interior hi
      exact (dis t).ne_of_mem hw hw' rfl
    · have hz : z ∈ closure (past c t)ᶜ := by rw [closure_compl]; exact h.2
      exact closure_minimal (fun w hw => ((cov t).symm ▸ mem_univ w : w ∈ past c t ∪ future c t).resolve_left hw)
        (cF t) hz
  have cutF : ∀ t, cut c t = frontier (future c t) := by
    intro t
    rw [(cF t).frontier_eq]
    ext z
    refine ⟨fun h => ⟨h.2, fun hi => ?_⟩, fun h => ⟨?_, h.1⟩⟩
    · have hz : z ∈ closure (interior (past c t)) := pr t ▸ h.1
      obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 hz _ isOpen_interior hi
      exact (dis t).ne_of_mem hw' hw rfl
    · have hz : z ∈ closure (future c t)ᶜ := by rw [closure_compl]; exact h.2
      exact closure_minimal (fun w hw => ((cov t).symm ▸ mem_univ w : w ∈ past c t ∪ future c t).resolve_right hw)
        (cP t) hz
  have diff : ∀ s t, s ≤ t → past c t \ past c s ⊆ c.interval s t := by
    rintro s t - z ⟨⟨u, hu, rfl⟩, h⟩
    exact ⟨u, ⟨le_of_not_ge fun h' => h ⟨u, h', rfl⟩, hu⟩, rfl⟩
  refine ⟨ha, cov, pr, fr, dis, cutP, cutF, diff, ?_, ?_, nul, ?_, ?_⟩
  · intro s t hst
    ext z
    refine ⟨fun ⟨h, hz⟩ => ⟨?_, hz⟩, fun ⟨h, hz⟩ => ⟨?_, hz⟩⟩
    · obtain ⟨⟨u, hu, rfl⟩, ⟨v, hv, hv'⟩⟩ := h
      refine ⟨⟨u, le_trans (show u ≤ s from hu) hst, rfl⟩, ⟨v, ?_, hv'⟩⟩
      exact le_of_not_ge fun h' => hz ⟨v, ⟨hv, h'⟩, hv'⟩
    · obtain ⟨⟨u, hu, hu'⟩, ⟨v, hv, rfl⟩⟩ := h
      refine ⟨⟨u, ?_, hu'⟩, ⟨v, le_trans hst (show t ≤ v from hv), rfl⟩⟩
      exact le_of_not_ge fun h' => hz ⟨u, ⟨h', hu⟩, hu'⟩
  · intro u q v huq hqv h
    exact ⟨⟨u, huq.le, rfl⟩, ⟨v, hqv.le, h.symm⟩⟩
  · have hsub : {z | (c.η ⁻¹' {z}).Nontrivial} ⊆ ⋃ q : ℚ, cut c q := by
      rintro z ⟨u, hu, v, hv, huv⟩
      have key : ∀ u v : ℝ, c.η u = z → c.η v = z → u < v → z ∈ ⋃ q : ℚ, cut c q := by
        intro u v hu hv huv
        obtain ⟨q, h1, h2⟩ := exists_rat_btwn huv
        exact mem_iUnion.2 ⟨q, ⟨u, h1.le, hu⟩, ⟨v, h2.le, hv⟩⟩
      rcases huv.lt_or_gt with h | h
      exacts [key u v hu hv h, key v u hv hu h]
    exact measure_mono_null hsub (measure_iUnion_null fun q => nul q)
  · intro s t hst
    obtain ⟨s', h1, h2⟩ := exists_between hst
    obtain ⟨t', h3, h4⟩ := exists_between h2
    have hne : (interior (c.interval s' t')).Nonempty := by
      have h : c.η s' ∈ c.interval s' t' := mem_image_of_mem _ ⟨le_rfl, h3.le⟩
      rw [ha s' t' h3] at h
      exact closure_nonempty_iff.1 ⟨_, h⟩
    set U := interior (c.interval s' t') \ (cut c s' ∪ cut c t') with hU
    have hUo : IsOpen U := isOpen_interior.sdiff ((cC s').union (cC t'))
    have hUne : U.Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro he
      have hsub : interior (c.interval s' t') ⊆ cut c s' ∪ cut c t' := sdiff_eq_empty.1 he
      have h0 : volume (interior (c.interval s' t')) = 0 :=
        measure_mono_null hsub (measure_union_null (nul s') (nul t'))
      exact hne.ne_empty ((isOpen_interior.measure_eq_zero_iff volume).1 h0)
    obtain ⟨z, hz⟩ := hUne
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hUo z hz
    refine ⟨z, r, hr, fun u hu => ?_⟩
    have hu' : c.η u ∈ U := hball hu
    have hin : c.η u ∈ c.η '' Icc s' t' := interior_subset hu'.1
    obtain ⟨w, hw, hwe⟩ := hin
    refine ⟨lt_of_not_ge fun h => hu'.2 (Or.inl ?_), lt_of_not_ge fun h => hu'.2 (Or.inr ?_)⟩
    · exact ⟨⟨u, le_trans h h1.le, rfl⟩, ⟨w, hw.1, hwe⟩⟩
    · exact ⟨⟨w, hw.2, hwe⟩, ⟨u, le_trans h4.le h, rfl⟩⟩

end MoT.Pf.S17_N1
