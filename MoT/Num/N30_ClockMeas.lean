import MoT.Num.N30_Clock
import MoT.S08IC
import IGBlueprint.Lib.N4_6Component

/-!
# The area clock is measurable

The disks cut out by the time `t` are the components of `ℍ \ η[0,t]` other than the unbounded one (`big_track`). They are listed by the first point of a
fixed dense sequence in each of them, so their number is a measurable function of the pair (`meas_cnt`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.N30

open MoT.S29N0

variable {γ : ℝ}

/-- The dense sequence. -/
def zs (k : ℕ) : ℂ := TopologicalSpace.denseSeq ℂ k

theorem zs_mem {V : Set ℂ} (hV : IsOpen V) (hne : V.Nonempty) : ∃ k, zs k ∈ V :=
  (TopologicalSpace.denseRange_denseSeq ℂ).exists_mem_open hV hne

/-- The complement of the chord up to `t`. -/
def off (t : ℝ≥0) (c : Curve) : Set ℂ := IGBlueprint.H \ (Zip.capOf c).track t

/-- The component of the point number `k`. -/
def cp (t : ℝ≥0) (k : ℕ) (c : Curve) : Set ℂ := connectedComponentIn (off t c) (zs k)

/-- The bounded components with area above `ε`. -/
def bigT (γ : ℝ) (x : HField × Curve) (t : ℝ≥0) (ε : ℝ) : Set (Set ℂ) :=
  {U | IsComp (off t x.2) U ∧ U ≠ rest (Zip.capOf x.2) t ∧ ENNReal.ofReal ε < qArea γ x.1 U}

theorem big_track {x : HField × Curve} (G : Good γ x) (t : ℝ≥0) (ε : ℝ) : bigDisks γ x t ε = bigT γ x t ε := by
  have h := G.drv
  ext U
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨c1, c2⟩ := comp_at h h1 (G.cls U h1).2 h2
    refine ⟨c1, fun e => ?_, h3⟩
    obtain ⟨z, hz⟩ := comp_nonempty h1
    exact disjoint_left.1 c2 hz (e ▸ hz)
  · rintro ⟨h1, h2, h3⟩
    have ho := open_comp h t h1
    have hd : Disjoint U (rest (Zip.capOf x.2) t) := by
      rw [Set.disjoint_left]
      intro z hz hz'
      obtain ⟨u, hu, rfl⟩ := h1
      obtain ⟨v, hv, hv'⟩ := rest_comp h t
      refine h2 ?_
      rw [← hv'] at hz' ⊢
      exact (connectedComponentIn_eq hz).trans (connectedComponentIn_eq hz').symm
    have hr : U ⊆ IGBlueprint.H \ range (Zip.capOf x.2).η := fun z hz => ⟨(comp_sub h1 hz).1, by
      rintro ⟨s, rfl⟩
      rcases le_total s t with hs | hs
      · exact (comp_sub h1 hz).2 ⟨s, ⟨zero_le, hs⟩, rfl⟩
      · obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 (after_closure h hs) U ho hz
        exact disjoint_left.1 hd hw hw'⟩
    have hc : IsComp (IGBlueprint.H \ range (Zip.capOf x.2).η) U := by
      obtain ⟨z, hz⟩ := comp_nonempty h1
      have e1 : U = connectedComponentIn (off t x.2) z := by
        obtain ⟨u, hu, rfl⟩ := h1; exact connectedComponentIn_eq hz
      refine ⟨z, hr hz, subset_antisymm ((comp_conn h1).subset_connectedComponentIn hz hr) (fun w hw => ?_)⟩
      rw [e1]
      exact connectedComponentIn_mono z (off_all (Zip.capOf x.2) t) hw
    refine ⟨hc, not_lt.1 fun hlt => ?_, h3⟩
    have h4 := (lt_closeCap h hc (G.cls U hc).2 t).2 hlt
    obtain ⟨z, hz⟩ := comp_nonempty h1
    exact disjoint_left.1 hd hz (h4 hz)

/-! ## Measurability -/

theorem off_open (t : ℝ≥0) (c : Chords) : IsOpen (off t c) := Lib.N11_1FinStpRim.isOpen_H.sdiff (track_compact (dc c) t).isClosed

theorem meas_off (t : ℝ≥0) {K : Set ℂ} (hK : IsCompact K) : MeasurableSet {c : Chords | K ⊆ off t c} := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  by_cases hH : K ⊆ IGBlueprint.H
  swap
  · convert MeasurableSet.empty using 1
    exact eq_empty_of_forall_notMem fun c hc => hH fun z hz => (hc hz).1
  have he : {c : Chords | K ⊆ off t c} = ⋃ n : ℕ, ⋂ k : ℕ,
      {c : Chords | 1 / ((n : ℝ) + 1) ≤ Metric.infDist ((Zip.capOf c).η (min (TopologicalSpace.denseSeq ℝ≥0 k) t)) K} := by
    ext c
    have hη := eta_cont (dc c)
    have hcd : Continuous fun s => Metric.infDist ((Zip.capOf c).η (min s t)) K :=
      (Metric.continuous_infDist_pt K).comp (hη.comp (continuous_id.min continuous_const))
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter]
    constructor
    · intro h
      obtain ⟨s, -, hs⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_isMinOn ⟨0, le_rfl, zero_le⟩ hcd.continuousOn
      have h1 : 0 < Metric.infDist ((Zip.capOf c).η (min s t)) K := by
        refine (hK.isClosed.notMem_iff_infDist_pos hne).1 fun h2 => (h h2).2 ⟨_, ⟨zero_le, min_le_right _ _⟩, rfl⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt h1
      refine ⟨n, fun k => hn.le.trans ?_⟩
      have := hs (show min (TopologicalSpace.denseSeq ℝ≥0 k) t ∈ Icc 0 t from ⟨zero_le, min_le_right _ _⟩)
      simpa using this
    · rintro ⟨n, hn⟩ z hz
      refine ⟨hH hz, ?_⟩
      rintro ⟨s, hs, rfl⟩
      have h1 : ∀ s, 1 / ((n : ℝ) + 1) ≤ Metric.infDist ((Zip.capOf c).η (min s t)) K := fun s =>
        (TopologicalSpace.denseRange_denseSeq ℝ≥0).induction_on (p := fun s => 1 / ((n : ℝ) + 1) ≤ Metric.infDist ((Zip.capOf c).η (min s t)) K) s
          (isClosed_le continuous_const hcd) hn
      have h2 := h1 s
      rw [min_eq_left hs.2, Metric.infDist_zero_of_mem hz] at h2
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  rw [he]
  refine MeasurableSet.iUnion fun n => MeasurableSet.iInter fun k => measurableSet_le measurable_const ?_
  exact (Metric.continuous_infDist_pt K).measurable.comp (meas_eta.comp (measurable_id.prodMk measurable_const))

theorem meas_cp (t : ℝ≥0) (k : ℕ) {K : Set ℂ} (hK : IsCompact K) : MeasurableSet {c : Chords | K ⊆ cp t k c} :=
  Lib.N4_6Component.measurable_compact_component (U := fun c : Chords => off t c) (off_open t) (fun _ hK => meas_off t hK) (zs k) hK

theorem meas_pt (t : ℝ≥0) (k j : ℕ) : MeasurableSet {c : Chords | zs j ∈ cp t k c} := by
  have := meas_cp t k (isCompact_singleton (x := zs j))
  simpa only [singleton_subset_iff] using this

theorem cp_open (t : ℝ≥0) (k : ℕ) (c : Chords) : IsOpen (cp t k c) := (off_open t c).connectedComponentIn

/-- The rational balls. -/
def qb (i : ℕ) : Set ℂ := Metric.closedBall (zs (Nat.unpair i).1) (1 / ((Nat.unpair i).2 + 1))

theorem qb_cover {V : Set ℂ} (hV : IsOpen V) {z : ℂ} (hz : z ∈ V) : ∃ i, z ∈ qb i ∧ qb i ⊆ V := by
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hV z hz
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hr)
  have h0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  obtain ⟨k, hk⟩ := zs_mem Metric.isOpen_ball ⟨z, Metric.mem_ball_self (x := z) h0⟩
  refine ⟨Nat.pair k n, ?_, fun w hw => hb ?_⟩
  · unfold qb; rw [Nat.unpair_pair]
    rw [Metric.mem_ball, dist_comm] at hk
    exact Metric.mem_closedBall.2 hk.le
  · unfold qb at hw; rw [Nat.unpair_pair] at hw
    have h1 := Metric.mem_closedBall.1 hw
    have h2 := Metric.mem_ball.1 hk
    have h3 := dist_triangle w (zs k) z
    refine Metric.mem_ball.2 ?_
    simp only at h1
    linarith

theorem meas_area (γ : ℝ) (t : ℝ≥0) (k : ℕ) (e : ℝ≥0∞) : MeasurableSet {p : HField × Chords | e < qArea γ p.1 (cp t k p.2)} := by
  have hQ : Measurable (qArea γ : HField → Measure ℂ) := (S03A2M.area_borel γ hWin).1
  have he : {p : HField × Chords | e < qArea γ p.1 (cp t k p.2)} = ⋃ N : ℕ, ⋃ F ∈ (Finset.range N).powerset,
      ((⋂ i ∈ Finset.range N, {p : HField × Chords | qb i ⊆ cp t k p.2 ↔ i ∈ F}) ∩ {p | e < qArea γ p.1 (⋃ i ∈ F, qb i)}) := by
    ext p
    have hU : cp t k p.2 = ⋃ N : ℕ, ⋃ i ∈ (Finset.range N).filter fun i => qb i ⊆ cp t k p.2, qb i := by
      ext z
      simp only [mem_iUnion, Finset.mem_filter, Finset.mem_range]
      constructor
      · intro hz
        obtain ⟨i, h1, h2⟩ := qb_cover (cp_open t k p.2) hz
        exact ⟨i + 1, i, ⟨Nat.lt_succ_self i, h2⟩, h1⟩
      · rintro ⟨N, i, ⟨-, h2⟩, h3⟩; exact h2 h3
    have hmono : Monotone fun N : ℕ => ⋃ i ∈ (Finset.range N).filter fun i => qb i ⊆ cp t k p.2, qb i := fun N M hNM => by
      refine biUnion_subset_biUnion_left fun i hi => ?_
      have hi' := Finset.mem_filter.1 hi
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 ((Finset.mem_range.1 hi'.1).trans_le hNM), hi'.2⟩
    have h1 : e < qArea γ p.1 (cp t k p.2) ↔ ∃ N : ℕ, e < qArea γ p.1 (⋃ i ∈ (Finset.range N).filter fun i => qb i ⊆ cp t k p.2, qb i) := by
      conv_lhs => rw [hU, hmono.measure_iUnion]
      exact lt_iSup_iff
    rw [mem_ofPred_eq, h1]
    simp only [mem_iUnion, mem_inter_iff, mem_iInter, mem_ofPred_eq, exists_prop]
    refine exists_congr fun N => ⟨fun h => ⟨_, Finset.mem_powerset.2 (Finset.filter_subset _ _), fun i hi => ?_, h⟩, ?_⟩
    · exact ⟨fun h => Finset.mem_filter.2 ⟨hi, h⟩, fun h => (Finset.mem_filter.1 h).2⟩
    · rintro ⟨F, hF, h2, h3⟩
      have : (Finset.range N).filter (fun i => qb i ⊆ cp t k p.2) = F := by
        ext i
        simp only [Finset.mem_filter]
        exact ⟨fun h => (h2 i h.1).1 h.2, fun h => ⟨Finset.mem_powerset.1 hF h, (h2 i (Finset.mem_powerset.1 hF h)).2 h⟩⟩
      rw [this]; exact h3
  rw [he]
  refine MeasurableSet.iUnion fun N => Finset.measurableSet_biUnion _ fun F _ => ((Finset.measurableSet_biInter _ fun i _ => ?_).inter ?_)
  · have h1 : MeasurableSet {p : HField × Chords | qb i ⊆ cp t k p.2} := measurable_snd (meas_cp t k (isCompact_closedBall _ _))
    exact h1.iff (MeasurableSet.const _)
  · have h1 : MeasurableSet (⋃ i ∈ F, qb i) := Finset.measurableSet_biUnion _ fun i _ => Metric.isClosed_closedBall.measurableSet
    exact measurableSet_lt measurable_const (((Measure.measurable_coe h1).comp hQ).comp measurable_fst)

theorem rest_unbdd {a : Stage} {c : Curve} (h : Zip.Drives a c) (t : ℝ≥0) : ¬ Bornology.IsBounded (rest a t) := by
  intro hb
  obtain ⟨C, hC⟩ := unzip_bound h t
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  obtain ⟨n, hn⟩ := exists_nat_gt (max (R + C) 0)
  have hn0 : (0 : ℝ) < n := (le_max_right _ _).trans_lt hn
  have hz : (n : ℂ) * Complex.I ∈ IGBlueprint.H := by show 0 < ((n : ℂ) * Complex.I).im; simpa using hn0
  have h1 := hC _ hz
  have h2 := hR _ ((conf h t).2.mapsTo hz)
  have h3 : ‖(n : ℂ) * Complex.I‖ = n := by simp
  have h4 := norm_sub_norm_le ((n : ℂ) * Complex.I) (a.unzip t (n * Complex.I))
  rw [norm_sub_rev, h3] at h4
  linarith [(le_max_left (R + C) 0).trans_lt hn]

/-- The list of the disks. -/
def lst (γ : ℝ) (t : ℝ≥0) (ε : ℝ) (p : HField × Chords) : Set ℕ :=
  {k | zs k ∈ cp t k p.2 ∧ (∃ N : ℕ, ∀ j, zs j ∈ cp t k p.2 → ‖zs j‖ ≤ N) ∧ ENNReal.ofReal ε < qArea γ p.1 (cp t k p.2) ∧ ∀ j < k, zs j ∉ cp t k p.2}

theorem meas_lst (γ : ℝ) (t : ℝ≥0) (ε : ℝ) (k : ℕ) : MeasurableSet {p : HField × Chords | k ∈ lst γ t ε p} := by
  have hp : ∀ j, MeasurableSet {p : HField × Chords | zs j ∈ cp t k p.2} := fun j => measurable_snd (meas_pt t k j)
  refine (hp k).inter (MeasurableSet.inter ?_ ((meas_area γ t k _).inter ?_))
  · have : {p : HField × Chords | ∃ N : ℕ, ∀ j, zs j ∈ cp t k p.2 → ‖zs j‖ ≤ N} = ⋃ N : ℕ, ⋂ j : ℕ, {p | zs j ∈ cp t k p.2 → ‖zs j‖ ≤ N} := by
      ext p; simp only [mem_ofPred_eq, mem_iUnion, mem_iInter]
    refine (congrArg MeasurableSet this).mpr (MeasurableSet.iUnion fun N => MeasurableSet.iInter fun j => (hp j).imp (MeasurableSet.const _))
  · have : {p : HField × Chords | ∀ j < k, zs j ∉ cp t k p.2} = ⋂ j : ℕ, ⋂ _ : j < k, {p | zs j ∈ cp t k p.2}ᶜ := by
      ext p; simp only [mem_ofPred_eq, mem_iInter, mem_compl_iff]
    exact (congrArg MeasurableSet this).mpr (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => (hp j).compl)

theorem lst_card (γ : ℝ) (t : ℝ≥0) (ε : ℝ) (p : HField × Chords) : (bigT γ (p.1, (p.2 : Curve)) t ε).ncard = (lst γ t ε p).ncard := by
  have h := dc p.2
  have h1 : bigT γ (p.1, (p.2 : Curve)) t ε = (fun k => cp t k p.2) '' lst γ t ε p := by
    ext U
    constructor
    · rintro ⟨c1, c2, c3⟩
      have ho := open_comp h t c1
      have hex := zs_mem ho (comp_nonempty c1)
      have e : cp t (Nat.find hex) p.2 = U := by
        obtain ⟨u, hu, rfl⟩ := c1
        exact (connectedComponentIn_eq (Nat.find_spec hex)).symm
      refine ⟨Nat.find hex, ⟨?_, ?_, ?_, ?_⟩, e⟩
      · rw [e]; exact Nat.find_spec hex
      · obtain ⟨R, hR⟩ := (other_bounded h t c1 c2).exists_norm_le
        obtain ⟨N, hN⟩ := exists_nat_ge R
        exact ⟨N, fun j hj => (hR _ (by rwa [e] at hj)).trans hN⟩
      · rw [e]; exact c3
      · intro j hj; rw [e]; exact Nat.find_min hex hj
    · rintro ⟨k, ⟨k1, ⟨N, k2⟩, k3, -⟩, rfl⟩
      have hz : zs k ∈ off t p.2 := connectedComponentIn_subset _ _ k1
      refine ⟨⟨_, hz, rfl⟩, fun e => ?_, k3⟩
      have e' : cp t k p.2 = rest (Zip.capOf p.2) t := e
      rw [e'] at k2
      obtain ⟨z, hz1, hz2⟩ : ∃ z ∈ rest (Zip.capOf p.2) t, (N : ℝ) < ‖z‖ := by
        by_contra hn
        push Not at hn
        exact rest_unbdd h t ((Metric.isBounded_iff_subset_closedBall 0).2 ⟨N, fun z hz => by simpa using hn z hz⟩)
      obtain ⟨j, hj1, hj2⟩ := zs_mem ((rest_open h t).inter (isOpen_lt continuous_const continuous_norm)) ⟨z, hz1, hz2⟩
      exact absurd (k2 j hj1) (not_le.2 hj2)
  rw [h1]
  refine InjOn.ncard_image fun k hk j hj e => ?_
  have e' : cp t k p.2 = cp t j p.2 := e
  rcases lt_trichotomy k j with h2 | h2 | h2
  · exact absurd (e' ▸ hk.1) (hj.2.2.2 k h2)
  · exact h2
  · exact absurd (e' ▸ hj.1) (hk.2.2.2 j h2)

theorem meas_cnt (γ : ℝ) (t : ℝ≥0) (ε : ℝ) : Measurable fun p : HField × Chords => ((bigT γ (p.1, (p.2 : Curve)) t ε).ncard : ℝ) := by
  simp only [lst_card]
  exact S08I.measurable_ncard (meas_lst γ t ε)

end MoT.N30
