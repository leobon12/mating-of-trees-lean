import MoT.Pf.S18_WalkMeas
import MoT.Pf.S17_N1

/-!
# Borel sets for the clauses on walks and mergers

The clauses of the merger lemma as Borel sets: on triples and pairs of curves, and, for the two clauses which speak of
the space filling curve itself, on the curve and one or two points.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S18_WalkSets

open MoT MoT.Sfc MoT.Pf.S18_WalkMeas IGBlueprint.Lib.N32_3Fin

/-! ## Clauses on curves -/

theorem mem_trace_iff (A : Curve) (z : Sph) : z ∈ A.trace ↔ ∃ u : unitInterval, A.rep u = z := by
  constructor
  · rintro ⟨t, ht, h⟩
    exact ⟨⟨t, ht⟩, (N17_2Chart.run_coe A ⟨t, ht⟩).symm.trans h⟩
  · rintro ⟨u, h⟩
    exact ⟨u, u.2, (N17_2Chart.run_coe A u).trans h⟩

theorem measurableSet_memTrace : MeasurableSet {p : Sph × Curve | p.1 ∈ p.2.trace} := by
  have hcl : IsClosed (Prod.fst '' {r : (RawCurve × Sph) × unitInterval | r.1.1 r.2 = r.1.2}) :=
    isClosedMap_fst_of_compactSpace _ (isClosed_eq
      (continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
      (continuous_snd.comp continuous_fst))
  have hm : Measurable fun p : Sph × Curve => (p.2.rep, p.1) :=
    (CurveRepMeasurable.measurable_rep.comp measurable_snd).prodMk measurable_fst
  have e : {p : Sph × Curve | p.1 ∈ p.2.trace} = (fun p : Sph × Curve => (p.2.rep, p.1)) ⁻¹'
      (Prod.fst '' {r : (RawCurve × Sph) × unitInterval | r.1.1 r.2 = r.1.2}) := by
    ext p
    rw [mem_ofPred_eq, mem_trace_iff]
    constructor
    · rintro ⟨u, h⟩
      exact ⟨((p.2.rep, p.1), u), h, rfl⟩
    · rintro ⟨⟨a, u⟩, h, ha⟩
      dsimp only at ha
      subst ha
      exact ⟨u, h⟩
  rw [e]
  exact hm hcl.measurableSet

attribute [local irreducible] IGBlueprint.Curve.merger in
/-- The walk from an intermediate time passes through the merger of the two outer walks. -/
theorem measurableSet_through :
    MeasurableSet {p : Curve × Curve × Curve | p.1.run (p.1.merger p.2.1).1 ∈ p.2.2.trace} := by
  have hm : Measurable fun p : Curve × Curve × Curve => (p.1.merger p.2.1).1 :=
    measurable_fst.comp (Measurable.comp (g := fun q : Curve × Curve => q.1.merger q.2) CurveMeas.measurable_merger
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
  have hr : Measurable fun x : Curve × ℝ => x.1.run x.2 := by
    have e : (fun x : Curve × ℝ => x.1.run x.2) = fun x => x.1.rep (projIcc (0 : ℝ) 1 zero_le_one x.2) := by
      funext x
      unfold Curve.run
      split_ifs with h h0
      · rw [projIcc_of_mem zero_le_one h]
      · rw [projIcc_of_le_left zero_le_one h0.le]; rfl
      · have h1 : 1 ≤ x.2 := le_of_lt (lt_of_not_ge fun h1 => h ⟨not_lt.1 h0, h1⟩)
        rw [projIcc_of_right_le zero_le_one h1]; rfl
    rw [e]
    exact (continuous_eval (F := C(unitInterval, Sph))).measurable.comp
      ((CurveRepMeasurable.measurable_rep.comp measurable_fst).prodMk
        ((continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).measurable.comp measurable_snd))
  have h1 : Measurable fun p : Curve × Curve × Curve => p.1.run (p.1.merger p.2.1).1 :=
    Measurable.comp (g := fun x : Curve × ℝ => x.1.run x.2) hr (measurable_fst.prodMk hm)
  exact measurableSet_memTrace.preimage (h1.prodMk (measurable_snd.comp measurable_snd))

theorem measurableSet_simple : MeasurableSet {A : Curve | A.Simple} := by
  have hcl : ∀ n : ℕ, IsClosed (Prod.fst '' {r : RawCurve × (unitInterval × unitInterval) |
      1 / ((n : ℝ) + 1) ≤ dist r.2.1 r.2.2 ∧ r.1 r.2.1 = r.1 r.2.2}) := fun n =>
    isClosedMap_fst_of_compactSpace _ ((isClosed_le continuous_const
      ((continuous_fst.comp continuous_snd).dist (continuous_snd.comp continuous_snd))).inter
      (isClosed_eq (continuous_eval.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
        (continuous_eval.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))))
  have e : {A : Curve | A.Simple} = Curve.rep ⁻¹' (⋃ n : ℕ, Prod.fst '' {r : RawCurve × (unitInterval × unitInterval) |
      1 / ((n : ℝ) + 1) ≤ dist r.2.1 r.2.2 ∧ r.1 r.2.1 = r.1 r.2.2})ᶜ := by
    ext A
    rw [mem_ofPred_eq, mem_preimage, mem_compl_iff, mem_iUnion]
    constructor
    · rintro h ⟨n, ⟨p, u, v⟩, ⟨hd, he⟩, hp⟩
      dsimp only at hp hd he
      subst hp
      have huv : (u : ℝ) = v := h u.2 v.2 (by rw [N17_2Chart.run_coe, N17_2Chart.run_coe]; exact he)
      rw [Subtype.ext huv, dist_self] at hd
      exact absurd hd (not_le.2 (by positivity))
    · intro h s hs t ht hst
      by_contra hne
      have hd : (0 : ℝ) < dist (⟨s, hs⟩ : unitInterval) ⟨t, ht⟩ :=
        dist_pos.2 fun he => hne (congrArg Subtype.val he)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hd
      refine h ⟨n, (A.rep, ⟨s, hs⟩, ⟨t, ht⟩), ⟨hn.le, ?_⟩, rfl⟩
      exact (N17_2Chart.run_coe A ⟨s, hs⟩).symm.trans (hst.trans (N17_2Chart.run_coe A ⟨t, ht⟩))
  rw [e]
  exact CurveRepMeasurable.measurable_rep (MeasurableSet.iUnion fun n => (hcl n).measurableSet).compl

theorem measurableSet_disjOpen : MeasurableSet {p : Curve × Curve | Disjoint p.1.openTrace p.2.openTrace} := by
  set K : ℕ → Set unitInterval := fun n => Subtype.val ⁻¹' Icc (1 / ((n : ℝ) + 2)) (1 - 1 / ((n : ℝ) + 2)) with hK
  have hKc : ∀ n, IsClosed (K n) := fun n => isClosed_Icc.preimage continuous_subtype_val
  set E : ℕ → Set (RawCurve × RawCurve) := fun n => Prod.fst '' {r : (RawCurve × RawCurve) × (unitInterval × unitInterval) |
      r.2.1 ∈ K n ∧ r.2.2 ∈ K n ∧ r.1.1 r.2.1 = r.1.2 r.2.2} with hE
  have hcl : ∀ n, IsClosed (E n) := fun n =>
    isClosedMap_fst_of_compactSpace _ (((hKc n).preimage (continuous_fst.comp continuous_snd)).inter
      (((hKc n).preimage (continuous_snd.comp continuous_snd)).inter
      (isClosed_eq (continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd)))
        (continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))))))
  have hin : ∀ (n : ℕ) (u : unitInterval), u ∈ K n → (u : ℝ) ∈ Ioo (0 : ℝ) 1 := fun n u hu => by
    have h0 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    exact ⟨h0.trans_le hu.1, lt_of_le_of_lt hu.2 (by linarith)⟩
  have e : {p : Curve × Curve | Disjoint p.1.openTrace p.2.openTrace} =
      (fun p : Curve × Curve => (p.1.rep, p.2.rep)) ⁻¹' (⋃ n, E n)ᶜ := by
    ext p
    rw [mem_ofPred_eq, mem_preimage, mem_compl_iff, mem_iUnion, disjoint_left]
    constructor
    · rintro h ⟨n, ⟨⟨a, b⟩, u, v⟩, ⟨hu, hv, he⟩, hp⟩
      simp only [Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      refine h ⟨u, hin n u hu, rfl⟩ ⟨v, hin n v hv, ?_⟩
      rw [N17_2Chart.run_coe, N17_2Chart.run_coe]
      exact he.symm
    · rintro h x ⟨s, hs, rfl⟩ ⟨t, ht, hst⟩
      have hm : (0 : ℝ) < min (min s (1 - s)) (min t (1 - t)) :=
        lt_min (lt_min hs.1 (sub_pos.2 hs.2)) (lt_min ht.1 (sub_pos.2 ht.2))
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hm
      have hn2 : 1 / ((n : ℝ) + 2) ≤ min (min s (1 - s)) (min t (1 - t)) :=
        le_of_lt (lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by linarith)) hn)
      simp only [le_min_iff] at hn2
      have hsI : s ∈ unitInterval := ⟨hs.1.le, hs.2.le⟩
      have htI : t ∈ unitInterval := ⟨ht.1.le, ht.2.le⟩
      refine h ⟨n, ((p.1.rep, p.2.rep), ⟨s, hsI⟩, ⟨t, htI⟩), ⟨⟨hn2.1.1, ?_⟩, ⟨hn2.2.1, ?_⟩, ?_⟩, rfl⟩
      · change s ≤ 1 - 1 / ((n : ℝ) + 2)
        linarith [hn2.1.2]
      · change t ≤ 1 - 1 / ((n : ℝ) + 2)
        linarith [hn2.2.2]
      · exact (N17_2Chart.run_coe p.1 ⟨s, hsI⟩).symm.trans (hst.symm.trans (N17_2Chart.run_coe p.2 ⟨t, htI⟩))
  rw [e]
  exact ((CurveRepMeasurable.measurable_rep.comp measurable_fst).prodMk
    (CurveRepMeasurable.measurable_rep.comp measurable_snd))
    (MeasurableSet.iUnion fun n => (hcl n).measurableSet).compl

theorem run_image_Ico (A : Curve) (a : ℝ) : A.run '' Ico 0 a = (fun u : unitInterval => A.rep u) '' {u | (u : ℝ) < a} := by
  ext x
  constructor
  · rintro ⟨t, ⟨h0, ha⟩, rfl⟩
    by_cases h1 : t ≤ 1
    · exact ⟨⟨t, h0, h1⟩, ha, (N17_2Chart.run_coe A ⟨t, h0, h1⟩).symm⟩
    · refine ⟨1, (lt_of_not_ge h1).trans ha, ?_⟩
      unfold Curve.run
      rw [dite_eq_right (fun h : t ∈ unitInterval => h1 h.2), ite_eq_right (not_lt.2 h0)]
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u, ⟨u.2.1, hu⟩, N17_2Chart.run_coe A u⟩

attribute [local irreducible] IGBlueprint.Curve.merger in
/-- The two walks are disjoint before their merger. -/
theorem measurableSet_disjInitial : MeasurableSet {p : Curve × Curve |
    Disjoint (p.1.run '' Ico 0 (p.1.merger p.2).1) (p.2.run '' Ico 0 (p.1.merger p.2).2)} := by
  set E : ℕ → Set ((RawCurve × RawCurve) × (ℝ × ℝ)) := fun n => Prod.fst ''
    {r : ((RawCurve × RawCurve) × (ℝ × ℝ)) × (unitInterval × unitInterval) |
      (r.2.1 : ℝ) ≤ r.1.2.1 - 1 / ((n : ℝ) + 1) ∧ (r.2.2 : ℝ) ≤ r.1.2.2 - 1 / ((n : ℝ) + 1) ∧
        r.1.1.1 r.2.1 = r.1.1.2 r.2.2} with hE
  have hcl : ∀ n, IsClosed (E n) := fun n => by
    have h1 : IsClosed {r : ((RawCurve × RawCurve) × (ℝ × ℝ)) × (unitInterval × unitInterval) |
        (r.2.1 : ℝ) ≤ r.1.2.1 - 1 / ((n : ℝ) + 1)} :=
      isClosed_le (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
        ((continuous_fst.comp (continuous_snd.comp continuous_fst)).sub continuous_const)
    have h2 : IsClosed {r : ((RawCurve × RawCurve) × (ℝ × ℝ)) × (unitInterval × unitInterval) |
        (r.2.2 : ℝ) ≤ r.1.2.2 - 1 / ((n : ℝ) + 1)} :=
      isClosed_le (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
        ((continuous_snd.comp (continuous_snd.comp continuous_fst)).sub continuous_const)
    have h3 : IsClosed {r : ((RawCurve × RawCurve) × (ℝ × ℝ)) × (unitInterval × unitInterval) |
        r.1.1.1 r.2.1 = r.1.1.2 r.2.2} :=
      isClosed_eq (continuous_eval.comp ((continuous_fst.comp (continuous_fst.comp continuous_fst)).prodMk
        (continuous_fst.comp continuous_snd)))
        (continuous_eval.comp ((continuous_snd.comp (continuous_fst.comp continuous_fst)).prodMk
        (continuous_snd.comp continuous_snd)))
    exact isClosedMap_fst_of_compactSpace _ (h1.inter (h2.inter h3))
  have hm : Measurable fun p : Curve × Curve => ((p.1.rep, p.2.rep), p.1.merger p.2) :=
    ((CurveRepMeasurable.measurable_rep.comp measurable_fst).prodMk
      (CurveRepMeasurable.measurable_rep.comp measurable_snd)).prodMk
      (Measurable.comp (g := fun q : Curve × Curve => q.1.merger q.2) CurveMeas.measurable_merger measurable_id)
  have e : {p : Curve × Curve | Disjoint (p.1.run '' Ico 0 (p.1.merger p.2).1) (p.2.run '' Ico 0 (p.1.merger p.2).2)} =
      (fun p : Curve × Curve => ((p.1.rep, p.2.rep), p.1.merger p.2)) ⁻¹' (⋃ n, E n)ᶜ := by
    ext p
    rw [mem_ofPred_eq, mem_preimage, mem_compl_iff, mem_iUnion, run_image_Ico, run_image_Ico, disjoint_left]
    generalize p.1.merger p.2 = m
    constructor
    · rintro h ⟨n, ⟨⟨⟨a, b⟩, c⟩, u, v⟩, ⟨hu, hv, he⟩, hp⟩
      simp only [Prod.mk.injEq] at hp
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hp
      have h0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      dsimp only at hu hv
      exact h ⟨u, (show (u : ℝ) < c.1 by linarith), rfl⟩ ⟨v, (show (v : ℝ) < c.2 by linarith), he.symm⟩
    · rintro h x ⟨u, hu, rfl⟩ ⟨v, hv, huv⟩
      have h0 : (0 : ℝ) < min (m.1 - u) (m.2 - v) := lt_min (sub_pos.2 hu) (sub_pos.2 hv)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt h0
      rw [lt_min_iff] at hn
      refine h ⟨n, (((p.1.rep, p.2.rep), m), u, v), ⟨?_, ?_, huv.symm⟩, rfl⟩
      · change (u : ℝ) ≤ m.1 - 1 / ((n : ℝ) + 1)
        linarith [hn.1]
      · change (v : ℝ) ≤ m.2 - 1 / ((n : ℝ) + 1)
        linarith [hn.2]
  rw [e]
  exact hm (MeasurableSet.iUnion fun n => (hcl n).measurableSet).compl

/-! ## Hit sets -/

/-- Inclusion of one moving set in another is Borel where the larger one is closed. -/
theorem exists_subset_set {α : Type*} [MeasurableSpace α] (F G : α → Set ℂ)
    (hF : ∀ U, IsOpen U → MeasurableSet {x | (F x ∩ U).Nonempty})
    (hG : ∀ U, IsOpen U → MeasurableSet {x | (G x ∩ U).Nonempty}) :
    ∃ B : Set α, MeasurableSet B ∧ ∀ x, IsClosed (G x) → (x ∈ B ↔ F x ⊆ G x) := by
  refine ⟨⋂ U ∈ TopologicalSpace.countableBasis ℂ,
    ({x | (F x ∩ U).Nonempty}ᶜ ∪ {x | (G x ∩ U).Nonempty}), ?_, fun x hx => ?_⟩
  · refine MeasurableSet.biInter (TopologicalSpace.countable_countableBasis ℂ) fun U hU => ?_
    have := TopologicalSpace.isOpen_of_mem_countableBasis hU
    exact (hF U this).compl.union (hG U this)
  · simp only [mem_iInter, mem_union, mem_compl_iff, mem_ofPred_eq]
    constructor
    · intro h z hz
      by_contra hzG
      obtain ⟨U, hU, hzU, hUG⟩ := (TopologicalSpace.isBasis_countableBasis ℂ).exists_subset_of_mem_open
        (mem_compl hzG) hx.isOpen_compl
      rcases h U hU with h1 | ⟨y, hy, hyU⟩
      · exact h1 ⟨z, hz, hzU⟩
      · exact hUG hyU hy
    · intro h U _
      by_cases h1 : (F x ∩ U).Nonempty
      · obtain ⟨z, hz, hzU⟩ := h1
        exact Or.inr ⟨z, h hz, hzU⟩
      · exact Or.inl h1

theorem measurableSet_finiteTrace_hit {α : Type*} [MeasurableSpace α] {A : α → Curve} (hA : Measurable A)
    (U : Set ℂ) (hU : IsOpen U) : MeasurableSet {x | ((A x).finiteTrace ∩ U).Nonempty} := by
  have hV : IsOpen (pt '' U) := OnePoint.isOpenEmbedding_coe.isOpenMap U hU
  have hm : MeasurableSet {p : RawCurve | ∃ u, p u ∈ pt '' U} := by
    have e : {p : RawCurve | ∃ u, p u ∈ pt '' U} = ⋃ u : unitInterval, (fun p : RawCurve => p u) ⁻¹' (pt '' U) := by
      ext p
      simp only [mem_ofPred_eq, mem_iUnion, mem_preimage]
    rw [e]
    exact (isOpen_iUnion fun u => hV.preimage (continuous_eval_const u)).measurableSet
  have e : {x | ((A x).finiteTrace ∩ U).Nonempty} =
      (fun x => (A x).rep) ⁻¹' {p : RawCurve | ∃ u, p u ∈ pt '' U} := by
    ext x
    constructor
    · rintro ⟨z, hz, hzU⟩
      obtain ⟨u, hu⟩ := (mem_trace_iff _ _).1 hz
      exact ⟨u, z, hzU, hu.symm⟩
    · rintro ⟨u, z, hzU, hu⟩
      exact ⟨z, (mem_trace_iff _ _).2 ⟨u, hu.symm⟩, hzU⟩
  rw [e]
  exact (CurveRepMeasurable.measurable_rep.comp hA) hm

theorem isClosed_finiteTrace (A : Curve) : IsClosed A.finiteTrace := by
  have e : A.trace = range fun u : unitInterval => A.rep u := by
    ext z
    exact mem_trace_iff A z
  have h : IsClosed A.trace := by
    rw [e]
    exact (isCompact_range A.rep.continuous).isClosed
  exact h.preimage OnePoint.continuous_coe

/-- The space filling curve as a continuous map. -/
def cmap (c : Contour) : C(ℝ, ℂ) := if h : Continuous c.η then ⟨c.η, h⟩ else ContinuousMap.const ℝ 0

theorem cmap_apply {c : Contour} (h : Continuous c.η) (t : ℝ) : cmap c t = c.η t := by
  unfold cmap
  rw [dite_eq_left h]
  rfl

theorem measurable_cmap : Measurable cmap := by
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  have hp : Measurable fun c : Contour => (c.η, decide (Continuous c.η)) :=
    comap_measurable fun c : Contour => (c.η, decide (Continuous c.η))
  have hs : MeasurableSet {c : Contour | Continuous c.η} := by
    have e : {c : Contour | Continuous c.η} = (fun c : Contour => decide (Continuous c.η)) ⁻¹' {true} := by
      ext c
      simp
    rw [e]
    exact (measurable_snd.comp hp) (measurableSet_singleton _)
  have e : (fun c => cmap c t) = fun c : Contour => if Continuous c.η then c.η t else 0 := by
    funext c
    unfold cmap
    split_ifs <;> rfl
  rw [e]
  exact Measurable.ite hs ((measurable_pi_apply t).comp (measurable_fst.comp hp)) measurable_const

/-- The hit sets of the points visited at two times in a closed relation to two given times are Borel. -/
theorem measurableSet_visit_hit {R : Set ((ℝ × ℝ) × (ℝ × ℝ))} (hR : IsClosed R) {U : Set ℂ} (hU : IsOpen U) :
    MeasurableSet {q : C(ℝ, ℂ) × (ℝ × ℝ) | ∃ a b : ℝ, (q.2, (a, b)) ∈ R ∧ q.1 a = q.1 b ∧ q.1 a ∈ U} := by
  obtain ⟨K, hK, -, hKU, -⟩ := hU.exists_iUnion_isClosed
  have e : {q : C(ℝ, ℂ) × (ℝ × ℝ) | ∃ a b : ℝ, (q.2, (a, b)) ∈ R ∧ q.1 a = q.1 b ∧ q.1 a ∈ U} =
      ⋃ n : ℕ, ⋃ N : ℕ, Prod.fst '' {r : (C(ℝ, ℂ) × (ℝ × ℝ)) × (Icc (-(N : ℝ)) N × Icc (-(N : ℝ)) N) |
        (r.1.2, ((r.2.1 : ℝ), (r.2.2 : ℝ))) ∈ R ∧ r.1.1 r.2.1 = r.1.1 r.2.2 ∧ r.1.1 r.2.1 ∈ K n} := by
    ext q
    simp only [mem_iUnion]
    constructor
    · rintro ⟨a, b, h1, h2, h3⟩
      rw [← hKU, mem_iUnion] at h3
      obtain ⟨n, hn⟩ := h3
      obtain ⟨N, hN⟩ := exists_nat_ge (max |a| |b|)
      have ha := abs_le.1 ((le_max_left _ _).trans hN)
      have hb := abs_le.1 ((le_max_right _ _).trans hN)
      exact ⟨n, N, (q, ⟨a, ha⟩, ⟨b, hb⟩), ⟨h1, h2, hn⟩, rfl⟩
    · rintro ⟨n, N, ⟨q', a, b⟩, ⟨h1, h2, h3⟩, hq⟩
      dsimp only at hq
      subst hq
      exact ⟨a, b, h1, h2, hKU ▸ mem_iUnion_of_mem n h3⟩
  rw [e]
  refine MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun N =>
    (isClosedMap_fst_of_compactSpace _ ?_).measurableSet
  have ha : Continuous fun r : (C(ℝ, ℂ) × (ℝ × ℝ)) × (Icc (-(N : ℝ)) N × Icc (-(N : ℝ)) N) => (r.2.1 : ℝ) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have hb : Continuous fun r : (C(ℝ, ℂ) × (ℝ × ℝ)) × (Icc (-(N : ℝ)) N × Icc (-(N : ℝ)) N) => (r.2.2 : ℝ) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  have hf : Continuous fun r : (C(ℝ, ℂ) × (ℝ × ℝ)) × (Icc (-(N : ℝ)) N × Icc (-(N : ℝ)) N) => r.1.1 :=
    continuous_fst.comp continuous_fst
  have va := continuous_eval.comp (hf.prodMk ha)
  have vb := continuous_eval.comp (hf.prodMk hb)
  exact (hR.preimage ((continuous_snd.comp continuous_fst).prodMk (ha.prodMk hb))).inter
    ((isClosed_eq va vb).inter ((hK n).preimage va))

/-! ## The two clauses on the space filling curve -/

/-- The frontier of a time interval consists of its points which are also visited outside it. -/
theorem frontier_interval {c : Contour} (hc : c.atArea) (hf : ContourFacts c) {s t : ℝ} (hst : s < t) :
    _root_.frontier (c.interval s t) = c.interval s t ∩ (past c s ∪ future c t) := by
  have hcont : Continuous c.η := hc.1.1
  have hI : IsClosed (c.interval s t) := S17_N1.isClosed_interval hcont s t
  have hP : IsClosed (past c s) := S17_N1.isClosed_image hc.1 isClosed_Iic
  have hF : IsClosed (future c t) := S17_N1.isClosed_image hc.1 isClosed_Ici
  have key : ∀ O : Set ℂ, IsOpen O → interior (c.interval s t) ∩ O = ∅ → O ⊆ closure (c.interval s t)ᶜ := by
    intro O hO h z hz
    refine mem_closure_iff.2 fun V hV hzV => ?_
    by_contra hne
    have hsub : V ∩ O ⊆ c.interval s t := fun y hy => by
      by_contra hy'
      exact hne ⟨y, hy.1, hy'⟩
    have h1 : z ∈ interior (c.interval s t) := interior_maximal hsub (hV.inter hO) ⟨hzV, hz⟩
    exact Set.eq_empty_iff_forall_notMem.1 h z ⟨h1, hz⟩
  have hsub1 : c.interval s t ⊆ future c s := image_mono fun a ha => ha.1
  have hsub2 : c.interval s t ⊆ past c t := image_mono fun a ha => ha.2
  have hPc : past c s ⊆ closure (c.interval s t)ᶜ := by
    rw [hf.past_regular s]
    refine closure_minimal (key _ isOpen_interior ?_) isClosed_closure
    exact Set.disjoint_iff_inter_eq_empty.1 ((hf.disjoint s).symm.mono_left (interior_mono hsub1))
  have hFc : future c t ⊆ closure (c.interval s t)ᶜ := by
    rw [hf.future_regular t]
    refine closure_minimal (key _ isOpen_interior ?_) isClosed_closure
    exact Set.disjoint_iff_inter_eq_empty.1 ((hf.disjoint t).mono_left (interior_mono hsub2))
  rw [frontier_eq_closure_inter_closure, hI.closure_eq]
  refine Subset.antisymm (inter_subset_inter_right _ ?_) (inter_subset_inter_right _ (union_subset hPc hFc))
  refine closure_minimal (fun z hz => ?_) (hP.union hF)
  obtain ⟨a, rfl⟩ := hc.2.1 z
  by_cases h1 : a ≤ s
  · exact Or.inl ⟨a, h1, rfl⟩
  by_cases h2 : t ≤ a
  · exact Or.inr ⟨a, h2, rfl⟩
  exact absurd ⟨a, ⟨le_of_not_ge h1, le_of_not_ge h2⟩, rfl⟩ hz

theorem ae_good {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) : ∀ᵐ c ∂curveLaw γ, c.atArea ∧ ContourFacts c := by
  filter_upwards [S17_N1.n17_1 γ hγ] with c h
  exact ⟨h.1, h.2.2⟩

theorem fst_eq {c : Contour} (hc : c.atArea) (w : ℂ) : fst w c = c.through w := by
  unfold fst
  rw [ite_eq_left (show c ∈ Gd from ⟨hc.1, hc.2.1⟩)]

/-- **The clause on the frontier**: the cut at the first visit of `w` is the union of the two walks. -/
theorem exists_frontierSet (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2) :
    ∃ B : Set (Contour × ℂ), MeasurableSet B ∧ ∀ᵐ c ∂curveLaw γ, ∀ w : ℂ, ((c, w) ∈ B ↔
      MoT.Sfc.cut c (c.through w) = (walk (γ ^ 2) c (c.through w) .left).finiteTrace ∪
        (walk (γ ^ 2) c (c.through w) .right).finiteTrace) := by
  have hk : flowing (γ ^ 2) := flowing_sq hγ
  set R : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {r | r.2.1 ≤ r.1.1 ∧ r.1.1 ≤ r.2.2} with hRdef
  have hR : IsClosed R := (isClosed_le (continuous_fst.comp continuous_snd)
    (continuous_fst.comp continuous_fst)).inter (isClosed_le (continuous_fst.comp continuous_fst)
    (continuous_snd.comp continuous_snd))
  set F : Contour × ℂ → Set ℂ := fun p => {z | ∃ a b : ℝ,
    (((fst p.2 p.1, fst p.2 p.1), (a, b)) ∈ R) ∧ cmap p.1 a = cmap p.1 b ∧ cmap p.1 a = z} with hFdef
  set G : Contour × ℂ → Set ℂ := fun p =>
    (walkFrom (γ ^ 2) .left p).finiteTrace ∪ (walkFrom (γ ^ 2) .right p).finiteTrace with hGdef
  have hF : ∀ U, IsOpen U → MeasurableSet {p | (F p ∩ U).Nonempty} := fun U hU => by
    have hm : Measurable fun p : Contour × ℂ => (cmap p.1, (fst p.2 p.1, fst p.2 p.1)) :=
      (measurable_cmap.comp measurable_fst).prodMk (S18_N8.meas_fst_joint.prodMk S18_N8.meas_fst_joint)
    have e : {p | (F p ∩ U).Nonempty} =
        (fun p : Contour × ℂ => (cmap p.1, (fst p.2 p.1, fst p.2 p.1))) ⁻¹'
          {q : C(ℝ, ℂ) × (ℝ × ℝ) | ∃ a b : ℝ, (q.2, (a, b)) ∈ R ∧ q.1 a = q.1 b ∧ q.1 a ∈ U} := by
      ext p
      constructor
      · rintro ⟨z, ⟨a, b, h1, h2, rfl⟩, hz⟩
        exact ⟨a, b, h1, h2, hz⟩
      · rintro ⟨a, b, h1, h2, h3⟩
        exact ⟨_, ⟨a, b, h1, h2, rfl⟩, h3⟩
    rw [e]
    exact hm (measurableSet_visit_hit hR hU)
  have hG : ∀ U, IsOpen U → MeasurableSet {p | (G p ∩ U).Nonempty} := fun U hU => by
    have e : {p | (G p ∩ U).Nonempty} = {p | ((walkFrom (γ ^ 2) .left p).finiteTrace ∩ U).Nonempty} ∪
        {p | ((walkFrom (γ ^ 2) .right p).finiteTrace ∩ U).Nonempty} := by
      ext p
      simp only [hGdef, mem_ofPred_eq, mem_union, union_inter_distrib_right, union_nonempty]
    rw [e]
    exact (measurableSet_finiteTrace_hit (measurable_walkFrom hk _) U hU).union
      (measurableSet_finiteTrace_hit (measurable_walkFrom hk _) U hU)
  obtain ⟨B1, hB1, h1⟩ := exists_subset_set F G hF hG
  obtain ⟨B2, hB2, h2⟩ := exists_subset_set G F hG hF
  refine ⟨B1 ∩ B2, hB1.inter hB2, ?_⟩
  filter_upwards [ae_good hγ, walkFrom_eq hγ] with c ⟨hat, _⟩ hw w
  have hcont : Continuous c.η := hat.1.1
  have eF : F (c, w) = MoT.Sfc.cut c (c.through w) := by
    ext z
    simp only [hFdef, hRdef, mem_ofPred_eq, fst_eq hat, cmap_apply hcont]
    constructor
    · rintro ⟨a, b, ⟨ha, hb⟩, hab, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, ⟨b, hb, hab.symm⟩⟩
    · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, hbz⟩⟩
      exact ⟨a, b, ⟨ha, hb⟩, hbz.symm, rfl⟩
  have eG : G (c, w) = (walk (γ ^ 2) c (c.through w) .left).finiteTrace ∪
      (walk (γ ^ 2) c (c.through w) .right).finiteTrace := by
    simp only [hGdef, hw]
  have cF : IsClosed (F (c, w)) := by
    rw [eF]
    exact (S17_N1.isClosed_image hat.1 isClosed_Iic).inter (S17_N1.isClosed_image hat.1 isClosed_Ici)
  have cG : IsClosed (G (c, w)) := (isClosed_finiteTrace _).union (isClosed_finiteTrace _)
  rw [mem_inter_iff, h1 _ cG, h2 _ cF, eF, eG]
  exact ⟨fun h => Subset.antisymm h.1 h.2, fun h => ⟨h.subset, h.superset⟩⟩

/-- **The clause between two times.** -/
theorem exists_betweenSet (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2) :
    ∃ B : Set (Contour × ℂ × ℂ), MeasurableSet B ∧ ∀ᵐ c ∂curveLaw γ, ∀ w w' : ℂ,
      c.through w < c.through w' → ((c, w, w') ∈ B ↔
        _root_.frontier (c.interval (c.through w) (c.through w')) ⊆
          ⋃ i, ((walk (γ ^ 2) c (c.through w) i).joinPath (walk (γ ^ 2) c (c.through w') i)).finiteTrace) := by
  have hk : flowing (γ ^ 2) := flowing_sq hγ
  set R : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {r | (r.1.1 ≤ r.2.1 ∧ r.2.1 ≤ r.1.2) ∧ (r.2.2 ≤ r.1.1 ∨ r.1.2 ≤ r.2.2)} with hRdef
  have c1 : Continuous fun r : (ℝ × ℝ) × (ℝ × ℝ) => r.1.1 := continuous_fst.comp continuous_fst
  have c2 : Continuous fun r : (ℝ × ℝ) × (ℝ × ℝ) => r.1.2 := continuous_snd.comp continuous_fst
  have c3 : Continuous fun r : (ℝ × ℝ) × (ℝ × ℝ) => r.2.1 := continuous_fst.comp continuous_snd
  have c4 : Continuous fun r : (ℝ × ℝ) × (ℝ × ℝ) => r.2.2 := continuous_snd.comp continuous_snd
  have hR : IsClosed R := ((isClosed_le c1 c3).inter (isClosed_le c3 c2)).inter
    ((isClosed_le c4 c1).union (isClosed_le c2 c4))
  set s : Contour × ℂ × ℂ → ℝ := fun p => fst p.2.1 p.1 with hs
  set t : Contour × ℂ × ℂ → ℝ := fun p => fst p.2.2 p.1 with ht
  have ms : Measurable s :=
    Measurable.comp (g := fun q : Contour × ℂ => fst q.2 q.1) S18_N8.meas_fst_joint
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have mt : Measurable t :=
    Measurable.comp (g := fun q : Contour × ℂ => fst q.2 q.1) S18_N8.meas_fst_joint
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  set F : Contour × ℂ × ℂ → Set ℂ := fun p => {z | ∃ a b : ℝ,
    (((s p, t p), (a, b)) ∈ R) ∧ cmap p.1 a = cmap p.1 b ∧ cmap p.1 a = z} with hFdef
  set J : Side → Contour × ℂ × ℂ → Curve := fun i p =>
    (walkFrom (γ ^ 2) i (p.1, p.2.1)).joinPath (walkFrom (γ ^ 2) i (p.1, p.2.2)) with hJ
  set G : Contour × ℂ × ℂ → Set ℂ := fun p => ⋃ i, (J i p).finiteTrace with hGdef
  have mJ : ∀ i, Measurable (J i) := fun i => by
    have h1 : Measurable fun p : Contour × ℂ × ℂ => walkFrom (γ ^ 2) i (p.1, p.2.1) :=
      Measurable.comp (g := walkFrom (γ ^ 2) i) (measurable_walkFrom hk i)
        (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    have h2 : Measurable fun p : Contour × ℂ × ℂ => walkFrom (γ ^ 2) i (p.1, p.2.2) :=
      Measurable.comp (g := walkFrom (γ ^ 2) i) (measurable_walkFrom hk i)
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    exact Measurable.comp (g := fun q : Curve × Curve => q.1.joinPath q.2) CurveMeas.measurable_joinPath
      (h1.prodMk h2)
  have hF : ∀ U, IsOpen U → MeasurableSet {p | (F p ∩ U).Nonempty} := fun U hU => by
    have hm : Measurable fun p : Contour × ℂ × ℂ => (cmap p.1, (s p, t p)) :=
      (measurable_cmap.comp measurable_fst).prodMk (ms.prodMk mt)
    have e : {p | (F p ∩ U).Nonempty} = (fun p : Contour × ℂ × ℂ => (cmap p.1, (s p, t p))) ⁻¹'
          {q : C(ℝ, ℂ) × (ℝ × ℝ) | ∃ a b : ℝ, (q.2, (a, b)) ∈ R ∧ q.1 a = q.1 b ∧ q.1 a ∈ U} := by
      ext p
      constructor
      · rintro ⟨z, ⟨a, b, h1, h2, rfl⟩, hz⟩
        exact ⟨a, b, h1, h2, hz⟩
      · rintro ⟨a, b, h1, h2, h3⟩
        exact ⟨_, ⟨a, b, h1, h2, rfl⟩, h3⟩
    rw [e]
    exact hm (measurableSet_visit_hit hR hU)
  have hG : ∀ U, IsOpen U → MeasurableSet {p | (G p ∩ U).Nonempty} := fun U hU => by
    have e : {p | (G p ∩ U).Nonempty} = ⋃ i : Side, {p | ((J i p).finiteTrace ∩ U).Nonempty} := by
      ext p
      simp only [hGdef, mem_ofPred_eq, mem_iUnion, iUnion_inter, nonempty_iUnion]
    have : Countable Side := Finite.to_countable
    rw [e]
    exact MeasurableSet.iUnion fun i => measurableSet_finiteTrace_hit (mJ i) U hU
  obtain ⟨B, hB, h1⟩ := exists_subset_set F G hF hG
  refine ⟨B, hB, ?_⟩
  filter_upwards [ae_good hγ, walkFrom_eq hγ] with c ⟨hat, hfacts⟩ hw w w' hlt
  have hcont : Continuous c.η := hat.1.1
  have eF : F (c, w, w') = _root_.frontier (c.interval (c.through w) (c.through w')) := by
    rw [frontier_interval hat hfacts hlt]
    ext z
    simp only [hFdef, hRdef, hs, ht, mem_ofPred_eq, fst_eq hat, cmap_apply hcont]
    constructor
    · rintro ⟨a, b, ⟨ha, hb⟩, hab, rfl⟩
      refine ⟨⟨a, ha, rfl⟩, ?_⟩
      rcases hb with hb | hb
      · exact Or.inl ⟨b, hb, hab.symm⟩
      · exact Or.inr ⟨b, hb, hab.symm⟩
    · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, hbz⟩ | ⟨b, hb, hbz⟩⟩
      · exact ⟨a, b, ⟨ha, Or.inl hb⟩, hbz.symm, rfl⟩
      · exact ⟨a, b, ⟨ha, Or.inr hb⟩, hbz.symm, rfl⟩
  have eG : G (c, w, w') = ⋃ i, ((walk (γ ^ 2) c (c.through w) i).joinPath
      (walk (γ ^ 2) c (c.through w') i)).finiteTrace := by
    simp only [hGdef, hJ, hw]
  have cG : IsClosed (G (c, w, w')) := isClosed_iUnion_of_finite fun i => isClosed_finiteTrace _
  have : Finite Side := by infer_instance
  rw [h1 _ cG, eF, eG]

end MoT.Pf.S18_WalkSets
