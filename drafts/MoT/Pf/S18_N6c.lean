import MoT.Pf.S18_N6b
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N1_1RestartJoin
import IGBlueprint.Lib.N14_1RecordLimit

/-!
# 18.N18.6: the clauses at marked points

A statement about the curve and its walks which holds for the curve of a field holds for the curve law, because the curve
determines the field modulo constants (`to_curve`). The clauses at marked points then follow from the field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT MoT.Sfc IGBlueprint.Lib.N1_1
open scoped ENNReal NNReal Real Classical

namespace MoT.Pf.S18_N6

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N32_1Fin
  IGBlueprint.Lib.N32_2Fin IGBlueprint.Lib.N29_11Fin
open MoT.Pf.S17_N17_2 MoT.Pf.S23_P1 MoT.Pf.S17_N17_2b MoT.Sfc
open MoT.Pf.S18_N1

/-! ## From the field to the curve law -/

lemma measurableSet_continuous_contour : MeasurableSet {c : Contour | Continuous c.η} := by
  have h : Measurable fun c : Contour => decide (Continuous c.η) := measurable_snd.comp (comap_measurable _)
  have e : {c : Contour | Continuous c.η} = (fun c : Contour => decide (Continuous c.η)) ⁻¹' {true} := by
    ext c
    simp
  rw [e]
  exact h (measurableSet_singleton _)

/-- Whatever holds for the curve of the field, for almost every field, holds for almost every curve of the curve law.
No measurability of the statement is needed. -/
theorem to_curve {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {Q : Contour → Prop}
    (h : ∀ᵐ x ∂plaw (sd (γ ^ 2)), Q (planeContour (γ ^ 2) (reduceField (period (γ ^ 2)) x))) :
    ∀ᵐ c ∂curveLaw γ, Q c := by
  have hk : flowing (γ ^ 2) := flowing_sq hγ
  have hper : (sd (γ ^ 2)).r = period (γ ^ 2) := N29_11Fin.sd_r hk
  have hr := N21_2.seed_r_pos (good hk)
  have mp : MeasurePreserving (fun x => planeContour (γ ^ 2) (reduceField (period (γ ^ 2)) x))
      (plaw (sd (γ ^ 2))) (curveLaw γ) := contour_preserving hk
  have mr : MeasurePreserving (reduceField (period (γ ^ 2))) (plaw (sd (γ ^ 2))) (wpField (period (γ ^ 2))) := by
    rw [← hper]; exact ⟨N21_2.measurable_reduce _, reduce_law hk⟩
  obtain ⟨L, R, hl, hr'⟩ := MoT.Pf.S17_N1.samples hk 0
  obtain ⟨-, g, hg, hgc⟩ := (IGBlueprint.n32_3 (γ ^ 2) _ 0 id L R hk (isProb_plaw (good hk)) hl hr').2.2.2.1
  change ∀ᵐ x ∂plaw (sd (γ ^ 2)), g (planeContour (γ ^ 2) (reduceField (period (γ ^ 2)) x)) =
    reduceField (period (γ ^ 2)) x at hgc
  have mg : MeasurePreserving g (curveLaw γ) (wpField (period (γ ^ 2))) := by
    refine ⟨hg, ?_⟩
    rw [← mp.map_eq, Measure.map_map hg mp.measurable, ← mr.map_eq]
    exact Measure.map_congr hgc
  have hQ : ∀ᵐ H ∂wpField (period (γ ^ 2)), Q (planeContour (γ ^ 2) H) := by
    have hr0 : 0 < period (γ ^ 2) := hper ▸ hr
    have e : plaw (sd (γ ^ 2)) = (wpField (period (γ ^ 2))).map ModField.rep := by
      rw [← hper]; exact N28_3.plane_background_law (good hk)
    rw [e] at h
    have h' := ae_of_ae_map (N21_2.measurable_rep hr0).aemeasurable h
    filter_upwards [h'] with H hH
    have e' : reduceField (U := ⊤) (period (γ ^ 2)) H.rep = H := N21_2.reduce_rep hr0 H
    rwa [e'] at hH
  have hcont : Measurable fun c => planeContour (γ ^ 2) (g c) := (IGBlueprint.n32_2 (γ ^ 2) hk).1.1.comp hg
  set E : Set Contour := {c | Continuous c.η} ∩ (fun c => planeContour (γ ^ 2) (g c)) ⁻¹' {c | Continuous c.η} ∩
    ⋂ q : ℚ, {c | (planeContour (γ ^ 2) (g c)).η q = c.η q} with hE
  have mE : MeasurableSet E :=
    (measurableSet_continuous_contour.inter (hcont measurableSet_continuous_contour)).inter
      (MeasurableSet.iInter fun q => measurableSet_eq_fun ((measurable_contour_eval q).comp hcont)
        (measurable_contour_eval q))
  have hEae : ∀ᵐ c ∂curveLaw γ, c ∈ E := by
    rw [← mp.map_eq]
    refine (ae_map_iff mp.measurable.aemeasurable mE).2 ?_
    filter_upwards [hgc, MoT.Pf.S17_N1.model_good hk] with x h1 h2
    have c1 : Continuous (planeContour (γ ^ 2) (reduceField (period (γ ^ 2)) x)).η := h2.1.1.1
    have e1 : planeContour (γ ^ 2) (g (planeContour (γ ^ 2) (reduceField (period (γ ^ 2)) x))) =
        planeContour (γ ^ 2) (reduceField (period (γ ^ 2)) x) := by rw [h1]
    refine ⟨⟨c1, ?_⟩, mem_iInter.2 fun q => ?_⟩
    · show Continuous (planeContour (γ ^ 2) (g _)).η
      rw [e1]; exact c1
    · show (planeContour (γ ^ 2) (g _)).η q = _
      rw [e1]
  filter_upwards [mg.quasiMeasurePreserving.ae hQ, hEae] with c h1 h2
  obtain ⟨⟨c1, c2⟩, c3⟩ := h2
  have e : planeContour (γ ^ 2) (g c) = c := by
    have : (planeContour (γ ^ 2) (g c)).η = c.η :=
      Continuous.ext_on Rat.denseRange_cast c2 c1 (by
        rintro _ ⟨q, rfl⟩
        exact mem_iInter.1 c3 q)
    exact congrArg Contour.mk this
  rwa [e] at h1

/-! ## Joining two walks -/

lemma swap_merger {a b : Curve} (h : IsLeast (a.tailPairs b) (a.merger b)) (h' : IsLeast (b.tailPairs a) (b.merger a)) :
    b.merger a = (a.merger b).swap := by
  have hm : ∀ x y : ℝ, (x, y) ∈ b.tailPairs a ↔ (y, x) ∈ a.tailPairs b := fun x y =>
    ⟨fun hx => ⟨hx.2.1, hx.1, hx.2.2.symm⟩, fun hx => ⟨hx.2.1, hx.1, hx.2.2.symm⟩⟩
  refine h'.unique ⟨(hm _ _).2 h.1, fun p hp => ?_⟩
  have := h.2 ((hm p.1 p.2).1 hp)
  exact ⟨this.2, this.1⟩

/-- The trace of the joining path of two walks which have a merger. -/
lemma joinPath_trace {a b : Curve} (hs : a.start ≠ b.start) (h : IsLeast (a.tailPairs b) (a.merger b)) :
    (a.joinPath b).trace = (a.part 0 (a.merger b).1).trace ∪ (b.part 0 (a.merger b).2).trace ∧
      (a.joinPath b).start = a.start ∧ (a.joinPath b).finish = b.start := by
  have hj : (a.part 0 (a.merger b).1).finish = (b.part 0 (a.merger b).2).rev.start := by
    have h1 : (a.part 0 (a.merger b).1).finish = a.run (a.merger b).1 := N1_1J.part_finish _ _ _
    have h2 : (b.part 0 (a.merger b).2).rev.start = (b.part 0 (a.merger b).2).finish := by
      unfold Curve.rev
      rw [N1_1J.part_start]
      rfl
    have h3 := congrArg Curve.start h.1.2.2
    rw [N1_1J.part_start, N1_1J.part_start] at h3
    rw [h1, h2, N1_1J.part_finish, h3]
  have e : a.joinPath b = (a.part 0 (a.merger b).1).join (b.part 0 (a.merger b).2).rev := by
    unfold Curve.joinPath
    rw [ite_eq_right hs]
  have hrev : ∀ c : Curve, c.rev.trace = c.trace := N14_1.trace_rev_eq
  refine ⟨?_, ?_, ?_⟩
  · rw [e, N7_3Fin.trace_join hj, hrev]
  · rw [e]
    rw [N1_1J.join_eq, N4_3Rep.start_ofFun (N1_1J.continuous_joinF hj).continuousOn]
    show (if (0 : ℝ) ≤ 1 / 2 then _ else _) = _
    rw [ite_eq_left (by norm_num), mul_zero]
    exact N1_1J.part_start _ _ _
  · rw [e, N1_1.join_finish _ _ hj]
    unfold Curve.rev
    rw [N1_1J.part_finish]
    exact N1_1J.part_start _ _ _

lemma simple_crv {x : ℝ → ℂ} {z : ℂ} (h : Ridge x z) (hne : ∀ s, x s ≠ z) (hi : Function.Injective x) :
    (crv x z).Simple := by
  have val : ∀ u ∈ unitInterval, (u = 0 ∧ (crv x z).run u = pt z) ∨ (u = 1 ∧ (crv x z).run u = pole) ∨
      ∃ s, ck h s = u ∧ (crv x z).run u = pt (x s) := by
    intro u hu
    rcases eq_or_lt_of_le hu.1 with h0 | h0
    · exact Or.inl ⟨h0.symm, h0 ▸ run_zero h⟩
    rcases eq_or_lt_of_le hu.2 with h1 | h1
    · exact Or.inr (Or.inl ⟨h1, h1 ▸ run_one h⟩)
    obtain ⟨s, hs⟩ := exists_ck h ⟨h0, h1⟩
    exact Or.inr (Or.inr ⟨s, hs, hs ▸ run_ck h s⟩)
  intro a ha b hb e
  rcases val a ha with ⟨a0, ea⟩ | ⟨a1, ea⟩ | ⟨s, hs, ea⟩ <;>
    rcases val b hb with ⟨b0, eb⟩ | ⟨b1, eb⟩ | ⟨t, ht, eb⟩ <;> rw [ea, eb] at e
  · rw [a0, b0]
  · exact absurd e (OnePoint.coe_ne_infty _)
  · exact absurd (OnePoint.coe_injective e).symm (hne t)
  · exact absurd e.symm (OnePoint.coe_ne_infty _)
  · rw [a1, b1]
  · exact absurd e.symm (OnePoint.coe_ne_infty _)
  · exact absurd (OnePoint.coe_injective e) (hne s)
  · exact absurd e (OnePoint.coe_ne_infty _)
  · rw [← hs, ← ht, hi (OnePoint.coe_injective e)]

/-! ## The clauses at marked points -/

/-- **The clauses of 18.N18.6 at marked points**, except the matching of the lengths. -/
structure MarksGood (γ : ℝ) (c : Contour) (S : Set ℝ) : Prop where
  single : ∀ t ∈ S, c.η ⁻¹' {c.η t} = {t}
  frontier : ∀ t ∈ S, cut c t = (walk (γ ^ 2) c t .left).finiteTrace ∪ (walk (γ ^ 2) c t .right).finiteTrace
  merge : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → ∀ i, let A := walk (γ ^ 2) c s i; let B := walk (γ ^ 2) c t i
    IsLeast (A.tailPairs B) (A.merger B)
  between : ∀ s ∈ S, ∀ t ∈ S, s < t → _root_.frontier (c.interval s t) ⊆
    ⋃ i, ((walk (γ ^ 2) c s i).joinPath (walk (γ ^ 2) c t i)).finiteTrace
  through : ∀ s ∈ S, ∀ u ∈ S, ∀ t ∈ S, s < u → u < t → ∀ i,
    let A := walk (γ ^ 2) c s i; let B := walk (γ ^ 2) c t i
    A.run (A.merger B).1 ∈ (walk (γ ^ 2) c u i).trace
  low : γ ^ 2 ≤ 2 → ∀ s ∈ S, ∀ t ∈ S, ∀ i, let A := walk (γ ^ 2) c s i
    A.Simple ∧ Disjoint A.openTrace (walk (γ ^ 2) c t i.opp).openTrace
  lowMerge : γ ^ 2 ≤ 2 → ∀ s ∈ S, ∀ t ∈ S, s ≠ t → ∀ i, let A := walk (γ ^ 2) c s i; let B := walk (γ ^ 2) c t i
    Disjoint (A.run '' Ico 0 (A.merger B).1) (B.run '' Ico 0 (A.merger B).2)

/-- **18.N18.6 at marked points**, except the matching of the lengths, for the curve law. -/
theorem marks_good (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (z : ℕ → ℂ) :
    ∀ᵐ c ∂curveLaw γ, MarksGood γ c (range fun n => c.through (z n)) := by
  have hk : flowing (γ ^ 2) := flowing_sq hγ
  obtain ⟨-, ⟨F, hF⟩, -⟩ := graph28_3 IGBlueprint.n27_5 IGBlueprint.n28_2 hk
  obtain ⟨w, hw, hι⟩ := exists_seeds z
  choose ι hι using hι
  choose A _ hA hA' using fun (i : Side) (q : ℕ) => exists_ray_sample hk hF (colourAngle i) (w q)
  have htrees : WholeTrees (γ ^ 2) (plaw (sd (γ ^ 2))) w id (fun h q => A .left q h) (fun h q => A .right q h) := by
    have e : ∀ i : Side, planeSamples (γ ^ 2) (colourAngle i) (plaw (sd (γ ^ 2))) w id fun h q => A i q h := fun i =>
      ⟨hk, (IGBlueprint.Lib.N34_5Fin.smp_of hk (hA i 0)).1, isProb_plaw (good hk),
        by rw [show period (γ ^ 2) = (sd (γ ^ 2)).r from (sd_r hk).symm]; exact ⟨aemeasurable_id, Measure.map_id⟩,
        fun q => (IGBlueprint.Lib.N34_5Fin.smp_of hk (hA i q)).2.2⟩
    exact ⟨hw, e .left, e .right⟩
  have hfam : WalkFamily (γ ^ 2) (plaw (sd (γ ^ 2))) w id (fun h p => A p.2 p.1 h) :=
    ⟨hk, fits_plane hk, isProb_plaw (good hk), ⟨aemeasurable_id, Measure.map_id⟩, fun p => hA p.2 p.1⟩
  have : Countable Side :=
    Function.Injective.countable (f := fun i : Side => decide (i = .left)) fun a b h => by
      cases a <;> cases b <;> simp_all
  have hread : ∀ᵐ h ∂plaw (sd (γ ^ 2)), ∀ i q,
      walk (γ ^ 2) (planeContour (γ ^ 2) (reduceField (period (γ ^ 2)) h))
        ((planeContour (γ ^ 2) (reduceField (period (γ ^ 2)) h)).through (w q)) i = Ray.limitPath ⊤ (w q) (A i q h) :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun q => walk_read hk hF (w q) i (A i q) (hA' i q)
  have hcut : ∀ᵐ h ∂plaw (sd (γ ^ 2)), ∀ q,
      let c := planeContour (γ ^ 2) (reduceField (period (γ ^ 2)) h)
      cut c (c.through (w q)) = (Ray.limitPath ⊤ (w q) (A .left q h)).finiteTrace ∪
        (Ray.limitPath ⊤ (w q) (A .right q h)).finiteTrace := by
    refine ae_all_iff.2 fun q => ?_
    have o : ∀ i : Side, ordinarySample (plaw (sd (γ ^ 2))) (.plane (period (γ ^ 2))) (γ ^ 2) (w q)
        (colourAngle i) id (A i q) := fun i =>
      ⟨(IGBlueprint.Lib.N34_5Fin.smp_of hk (hA i q)).1,
        by rw [show period (γ ^ 2) = (sd (γ ^ 2)).r from (sd_r hk).symm]; exact ⟨aemeasurable_id, Measure.map_id⟩,
        (IGBlueprint.Lib.N34_5Fin.smp_of hk (hA i q)).2.2⟩
    have := isProb_plaw (good hk)
    exact MoT.Pf.S17_N1.n17_1_mark γ hγ _ id (A .left q) (A .right q) (w q) (o .left) (o .right)
  have hline : ∀ᵐ h ∂plaw (sd (γ ^ 2)), ∀ i q, ∃ x : ℝ → ℂ, Ridge x (w q) ∧ (∀ s, x s ≠ w q) ∧
      (γ ^ 2 ≤ 2 → Function.Injective x) ∧ Ray.limitPath ⊤ (w q) (A i q h) = crv x (w q) := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun q => ?_
    have inj : ∀ᵐ h ∂plaw (sd (γ ^ 2)), γ ^ 2 ≤ 2 → Function.Injective (ln F (colourAngle i) (w q) h) := by
      by_cases h2 : γ ^ 2 ≤ 2
      · exact (ae_injective hk (h2.trans (by norm_num)) hF (colourAngle i) (w q)).mono fun _ h _ => h
      · exact Eventually.of_forall fun _ h => absurd h h2
    filter_upwards [hA' i q, ae_ray hk hF (colourAngle i) (w q), inj] with h h1 n1 h2
    obtain ⟨j, hj⟩ := h1
    exact ⟨_, n1.ridge (w q), n1.ne_seed, h2, by rw [hj]; exact n1.limitPath j (w q)⟩
  have hmerge : ∀ᵐ h ∂plaw (sd (γ ^ 2)), ∀ (i : Side) (n m : ℕ), w n ≠ w m →
      let X := Ray.limitPath ⊤ (w n) (A i n h)
      let Y := Ray.limitPath ⊤ (w m) (A i m h)
      IsLeast (X.tailPairs Y) (X.merger Y) ∧ (γ ^ 2 ≤ 2 → Disjoint (X.run '' Ico 0 (X.merger Y).1) (Y.run '' Ico 0 (X.merger Y).2)) := by
    filter_upwards [n18_1_merge γ hγ (plaw (sd (γ ^ 2))) w id _ hfam] with h h1 i n m hnm
    have h2 := (h1 i n m hnm).2.2.2.2.2
    exact ⟨h2.1, fun hg => (h2.2 (hg.trans (by norm_num))).1⟩
  have hlow : ∀ᵐ h ∂plaw (sd (γ ^ 2)), γ ^ 2 ≤ 2 → ∀ (i : Side) (n m : ℕ),
      Disjoint (Ray.limitPath ⊤ (w n) (A i n h)).openTrace (Ray.limitPath ⊤ (w m) (A i.opp m h)).openTrace := by
    by_cases h2 : γ ^ 2 ≤ 2
    swap
    · exact Eventually.of_forall fun _ h => absurd h h2
    have hpos : ∀ᵐ h ∂plaw (sd (γ ^ 2)), ∀ i q,
        (walkPass (γ ^ 2) (w q) i (A i q h)).pos = ln F (colourAngle i) (w q) h := by
      refine ae_all_iff.2 fun i => ae_all_iff.2 fun q => ?_
      filter_upwards [hA' i q, ae_ray hk hF (colourAngle i) (w q)] with h h1 n1
      obtain ⟨j, hj⟩ := h1
      unfold walkPass
      rw [hj]
      exact funext fun r => n1.pos_eq r
    have hxi : ∀ᵐ h ∂plaw (sd (γ ^ 2)), ∀ i q,
        Ridge (ln F (colourAngle i) (w q) h) (w q) ∧
          Ray.limitPath ⊤ (w q) (A i q h) = crv (ln F (colourAngle i) (w q) h) (w q) := by
      refine ae_all_iff.2 fun i => ae_all_iff.2 fun q => ?_
      filter_upwards [hA' i q, ae_ray hk hF (colourAngle i) (w q)] with h h1 n1
      obtain ⟨j, hj⟩ := h1
      exact ⟨n1.ridge (w q), by rw [hj]; exact n1.limitPath j (w q)⟩
    filter_upwards [n18_1_low γ hγ h2 (plaw (sd (γ ^ 2))) w id _ hfam, hpos, hxi] with h h1 h3 h4 _ i n m
    obtain ⟨r1, e1⟩ := h4 i n
    obtain ⟨r2, e2⟩ := h4 i.opp m
    have open_pt : ∀ (x : ℝ → ℂ) (z : ℂ), Ridge x z → ∀ p ∈ (crv x z).openTrace, ∃ s, p = pt (x s) := by
      rintro x z r _ ⟨u, hu, rfl⟩
      obtain ⟨s, hs⟩ := exists_ck r hu
      exact ⟨s, hs ▸ run_ck r s⟩
    rw [e1, e2, Set.disjoint_left]
    intro p hp hp'
    obtain ⟨s, hs⟩ := open_pt _ _ r1 p hp
    obtain ⟨t, ht⟩ := open_pt _ _ r2 p hp'
    have hne : i ≠ i.opp := by cases i <;> decide
    refine h1 (n, i) (m, i.opp) s t hne ?_
    show (walkPass (γ ^ 2) (w n) i (A i n h)).pos s = (walkPass (γ ^ 2) (w m) i.opp (A i.opp m h)).pos t
    rw [h3 i n, h3 i.opp m]
    exact OnePoint.coe_injective (hs.symm.trans ht)
  have htrees' := (IGBlueprint.n32_2 (γ ^ 2) hk).1.2 _ w id _ _ htrees
  have hsample : ∀ᵐ c ∂curveLaw γ,
      (∀ i q, ∃ x : ℝ → ℂ, Ridge x (w q) ∧ (∀ s, x s ≠ w q) ∧ (γ ^ 2 ≤ 2 → Function.Injective x) ∧
        walk (γ ^ 2) c (c.through (w q)) i = crv x (w q)) ∧
      (∀ q, c.atMark (w q)) ∧
      (∀ q, cut c (c.through (w q)) = (walk (γ ^ 2) c (c.through (w q)) .left).finiteTrace ∪
        (walk (γ ^ 2) c (c.through (w q)) .right).finiteTrace) ∧
      (∀ (i : Side) (n m : ℕ), w n ≠ w m →
        let X := walk (γ ^ 2) c (c.through (w n)) i
        let Y := walk (γ ^ 2) c (c.through (w m)) i
        IsLeast (X.tailPairs Y) (X.merger Y) ∧
          (γ ^ 2 ≤ 2 → Disjoint (X.run '' Ico 0 (X.merger Y).1) (Y.run '' Ico 0 (X.merger Y).2))) ∧
      (∀ q q', c.through (w q) < c.through (w q') → _root_.frontier (c.interval (c.through (w q)) (c.through (w q'))) ⊆
        (((walk (γ ^ 2) c (c.through (w q)) .left).joinPath (walk (γ ^ 2) c (c.through (w q')) .left)).join
          ((walk (γ ^ 2) c (c.through (w q')) .right).joinPath (walk (γ ^ 2) c (c.through (w q)) .right))).finiteTrace) ∧
      (γ ^ 2 ≤ 2 → ∀ (i : Side) (n m : ℕ), Disjoint (walk (γ ^ 2) c (c.through (w n)) i).openTrace
        (walk (γ ^ 2) c (c.through (w m)) i.opp).openTrace) := by
    refine to_curve hγ ?_
    filter_upwards [hread, hcut, hline, hmerge, hlow, htrees'] with h h1 h2 h3 h4 h5 h6
    set c := planeContour (γ ^ 2) (reduceField (period (γ ^ 2)) h) with hc
    replace h6 : c.realizes (γ ^ 2) w (fun q => A .left q h) (fun q => A .right q h) := h6
    obtain ⟨harea, -, ⟨⟨-, T, -, -, hT, hTv⟩, -, -⟩, hmark, himg⟩ := h6
    have hthr : ∀ q, T q = c.through (w q) := fun q => by
      have : T q ∈ c.η ⁻¹' {w q} := hTv q
      rw [hmark q] at this
      simpa using this
    refine ⟨fun i q => ?_, hmark, fun q => ?_, fun i n m hnm => ?_, fun q q' hlt => ?_, fun hg i n m => ?_⟩
    · obtain ⟨x, r1, r2, r3, r4⟩ := h3 i q
      exact ⟨x, r1, r2, r3, (h1 i q).trans r4⟩
    · rw [h1 .left q, h1 .right q]
      exact h2 q
    · rw [h1 i n, h1 i m]
      exact h4 i n m hnm
    · have hr : leftOrder (γ ^ 2) w (fun q => A .left q h) q q' := by
        rw [hT, hthr, hthr]
        exact hlt
      rw [h1 .left q, h1 .left q', h1 .right q, h1 .right q']
      exact (himg q q' hr).2.1
    · rw [h1 i n, h1 i.opp m]
      exact h5 hg i n m
  filter_upwards [hsample, MoT.Pf.S17_N1.n17_1 γ hγ, ae_all_iff.2 fun n => MoT.Pf.S17_N1.n17_1_once γ hγ (z n),
    merger_order_marks γ hγ z] with c h harea honce horder
  obtain ⟨hline, hmark, hcut, hmerge, hbetween, hlow⟩ := h
  have hat : c.atArea := harea.1
  have hz : ∀ n, c.through (z n) = c.through (w (ι n)) := fun n => by rw [hι]
  have hne : ∀ n m, c.through (z n) ≠ c.through (z m) → w (ι n) ≠ w (ι m) := fun n m h e => by
    rw [hι, hι] at e
    exact h (by rw [e])
  have hmg : ∀ s ∈ range fun n => c.through (z n), ∀ t ∈ range fun n => c.through (z n), s ≠ t → ∀ i,
      let X := walk (γ ^ 2) c s i; let Y := walk (γ ^ 2) c t i
      IsLeast (X.tailPairs Y) (X.merger Y) := by
    rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩ hst i
    have := (hmerge i _ _ (hne n m hst)).1
    rwa [← hz, ← hz] at this
  refine ⟨?_, ?_, hmg, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    have e : c.η (c.through (z n)) = z n := (IGBlueprint.Lib.N34_4.Trav.through_spec hat (z n)).1
    rw [e]
    exact honce n
  · rintro _ ⟨n, rfl⟩
    simp only [hz]
    exact hcut _
  · rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩ hst
    have hb := hbetween (ι n) (ι m) (by rw [← hz n, ← hz m]; exact hst)
    have m1 := fun i => (hmerge i _ _ (hne n m hst.ne)).1
    have m2 := fun i => (hmerge i _ _ (hne m n hst.ne')).1
    have hstart : ∀ i, ∀ n m, w (ι n) ≠ w (ι m) →
        (walk (γ ^ 2) c (c.through (w (ι n))) i).start ≠ (walk (γ ^ 2) c (c.through (w (ι m))) i).start := by
      intro i n m hnm e
      obtain ⟨x, rx, -, -, ex⟩ := hline i (ι n)
      obtain ⟨y, ry, -, -, ey⟩ := hline i (ι m)
      rw [ex, ey] at e
      unfold Curve.start at e
      rw [run_zero rx, run_zero ry] at e
      exact hnm (OnePoint.coe_injective e)
    simp only [← hz] at hb m1 m2 hstart
    have hne' : w (ι n) ≠ w (ι m) := hne n m hst.ne
    have hne'' : w (ι m) ≠ w (ι n) := hne'.symm
    have J1 := joinPath_trace (hstart .left n m hne') (m1 .left)
    have J2 := joinPath_trace (hstart .right m n hne'') (m2 .right)
    have J3 := joinPath_trace (hstart .right n m hne') (m1 .right)
    have hsw := swap_merger (m1 .right) (m2 .right)
    have htr : (((walk (γ ^ 2) c (c.through (z m)) .right).joinPath (walk (γ ^ 2) c (c.through (z n)) .right))).trace =
        (((walk (γ ^ 2) c (c.through (z n)) .right).joinPath (walk (γ ^ 2) c (c.through (z m)) .right))).trace := by
      rw [J2.1, J3.1, hsw, union_comm]
      rfl
    have hfin : ((walk (γ ^ 2) c (c.through (z n)) .left).joinPath (walk (γ ^ 2) c (c.through (z m)) .left)).finish =
        ((walk (γ ^ 2) c (c.through (z m)) .right).joinPath (walk (γ ^ 2) c (c.through (z n)) .right)).start := by
      rw [J1.2.2, J2.2.1]
      obtain ⟨x, rx, -, -, ex⟩ := hline .left (ι m)
      obtain ⟨y, ry, -, -, ey⟩ := hline .right (ι m)
      rw [hz, ex, ey]
      unfold Curve.start
      rw [run_zero rx, run_zero ry]
    intro p hp
    have h1 : pt p ∈ (((walk (γ ^ 2) c (c.through (z n)) .left).joinPath (walk (γ ^ 2) c (c.through (z m)) .left)).join
        ((walk (γ ^ 2) c (c.through (z m)) .right).joinPath (walk (γ ^ 2) c (c.through (z n)) .right))).trace := hb hp
    rw [N7_3Fin.trace_join hfin, htr] at h1
    rcases h1 with h1 | h1
    · exact mem_iUnion.2 ⟨.left, h1⟩
    · exact mem_iUnion.2 ⟨.right, h1⟩
  · rintro _ ⟨n, rfl⟩ _ ⟨l, rfl⟩ _ ⟨m, rfl⟩ hsu hut i
    have hle := horder n l m hsu hut i
    have h1 := hmg _ ⟨n, rfl⟩ _ ⟨m, rfl⟩ (hsu.trans hut).ne i
    have h2 := hmg _ ⟨n, rfl⟩ _ ⟨l, rfl⟩ hsu.ne i
    set X := walk (γ ^ 2) c (c.through (z n)) i
    set Y := walk (γ ^ 2) c (c.through (z m)) i
    set C := walk (γ ^ 2) c (c.through (z l)) i
    have hb : (X.merger Y).1 ∈ Icc (X.merger C).1 1 := ⟨hle, h1.1.1.2.le⟩
    have hx : X.run (X.merger Y).1 ∈ (X.part (X.merger C).1 1).trace := by
      rw [N15_1.trace_part X h2.1.1.1.le h2.1.1.2.le le_rfl]
      exact mem_image_of_mem _ hb
    rw [h2.1.2.2, N15_1.trace_part C h2.1.2.1.1.le h2.1.2.1.2.le le_rfl] at hx
    obtain ⟨u, hu, e⟩ := hx
    exact ⟨u, ⟨h2.1.2.1.1.le.trans hu.1, hu.2⟩, e⟩
  · intro hg
    rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩ i
    simp only [hz]
    refine ⟨?_, hlow hg i _ _⟩
    obtain ⟨x, rx, hx, hinj, ex⟩ := hline i (ι n)
    rw [ex]
    exact simple_crv rx hx (hinj hg)
  · intro hg
    rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩ hst i
    have := (hmerge i _ _ (hne n m hst)).2 hg
    rwa [← hz, ← hz] at this

end MoT.Pf.S18_N6
