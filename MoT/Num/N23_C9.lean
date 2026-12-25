import MoT.Num.N23_ContLim
import IGBlueprint.Lib.N1_1LiftMeas
import IGBlueprint.Lib.N17_2Window

/-! # The content measure is a measurable function of the curve

The part of the curve at finite points is `{run t : run t ≠ ∞}`; these times are relatively open and `run` is continuous, so the
distance to it is an infimum over rational times (and the ends of the interval for an arc). Choose the measure on the complement of
a measurable null set which contains the bad curves, and zero elsewhere. On the good set the mass of `[s,t]` is the limit of scaled
areas, which is measurable. The measure may be infinite on `(0,1)`, while `Measurable.measure_of_isPiSystem` asks for finite
measures. So it is applied to the restrictions to `[1/n, 1-1/n]`, and the measure is the supremum of these. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real
open IGBlueprint

namespace MoT.N23

/-- The distance to an arc is the infimum over the rational times and the two ends at which the curve is finite. -/
private theorem infEDist_arc (A : Curve) (s t : ℝ) (z : ℂ) :
    Metric.infEDist z (arc A s t) =
      ⨅ u : ↥(({s, t} ∪ range ((↑) : ℚ → ℝ)) ∩ Icc s t),
        ⨅ (_ : A.run u ≠ pole), edist z (value (A.run u)) := by
  have hpt : ∀ u, A.run u ≠ pole → pt (value (A.run u)) = A.run u := by
    intro u hu
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 hu
    rw [← hw]
    rfl
  apply le_antisymm
  · refine le_iInf fun u => le_iInf fun hu => Metric.infEDist_le_edist_of_mem ?_
    change pt (value (A.run u)) ∈ A.run '' Icc s t
    rw [hpt _ hu]
    exact mem_image_of_mem _ u.2.2
  · refine Metric.le_infEDist.2 fun w hw => ?_
    obtain ⟨u, hu, huw⟩ : pt w ∈ A.run '' Icc s t := hw
    have hcont : Continuous A.run := IGBlueprint.Lib.N17_2Window.continuous_run A
    have hU : IsOpen {v | A.run v ≠ pole} := isOpen_ne.preimage hcont
    have huU : u ∈ {v | A.run v ≠ pole} := by
      change A.run u ≠ pole
      rw [huw]
      exact OnePoint.coe_ne_infty w
    have hval : value (A.run u) = w := by
      rw [huw]
      rfl
    have hg : ContinuousAt (fun v => edist z (value (A.run v))) u := by
      obtain ⟨a, ha⟩ := OnePoint.ne_infty_iff_exists.1 huU
      have h1 : ContinuousAt value (A.run u) := by
        rw [← ha]
        exact IGBlueprint.Lib.N1_1.continuousAt_value a
      exact continuousAt_const.edist (h1.comp hcont.continuousAt)
    rw [← hval]
    by_contra hlt
    push Not at hlt
    have hmem : u ∈ closure ((({s, t} ∪ range ((↑) : ℚ → ℝ)) ∩ Icc s t) ∩ {v | A.run v ≠ pole}) := by
      by_cases hend : u = s ∨ u = t
      · exact subset_closure ⟨⟨Or.inl hend, hu⟩, huU⟩
      · push Not at hend
        have hio : u ∈ Ioo s t ∩ {v | A.run v ≠ pole} :=
          ⟨⟨lt_of_le_of_ne hu.1 (Ne.symm hend.1), lt_of_le_of_ne hu.2 hend.2⟩, huU⟩
        refine closure_mono ?_ (Rat.denseRange_cast.open_subset_closure_inter (isOpen_Ioo.inter hU) hio)
        rintro v ⟨⟨hv, hvU⟩, hr⟩
        exact ⟨⟨Or.inr hr, Ioo_subset_Icc_self hv⟩, hvU⟩
    obtain ⟨v, hvlt, hvD, hvU⟩ := mem_closure_iff_nhds.1 hmem _ (hg.eventually_lt_const hlt)
    have hle : (⨅ u : ↥(({s, t} ∪ range ((↑) : ℚ → ℝ)) ∩ Icc s t),
        ⨅ (_ : A.run u ≠ pole), edist z (value (A.run u))) ≤ edist z (value (A.run v)) :=
      iInf_le_of_le ⟨v, hvD⟩ (iInf_le (fun _ : A.run v ≠ pole => edist z (value (A.run v))) hvU)
    exact hle.not_gt hvlt

private theorem measurable_infEDist_arc (s t : ℝ) :
    Measurable fun p : Curve × ℂ => Metric.infEDist p.2 (arc p.1 s t) := by
  classical
  have : BorelSpace Sph := ⟨rfl⟩
  have hc : Countable ↥(({s, t} ∪ range ((↑) : ℚ → ℝ)) ∩ Icc s t) :=
    ((((finite_singleton t).insert s).countable.union (countable_range _)).mono inter_subset_left).to_subtype
  have e : (fun p : Curve × ℂ => Metric.infEDist p.2 (arc p.1 s t)) = fun p =>
      ⨅ u : ↥(({s, t} ∪ range ((↑) : ℚ → ℝ)) ∩ Icc s t),
        if p.1.run u ≠ pole then edist p.2 (value (p.1.run u)) else ⊤ := by
    funext p
    rw [infEDist_arc]
    simp only [iInf_eq_if]
  rw [e]
  refine Measurable.iInf fun u => ?_
  have hr : Measurable fun p : Curve × ℂ => p.1.run u :=
    (IGBlueprint.Lib.N1_1.measurable_run u).comp measurable_fst
  exact Measurable.ite (hr isOpen_ne.measurableSet)
    (measurable_snd.edist (IGBlueprint.Lib.N1_1.measurable_value.comp hr)) measurable_const

/-- **The distance to the curve is measurable in the curve and the point together.** -/
theorem measurable_infDist_trace : Measurable fun p : Curve × ℂ => Metric.infDist p.2 p.1.finiteTrace :=
  (measurable_infEDist_arc 0 1).ennreal_toReal

/-- **The area of the neighbourhood of an arc is measurable in the curve.** -/
theorem measurable_volume_cthickening_arc (e s t : ℝ) :
    Measurable fun A : Curve => volume (Metric.cthickening e (arc A s t)) :=
  measurable_measure_prodMk_left (measurableSet_le (measurable_infEDist_arc s t) measurable_const)

/-- **The limit on a square is a Borel function of the curve**, for every curve. The scaled area is continuous from the left in `r`,
so the upper limit may be taken through the rationals. -/
theorem measurable_boxLim (d : ℝ) (n j : ℤ) (k : ℕ) : Measurable fun A : Curve => boxLim d A (dyadicSquare n j k) := by
  have hS : MeasurableSet (dyadicSquare n j k) :=
    (Complex.measurable_re measurableSet_Ico).inter (Complex.measurable_im measurableSet_Ico)
  have hb : (atTop : Filter ℝ).HasBasis (fun _ : ℕ => True) fun N => Ioi (N : ℝ) := by
    refine ⟨fun S => ?_⟩
    rw [mem_atTop_sets]
    constructor
    · rintro ⟨a, ha⟩
      obtain ⟨N, hN⟩ := exists_nat_ge a
      exact ⟨N, trivial, fun x hx => ha x (hN.trans (le_of_lt hx))⟩
    · rintro ⟨N, -, hN⟩
      exact ⟨(N : ℝ) + 1, fun x hx => hN (show (N : ℝ) < x by linarith)⟩
  have hsup : ∀ (A : Curve) (N : ℕ), (⨆ r ∈ Ioi (N : ℝ), boxApprox d A (dyadicSquare n j k) r) =
      ⨆ (q : ℚ) (_ : (N : ℝ) < q), boxApprox d A (dyadicSquare n j k) q := by
    intro A N
    apply le_antisymm
    · refine iSup₂_le fun r hr => ?_
      have hr' : (N : ℝ) < r := hr
      have htend : Tendsto (fun x : ℝ => volume (dyadicSquare n j k ∩
            {z | Metric.infDist z A.finiteTrace ≤ Real.exp (-r)}) * ENNReal.ofReal (Real.exp ((2 - d) * x)))
          (𝓝[<] r) (𝓝 (boxApprox d A (dyadicSquare n j k) r)) := by
        refine ENNReal.Tendsto.const_mul ?_ (Or.inl ?_)
        · exact (ENNReal.continuous_ofReal.comp (by fun_prop)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        · exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
      refine le_of_forall_lt fun c hc => ?_
      have h1 := htend.eventually_const_lt hc
      have h2 : ∀ᶠ x in 𝓝[<] r, (N : ℝ) < x := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hr')
      obtain ⟨a, ha, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (show r - 1 < r by linarith)).1 (h1.and h2)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show a < r from ha)
      obtain ⟨h3, h4⟩ := hsub ⟨hq1, hq2⟩
      refine h3.trans_le (le_iSup₂_of_le q h4 ?_)
      exact mul_le_mul' (measure_mono (inter_subset_inter_right _ fun z (hz : _ ≤ _) =>
        hz.trans (Real.exp_le_exp.2 (by linarith)))) le_rfl
    · exact iSup₂_le fun q hq => le_iSup₂_of_le (q : ℝ) hq le_rfl
  have e : (fun A : Curve => boxLim d A (dyadicSquare n j k)) = fun A =>
      ⨅ N : ℕ, ⨆ (q : ℚ) (_ : (N : ℝ) < q), boxApprox d A (dyadicSquare n j k) q := by
    funext A
    rw [boxLim, hb.limsup_eq_iInf_iSup]
    simp only [iInf_true, hsup]
  rw [e]
  refine Measurable.iInf fun N => Measurable.iSup fun q => Measurable.iSup fun _ => ?_
  have hE : MeasurableSet {p : Curve × ℂ | p.2 ∈ dyadicSquare n j k ∧
      Metric.infDist p.2 p.1.finiteTrace ≤ Real.exp (-(q : ℝ))} :=
    (measurable_snd hS).inter (measurableSet_le measurable_infDist_trace measurable_const)
  exact (measurable_measure_prodMk_left (ν := volume) hE).mul_const _

/-- **A measurable choice**, for any law `ν` on curves. The property `P` is carried along; it needs no measurability, since the
measure is determined by its arcs. -/
theorem exists_measurable_arcMeasure {d : ℝ} {ν : Measure Curve} {P : Curve → Measure ℝ → Prop}
    (h : ∀ᵐ A ∂ν, ∃ m : Measure ℝ, IsArcMeasure d A m ∧ P A m) :
    ∃ M : Curve → Measure ℝ, Measurable M ∧ ∀ᵐ A ∂ν, IsArcMeasure d A (M A) ∧ P A (M A) := by
  classical
  obtain ⟨G, hG, hG0, hGm⟩ : ∃ G : Set Curve, MeasurableSet G ∧ (∀ᵐ A ∂ν, A ∈ G) ∧
      ∀ A ∈ G, ∃ m : Measure ℝ, IsArcMeasure d A m ∧ P A m := by
    obtain ⟨N, hsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
    refine ⟨Nᶜ, hNm.compl, ?_, fun A hA => ?_⟩
    · exact measure_eq_zero_iff_ae_notMem.1 hN0
    · by_contra hc
      exact hA (hsub hc)
  obtain ⟨M, hM⟩ : ∃ M : Curve → Measure ℝ,
      M = fun A => if hA : A ∈ G then (hGm A hA).choose else 0 := ⟨_, rfl⟩
  have hin : ∀ A ∈ G, IsArcMeasure d A (M A) ∧ P A (M A) := by
    intro A hA
    rw [hM]
    simp only [dite_eq_left hA]
    exact (hGm A hA).choose_spec
  have hout : ∀ A ∉ G, M A = 0 := by
    intro A hA
    rw [hM]
    simp only [dite_eq_right hA]
  have hsupp : ∀ A, M A (Ioo 0 1)ᶜ = 0 := by
    intro A
    by_cases hA : A ∈ G
    · exact (hin A hA).1.supp
    · rw [hout A hA]
      rfl
  have hfin : ∀ (A) (s t : ℝ), 0 < s → t < 1 → M A (Icc s t) ≠ ∞ := by
    intro A s t hs ht
    by_cases hA : A ∈ G
    · exact (hin A hA).1.finite s t hs ht
    · rw [hout A hA]
      exact ENNReal.zero_ne_top
  -- the mass of a compact interval of interior times is measurable
  have hIcc : ∀ s t : ℝ, 0 < s → t < 1 → Measurable fun A => M A (Icc s t) := by
    intro s t hs ht
    by_cases hst : s ≤ t
    swap
    · simp only [Icc_eq_empty hst, measure_empty]
      exact measurable_const
    have he : Tendsto (fun i : ℕ => 1 / ((i : ℝ) + 1)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        Eventually.of_forall fun i => show (0 : ℝ) < 1 / ((i : ℝ) + 1) by positivity⟩
    refine measurable_of_tendsto_metrizable (f := fun (i : ℕ) A => if A ∈ G then
        volume (Metric.cthickening (1 / ((i : ℝ) + 1)) (arc A s t)) *
          ENNReal.ofReal ((1 / ((i : ℝ) + 1)) ^ (d - 2)) else 0) (fun i => ?_) ?_
    · exact Measurable.ite hG ((measurable_volume_cthickening_arc _ s t).mul_const _) measurable_const
    · refine tendsto_pi_nhds.2 fun A => ?_
      by_cases hA : A ∈ G
      · simp only [ite_eq_left hA]
        exact ((hin A hA).1.content s t hs hst ht).comp he
      · simp only [ite_eq_right hA, hout A hA, Measure.coe_zero, Pi.zero_apply]
        exact tendsto_const_nhds
  have hu : ∀ i : ℕ, (0 : ℝ) < 1 / ((i : ℝ) + 2) ∧ 1 - 1 / ((i : ℝ) + 2) < 1 := by
    intro i
    have : (0 : ℝ) < 1 / ((i : ℝ) + 2) := by positivity
    exact ⟨this, by linarith⟩
  have hres : ∀ i : ℕ, Measurable fun A =>
      (M A).restrict (Icc (1 / ((i : ℝ) + 2)) (1 - 1 / ((i : ℝ) + 2))) := by
    intro i
    have : ∀ A, IsFiniteMeasure ((M A).restrict (Icc (1 / ((i : ℝ) + 2)) (1 - 1 / ((i : ℝ) + 2)))) :=
      fun A => ⟨by
        rw [Measure.restrict_apply_univ]
        exact (hfin A _ _ (hu i).1 (hu i).2).lt_top⟩
    refine Measurable.measure_of_isPiSystem (S := range Iic)
      (by rw [BorelSpace.measurable_eq (α := ℝ)]; exact borel_eq_generateFrom_Iic ℝ) isPiSystem_Iic ?_ ?_
    · rintro _ ⟨a, rfl⟩
      have e : ∀ A, (M A).restrict (Icc (1 / ((i : ℝ) + 2)) (1 - 1 / ((i : ℝ) + 2))) (Iic a) =
          M A (Icc (1 / ((i : ℝ) + 2)) (min (1 - 1 / ((i : ℝ) + 2)) a)) := by
        intro A
        rw [Measure.restrict_apply measurableSet_Iic]
        congr 1
        ext x
        simp only [mem_inter_iff, mem_Iic, mem_Icc, le_min_iff]
        tauto
      simp only [e]
      exact hIcc _ _ (hu i).1 ((min_le_left _ _).trans_lt (hu i).2)
    · simp only [Measure.restrict_apply_univ]
      exact hIcc _ _ (hu i).1 (hu i).2
  have hmono : Monotone fun i : ℕ => Icc (1 / ((i : ℝ) + 2)) (1 - 1 / ((i : ℝ) + 2)) := by
    intro a b hab
    have : 1 / ((b : ℝ) + 2) ≤ 1 / ((a : ℝ) + 2) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 2)
    exact Icc_subset_Icc this (by linarith)
  have hunion : (⋃ i : ℕ, Icc (1 / ((i : ℝ) + 2)) (1 - 1 / ((i : ℝ) + 2))) = Ioo 0 1 := by
    ext x
    simp only [mem_iUnion, mem_Icc, mem_Ioo]
    constructor
    · rintro ⟨i, h1, h2⟩
      exact ⟨(hu i).1.trans_le h1, h2.trans_lt (hu i).2⟩
    · rintro ⟨h0, h1⟩
      obtain ⟨i, hi⟩ := exists_nat_one_div_lt (lt_min h0 (sub_pos.2 h1))
      have h2 : 1 / ((i : ℝ) + 2) ≤ 1 / ((i : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have h3 := min_le_left x (1 - x)
      have h4 := min_le_right x (1 - x)
      exact ⟨i, by linarith, by linarith⟩
  refine ⟨M, Measure.measurable_of_measurable_coe M fun B hB => ?_, ?_⟩
  · have e : (fun A => M A B) = fun A =>
        ⨆ i : ℕ, (M A).restrict (Icc (1 / ((i : ℝ) + 2)) (1 - 1 / ((i : ℝ) + 2))) B := by
      funext A
      have h1 : M A B = M A (B ∩ Ioo 0 1) := (measure_inter_conull (hsupp A)).symm
      have h2 : Monotone fun i : ℕ => B ∩ Icc (1 / ((i : ℝ) + 2)) (1 - 1 / ((i : ℝ) + 2)) :=
        fun a b hab => inter_subset_inter_right _ (hmono hab)
      rw [h1, ← hunion, inter_iUnion, h2.measure_iUnion]
      simp only [Measure.restrict_apply hB]
    rw [e]
    exact Measurable.iSup fun i => (Measure.measurable_coe hB).comp (hres i)
  · filter_upwards [hG0] with A hA
    exact hin A hA

end MoT.N23
