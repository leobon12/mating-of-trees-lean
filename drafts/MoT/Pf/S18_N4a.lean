import MoT.Pf.S17_N17_2b
import IGBlueprint.Lib.N24_5G
import IGBlueprint.Lib.N24_5H

/-!
# 18.N18.4, first part: the law and the two ends of the walk from the origin

The walk of colour `i` from `0` is the flow line of the plane field, so it has the law of whole-plane `SLE_k(2-k)`, the curve
along which Lemma 16.1 cuts the cone. It starts at `0` and reaches `∞` only at its end.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S18_N4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N32_1Fin
  IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N32_2Fin
open MoT.Sfc MoT.Pf.S17_N17_2 MoT.Pf.S17_N17_2b MoT.Pf.S23_P1

/-- The walk of colour `i` from the origin. -/
def rootWalk (k : ℝ) (i : Side) (c : Contour) : Curve := i.select (rootWalks k c).1 (rootWalks k c).2

theorem measurable_rootWalk {k : ℝ} (hk : flowing k) (i : Side) : Measurable (rootWalk k i) := by
  have h := (rootWalks_spec hk).1
  cases i
  · exact measurable_fst.comp h
  · exact measurable_snd.comp h

/-! ### The law -/

theorem aemeasurable_path {k : ℝ} (hk : flowing k) : AEMeasurable PlaneRay.path (sd k).rayLaw := by
  have hreg : ∀ᵐ e ∂(sd k).rayLaw, e.path = N24_5.pathM e := by
    filter_upwards [(N24_5.planeLaw_rayLaw (good hk)).2.1, (N20_1.n20_1_from_planeLaw _ _ _ (good hk).1 (good hk).2
      (N20_0.exists_planeLaw (good hk).1 (good hk).2)).2] with e he ht
    exact N24_5.path_eq_pathM (N24_5.mem_regSet he.1 (N24_5.tendsto_cobounded_of_pt ht))
  exact N24_5.measurable_pathM.aemeasurable.congr (hreg.mono fun _ h => h.symm)

theorem rayLaw_sd (k : ℝ) : (sd k).rayLaw = wpLaw k (2 - k) 0 := by
  simp [Seed.rayLaw, Seed.μ, sd, Seed.flow]

/-- The angle of the colour `i`. -/
def angle (i : Side) : ℝ := i.select (π / 2) (-π / 2)

theorem reading_eq (k : ℝ) (F : WPField (sd k).r → PlaneRay) (h : PlaneField) (i : Side) :
    i.select (reading k F h).1 (reading k F h).2 = (ray F (angle i) 0 h).path := by
  have key : ∀ θ : ℝ, Lib.N28_4Fin.crv (ln F θ 0 h) 0 = (ray F θ 0 h).path := by
    intro θ
    unfold Lib.N28_4Fin.crv PlaneRay.path
    congr 1
    funext t
    simp [pathX, ln, pos]
  cases i
  · exact key (π / 2)
  · exact key (-π / 2)

/-- Read on the plane field, the walk has the law of the whole-plane flow line. -/
theorem law_reading {k : ℝ} (hk : flowing k) {F : WPField (sd k).r → PlaneRay} (hF : PlaneVersion (sd k) F) (i : Side) :
    AEMeasurable (fun h => i.select (reading k F h).1 (reading k F h).2) (plaw (sd k)) ∧
      (plaw (sd k)).map (fun h => i.select (reading k F h).1 (reading k F h).2) = wpTrace k (2 - k) 0 := by
  set c : ℝ := angle i * (sd k).σ with hc
  have hfun : (fun h => i.select (reading k F h).1 (reading k F h).2) =
      (PlaneRay.path ∘ F) ∘ nf (sd k).r 0 c := by
    funext h
    exact reading_eq k F h i
  have h1 : (wpField (sd k).r).map F = (sd k).rayLaw := by
    rw [← N24_5.map_snd_entrance (good hk), Measure.map_map hF.1 measurable_snd]
    have : (F ∘ Prod.snd) =ᵐ[entrance (sd k)] Prod.fst := hF.2
    rw [Measure.map_congr this, N24_5.map_fst_entrance (good hk)]
  have h2 : AEMeasurable PlaneRay.path ((wpField (sd k).r).map F) := by rw [h1]; exact aemeasurable_path hk
  have h3 : AEMeasurable (PlaneRay.path ∘ F) (wpField (sd k).r) := h2.comp_measurable hF.1
  have h4 : AEMeasurable (PlaneRay.path ∘ F) ((plaw (sd k)).map (nf (sd k).r 0 c)) := by
    rw [law_nf (good hk)]; exact h3
  rw [hfun]
  refine ⟨h4.comp_measurable (measurable_nf _ _ _), ?_⟩
  rw [← AEMeasurable.map_map_of_aemeasurable h4 (measurable_nf _ _ _).aemeasurable, law_nf (good hk),
    ← AEMeasurable.map_map_of_aemeasurable h2 hF.1.aemeasurable, h1, rayLaw_sd]
  rfl

theorem rootWalk_reading {k : ℝ} (hk : flowing k) {F : WPField (sd k).r → PlaneRay} (hF : PlaneVersion (sd k) F)
    (i : Side) :
    (fun h => rootWalk k i (planeContour k (reduceField (period k) h))) =ᵐ[plaw (sd k)]
      fun h => i.select (reading k F h).1 (reading k F h).2 := by
  filter_upwards [walks_read hk hF] with h hh
  unfold rootWalk
  rw [hh]

/-- **The walk from the origin is the whole-plane `SLE_k(2-k)`.** -/
theorem law_rootWalk (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (i : Side) :
    (curveLaw γ).map (rootWalk (γ ^ 2) i) = wpTrace (γ ^ 2) (2 - γ ^ 2) 0 := by
  have hk : flowing (γ ^ 2) := flowing_sq hγ
  obtain ⟨-, ⟨F, hF⟩, -⟩ := graph28_3 IGBlueprint.n27_5 IGBlueprint.n28_2 hk
  have hf := contour_preserving hk
  unfold curveLaw
  rw [← hf.map_eq, Measure.map_map (measurable_rootWalk hk i) hf.measurable]
  exact (Measure.map_congr (rootWalk_reading hk hF i)).trans (law_reading hk hF i).2

/-! ### The two ends -/

theorem continuous_run (A : Curve) : Continuous A.run := by
  have : A.run = IccExtend (zero_le_one' ℝ) A.rep := by
    funext t
    unfold Curve.run
    split_ifs with h h0
    · rw [IccExtend_of_mem _ _ h]
    · rw [IccExtend_of_le_left _ _ h0.le]; rfl
    · have h1 : 1 ≤ t := by
        by_contra h1
        exact h ⟨not_lt.1 h0, (not_le.1 h1).le⟩
      rw [IccExtend_of_right_le _ _ h1]; rfl
  rw [this]
  exact A.rep.continuous.Icc_extend'

/-- The curve goes from `0` to `∞`, which it reaches only at its end. -/
def Ends (A : Curve) : Prop := A.start = pt 0 ∧ A.finish = pole ∧ A.times pole = {1}

theorem times_pole_iff {A : Curve} (h1 : A.finish = pole) : A.times pole = {1} ↔ ∀ t ∈ Ico (0 : ℝ) 1, A.run t ≠ pole := by
  constructor
  · intro h t ht he
    have : t ∈ A.times pole := ⟨⟨ht.1, ht.2.le⟩, he⟩
    rw [h] at this
    exact ht.2.ne this
  · intro h
    ext t
    refine ⟨fun ⟨ht, he⟩ => ?_, fun ht => ?_⟩
    · rcases ht.2.lt_or_eq with hl | hl
      · exact absurd he (h t ⟨ht.1, hl⟩)
      · exact hl
    · rw [mem_singleton_iff] at ht
      subst ht
      exact ⟨⟨zero_le_one, le_rfl⟩, h1⟩

theorem measurableSet_ends : MeasurableSet {A : Curve | Ends A} := by
  let K : ℕ → Set Sph := fun n => pt '' Metric.closedBall (0 : ℂ) n
  have hK : ∀ n, IsClosed (K n) := fun n =>
    ((isCompact_closedBall (0 : ℂ) (n : ℝ)).image OnePoint.continuous_coe).isClosed
  have hne : ∀ n, pole ∉ K n := by
    rintro n ⟨z, -, hz⟩
    exact OnePoint.coe_ne_infty z hz
  have key : ∀ A : Curve, (∀ t ∈ Ico (0 : ℝ) 1, A.run t ≠ pole) ↔
      ∀ q : ℚ, (q : ℝ) ∈ Ico (0 : ℝ) 1 → ∃ n : ℕ, ∀ r : ℚ, (r : ℝ) ∈ Icc (0 : ℝ) q → A.run r ∈ K n := by
    intro A
    constructor
    · intro h q hq
      have hc : IsCompact (A.run '' Icc (0 : ℝ) q) := isCompact_Icc.image (continuous_run A)
      have hsub : A.run '' Icc (0 : ℝ) q ⊆ ⋃ n : ℕ, pt '' Metric.ball (0 : ℂ) n := by
        rintro _ ⟨t, ht, rfl⟩
        have := h t ⟨ht.1, lt_of_le_of_lt ht.2 hq.2⟩
        obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 this
        obtain ⟨n, hn⟩ := exists_nat_gt ‖z‖
        exact mem_iUnion.2 ⟨n, z, by simpa using hn, hz⟩
      have hmono : Monotone fun n : ℕ => pt '' Metric.ball (0 : ℂ) n := fun a b hab =>
        image_mono (Metric.ball_subset_ball (by exact_mod_cast hab))
      obtain ⟨n, hn⟩ := hc.elim_directed_cover (fun n : ℕ => pt '' Metric.ball (0 : ℂ) n)
        (fun n => OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball) hsub hmono.directed_le
      exact ⟨n, fun r hr => image_mono Metric.ball_subset_closedBall (hn (mem_image_of_mem _ hr))⟩
    · intro h t ht he
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn ht.2
      have hq : (q : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨ht.1.trans hq1.le, hq2⟩
      obtain ⟨n, hn⟩ := h q hq
      have : Ioo (0 : ℝ) q ⊆ A.run ⁻¹' K n := by
        refine (Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo).trans
          (closure_minimal ?_ ((hK n).preimage (continuous_run A)))
        rintro _ ⟨hs, r, rfl⟩
        exact hn r ⟨hs.1.le, hs.2.le⟩
      have hcl : ∀ s ∈ Icc (0 : ℝ) q, A.run s ∈ K n := by
        intro s hs
        have h0 : (0 : ℝ) < q := by
          rcases (ht.1.trans hq1.le).lt_or_eq with h0 | h0
          · exact h0
          · exact absurd hq1 (not_lt.2 (h0 ▸ ht.1))
        have hsub : closure (Ioo (0 : ℝ) q) ⊆ A.run ⁻¹' K n :=
          closure_minimal this ((hK n).preimage (continuous_run A))
        rw [closure_Ioo h0.ne] at hsub
        exact hsub hs
      exact hne n (he ▸ hcl t ⟨ht.1, hq1.le⟩)
  have e : {A : Curve | Ends A} = {A | A.start = pt 0} ∩ {A | A.finish = pole} ∩
      {A | ∀ q : ℚ, (q : ℝ) ∈ Ico (0 : ℝ) 1 → ∃ n : ℕ, ∀ r : ℚ, (r : ℝ) ∈ Icc (0 : ℝ) q → A.run r ∈ K n} := by
    ext A
    refine ⟨fun h => ⟨⟨h.1, h.2.1⟩, (key A).1 ((times_pole_iff h.2.1).1 h.2.2)⟩, fun h => ?_⟩
    exact ⟨h.1.1, h.1.2, (times_pole_iff h.1.2).2 ((key A).2 h.2)⟩
  rw [e]
  refine ((Lib.N4_3Start.measurableSet_start _).inter (Lib.N15_3.measurableSet_finish_pole)).inter ?_
  have : {A : Curve | ∀ q : ℚ, (q : ℝ) ∈ Ico (0 : ℝ) 1 → ∃ n : ℕ, ∀ r : ℚ, (r : ℝ) ∈ Icc (0 : ℝ) q → A.run r ∈ K n} =
      ⋂ q : ℚ, ⋂ _ : (q : ℝ) ∈ Ico (0 : ℝ) 1, ⋃ n : ℕ, ⋂ r : ℚ, ⋂ _ : (r : ℝ) ∈ Icc (0 : ℝ) q,
        {A : Curve | A.run r ∈ K n} := by
    ext A
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
  rw [this]
  have : BorelSpace Sph := ⟨rfl⟩
  exact .iInter fun q => .iInter fun _ => .iUnion fun n => .iInter fun r => .iInter fun _ =>
    Lib.N1_1.measurable_run _ (hK n).measurableSet

theorem ends_path {e : PlaneRay} (h : Lib.N28_4Fin.Nice e) : Ends e.path := by
  have hr := h.ridge 0
  have he : e.path = Lib.N28_4Fin.crv (pos e 0) 0 := by
    unfold Lib.N28_4Fin.crv PlaneRay.path
    congr 1
    funext t
    simp [pathX, pos]
  rw [he]
  have h1 : (Lib.N28_4Fin.crv (pos e 0) 0).finish = pole := run_one hr
  refine ⟨run_zero hr, h1, (times_pole_iff h1).2 fun t ht hp => ?_⟩
  rcases ht.1.lt_or_eq with h0 | h0
  · obtain ⟨s, hs⟩ := exists_ck hr ⟨h0, ht.2⟩
    rw [← hs, run_ck hr] at hp
    exact OnePoint.coe_ne_infty _ hp
  · rw [← h0, run_zero hr] at hp
    exact OnePoint.coe_ne_infty _ hp

/-- **The walks from the origin go from `0` to `∞` and reach `∞` only at their end.** -/
theorem ae_ends (γ : ℝ) (hγ : γ ∈ Ioo 0 2) : ∀ᵐ c ∂curveLaw γ, ∀ i, Ends (rootWalk (γ ^ 2) i c) := by
  have hk : flowing (γ ^ 2) := flowing_sq hγ
  obtain ⟨-, ⟨F, hF⟩, -⟩ := graph28_3 IGBlueprint.n27_5 IGBlueprint.n28_2 hk
  have hside : ∀ i, ∀ᵐ c ∂curveLaw γ, Ends (rootWalk (γ ^ 2) i c) := by
    intro i
    have h1 : ∀ᵐ h ∂plaw (sd (γ ^ 2)), Ends (i.select (reading (γ ^ 2) F h).1 (reading (γ ^ 2) F h).2) := by
      filter_upwards [ae_ray hk hF (angle i) 0] with h hh
      rw [reading_eq]
      exact ends_path hh
    have h2 := (ae_map_iff (law_reading hk hF i).1 measurableSet_ends).2 h1
    rw [(law_reading hk hF i).2, ← law_rootWalk γ hγ i] at h2
    exact (ae_map_iff (measurable_rootWalk hk i).aemeasurable measurableSet_ends).1 h2
  filter_upwards [hside .left, hside .right] with c hl hr i
  cases i
  · exact hl
  · exact hr

end MoT.Pf.S18_N4
