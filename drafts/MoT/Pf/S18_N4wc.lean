import MoT.Pf.S18_N4a
import IGBlueprint.Lib.N28_4Polarity

/-!
# The walk from the origin does not return and misses a fixed point

`ae_walk_avoids`: for each colour and each `y ≠ 0`, almost surely the walk from `0` is at `0` only at time `0` and does
not pass through `y`. Both facts hold for the whole-plane ray and are carried to the curve through the law of the walk.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S18_N4wc

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N32_1Fin
  IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N32_2Fin
open MoT.Sfc MoT.Pf.S17_N17_2 MoT.Pf.S17_N17_2b MoT.Pf.S23_P1 MoT.Pf.S18_N4

/-- Curves which are not at `z` from the time `q` on form a measurable set. -/
theorem measurableSet_miss (z : ℂ) (q : ℚ) (hq0 : (0 : ℝ) ≤ q) (hq1 : (q : ℝ) < 1) :
    MeasurableSet {A : Curve | ∀ a ∈ Icc (q : ℝ) 1, A.run a ≠ pt z} := by
  let K : ℕ → Set Sph := fun n => (pt '' Metric.ball z (1 / (n + 1)))ᶜ
  have hK : ∀ n, IsClosed (K n) := fun n =>
    (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball).isClosed_compl
  have key : ∀ A : Curve, (∀ a ∈ Icc (q : ℝ) 1, A.run a ≠ pt z) ↔
      ∃ n : ℕ, ∀ r : ℚ, (r : ℝ) ∈ Icc (q : ℝ) 1 → A.run r ∈ K n := by
    intro A
    constructor
    · intro h
      have hc : IsCompact (A.run '' Icc (q : ℝ) 1) := isCompact_Icc.image (MoT.Pf.S18_N4.continuous_run A)
      have hz : pt z ∈ (A.run '' Icc (q : ℝ) 1)ᶜ := by
        rintro ⟨a, ha, e⟩
        exact h a ha e
      have ho : IsOpen (pt ⁻¹' (A.run '' Icc (q : ℝ) 1)ᶜ) :=
        hc.isClosed.isOpen_compl.preimage OnePoint.continuous_coe
      obtain ⟨ε, hε, hε'⟩ := Metric.isOpen_iff.1 ho z hz
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      refine ⟨n, fun r hr => ?_⟩
      rintro ⟨w, hw, e⟩
      exact hε' (Metric.ball_subset_ball hn.le hw) ⟨r, hr, e.symm⟩
    · rintro ⟨n, hn⟩ a ha e
      have hsub : Ioo (q : ℝ) 1 ⊆ A.run ⁻¹' K n := by
        refine (Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo).trans
          (closure_minimal ?_ ((hK n).preimage (MoT.Pf.S18_N4.continuous_run A)))
        rintro _ ⟨hs, r, rfl⟩
        exact hn r ⟨hs.1.le, hs.2.le⟩
      have hcl : closure (Ioo (q : ℝ) 1) ⊆ A.run ⁻¹' K n :=
        closure_minimal hsub ((hK n).preimage (MoT.Pf.S18_N4.continuous_run A))
      rw [closure_Ioo hq1.ne] at hcl
      have h1 : A.run a ∈ K n := hcl ha
      rw [e] at h1
      exact h1 ⟨z, Metric.mem_ball_self (by positivity), rfl⟩
  have e : {A : Curve | ∀ a ∈ Icc (q : ℝ) 1, A.run a ≠ pt z} =
      ⋃ n : ℕ, ⋂ r : ℚ, ⋂ _ : (r : ℝ) ∈ Icc (q : ℝ) 1, {A : Curve | A.run r ∈ K n} := by
    ext A
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter]
    exact key A
  rw [e]
  have : BorelSpace Sph := ⟨rfl⟩
  exact .iUnion fun n => .iInter fun r => .iInter fun _ => Lib.N1_1.measurable_run _ (hK n).measurableSet

/-- The walk is at `0` only at time `0` and does not pass through `y`. -/
def Avoids (y : ℂ) (A : Curve) : Prop :=
  (∀ a ∈ unitInterval, A.run a = pt 0 → a = 0) ∧ ∀ a ∈ unitInterval, A.run a ≠ pt y

theorem measurableSet_avoids (y : ℂ) : MeasurableSet {A : Curve | Avoids y A} := by
  have h1 : {A : Curve | ∀ a ∈ unitInterval, A.run a = pt 0 → a = 0} =
      ⋂ q : ℚ, ⋂ _ : (q : ℝ) ∈ Ioo (0 : ℝ) 1, {A : Curve | ∀ a ∈ Icc (q : ℝ) 1, A.run a ≠ pt 0} := by
    ext A
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · intro h q hq a ha e
      have := h a ⟨hq.1.le.trans ha.1, ha.2⟩ e
      exact absurd (hq.1.trans_le ha.1) (by rw [this]; exact lt_irrefl _)
    · intro h a ha e
      by_contra hne
      have h0 : 0 < a := lt_of_le_of_ne ha.1 (Ne.symm hne)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min h0 zero_lt_one)
      exact h q ⟨hq1, hq2.trans_le (min_le_right _ _)⟩ a ⟨(hq2.trans_le (min_le_left _ _)).le, ha.2⟩ e
  have h2 : {A : Curve | ∀ a ∈ unitInterval, A.run a ≠ pt y} =
      {A : Curve | ∀ a ∈ Icc ((0 : ℚ) : ℝ) 1, A.run a ≠ pt y} := by
    rw [Rat.cast_zero]
  have e : {A : Curve | Avoids y A} = {A : Curve | ∀ a ∈ unitInterval, A.run a = pt 0 → a = 0} ∩
      {A : Curve | ∀ a ∈ unitInterval, A.run a ≠ pt y} := rfl
  rw [e, h1, h2]
  refine (MeasurableSet.iInter fun q => MeasurableSet.iInter fun hq => ?_).inter
    (measurableSet_miss y 0 (by simp) (by simp))
  exact measurableSet_miss 0 q hq.1.le hq.2

theorem avoids_path {e : PlaneRay} (hn : Lib.N28_4Fin.Nice e) {y : ℂ} (hy : y ≠ 0) (hr : y ∉ range e.η) :
    Avoids y e.path := by
  have hR := hn.ridge 0
  have he : e.path = Lib.N28_4Fin.crv (pos e 0) 0 := by
    unfold Lib.N28_4Fin.crv PlaneRay.path
    congr 1
    funext t
    simp [pathX, pos]
  have hη : ∀ s, e.η s ≠ 0 := fun s => ((hn.ord s).2.2 s le_rfl).1
  have hpos : ∀ s, pos e 0 s = e.η s := fun s => add_zero _
  rw [he]
  refine ⟨fun a ha h => ?_, fun a ha h => ?_⟩
  · by_contra hne
    have h0 : 0 < a := lt_of_le_of_ne ha.1 (Ne.symm hne)
    rcases ha.2.lt_or_eq with h1 | h1
    · obtain ⟨s, hs⟩ := exists_ck hR ⟨h0, h1⟩
      rw [← hs, run_ck hR, hpos] at h
      exact hη s (OnePoint.coe_injective h)
    · rw [h1, run_one hR] at h
      exact OnePoint.infty_ne_coe _ h
  · rcases ha.1.lt_or_eq with h0 | h0
    · rcases ha.2.lt_or_eq with h1 | h1
      · obtain ⟨s, hs⟩ := exists_ck hR ⟨h0, h1⟩
        rw [← hs, run_ck hR, hpos] at h
        exact hr ⟨s, OnePoint.coe_injective h⟩
      · rw [h1, run_one hR] at h
        exact OnePoint.infty_ne_coe _ h
    · rw [← h0, run_zero hR] at h
      exact hy (OnePoint.coe_injective h).symm

/-- **The walk from the origin does not return to it and misses each fixed `y ≠ 0`.** -/
theorem ae_walk_avoids (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (i : Side) {y : ℂ} (hy : y ≠ 0) :
    ∀ᵐ c ∂curveLaw γ, Avoids y (rootWalk (γ ^ 2) i c) := by
  have hk : flowing (γ ^ 2) := flowing_sq hγ
  obtain ⟨-, ⟨F, hF⟩, -⟩ := graph28_3 IGBlueprint.n27_5 IGBlueprint.n28_2 hk
  have hpol : ∀ᵐ h ∂plaw (sd (γ ^ 2)), y ∉ range (ray F (angle i) 0 h).η := by
    have h0 : ∀ᵐ e ∂(sd (γ ^ 2)).rayLaw, y ∉ range e.η :=
      IGBlueprint.Lib.N28_4.polarity (sd (γ ^ 2)) (good hk) hk.2 hy
    have h1 : (wpField (sd (γ ^ 2)).r).map F = (sd (γ ^ 2)).rayLaw := by
      rw [← N24_5.map_snd_entrance (good hk), Measure.map_map hF.1 measurable_snd]
      have : (F ∘ Prod.snd) =ᵐ[entrance (sd (γ ^ 2))] Prod.fst := hF.2
      rw [Measure.map_congr this, N24_5.map_fst_entrance (good hk)]
    rw [← h1] at h0
    have h2 := ae_of_ae_map hF.1.aemeasurable h0
    rw [← law_nf (good hk) 0 (angle i * (sd (γ ^ 2)).σ)] at h2
    exact ae_of_ae_map (measurable_nf _ _ _).aemeasurable h2
  have h1 : ∀ᵐ h ∂plaw (sd (γ ^ 2)),
      Avoids y (i.select (reading (γ ^ 2) F h).1 (reading (γ ^ 2) F h).2) := by
    filter_upwards [ae_ray hk hF (angle i) 0, hpol] with h hh hp
    rw [reading_eq]
    exact avoids_path hh hy hp
  have h2 := (ae_map_iff (law_reading hk hF i).1 (measurableSet_avoids y)).2 h1
  rw [(law_reading hk hF i).2, ← law_rootWalk γ hγ i] at h2
  exact (ae_map_iff (measurable_rootWalk hk i).aemeasurable (measurableSet_avoids y)).1 h2

end MoT.Pf.S18_N4wc
