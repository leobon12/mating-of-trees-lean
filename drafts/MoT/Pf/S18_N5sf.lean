/-
The walks from a point merge with the walks from nearby points at times close to zero, for a set of points of positive area:
translation invariance, scaling invariance and Fubini.
-/
import MoT.Pf.S18_N5se
import MoT.Pf.S18_N5p
import MoT.Pf.S18_N4

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter IGBlueprint MoT MoT.Sfc
open scoped NNReal ENNReal Real Classical Topology

namespace MoT.Pf.S18_N5s

open IGBlueprint.Lib.N60_4Fin (run_cont)

attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable
  IGBlueprint.Lib.PathMeasurable.sph_borel

/-! ### Measurable events of a curve and of a pair of curves -/

/-- The closed disc on the sphere. -/
def disc (z : ℂ) (r : ℝ) : Set Sph := pt '' Metric.closedBall z r

lemma continuous_pt : Continuous pt := OnePoint.continuous_coe

lemma isClosed_disc (z : ℂ) (r : ℝ) : IsClosed (disc z r) :=
  ((isCompact_closedBall z r).image continuous_pt).isClosed

/-- The curve stays in `F` up to the time `q`. -/
def Stays (F : Set Sph) (q : ℚ) (A : Curve) : Prop := ∀ a ∈ Icc (0 : ℝ) q, A.run a ∈ F

lemma measurableSet_stays {F : Set Sph} (hF : IsClosed F) (q : ℚ) : MeasurableSet {A : Curve | Stays F q A} := by
  have e : {A : Curve | Stays F q A} = ⋂ (t : ℚ) (_ : (t : ℝ) ∈ Icc (0 : ℝ) q), (fun A : Curve => A.run t) ⁻¹' F := by
    ext A
    simp only [mem_ofPred_eq, mem_iInter, mem_preimage]
    refine ⟨fun h t ht => h t ht, fun h a ha => ?_⟩
    have hsub : Icc (0 : ℝ) q ⊆ closure (Icc (0 : ℝ) q ∩ range ((↑) : ℚ → ℝ)) := by
      rcases eq_or_lt_of_le (ha.1.trans ha.2) with h0 | h0
      · intro x hx
        refine subset_closure ⟨hx, 0, ?_⟩
        rw [← h0] at hx
        rw [Rat.cast_zero, le_antisymm hx.2 hx.1]
      · have h1 := Rat.denseRange_cast.open_subset_closure_inter (isOpen_Ioo (a := (0 : ℝ)) (b := q))
        have h2 := closure_mono h1
        rw [closure_closure, closure_Ioo h0.ne] at h2
        exact h2.trans (closure_mono (inter_subset_inter_left _ Ioo_subset_Icc_self))
    have hcl : IsClosed (A.run ⁻¹' F) := hF.preimage (run_cont A)
    refine (hcl.closure_subset_iff.2 ?_) (hsub ha)
    rintro x ⟨hx, t, rfl⟩
    exact h t hx
  rw [e]
  exact MeasurableSet.iInter fun t => MeasurableSet.iInter fun _ =>
    IGBlueprint.Lib.N1_1.measurable_run _ hF.measurableSet

/-- The tails meet before the time `q` and the first curve stays in the disc of radius `n` until then. -/
def Meets (n : ℕ) (p : Curve × Curve) : Prop :=
  ∃ q : ℚ, q ∈ Icc (0 : ℚ) 1 ∧ Stays (disc 0 n) q p.1 ∧ ∃ x ∈ p.1.tailPairs p.2, x.1 < q

lemma measurableSet_meets (n : ℕ) : MeasurableSet {p : Curve × Curve | Meets n p} := by
  have e : {p : Curve × Curve | Meets n p} = ⋃ (q : ℚ) (_ : q ∈ Icc (0 : ℚ) 1),
      (Prod.fst ⁻¹' {A | Stays (disc 0 n) q A}) ∩ {p | ∃ x ∈ p.1.tailPairs p.2, x.1 < (q : ℝ)} := by
    ext p
    simp only [Meets, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage, exists_prop]
  rw [e]
  exact MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ =>
    (measurable_fst (measurableSet_stays (isClosed_disc _ _) q)).inter
      (MoT.Pf.S18_N6.meas_exists_tail Prod.fst continuous_fst _)

lemma inU_of_meets {n : ℕ} {p : Curve × Curve} (h : Meets n p) {R : ℝ} (hR : (n : ℝ) ≤ R) :
    InU (disc 0 R) p.1 p.2 := by
  obtain ⟨q, -, hs, x, hx, hxq⟩ := h
  exact ⟨x, hx, fun a ha =>
    (image_mono (Metric.closedBall_subset_closedBall hR)) (hs a ⟨ha.1, ha.2.trans hxq.le⟩)⟩

lemma meets_mono {n m : ℕ} {p : Curve × Curve} (h : Meets n p) (hnm : n ≤ m) : Meets m p := by
  obtain ⟨q, hq, hs, hx⟩ := h
  exact ⟨q, hq, fun a ha => (image_mono (Metric.closedBall_subset_closedBall (by exact_mod_cast hnm))) (hs a ha), hx⟩

/-- The curve does not reach `∞` before its end. -/
def Away (A : Curve) : Prop := ∀ a ∈ Ico (0 : ℝ) 1, A.run a ≠ pole

lemma bounded_of_away {A : Curve} (h : Away A) {s : ℝ} (hs : s < 1) :
    ∃ R : ℝ, ∀ a ∈ Icc (0 : ℝ) s, A.run a ∈ disc 0 R := by
  set K := A.run '' Icc 0 s with hK
  have hKc : IsCompact K := isCompact_Icc.image (run_cont A)
  have hsub : K ⊆ range pt := by
    rintro _ ⟨a, ha, rfl⟩
    have hne := h a ⟨ha.1, ha.2.trans_lt hs⟩
    exact OnePoint.ne_infty_iff_exists.1 hne
  have hc : IsCompact (pt ⁻¹' K) := by
    have he : Topology.IsEmbedding pt := OnePoint.isOpenEmbedding_coe.isEmbedding
    rw [he.isCompact_iff, image_preimage_eq_of_subset hsub]
    exact hKc
  obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall 0
  refine ⟨R, fun a ha => ?_⟩
  obtain ⟨w, hw⟩ := hsub (mem_image_of_mem _ ha)
  refine ⟨w, hR ?_, hw⟩
  show pt w ∈ K
  rw [hw]
  exact mem_image_of_mem _ ha

lemma exists_meets {A B : Curve} (hA : Away A) (h : (A.tailPairs B).Nonempty) : ∃ n, Meets n (A, B) := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨q, hxq, hq1⟩ := exists_rat_btwn hx.1.2
  have hq0 : (0 : ℝ) < q := hx.1.1.trans hxq
  obtain ⟨R, hR⟩ := bounded_of_away hA hq1
  obtain ⟨n, hn⟩ := exists_nat_ge R
  exact ⟨n, q, ⟨by exact_mod_cast hq0.le, by exact_mod_cast hq1.le⟩,
    fun a ha => (image_mono (Metric.closedBall_subset_closedBall hn)) (hR a ha), x, hx, hxq⟩

/-! ### The root walk does not reach `∞` before its end -/

variable {Ω : Type} [MeasurableSpace Ω]

lemma through_retime {c : Contour} (hc : c.atArea) (τ : ℝ ≃o ℝ) (w : ℂ) :
    (retime c τ).through w = τ.symm (c.through w) := by
  have h := IGBlueprint.Lib.N34_4.Trav.through_spec hc w
  have hl : IsLeast ((retime c τ).η ⁻¹' {w}) (τ.symm (c.through w)) := by
    refine ⟨?_, fun t ht => ?_⟩
    · show c.η (τ (τ.symm (c.through w))) = w
      rw [τ.apply_symm_apply]
      exact h.1
    have hm : τ t ∈ c.η ⁻¹' {w} := ht
    have hbdd : BddBelow (c.η ⁻¹' {w}) := by
      have h1 : ∀ᶠ t in atBot, (pt ∘ c.η) t ∈ ({pt w}ᶜ : Set Sph) :=
        hc.1.2.1.eventually (isOpen_compl_singleton.mem_nhds (OnePoint.infty_ne_coe w))
      obtain ⟨a, ha⟩ := eventually_atBot.1 h1
      refine ⟨a, fun t ht => le_of_not_gt fun hta => ha t hta.le ?_⟩
      show pt (c.η t) = pt w
      exact congrArg pt ht
    have hle : c.through w ≤ τ t := csInf_le hbdd hm
    have := τ.symm.monotone hle
    rwa [τ.symm_apply_apply] at this
  exact hl.csInf_eq

lemma atArea_of_md {c : Contour} (hc : c ∈ MoT.Pf.S17_N17_2.Md) : c.atArea :=
  ⟨hc.1.1.1, hc.1.1.2, MoT.Pf.S17_N17_2.area_of_md hc⟩

/-- The walks of a change of clock of a curve of the contour law, at the first visit of a point. -/
lemma walk_through_retime {k : ℝ} {c : Contour} (hc : c ∈ MoT.Pf.S17_N17_2.Md) (τ : ℝ ≃o ℝ) (w : ℂ) (i : Side) :
    walk k (retime c τ) ((retime c τ).through w) i = walk k c (c.through w) i := by
  rw [walk_retime k (MoT.Pf.S17_N17_2.area_of_md hc) τ, through_retime (atArea_of_md hc), τ.apply_symm_apply]

/-- A contour of the law and the quantum curve: one is the other in another clock. -/
lemma ae_clock (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) :
    ∀ᵐ x ∂P, ξ x ∈ MoT.Pf.S17_N17_2.Md ∧ ∃ τ : ℝ ≃o ℝ, quantumCurve γ (h x) (ξ x) = retime (ξ x) τ := by
  have h1 : ∀ᵐ x ∂P, ξ x ∈ MoT.Pf.S17_N17_2.Md := by
    refine ae_of_ae_map (p := fun c => c ∈ MoT.Pf.S17_N17_2.Md) hC.curve.1 ?_
    rw [hC.curve.2]
    exact ae_mem_md hγ
  filter_upwards [h1, MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC] with x hx hq
  obtain ⟨-, -, -, -, -, τ, -, -, he⟩ := hq
  refine ⟨hx, τ.symm, ?_⟩
  have e : (quantumCurve γ (h x) (ξ x)).η = (retime (ξ x) τ.symm).η := by
    funext t
    have := congrFun (congrArg Contour.η he) (τ.symm t)
    simpa [retime, τ.apply_symm_apply] using this.symm
  exact congrArg Contour.mk e

lemma ae_away (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) (i : Side) : ∀ᵐ c ∂curveLaw γ, Away (walk (γ ^ 2) c (c.through 0) i) := by
  have hP : ∀ᵐ x ∂P, Away (walk (γ ^ 2) (ξ x) ((ξ x).through 0) i) := by
    filter_upwards [MoT.Pf.S18_N4.n18_4 γ hγ P h ξ hC (fun _ => 0) (fun _ => 0), ae_clock γ hγ P h ξ hC]
      with x hx ⟨hmd, τ, he⟩
    have hw := (hx.1 ((quantumCurve γ (h x) (ξ x)).through 0) (Or.inl ⟨0, rfl⟩) i).1
    have hend := hw
    rw [he] at hend
    rw [walk_through_retime hmd] at hend
    exact (MoT.Pf.S18_N4.times_pole_iff hend.2.1).1 hend.2.2
  set S : Set Curve := ⋂ n : ℕ, ⋃ m : ℕ, ⋂ (q : ℚ) (_ : (q : ℝ) ∈ Icc (0 : ℝ) (1 - 1 / ((n : ℝ) + 1))),
    {A | A.run q ∈ disc 0 m} with hS
  have hSm : MeasurableSet S := MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m =>
    MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ =>
      IGBlueprint.Lib.N1_1.measurable_run _ (isClosed_disc 0 m).measurableSet
  have hSe : ∀ A : Curve, A ∈ S ↔ Away A := by
    intro A
    simp only [hS, mem_iInter, mem_iUnion, mem_ofPred_eq]
    constructor
    · intro hA a ha
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < 1 - a by linarith [ha.2])
      obtain ⟨n', hn'⟩ : ∃ n' : ℕ, n' = n := ⟨n, rfl⟩
      obtain ⟨m, hm⟩ := hA n
      have hb : a < 1 - 1 / ((n : ℝ) + 1) := by linarith
      have hcl : IsClosed (A.run ⁻¹' disc 0 m) := (isClosed_disc 0 m).preimage (run_cont A)
      have h0 : (0 : ℝ) < 1 - 1 / ((n : ℝ) + 1) := ha.1.trans_lt hb
      have hsub : Ioo (0 : ℝ) (1 - 1 / ((n : ℝ) + 1)) ⊆ A.run ⁻¹' disc 0 m := by
        refine (Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo).trans (hcl.closure_subset_iff.2 ?_)
        rintro x ⟨hx, t, rfl⟩
        exact hm t (Ioo_subset_Icc_self hx)
      have h2 := hcl.closure_subset_iff.2 hsub
      rw [closure_Ioo h0.ne] at h2
      obtain ⟨w, -, hw⟩ := h2 ⟨ha.1, hb.le⟩
      rw [← hw]
      exact OnePoint.coe_ne_infty w
    · intro hA n
      have h1 : (1 : ℝ) - 1 / ((n : ℝ) + 1) < 1 := by
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      obtain ⟨R, hR⟩ := bounded_of_away hA h1
      obtain ⟨m, hm⟩ := exists_nat_ge R
      exact ⟨m, fun q hq => (image_mono (Metric.closedBall_subset_closedBall hm)) (hR q hq)⟩
  have hX := MoT.Pf.S18_N6.aemeasurable_walk γ hγ 0 i
  have hP' : ∀ᵐ x ∂P, walk (γ ^ 2) (ξ x) ((ξ x).through 0) i ∈ S := hP.mono fun x hx => (hSe _).2 hx
  have hμ : ∀ᵐ c ∂curveLaw γ, walk (γ ^ 2) c (c.through 0) i ∈ S := by
    set g := hX.mk _ with hg
    have h3 : ∀ᵐ x ∂P, walk (γ ^ 2) (ξ x) ((ξ x).through 0) i = g (ξ x) := by
      refine ae_of_ae_map (p := fun c => walk (γ ^ 2) c (c.through 0) i = g c) hC.curve.1 ?_
      rw [hC.curve.2]
      exact hX.ae_eq_mk
    have h2 : ∀ᵐ c ∂P.map ξ, g c ∈ S := by
      refine (ae_map_iff hC.curve.1 (hX.measurable_mk hSm)).2 ?_
      filter_upwards [hP', h3] with x h4 h5
      rwa [h5] at h4
    rw [hC.curve.2] at h2
    filter_upwards [h2, hX.ae_eq_mk] with c h4 h5
    rw [← hg] at h5
    rwa [h5]
  exact hμ.mono fun c hc => (hSe _).1 hc

end MoT.Pf.S18_N5s
