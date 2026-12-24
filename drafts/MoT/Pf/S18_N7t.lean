import MoT.Pf.S18_N7o
import MoT.Pf.S18_N7w
import MoT.Pf.S18_N7m
import MoT.Pf.S17_N17W
import IGBlueprint.Lib.ExtWangWuLevelContact
import IGBlueprint.Lib.CurveMeasBase
import MoT.Pf.S18_N4

/-!
# 18.N18.7t: the walks at a deterministic time

For each fixed quantum time `t` and almost every time `u`, the walks at `t` and `u` have no contact of positive length. For
almost every pair of times this is 18.N18.5. To fix one of the times the field is changed by a smooth bump `a f`, `f ≥ 0`,
away from the origin and the unit circle. The curve of the changed field is the old curve with another clock: its time `t`
is the old time `τ_a(t)`, the walks are the old walks at that time, and their lengths have the same null sets. If the curve
passes `{f > 0}` between `0` and `t`, then `τ_a(t)` moves with `a` at a speed bounded below, so for almost every `a` it is a
typical time. Absolute continuity of the law of the field (17.N17.W) brings this back to `a = 0`.

The statement is the typed one (18.N18.7t). Inputs: `n18_4`, `n18_5` (`S18_N4`, `S18_N5`);
under 17.N17.W and the field also the resampling anchors (`MoT.Anc`, `exists_latC`) and
`ae_cone_area`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT MoT.Sfc MoT.Pf.S18_N7

namespace MoT.Pf.S18_N7t

/-- **18.N18.4 on the product of the sample and the time**: the length part of `MoT.Pf.S18_N4.n18_4_prod`. -/
theorem n18_4_prod {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    ∀ᵐ p ∂P.prod (volume : Measure ℝ), ∀ i, WalkLength γ (h p.1) (η p.1) p.2 i := by
  intro η
  filter_upwards [MoT.Pf.S18_N4.n18_4_prod γ hγ P h ξ hC] with p hp i using (hp i).1

/-! ### The null condition is measurable -/

/-- A measure on the walk parameter, as the common length is. -/
def Conc (m : Measure ℝ) : Prop := m (Ioo 0 1)ᶜ = 0 ∧ ∀ b < 1, m (Iic b) < ⊤

theorem nullSet_meas {Z : Type*} [MeasurableSpace Z] {ν : Z → Measure ℝ} (hν : Measurable ν) {E : Set (Z × ℝ)}
    (hE : MeasurableSet E) :
    ∃ N : Set Z, MeasurableSet N ∧ ∀ z, Conc (ν z) → (z ∈ N ↔ ν z (Prod.mk z ⁻¹' E) = 0) := by
  set c : ℕ → ℝ := fun n => 1 - 1 / (n + 2) with hc
  have hc1 : ∀ n, c n < 1 := fun n => by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    simp only [hc]
    linarith
  set G : Set Z := {z | ν z (Ioo 0 1)ᶜ = 0} ∩ ⋂ n, {z | ν z (Iic (c n)) < ⊤} with hG
  have hGm : MeasurableSet G :=
    (measurableSet_eq_fun ((Measure.measurable_coe measurableSet_Ioo.compl).comp hν) measurable_const).inter
      (.iInter fun n => measurableSet_lt ((Measure.measurable_coe measurableSet_Iic).comp hν) measurable_const)
  set m : Z → Measure ℝ := fun z => if z ∈ G then ν z else 0 with hm
  have hmm : Measurable m := Measurable.ite hGm hν measurable_const
  have hk : IsSFiniteKernel (⟨m, hmm⟩ : Kernel Z ℝ) := by
    refine MoT.Pf.S18_N7m.sfinite_of_cover m hmm (fun n => Iic (c n) ∪ Ici 1)
      (fun n => measurableSet_Iic.union measurableSet_Ici) (fun z n => ?_) (fun z => ?_)
    · simp only [hm]
      split_ifs with h
      · have h0 : ν z (Ioo 0 1)ᶜ = 0 := h.1
        have h1 : ν z (Ici 1) = 0 := measure_mono_null
          (fun a (ha : a ∈ Ici (1 : ℝ)) (h' : a ∈ Ioo (0 : ℝ) 1) => not_lt.2 (mem_Ici.1 ha) h'.2) h0
        refine (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨mem_iInter.1 h.2 n, ?_⟩)
        rw [h1]
        exact ENNReal.zero_lt_top
      · simp
    · have : (⋃ n, Iic (c n) ∪ Ici (1 : ℝ)) = univ := by
        refine eq_univ_of_forall fun a => mem_iUnion.2 ?_
        rcases le_or_gt 1 a with ha | ha
        · exact ⟨0, Or.inr ha⟩
        · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 ha)
          refine ⟨n, Or.inl ?_⟩
          have : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by linarith)
          change a ≤ 1 - 1 / ((n : ℝ) + 2)
          linarith
      rw [this, compl_univ, measure_empty]
  refine ⟨{z | (⟨m, hmm⟩ : Kernel Z ℝ) z (Prod.mk z ⁻¹' E) = 0},
    measurableSet_eq_fun (Kernel.measurable_kernel_prodMk_left hE) measurable_const, fun z hz => ?_⟩
  have hzG : z ∈ G := ⟨hz.1, mem_iInter.2 fun n => hz.2 _ (hc1 n)⟩
  change m z (Prod.mk z ⁻¹' E) = 0 ↔ _
  simp only [hm, if_pos hzG]

theorem measurable_run₂ : Measurable fun p : Curve × ℝ => p.1.run p.2 := by
  have e : (fun p : Curve × ℝ => p.1.run p.2) = fun p => p.1.rep (projIcc 0 1 zero_le_one p.2) :=
    funext fun p => MoT.Pf.S18_N7m.run_eq _ _
  rw [e]
  have h : Measurable fun q : C(unitInterval, Sph) × unitInterval => q.1 q.2 := continuous_eval.measurable
  have h2 : Measurable (projIcc (0 : ℝ) 1 zero_le_one) := continuous_projIcc.measurable
  have h3 : Measurable fun p : Curve × ℝ => p.1.rep := IGBlueprint.Lib.CurveRepMeasurable.measurable_rep.comp measurable_fst
  exact h.comp (h3.prodMk (h2.comp measurable_snd))

theorem forall_side {p : Side → Prop} : (∀ i, p i) ↔ p .left ∧ p .right :=
  ⟨fun h => ⟨h _, h _⟩, fun h i => by cases i; exacts [h.1, h.2]⟩

theorem meas_on_trace {Z : Type*} [MeasurableSpace Z] {A B : Z → Curve} (hA : Measurable A) (hB : Measurable B) :
    MeasurableSet {q : Z × ℝ | (A q.1).run q.2 ∈ (B q.1).trace} := by
  have h : Measurable fun q : Z × ℝ => ((A q.1).run q.2, B q.1) :=
    (measurable_run₂.comp ((hA.comp measurable_fst).prodMk measurable_snd)).prodMk (hB.comp measurable_fst)
  exact h IGBlueprint.Lib.ExtWangWuLevel.measurableSet_mem_trace_pair

/-- The condition between the two colours. -/
theorem trace_meas {Z : Type*} [MeasurableSpace Z] {A B : Z → Curve} {ν : Z → Measure ℝ} (hA : Measurable A)
    (hB : Measurable B) (hν : Measurable ν) :
    ∃ N : Set Z, MeasurableSet N ∧ ∀ z, Conc (ν z) → (z ∈ N ↔
      ν z {a ∈ Ioo 0 1 | (A z).run a ∈ (B z).trace} = 0) := by
  have h1 : MeasurableSet {q : Z × ℝ | q.2 ∈ Ioo (0 : ℝ) 1 ∧ (A q.1).run q.2 ∈ (B q.1).trace} :=
    (measurable_snd measurableSet_Ioo).inter (meas_on_trace hA hB)
  exact nullSet_meas hν h1

/-- The same before a time which depends measurably on the sample. -/
theorem upto_meas {Z : Type*} [MeasurableSpace Z] {A B : Z → Curve} {ν : Z → Measure ℝ} {m : Z → ℝ} (hA : Measurable A)
    (hB : Measurable B) (hν : Measurable ν) (hm : Measurable m) :
    ∃ N : Set Z, MeasurableSet N ∧ ∀ z, Conc (ν z) → (z ∈ N ↔ ν z {a ∈ Ioo 0 (m z) | (A z).run a ∈ (B z).trace} = 0) := by
  have h2 : MeasurableSet {q : Z × ℝ | q.2 ∈ Ioo 0 (m q.1) ∧ (A q.1).run q.2 ∈ (B q.1).trace} :=
    ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (hm.comp measurable_fst))).inter (meas_on_trace hA hB)
  exact nullSet_meas hν h2

theorem meas_merger {Z : Type*} [MeasurableSpace Z] {A B : Z → Curve} (hA : Measurable A) (hB : Measurable B) :
    Measurable fun z => ((A z).merger (B z)).1 := by
  have h : Measurable fun p : Curve × Curve => (p.1.merger p.2).1 :=
    measurable_fst.comp IGBlueprint.Lib.CurveMeas.measurable_merger
  have h2 := h.comp (hA.prodMk hB)
  exact h2

/-! ### Walks and lengths as functions of the sample and the time -/

theorem conc_of {γ : ℝ} {h : PlaneField} {c : Contour} {t : ℝ} {i : Side} (hw : WalkLength γ h c t i) :
    Conc (wallLen γ h (walk (γ ^ 2) c t i)) :=
  ⟨measure_mono_null (compl_subset_compl.2 (seen_subset _ .left)) (hw.2.1.1 .left).1, hw.2.1.2.2.2.1⟩

theorem has_of {γ : ℝ} {h : PlaneField} {c : Contour} {t : ℝ} {i : Side} (hw : WalkLength γ h c t i) :
    MoT.Pf.S18_N7m.HasWalkLength γ h c t i :=
  ⟨hw.1.2.1, _, hw.2.1.1⟩

/-- **The times at which all contacts with the walks at time `t` are null form a measurable set of samples**, up to a null
set. -/
theorem good_meas {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (t : ℝ) :
    NullMeasurableSet {x | ∀ᵐ u : ℝ, PairNull γ (h x) (quantumCurve γ (h x) (ξ x)) t u ∧
      PairNull γ (h x) (quantumCurve γ (h x) (ξ x)) u t} P := by
  have := hC.prob
  set η := fun x => quantumCurve γ (h x) (ξ x) with hη
  have h4t : ∀ᵐ x ∂P, ∀ i, WalkLength γ (h x) (η x) t i := by
    filter_upwards [MoT.Pf.S18_N4.n18_4 γ hγ P h ξ hC (fun _ => 0) (fun _ => t)] with x hx i
    exact hx.1 t (Or.inr ⟨0, rfl⟩) i
  have h4p := n18_4_prod γ hγ P h ξ hC
  have hL : MoT.Pf.S18_N7m.WalkCommonLength γ P h ξ := by
    refine ⟨fun s i => ?_, fun i => ?_⟩
    · filter_upwards [MoT.Pf.S18_N4.n18_4 γ hγ P h ξ hC (fun _ => 0) (fun _ => s)] with x hx
      exact has_of (hx.1 s (Or.inr ⟨0, rfl⟩) i)
    · filter_upwards [h4p] with p hp
      exact has_of (hp i)
  obtain ⟨m1, m2⟩ := MoT.Pf.S18_N7m.n18_7m_of γ hγ P h ξ hC hL
  obtain ⟨Wt, hWt⟩ : ∃ W : Side → Ω → Curve × Measure ℝ, W = fun i => (m1 t i).mk _ := ⟨_, rfl⟩
  obtain ⟨Wu, hWu⟩ : ∃ W : Side → Ω × ℝ → Curve × Measure ℝ, W = fun i => (m2 i).mk _ := ⟨_, rfl⟩
  have hWtm : ∀ i, Measurable (Wt i) := fun i => hWt ▸ (m1 t i).measurable_mk
  have hWum : ∀ i, Measurable (Wu i) := fun i => hWu ▸ (m2 i).measurable_mk
  have hD1 : MeasurableSet {p : Ω × ℝ | t ≠ p.2} :=
    (measurableSet_eq_fun measurable_const measurable_snd).compl
  have hD2 : MeasurableSet {p : Ω × ℝ | p.2 ≠ t} :=
    (measurableSet_eq_fun measurable_snd measurable_const).compl
  have t1 : ∀ i, Measurable fun p : Ω × ℝ => (Wt i p.1).1 := fun i => measurable_fst.comp ((hWtm i).comp measurable_fst)
  have t2 : ∀ i, Measurable fun p : Ω × ℝ => (Wt i p.1).2 := fun i => measurable_snd.comp ((hWtm i).comp measurable_fst)
  have u1 : ∀ i, Measurable fun p : Ω × ℝ => (Wu i p).1 := fun i => measurable_fst.comp (hWum i)
  have u2 : ∀ i, Measurable fun p : Ω × ℝ => (Wu i p).2 := fun i => measurable_snd.comp (hWum i)
  choose N1 hN1 e1 using fun i => trace_meas (t1 i) (u1 i.opp) (t2 i)
  choose N1' hN1' e1' using fun i => upto_meas (t1 i) (u1 i) (t2 i) (meas_merger (t1 i) (u1 i))
  choose N2 hN2 e2 using fun i => trace_meas (u1 i) (t1 i.opp) (u2 i)
  choose N2' hN2' e2' using fun i => upto_meas (u1 i) (t1 i) (u2 i) (meas_merger (u1 i) (t1 i))
  obtain ⟨S, hS⟩ : ∃ S : Side → Set (Ω × ℝ), S = fun i =>
      (N1 i ∩ ({p : Ω × ℝ | t ≠ p.2}ᶜ ∪ N1' i)) ∩ (N2 i ∩ ({p : Ω × ℝ | p.2 ≠ t}ᶜ ∪ N2' i)) := ⟨_, rfl⟩
  have hSm : ∀ i, MeasurableSet (S i) := fun i => hS ▸
    ((hN1 i).inter (hD1.compl.union (hN1' i))).inter ((hN2 i).inter (hD2.compl.union (hN2' i)))
  obtain ⟨M, hM⟩ : ∃ M : Set (Ω × ℝ), M = S .left ∩ S .right := ⟨_, rfl⟩
  have hMm : MeasurableSet M := hM ▸ (hSm _).inter (hSm _)
  have key : ∀ᵐ p ∂P.prod (volume : Measure ℝ),
      (p ∈ M ↔ PairNull γ (h p.1) (η p.1) t p.2 ∧ PairNull γ (h p.1) (η p.1) p.2 t) := by
    have hf := Measure.quasiMeasurePreserving_fst (μ := P) (ν := (volume : Measure ℝ))
    have a1 : ∀ᵐ p ∂P.prod (volume : Measure ℝ), ∀ i,
        (walk (γ ^ 2) (η p.1) t i, wallLen γ (h p.1) (walk (γ ^ 2) (η p.1) t i)) = Wt i p.1 := by
      have : ∀ᵐ x ∂P, ∀ i, (walk (γ ^ 2) (η x) t i, wallLen γ (h x) (walk (γ ^ 2) (η x) t i)) = Wt i x := by
        filter_upwards [(m1 t .left).ae_eq_mk, (m1 t .right).ae_eq_mk] with x l r
        rw [hWt]
        exact forall_side.2 ⟨l, r⟩
      exact hf.ae this
    have a2 : ∀ᵐ p ∂P.prod (volume : Measure ℝ), ∀ i,
        (walk (γ ^ 2) (η p.1) p.2 i, wallLen γ (h p.1) (walk (γ ^ 2) (η p.1) p.2 i)) = Wu i p := by
      filter_upwards [(m2 .left).ae_eq_mk, (m2 .right).ae_eq_mk] with p l r
      rw [hWu]
      exact forall_side.2 ⟨l, r⟩
    filter_upwards [a1, a2, hf.ae h4t, h4p] with p w1 w2 c1 c2
    have v1 : ∀ i, (Wt i p.1).1 = walk (γ ^ 2) (η p.1) t i := fun i => (congrArg Prod.fst (w1 i)).symm
    have v1' : ∀ i, (Wt i p.1).2 = wallLen γ (h p.1) (walk (γ ^ 2) (η p.1) t i) := fun i =>
      (congrArg Prod.snd (w1 i)).symm
    have v2 : ∀ i, (Wu i p).1 = walk (γ ^ 2) (η p.1) p.2 i := fun i => (congrArg Prod.fst (w2 i)).symm
    have v2' : ∀ i, (Wu i p).2 = wallLen γ (h p.1) (walk (γ ^ 2) (η p.1) p.2 i) := fun i =>
      (congrArg Prod.snd (w2 i)).symm
    have k1 : ∀ i, Conc (Wt i p.1).2 := fun i => (v1' i).symm ▸ conc_of (c1 i)
    have k2 : ∀ i, Conc (Wu i p).2 := fun i => (v2' i).symm ▸ conc_of (c2 i)
    have z1 := fun i => e1 i p (k1 i)
    have z1' := fun i => e1' i p (k1 i)
    have z2 := fun i => e2 i p (k2 i)
    have z2' := fun i => e2' i p (k2 i)
    simp only [v1, v1', v2, v2'] at z1 z1' z2 z2'
    have imp : ∀ (i : Side) (D : Set (Ω × ℝ)) (N : Set (Ω × ℝ)) (Q : Prop), (p ∈ N ↔ Q) →
        (p ∈ Dᶜ ∪ N ↔ (p ∈ D → Q)) := fun _ D N Q hq => by
      rw [mem_union, mem_compl_iff, ← imp_iff_not_or]
      exact imp_congr_right fun _ => hq
    unfold PairNull
    rw [← forall_and, forall_side, hM, hS]
    exact and_congr (and_congr (and_congr (z1 _) (imp .left _ _ _ (z1' _))) (and_congr (z2 _) (imp .left _ _ _ (z2' _))))
      (and_congr (and_congr (z1 _) (imp .left _ _ _ (z1' _))) (and_congr (z2 _) (imp .left _ _ _ (z2' _))))
  have hsec : ∀ᵐ x ∂P, ∀ᵐ u : ℝ, ((x, u) ∈ M ↔ PairNull γ (h x) (η x) t u ∧ PairNull γ (h x) (η x) u t) :=
    Measure.ae_ae_of_ae_prod key
  have hN : MeasurableSet {x | volume (Prod.mk x ⁻¹' Mᶜ) = 0} :=
    measurableSet_eq_fun (measurable_measure_prodMk_left hMm.compl) measurable_const
  refine hN.nullMeasurableSet.congr ?_
  filter_upwards [hsec] with x hx
  refine propext ?_
  change volume (Prod.mk x ⁻¹' Mᶜ) = 0 ↔ ∀ᵐ u : ℝ, PairNull γ (h x) (η x) t u ∧ PairNull γ (h x) (η x) u t
  rw [show volume (Prod.mk x ⁻¹' Mᶜ) = 0 ↔ ∀ᵐ u : ℝ, (x, u) ∈ M from (ae_iff (p := fun u => (x, u) ∈ M)).symm]
  exact eventually_congr hx

/-! ### The change of clock -/

theorem null_image {S N : Set ℝ} {ψ : ℝ → ℝ} {K : ℝ≥0} (hψ : LipschitzOnWith K ψ S) (hN : volume N = 0) :
    volume (ψ '' (N ∩ S)) = 0 := by
  have h := (hψ.mono (inter_subset_right (s := N))).hausdorffMeasure_image_le (d := 1) zero_le_one
  rw [hausdorffMeasure_real, measure_mono_null inter_subset_left hN, mul_zero] at h
  exact le_antisymm h bot_le

/-- A change of clock with a Lipschitz inverse keeps null sets under preimage. -/
theorem null_preimage (τ : ℝ ≃o ℝ) {K : ℝ≥0} (h : LipschitzWith K τ.symm) {N : Set ℝ} (hN : volume N = 0) :
    volume (τ ⁻¹' N) = 0 := by
  have e : τ ⁻¹' N = τ.symm '' (N ∩ univ) := by
    rw [inter_univ]
    exact (τ.toEquiv.image_symm_eq_preimage N).symm
  rw [e]
  exact null_image h.lipschitzOnWith hN

theorem abs_int_mono {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v) (h0 : ∀ x, 0 ≤ u x) (h : ∀ x, u x ≤ v x)
    (s : ℝ) : |∫ x in (0 : ℝ)..s, u x| ≤ |∫ x in (0 : ℝ)..s, v x| := by
  have key : ∀ a b : ℝ, a ≤ b → |∫ x in a..b, u x| ≤ |∫ x in a..b, v x| := fun a b hab => by
    have h1 : 0 ≤ ∫ x in a..b, u x := intervalIntegral.integral_nonneg hab fun x _ => h0 x
    have h2 : ∫ x in a..b, u x ≤ ∫ x in a..b, v x :=
      intervalIntegral.integral_mono_on hab (hu.intervalIntegrable _ _) (hv.intervalIntegrable _ _) fun x _ => h x
    rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]
    exact h2
  rcases le_total 0 s with hs | hs
  · exact key _ _ hs
  · rw [intervalIntegral.integral_symm, abs_neg, intervalIntegral.integral_symm s, abs_neg]
    exact key _ _ hs

section Clock

variable {γ M : ℝ} {g : ℝ → ℝ} {τ : ℝ → ℝ ≃o ℝ} (hγ : 0 < γ) (hg : Continuous g) (h0 : ∀ v, 0 ≤ g v)
  (hM : ∀ v, g v ≤ M) (hτ0 : ∀ a, τ a 0 = 0)
  (hτ : ∀ a s, (τ a).symm s = ∫ v in (0 : ℝ)..s, Real.exp (γ * (a * g v)))

include hγ hg h0 hM hτ in
theorem lip_symm {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) : LipschitzWith (Real.exp (γ * M)).toNNReal (τ a).symm := by
  have hc : Continuous fun v => Real.exp (γ * (a * g v)) := by fun_prop
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [hτ, hτ, Real.dist_eq, intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _), Real.coe_toNNReal _ (Real.exp_pos _).le, Real.dist_eq, ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun v _ => ?_
  rw [Real.norm_eq_abs, Real.abs_exp]
  refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hγ.le)
  exact (mul_le_of_le_one_left (h0 v) ha.2).trans (hM v)

include hγ hg h0 hτ0 hτ in
/-- The new time of `t` lies between `0` and `t`. -/
theorem clock_between {a : ℝ} (ha : 0 ≤ a) (t : ℝ) : min 0 t ≤ min 0 (τ a t) ∧ max 0 (τ a t) ≤ max 0 t := by
  have hc : Continuous fun v => Real.exp (γ * (a * g v)) := by fun_prop
  have h1 := abs_int_mono (u := fun _ => (1 : ℝ)) continuous_const hc (fun _ => zero_le_one)
    (fun v => Real.one_le_exp (mul_nonneg hγ.le (mul_nonneg ha (h0 v)))) (τ a t)
  rw [← hτ, (τ a).symm_apply_apply, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at h1
  rcases le_total 0 t with ht | ht
  · have h2 : 0 ≤ τ a t := hτ0 a ▸ (τ a).monotone ht
    rw [abs_of_nonneg h2, abs_of_nonneg ht] at h1
    rw [min_eq_left ht, min_eq_left h2, max_eq_right h2, max_eq_right ht]
    exact ⟨le_rfl, h1⟩
  · have h2 : τ a t ≤ 0 := hτ0 a ▸ (τ a).monotone ht
    rw [abs_of_nonpos h2, abs_of_nonpos ht] at h1
    rw [min_eq_right ht, min_eq_right h2, max_eq_left h2, max_eq_left ht]
    exact ⟨by linarith, le_rfl⟩

include hγ hg h0 hM hτ0 hτ in
/-- **The new time of `t` moves with the size of the bump**, at a speed bounded below if the bump is seen before `t`. -/
theorem null_param {t : ℝ} (ht : ∃ r ∈ Ioo (min 0 t) (max 0 t), 0 < g r) {N : Set ℝ} (hN : volume N = 0) :
    volume {a | a ∈ Ioo (0 : ℝ) 1 ∧ τ a t ∈ N} = 0 := by
  set φ := fun a => τ a t with hφ
  have hc : ∀ a : ℝ, Continuous fun v => Real.exp (γ * (a * g v)) := fun a => by fun_prop
  have hF : ∀ a, (∫ v in (0 : ℝ)..φ a, Real.exp (γ * (a * g v))) = t := fun a => by
    rw [← hτ]; exact (τ a).symm_apply_apply t
  have hs0 : ∀ a, (τ a).symm 0 = 0 := fun a => (τ a).symm_apply_eq.2 (hτ0 a).symm
  have htne : t ≠ 0 := by
    rintro rfl
    obtain ⟨r, hr, -⟩ := ht
    simp at hr
  have hmono : ∀ a ∈ Icc (0 : ℝ) 1, |∫ v in (0 : ℝ)..φ 1, g v| ≤ |∫ v in (0 : ℝ)..φ a, g v| := fun a ha => by
    have h1 : |t| ≤ |(τ 1).symm (φ a)| := by
      conv_lhs => rw [← hF a]
      rw [hτ]
      refine abs_int_mono (hc a) (hc 1) (fun _ => (Real.exp_pos _).le) (fun v => Real.exp_le_exp.2 ?_) _
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha.2 (h0 v)) hγ.le
    have hg0 : ∀ μ : Measure ℝ, 0 ≤ᵐ[μ] g := fun _ => Eventually.of_forall h0
    rcases le_total 0 t with htp | htp
    · have p1 : ∀ b, 0 ≤ φ b := fun b => hτ0 b ▸ (τ b).monotone htp
      have h2 : 0 ≤ (τ 1).symm (φ a) := hs0 1 ▸ (τ 1).symm.monotone (p1 a)
      rw [abs_of_nonneg htp, abs_of_nonneg h2] at h1
      have h3 : φ 1 ≤ φ a := (τ 1).le_symm_apply.1 h1
      rw [abs_of_nonneg (intervalIntegral.integral_nonneg (p1 1) fun v _ => h0 v),
        abs_of_nonneg (intervalIntegral.integral_nonneg (p1 a) fun v _ => h0 v)]
      exact intervalIntegral.integral_mono_interval le_rfl (p1 1) h3 (hg0 _) (hg.intervalIntegrable _ _)
    · have p1 : ∀ b, φ b ≤ 0 := fun b => hτ0 b ▸ (τ b).monotone htp
      have h2 : (τ 1).symm (φ a) ≤ 0 := hs0 1 ▸ (τ 1).symm.monotone (p1 a)
      rw [abs_of_nonpos htp, abs_of_nonpos h2, neg_le_neg_iff] at h1
      have h3 : φ a ≤ φ 1 := (τ 1).symm_apply_le.1 h1
      rw [intervalIntegral.integral_symm, abs_neg, intervalIntegral.integral_symm (φ a), abs_neg,
        abs_of_nonneg (intervalIntegral.integral_nonneg (p1 1) fun v _ => h0 v),
        abs_of_nonneg (intervalIntegral.integral_nonneg (p1 a) fun v _ => h0 v)]
      exact intervalIntegral.integral_mono_interval h3 (p1 1) le_rfl (hg0 _) (hg.intervalIntegrable _ _)
  set c := |∫ v in (0 : ℝ)..φ 1, g v| with hcdef
  have hcpos : 0 < c := by
    refine abs_pos.2 fun hz => ?_
    have hne : φ 1 ≠ 0 := fun h => htne (by rw [← hF 1, h, intervalIntegral.integral_same])
    have hlt : min 0 (φ 1) < max 0 (φ 1) := min_lt_max.2 hne.symm
    have hz' : ∫ v in min 0 (φ 1)..max 0 (φ 1), g v = 0 := by
      rcases le_total 0 (φ 1) with h | h
      · rwa [min_eq_left h, max_eq_right h]
      · rw [min_eq_right h, max_eq_left h, intervalIntegral.integral_symm, hz, neg_zero]
    have hg00 : ∀ v ∈ Icc (min 0 (φ 1)) (max 0 (φ 1)), g v = 0 := fun v hv => by
      refine le_antisymm (le_of_not_gt fun hpos => ?_) (h0 v)
      exact (intervalIntegral.integral_pos hlt hg.continuousOn (fun x _ => h0 x) ⟨v, hv, hpos⟩).ne' hz'
    have e : φ 1 = t := by
      have : (∫ v in (0 : ℝ)..φ 1, Real.exp (γ * (1 * g v))) = ∫ _ in (0 : ℝ)..φ 1, (1 : ℝ) := by
        refine intervalIntegral.integral_congr fun v hv => ?_
        have : g v = 0 := hg00 v hv
        simp [this]
      rw [hF 1, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at this
      exact this.symm
    obtain ⟨r, hr, hgr⟩ := ht
    rw [← e] at hr
    exact hgr.ne' (hg00 r (Ioo_subset_Icc_self hr))
  set c' := γ * c / Real.exp (γ * M) with hc'
  have hc'pos : 0 < c' := div_pos (mul_pos hγ hcpos) (Real.exp_pos _)
  have key : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a ≤ b → c' * (b - a) ≤ |φ a - φ b| := by
    intro a ha b hb hab
    have e1 : (∫ v in (0 : ℝ)..φ a, (Real.exp (γ * (b * g v)) - Real.exp (γ * (a * g v)))) =
        ∫ v in φ b..φ a, Real.exp (γ * (b * g v)) := by
      rw [intervalIntegral.integral_sub ((hc b).intervalIntegrable _ _) ((hc a).intervalIntegrable _ _), hF a]
      conv_lhs => arg 2; rw [← hF b]
      exact intervalIntegral.integral_interval_sub_left ((hc b).intervalIntegrable _ _) ((hc b).intervalIntegrable _ _)
    have up : |∫ v in φ b..φ a, Real.exp (γ * (b * g v))| ≤ Real.exp (γ * M) * |φ a - φ b| := by
      rw [← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun v _ => ?_
      rw [Real.norm_eq_abs, Real.abs_exp]
      refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hγ.le)
      exact (mul_le_of_le_one_left (h0 v) hb.2).trans (hM v)
    have low : γ * (b - a) * |∫ v in (0 : ℝ)..φ a, g v| ≤
        |∫ v in (0 : ℝ)..φ a, (Real.exp (γ * (b * g v)) - Real.exp (γ * (a * g v)))| := by
      have hk : 0 ≤ γ * (b - a) := mul_nonneg hγ.le (sub_nonneg.2 hab)
      rw [← abs_of_nonneg hk, ← abs_mul, ← intervalIntegral.integral_const_mul]
      refine abs_int_mono (continuous_const.mul hg) ((hc b).sub (hc a)) (fun v => mul_nonneg hk (h0 v))
        (fun v => ?_) _
      simp only [Pi.mul_apply, Pi.sub_apply]
      have hx : 0 ≤ γ * (a * g v) := mul_nonneg hγ.le (mul_nonneg ha.1 (h0 v))
      have hxy : γ * (a * g v) ≤ γ * (b * g v) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hab (h0 v)) hγ.le
      have h1 := Real.add_one_le_exp (γ * (b * g v) - γ * (a * g v))
      have h2 : Real.exp (γ * (b * g v)) =
          Real.exp (γ * (a * g v)) * Real.exp (γ * (b * g v) - γ * (a * g v)) := by
        rw [← Real.exp_add]; congr 1; ring
      have h3 := Real.one_le_exp hx
      rw [h2]
      nlinarith
    rw [e1] at low
    have := (mul_le_mul_of_nonneg_left (hmono a ha) (mul_nonneg hγ.le (sub_nonneg.2 hab))).trans (low.trans up)
    rw [hc', div_mul_eq_mul_div, div_le_iff₀ (Real.exp_pos _)]
    nlinarith
  have key' : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, c' * |a - b| ≤ |φ a - φ b| := by
    intro a ha b hb
    rcases le_total a b with h | h
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
      exact key a ha b hb h
    · rw [abs_of_nonneg (sub_nonneg.2 h), abs_sub_comm (φ a)]
      exact key b hb a ha h
  have inj : InjOn φ (Ioo 0 1) := fun a ha b hb e => by
    have h := key' a (Ioo_subset_Icc_self ha) b (Ioo_subset_Icc_self hb)
    rw [e, sub_self, abs_zero] at h
    have h2 : |a - b| ≤ 0 := nonpos_of_mul_nonpos_right h hc'pos
    exact sub_eq_zero.1 (abs_nonpos_iff.1 h2)
  set ψ := Function.invFunOn φ (Ioo (0 : ℝ) 1) with hψ
  have hψl : LipschitzOnWith c'⁻¹.toNNReal ψ (φ '' Ioo (0 : ℝ) 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    have m : ∀ z ∈ φ '' Ioo (0 : ℝ) 1, ψ z ∈ Ioo (0 : ℝ) 1 ∧ φ (ψ z) = z := fun z hz =>
      ⟨Function.invFunOn_mem hz, Function.invFunOn_eq hz⟩
    have h := key' _ (Ioo_subset_Icc_self (m x hx).1) _ (Ioo_subset_Icc_self (m y hy).1)
    rw [(m x hx).2, (m y hy).2] at h
    rw [Real.coe_toNNReal _ (inv_nonneg.2 hc'pos.le), Real.dist_eq, Real.dist_eq, inv_mul_eq_div,
      le_div_iff₀' hc'pos]
    exact h
  refine measure_mono_null ?_ (null_image hψl hN)
  rintro a ⟨ha, haN⟩
  exact ⟨φ a, ⟨haN, mem_image_of_mem φ ha⟩, inj.leftInvOn_invFunOn ha⟩

end Clock

/-! ### The shift of the field by a bump -/

theorem reg_smul (φ : PlaneTest) (a : ℝ) : regular ⊤ (fun z => a * φ z) = a • regular ⊤ (φ : ℂ → ℝ) := by
  have h1 : LocallyIntegrableOn (fun z => a * φ z) (points (⊤ : Window)) :=
    (continuous_const.mul φ.continuous).locallyIntegrable.locallyIntegrableOn _
  have h2 : LocallyIntegrableOn (φ : ℂ → ℝ) (points (⊤ : Window)) := φ.continuous.locallyIntegrable.locallyIntegrableOn _
  refine DFunLike.ext _ _ fun ψ => ?_
  change _ = a * regular ⊤ (φ : ℂ → ℝ) ψ
  rw [IGBlueprint.Lib.N25_2.regular_apply h1, IGBlueprint.Lib.N25_2.regular_apply h2, ← integral_const_mul]
  simp only [mul_assoc]

/-- The field with the bump of size `a`. -/
def Sh (φ : PlaneTest) (a : ℝ) (h : PlaneField) : PlaneField := h + a • regular ⊤ (φ : ℂ → ℝ)

theorem meas_Sh (φ : PlaneTest) : Measurable fun p : PlaneField × ℝ => Sh φ p.2 p.1 :=
  LQGMetric.measurable_distOn_iff.2 fun ψ => ((LQGMetric.measurable_distOn_apply ψ).comp measurable_fst).add
    (measurable_snd.mul_const (regular ⊤ (φ : ℂ → ℝ) ψ))

theorem meas_Sh' (φ : PlaneTest) (a : ℝ) : Measurable (Sh φ a) :=
  (meas_Sh φ).comp (measurable_id.prodMk measurable_const)

/-- The points away from the origin and the unit circle. -/
def Away : Set ℂ := {z | z ≠ 0 ∧ ‖z‖ ≠ 1}

theorem shift_ac (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (φ : PlaneTest) (h0 : ∀ z, 0 ≤ φ z) (hs : tsupport φ ⊆ Away) {a : ℝ}
    (ha : 0 ≤ a) : coneField γ (4 - γ ^ 2) ≪ (coneField γ (4 - γ ^ 2)).map (Sh φ a) := by
  have hW : 0 < 4 - γ ^ 2 := by nlinarith [hγ.1, hγ.2]
  set g : PlaneTest := (-a) • φ with hg
  have hge : (g : ℂ → ℝ) = fun z => -a * φ z := by
    funext z
    rfl
  have h1 := MoT.Pf.S17_N17W.ac_shift γ (4 - γ ^ 2) hγ hW g (by
    rw [hge]
    exact (closure_mono (Function.support_mul_subset_right _ _)).trans hs) (fun r _ => by
    simp only [hge, intervalIntegral.integral_const_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 ha)
      (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun θ _ => h0 _))
  have e : (fun h : PlaneField => h + regular ⊤ (g : ℂ → ℝ)) = Sh φ (-a) := by
    funext h
    rw [hge, reg_smul]
    rfl
  rw [e] at h1
  have h2 := h1.map (meas_Sh' φ a)
  rw [Measure.map_map (meas_Sh' φ a) (meas_Sh' φ (-a))] at h2
  have e2 : Sh φ a ∘ Sh φ (-a) = id := by
    funext h
    change h + (-a) • _ + a • _ = h
    rw [neg_smul, neg_add_cancel_right]
  rwa [e2, Measure.map_id] at h2

/-! ### One sample -/

/-- What is used of one sample. -/
structure Sample (γ : ℝ) (h : PlaneField) (c : Contour) : Prop where
  area : c.areaTime
  read : AreaReadings γ (restrictField deletedPlane h)
  meas : MeasureTime (planeArea γ h) (quantumCurve γ h c)
  cont : Continuous (quantumCurve γ h c).η
  zero : (quantumCurve γ h c).η 0 = 0
  mark : (quantumCurve γ h c).atMark 0
  base : ∃ σ : ℝ ≃o ℝ, σ 0 = 0 ∧ c = retime (quantumCurve γ h c) σ

theorem ae_sample {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) : ∀ᵐ x ∂P, Sample γ (h x) (ξ x) := by
  have hW : 0 < 4 - γ ^ 2 := by nlinarith [hγ.1, hγ.2]
  have hc : ∀ᵐ x ∂P, (ξ x).atArea ∧ (ξ x).centered := by
    refine ae_of_ae_map (p := fun c : Contour => c.atArea ∧ c.centered) hC.curve.1 ?_
    rw [hC.curve.2]
    exact curveLaw_good hγ
  have hr : ∀ᵐ x ∂P, AreaReadings γ (restrictField deletedPlane (h x)) := by
    refine ae_of_ae_map (p := fun h : PlaneField => AreaReadings γ (restrictField deletedPlane h)) hC.field.1 ?_
    rw [hC.field.2]
    exact (MoT.ae_cone_area hγ hW).mono fun _ h => h.1
  filter_upwards [hc, hr, MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC] with x h1 h2 h3
  obtain ⟨m, pr, -, mk, z, τ, -, τ0, e⟩ := h3
  exact ⟨h1.1.2.2, h2, m, pr.1, z, mk, τ, τ0, e⟩

variable {γ : ℝ} {h : PlaneField} {c : Contour}

theorem clock_shift (S : Sample γ h c) (φ : PlaneTest) :
    ∃ τ : ℝ → ℝ ≃o ℝ, (∀ a, τ a 0 = 0) ∧
      (∀ a s, (τ a).symm s = ∫ v in (0 : ℝ)..s, Real.exp (γ * (a * φ ((quantumCurve γ h c).η v)))) ∧
      ∀ a, quantumCurve γ (Sh φ a h) c = retime (quantumCurve γ h c) (τ a) := by
  obtain ⟨σ, σ0, e⟩ := S.base
  have key : ∀ a : ℝ, ∃ τ : ℝ ≃o ℝ, τ 0 = 0 ∧
      (∀ s, τ.symm s = ∫ v in (0 : ℝ)..s, Real.exp (γ * (a * φ ((quantumCurve γ h c).η v)))) ∧
      quantumCurve γ (Sh φ a h) c = retime (quantumCurve γ h c) τ := fun a => by
    have hf : Continuous fun z => a * φ z := continuous_const.mul φ.continuous
    have hfs : HasCompactSupport fun z => a * φ z := φ.hasCompactSupport.mul_left
    obtain ⟨τ, t0, ts, te⟩ := MoT.Pf.S17_N17W.clock_withDensity γ (planeArea γ h) (quantumCurve γ h c) σ σ0 S.cont
      S.meas (fun z => a * φ z) hf hfs
    refine ⟨τ, t0, ts, ?_⟩
    have hA : planeArea γ (Sh φ a h) =
        (planeArea γ h).withDensity fun z => ENNReal.ofReal (Real.exp (γ * (a * φ z))) := by
      rw [Sh, ← reg_smul]
      exact MoT.Pf.S17_N17W.planeArea_add γ h S.read _ hf hfs
    rw [← e] at te
    change clocked (planeArea γ (Sh φ a h)) c = _
    rw [hA]
    exact te
  choose τ t0 ts te using key
  exact ⟨τ, t0, ts, te⟩

theorem walk_shift (S : Sample γ h c) (k : ℝ) (τ : ℝ ≃o ℝ) (s : ℝ) (i : Side) :
    walk k (retime (quantumCurve γ h c) τ) s i = walk k (quantumCurve γ h c) (τ s) i := by
  obtain ⟨σ, -, e⟩ := S.base
  have e' : quantumCurve γ h c = retime c σ.symm := by
    have : (quantumCurve γ h c).η = c.η ∘ σ.symm := by
      funext v
      have := congrFun (congrArg Contour.η e) (σ.symm v)
      simpa [retime] using this.symm
    exact congrArg Contour.mk this
  rw [e']
  change walk k (retime c (τ.trans σ.symm)) s i = _
  rw [walk_retime k S.area (τ.trans σ.symm), walk_retime k S.area σ.symm]
  rfl

theorem pair_shift (S : Sample γ h c) (φ : PlaneTest) (a : ℝ) (τ : ℝ ≃o ℝ) (s s' : ℝ)
    (hw : ∀ i, WalkLength γ h (quantumCurve γ h c) (τ s) i) :
    PairNull γ (Sh φ a h) (retime (quantumCurve γ h c) τ) s s' ↔
      PairNull γ h (quantumCurve γ h c) (τ s) (τ s') := by
  have hn : ∀ i (E : Set ℝ), wallLen γ (Sh φ a h) (walk (γ ^ 2) (quantumCurve γ h c) (τ s) i) E = 0 ↔
      wallLen γ h (walk (γ ^ 2) (quantumCurve γ h c) (τ s) i) E = 0 := fun i E => by
    set A := walk (γ ^ 2) (quantumCurve γ h c) (τ s) i with hA
    have hf : smooth fun z => a * φ z := contDiff_const.mul φ.contDiff
    have hm := MoT.Pf.S18_N7.weyl_of_common γ h A (fun z => a * φ z) hf _ (hw i).2.1.1 (hw i).2.1.2.2.1
      (hw i).1.2.1 (hw i).1.2.2
    rw [reg_smul] at hm
    change wallLen γ (h + a • regular ⊤ (φ : ℂ → ℝ)) A E = 0 ↔ _
    rw [wallLen_eq hm]
    have hgm : Measurable fun b => ENNReal.ofReal (Real.exp (γ / 2 * (a * φ (value (A.run b))))) := by
      refine (Real.measurable_exp.comp (measurable_const.mul (measurable_const.mul
        (φ.continuous.measurable.comp (IGBlueprint.Lib.N1_1.measurable_value.comp ?_))))).ennreal_ofReal
      exact measurable_run₂.comp (measurable_const.prodMk measurable_id)
    rw [withDensity_apply_eq_zero' hgm.aemeasurable]
    have : {b | ENNReal.ofReal (Real.exp (γ / 2 * (a * φ (value (A.run b))))) ≠ 0} = univ :=
      eq_univ_of_forall fun b => (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
    rw [this, univ_inter]
  unfold PairNull
  refine forall_congr' fun i => ?_
  simp only [walk_shift S]
  exact and_congr (hn i _) (imp_congr τ.injective.ne_iff.symm (hn i _))

/-! ### The bumps -/

theorem exists_bumps : ∃ φ : ℕ × ℕ → PlaneTest, (∀ k z, 0 ≤ φ k z) ∧ (∀ k, tsupport (φ k) ⊆ Away) ∧
    ∀ z ∈ Away, ∃ k, 0 < φ k z := by
  set q := TopologicalSpace.denseSeq ℂ with hq
  have hr : ∀ n : ℕ, (0 : ℝ) < 1 / (n + 1) := fun n => by positivity
  let B : ∀ k : ℕ × ℕ, ContDiffBump (q k.1) := fun k =>
    ⟨1 / (k.2 + 1) / 2, 1 / (k.2 + 1), half_pos (hr _), half_lt_self (hr _)⟩
  let T : ℕ × ℕ → PlaneTest := fun k => ⟨B k, (B k).contDiff, (B k).hasCompactSupport, subset_univ _⟩
  refine ⟨fun k => if Metric.closedBall (q k.1) (1 / (k.2 + 1)) ⊆ Away then T k else 0, fun k z => ?_, fun k => ?_,
    fun z hz => ?_⟩
  · simp only
    split_ifs
    · exact (B k).nonneg
    · exact le_rfl
  · simp only
    split_ifs with hk
    · exact (B k).tsupport_eq.subset.trans hk
    · rw [show ((0 : PlaneTest) : ℂ → ℝ) = 0 from rfl, tsupport_zero]
      exact empty_subset _
  · have ho : IsOpen Away := isOpen_ne.inter (isOpen_ne_fun continuous_norm continuous_const)
    obtain ⟨δ, δ0, hδ⟩ := Metric.isOpen_iff.1 ho z hz
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos δ0)
    obtain ⟨j, hj⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_dist_lt z (half_pos (hr n))
    have hsub : Metric.closedBall (q j) (1 / (n + 1)) ⊆ Away := fun w hw => by
      refine hδ (Metric.mem_ball.2 ((dist_triangle w (q j) z).trans_lt ?_))
      rw [dist_comm (q j)]
      have h1 := Metric.mem_closedBall.1 hw
      have h2 : dist z (q j) < 1 / (n + 1) / 2 := hj
      have h3 := hr n
      linarith
    refine ⟨(j, n), ?_⟩
    simp only [if_pos hsub]
    refine (B (j, n)).pos_of_mem_ball (Metric.mem_ball.2 (hj.trans (half_lt_self (hr n))))

theorem exists_away (S : Sample γ h c) {t : ℝ} (ht : t ≠ 0) :
    ∃ r ∈ Ioo (min 0 t) (max 0 t), (quantumCurve γ h c).η r ∈ Away := by
  by_contra hcon
  push Not at hcon
  obtain ⟨σ, -, e⟩ := S.base
  set η := quantumCurve γ h c with hη
  set m := min 0 t
  set M := max 0 t
  have hmM : m < M := min_lt_max.2 ht.symm
  have e' : η.η '' Icc m M = c.interval (σ.symm m) (σ.symm M) := by
    have : η.η = c.η ∘ σ.symm := by
      funext v
      have := congrFun (congrArg Contour.η e) (σ.symm v)
      simpa [retime] using this.symm
    rw [this, image_comp, σ.symm.image_Icc]
    rfl
  have hpos : volume (η.η '' Icc m M) ≠ 0 := by
    rw [e', S.area _ _ (σ.symm.monotone hmM.le)]
    exact (ENNReal.ofReal_pos.2 (sub_pos.2 (σ.symm.strictMono hmM))).ne'
  refine hpos (measure_mono_null (t := ({η.η m, η.η M, 0} : Set ℂ) ∪ Metric.sphere 0 1) ?_ ?_)
  · rintro z ⟨v, hv, rfl⟩
    rcases eq_or_lt_of_le hv.1 with h1 | h1
    · exact Or.inl (Or.inl (by rw [h1]))
    rcases eq_or_lt_of_le hv.2 with h2 | h2
    · exact Or.inl (Or.inr (Or.inl (by rw [h2])))
    have := hcon v ⟨h1, h2⟩
    by_cases h0 : η.η v = 0
    · exact Or.inl (Or.inr (Or.inr h0))
    · refine Or.inr (mem_sphere_zero_iff_norm.2 ?_)
      by_contra h3
      exact this ⟨h0, h3⟩
  · exact measure_union_null (Set.Finite.measure_zero (by simp) _) (Measure.addHaar_sphere _ _ _)

/-! ### On the product of the two laws -/

/-- A contact-free time pair, both orders, with the lengths there. -/
def Fine (γ : ℝ) (h : PlaneField) (c : Contour) (s s' : ℝ) : Prop :=
  (PairNull γ h c s s' ∧ PairNull γ h c s' s) ∧ (∀ i, WalkLength γ h c s i) ∧ ∀ i, WalkLength γ h c s' i

theorem pair_of_five {S : Set ℝ} {c : Contour}
    (h2 : (∀ u ∈ S, ∀ t ∈ S, ∀ i, let A := walk (γ ^ 2) c u i; let B := walk (γ ^ 2) c t i.opp
        wallLen γ h A {a ∈ Ioo 0 1 | A.run a ∈ B.trace} = 0) ∧
      (∀ u ∈ S, ∀ t ∈ S, u ≠ t → ∀ i, let A := walk (γ ^ 2) c u i; let B := walk (γ ^ 2) c t i
        wallLen γ h A {a ∈ Ioo 0 (A.merger B).1 | A.run a ∈ B.trace} = 0))
    {u t : ℝ} (hu : u ∈ S) (ht : t ∈ S) : PairNull γ h c u t :=
  fun i => ⟨h2.1 u hu t ht i, fun hne => h2.2 u hu t ht hne i⟩

theorem ae_fine {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) :
    ∀ᵐ x ∂P, ∀ᵐ s : ℝ, ∀ᵐ s' : ℝ, Fine γ (h x) (quantumCurve γ (h x) (ξ x)) s s' := by
  filter_upwards [MoT.Pf.S18_N4.n18_4 γ hγ P h ξ hC (fun _ => 0) (fun _ => 0), n18_5 γ hγ P h ξ hC (fun _ => 0) 2] with x h4 h5
  refine Measure.ae_ae_of_ae_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (p := fun p : ℝ × ℝ => Fine γ (h x) (quantumCurve γ (h x) (ξ x)) p.1 p.2) ?_
  have h5' : ∀ᵐ p : ℝ × ℝ, PairNull γ (h x) (quantumCurve γ (h x) (ξ x)) p.1 p.2 ∧
      PairNull γ (h x) (quantumCurve γ (h x) (ξ x)) p.2 p.1 := by
    have := ((volume_preserving_finTwoArrow ℝ).symm _).quasiMeasurePreserving.ae h5
    filter_upwards [this] with p hp
    have m1 : p.1 ∈ range (MeasurableEquiv.finTwoArrow.symm p : Fin 2 → ℝ) := ⟨0, rfl⟩
    have m2 : p.2 ∈ range (MeasurableEquiv.finTwoArrow.symm p : Fin 2 → ℝ) := ⟨1, rfl⟩
    exact ⟨pair_of_five hp.2 (Or.inr m1) (Or.inr m2), pair_of_five hp.2 (Or.inr m2) (Or.inr m1)⟩
  have f1 := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).ae h4.2
  have f2 := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).ae h4.2
  filter_upwards [h5', f1, f2] with p a b d
  exact ⟨a, b, d⟩

theorem common {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) : MoT.Pf.S18_N7m.WalkCommonLength γ P h ξ := by
  refine ⟨fun s i => ?_, fun i => ?_⟩
  · filter_upwards [MoT.Pf.S18_N4.n18_4 γ hγ P h ξ hC (fun _ => 0) (fun _ => s)] with x hx
    exact has_of (hx.1 s (Or.inr ⟨0, rfl⟩) i)
  · filter_upwards [n18_4_prod γ hγ P h ξ hC] with p hp
    exact has_of (hp i)

/-- "The bump is seen between `0` and `t`" is measurable, up to a null set. -/
theorem seen_meas {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (t : ℝ) (φ : PlaneTest) :
    NullMeasurableSet {x | ∃ r ∈ Ioo (min 0 t) (max 0 t), 0 < φ ((quantumCurve γ (h x) (ξ x)).η r)} P := by
  have := hC.prob
  set I := Ioo (min 0 t) (max 0 t) with hI
  set W := fun (q : ℚ) x => walk (γ ^ 2) (quantumCurve γ (h x) (ξ x)) q .left with hW
  have hm : ∀ q : ℚ, AEMeasurable (W q) P := fun q =>
    ((MoT.Pf.S18_N7m.n18_7m_of γ hγ P h ξ hC (common γ hγ P h ξ hC)).1 q .left).fst
  set E := ⋃ q : ℚ, {x | (q : ℝ) ∈ I ∧ 0 < φ (value ((W q x).start))} with hE
  have hEm : NullMeasurableSet E P := by
    refine .iUnion fun q => ?_
    by_cases hq : (q : ℝ) ∈ I
    · simp only [hq, true_and]
      have hF : Measurable fun A : Curve => φ (value A.start) :=
        φ.continuous.measurable.comp (IGBlueprint.Lib.N1_1.measurable_value.comp
          (measurable_run₂.comp (measurable_id.prodMk measurable_const)))
      exact (hF.comp_aemeasurable (hm q)).nullMeasurable measurableSet_Ioi
    · simp only [hq, false_and, setOf_false]
      exact MeasurableSet.empty.nullMeasurableSet
  have hst : ∀ᵐ x ∂P, ∀ q : ℚ, (W q x).start = pt ((quantumCurve γ (h x) (ξ x)).η q) := by
    refine ae_all_iff.2 fun q => ?_
    filter_upwards [MoT.Pf.S18_N4.n18_4 γ hγ P h ξ hC (fun _ => 0) (fun _ => (q : ℝ))] with x hx
    exact (hx.1 q (Or.inr ⟨0, rfl⟩) .left).1.1
  refine hEm.congr ?_
  filter_upwards [hst, ae_sample γ hγ P h ξ hC] with x hx S
  refine propext ?_
  change x ∈ E ↔ ∃ r ∈ I, 0 < φ ((quantumCurve γ (h x) (ξ x)).η r)
  simp only [hE, mem_iUnion, mem_setOf_eq, hx]
  constructor
  · rintro ⟨q, hq, hp⟩
    exact ⟨q, hq, hp⟩
  · rintro ⟨r, hr, hp⟩
    have ho : IsOpen (I ∩ {v | 0 < φ ((quantumCurve γ (h x) (ξ x)).η v)}) :=
      isOpen_Ioo.inter (isOpen_lt continuous_const (φ.continuous.comp S.cont))
    obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open ho ⟨r, hr, hp⟩
    exact ⟨q, hq.1, hq.2⟩

section Product

variable (γ : ℝ) (hγ : γ ∈ Ioo 0 2) [IsProbabilityMeasure (coneField γ (4 - γ ^ 2))]
  [IsProbabilityMeasure (curveLaw γ)]

theorem canon : Coupled γ ((coneField γ (4 - γ ^ 2)).prod (curveLaw γ)) Prod.fst Prod.snd := by
  refine ⟨inferInstance, ⟨measurable_fst.aemeasurable, ?_⟩, ⟨measurable_snd.aemeasurable, ?_⟩,
    indepFun_prod measurable_id measurable_id⟩
  · rw [Measure.map_fst_prod, measure_univ, one_smul]
  · rw [Measure.map_snd_prod, measure_univ, one_smul]

include hγ in
/-- **The bump argument.** -/
theorem bump_good (t : ℝ) (φ : PlaneTest) (h0 : ∀ z, 0 ≤ φ z) (hs : tsupport φ ⊆ Away) :
    ∀ᵐ x ∂(coneField γ (4 - γ ^ 2)).prod (curveLaw γ),
      (∃ r ∈ Ioo (min 0 t) (max 0 t), 0 < φ ((quantumCurve γ x.1 x.2).η r)) →
      ∀ᵐ u : ℝ, PairNull γ x.1 (quantumCurve γ x.1 x.2) t u ∧ PairNull γ x.1 (quantumCurve γ x.1 x.2) u t := by
  set μ := coneField γ (4 - γ ^ 2) with hμ
  set P := μ.prod (curveLaw γ) with hP
  have hC : Coupled γ P Prod.fst Prod.snd := canon γ
  set G := fun x : PlaneField × Contour =>
    ∃ r ∈ Ioo (min 0 t) (max 0 t), 0 < φ ((quantumCurve γ x.1 x.2).η r) with hG
  set Q := fun x : PlaneField × Contour => ∀ᵐ u : ℝ, PairNull γ x.1 (quantumCurve γ x.1 x.2) t u ∧
    PairNull γ x.1 (quantumCurve γ x.1 x.2) u t with hQ
  set E := {x | G x} ∩ {x | Q x}ᶜ with hE
  have hEm : NullMeasurableSet E P :=
    (seen_meas γ hγ P _ _ hC t φ).inter (good_meas γ hγ P _ _ hC t).compl
  obtain ⟨E', hsub, hE', heq⟩ := hEm.exists_measurable_subset_ae_eq
  set T := fun (x : PlaneField × Contour) (a : ℝ) => (Sh φ a x.1, x.2) with hT
  have hTm : Measurable fun p : (PlaneField × Contour) × ℝ => T p.1 p.2 :=
    ((meas_Sh φ).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
      (measurable_snd.comp measurable_fst)
  have main : ∀ᵐ x ∂P, ∀ᵐ a ∂volume.restrict (Ioo (0 : ℝ) 1), T x a ∉ E' := by
    filter_upwards [ae_sample γ hγ P _ _ hC, ae_fine γ hγ P _ _ hC] with x S hF
    obtain ⟨τ, t0, ts, te⟩ := clock_shift S φ
    have hgc : Continuous fun v => φ ((quantumCurve γ x.1 x.2).η v) := φ.continuous.comp S.cont
    obtain ⟨M, hM⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
    have hgM : ∀ v, φ ((quantumCurve γ x.1 x.2).η v) ≤ M := fun v => (Real.le_norm_self _).trans (hM _)
    rw [ae_restrict_iff' measurableSet_Ioo]
    by_cases hGx : G x
    · set N := {s | ¬ ∀ᵐ s' : ℝ, Fine γ x.1 (quantumCurve γ x.1 x.2) s s'} with hN
      have hN0 : volume N = 0 := ae_iff.1 hF
      have hbad := null_param hγ.1 hgc (fun v => h0 _) hgM t0 ts hGx hN0
      have : ∀ᵐ a : ℝ, ¬ (a ∈ Ioo (0 : ℝ) 1 ∧ τ a t ∈ N) := measure_eq_zero_iff_ae_notMem.1 hbad
      filter_upwards [this] with a ha haI hmem
      have hfa : ∀ᵐ s' : ℝ, Fine γ x.1 (quantumCurve γ x.1 x.2) (τ a t) s' :=
        not_not.1 fun h => ha ⟨haI, h⟩
      have hfu : ∀ᵐ u : ℝ, Fine γ x.1 (quantumCurve γ x.1 x.2) (τ a t) (τ a u) := by
        have hl := lip_symm hγ.1 hgc (fun v => h0 _) hgM ts (Ioo_subset_Icc_self haI)
        exact ae_iff.2 (null_preimage (τ a) hl (ae_iff.1 hfa))
      refine (hsub hmem).2 ?_
      change Q (T x a)
      simp only [hQ, hT]
      filter_upwards [hfu] with u hu
      rw [te a]
      exact ⟨(pair_shift S φ a (τ a) t u hu.2.1).2 hu.1.1, (pair_shift S φ a (τ a) u t hu.2.2).2 hu.1.2⟩
    · refine Eventually.of_forall fun a haI hmem => hGx ?_
      obtain ⟨r, hr, hp⟩ := (hsub hmem).1
      simp only [hT] at hp
      rw [te a] at hp
      have hb := clock_between hγ.1 hgc (fun v => h0 _) t0 ts haI.1.le t
      refine ⟨τ a r, ⟨?_, ?_⟩, hp⟩
      · refine hb.1.trans_lt ?_
        have := (τ a).strictMono hr.1
        rwa [(τ a).monotone.map_min, t0] at this
      · refine lt_of_lt_of_le ?_ hb.2
        have := (τ a).strictMono hr.2
        rwa [(τ a).monotone.map_max, t0] at this
  have hDm : MeasurableSet {p : (PlaneField × Contour) × ℝ | T p.1 p.2 ∉ E'} := (hTm hE').compl
  have swap := (Measure.ae_ae_comm (p := fun x a => T x a ∉ E') hDm).1 main
  have : NeZero (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨fun h => by
    have := congrArg (fun m : Measure ℝ => m univ) h
    simp at this⟩
  obtain ⟨a, ha, haI⟩ := (swap.and (ae_restrict_mem measurableSet_Ioo)).exists
  have hTa : Measurable (Prod.map (Sh φ a) (id : Contour → Contour)) := (meas_Sh' φ a).prodMap measurable_id
  have hac : P ≪ P.map (Prod.map (Sh φ a) id) := by
    rw [hP, ← Measure.map_prod_map _ _ (meas_Sh' φ a) measurable_id, Measure.map_id]
    exact (shift_ac γ hγ φ h0 hs haI.1.le).prod Measure.AbsolutelyContinuous.rfl
  have h1 : P.map (Prod.map (Sh φ a) id) E' = 0 := by
    rw [Measure.map_apply hTa hE']
    exact measure_eq_zero_iff_ae_notMem.2 ha
  have h2 : P E = 0 := by
    rw [← measure_congr heq]
    exact hac h1
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h2] with x hx hGx
  by_contra h
  exact hx ⟨hGx, h⟩

include hγ in
theorem product (t : ℝ) : ∀ᵐ x ∂(coneField γ (4 - γ ^ 2)).prod (curveLaw γ),
    ∀ᵐ u : ℝ, PairNull γ x.1 (quantumCurve γ x.1 x.2) t u ∧ PairNull γ x.1 (quantumCurve γ x.1 x.2) u t := by
  have hC := canon γ
  have hS := ae_sample γ hγ _ _ _ hC
  rcases eq_or_ne t 0 with rfl | ht
  · filter_upwards [hS, n18_5 γ hγ _ _ _ hC (fun _ => 0) 1] with x S h5
    have h0 : (0 : ℝ) ∈ markTimes (quantumCurve γ x.1 x.2) (fun _ => 0) := by
      refine ⟨0, ?_⟩
      have h1 : (0 : ℝ) ∈ (quantumCurve γ x.1 x.2).η ⁻¹' {0} := S.zero
      rw [S.mark] at h1
      exact (mem_singleton_iff.1 h1).symm
    have := ((volume_preserving_funUnique (Fin 1) ℝ).symm _).quasiMeasurePreserving.ae h5
    filter_upwards [this] with u hu
    have m : u ∈ range ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm u) := ⟨0, rfl⟩
    exact ⟨pair_of_five hu.2 (Or.inl h0) (Or.inr m), pair_of_five hu.2 (Or.inr m) (Or.inl h0)⟩
  · obtain ⟨φ, p0, ps, pc⟩ := exists_bumps
    filter_upwards [hS, ae_all_iff.2 fun k => bump_good γ hγ t (φ k) (p0 k) (ps k)] with x S hx
    obtain ⟨r, hr, ha⟩ := exists_away S ht
    obtain ⟨k, hk⟩ := pc _ ha
    exact hx k ⟨r, hr, hk⟩

end Product

/-- **18.N18.7t.** For each fixed `t` and almost every `u`, the walks at the times `t` and `u` have no contact of positive
length. -/
theorem n18_7t {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (t : ℝ) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    ∀ᵐ x ∂P, ∀ᵐ u : ℝ, PairNull γ (h x) (η x) t u ∧ PairNull γ (h x) (η x) u t := by
  intro η
  have := hC.prob
  have p1 : IsProbabilityMeasure (coneField γ (4 - γ ^ 2)) :=
    hC.field.2 ▸ ⟨by rw [Measure.map_apply_of_aemeasurable hC.field.1 .univ, preimage_univ, measure_univ]⟩
  have p2 : IsProbabilityMeasure (curveLaw γ) := hC.curve.2 ▸ ⟨by rw [Measure.map_apply_of_aemeasurable hC.curve.1 .univ, preimage_univ, measure_univ]⟩
  have e : P.map (fun x => (h x, ξ x)) = (coneField γ (4 - γ ^ 2)).prod (curveLaw γ) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hC.field.1 hC.curve.1).1 hC.indep, hC.field.2, hC.curve.2]
  have hp := product γ hγ t
  rw [← e] at hp
  exact ae_of_ae_map (hC.field.1.prodMk hC.curve.1) hp

end MoT.Pf.S18_N7t
