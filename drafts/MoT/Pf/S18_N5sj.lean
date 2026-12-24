/-
The property of the time of a mark, so also of the time `0`, holds for almost every pair of a cone field and an independent curve. The set on which the
contacts of two walks have no length is measurable up to a null set, so that it is enough to treat the field given the curve,
and the curve is the curve of a plane field.
-/
import MoT.Pf.S18_N5si
import MoT.Pf.S18_N5p
import MoT.Pf.S18_N7md

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter IGBlueprint MoT MoT.Sfc IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin
  IGBlueprint.Lib.N28_4Fin MoT.Pf.S18_N5
open scoped NNReal ENNReal Real Classical Topology

namespace MoT.Pf.S18_N5s

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

/-- The contacts of two walks which depend measurably on a parameter form a measurable set. -/
lemma measurable_contacts {X : Type*} [MeasurableSpace X] {A B : X → Curve} (hA : Measurable A) (hB : Measurable B)
    (same : Prop) : MeasurableSet {p : X × ℝ | p.2 ∈ contacts (A p.1) (B p.1) same} := by
  have hrun : ∀ C : X → Curve, Measurable C → Measurable fun p : ℝ × X => (C p.2).run p.1 := fun C hC =>
    measurable_uncurry_of_continuous_of_measurable (u := fun (t : ℝ) (x : X) => (C x).run t)
      (fun x => N17_2Window.continuous_run (C x))
      (fun t => (IGBlueprint.Lib.N1_1.measurable_run t).comp hC)
  let lo : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2)
  set S : ℕ → ℕ → ℕ → ℚ → Set (X × ℝ) := fun n k j q => {p | lo n - 1 / ((j : ℝ) + 1) ≤ q ∧
      (q : ℝ) ≤ 1 - lo n + 1 / ((j : ℝ) + 1) ∧ dist ((A p.1).run p.2) ((B p.1).run q) < 1 / ((j : ℝ) + 1) ∧
      (same → 1 / ((k : ℝ) + 1) < MoT.Pf.S18_N6.tailGap (A p.1, B p.1) (p.2, q))} with hS
  have hSm : ∀ n k j q, MeasurableSet (S n k j q) := fun n k j q => by
    refine (MeasurableSet.const _).inter ((MeasurableSet.const _).inter (MeasurableSet.inter ?_ ?_))
    · refine measurableSet_lt (Measurable.dist ?_ ?_) measurable_const
      · exact (hrun A hA).comp (measurable_snd.prodMk measurable_fst)
      · exact (hrun B hB).comp (measurable_const.prodMk measurable_fst)
    · by_cases hs : same
      · simp only [hs, forall_const]
        exact measurableSet_lt measurable_const (MoT.Pf.S18_N6.measurable_tailGap
          ((hA.comp measurable_fst).prodMk (hB.comp measurable_fst)) (measurable_snd.prodMk measurable_const))
      · simp only [hs, false_implies]
        exact MeasurableSet.univ
  have key : {p : X × ℝ | p.2 ∈ contacts (A p.1) (B p.1) same} =
      {p | p.2 ∈ Ioo (0 : ℝ) 1} ∩ ⋃ n, ⋃ k, ⋂ j, ⋃ q, S n k j q := by
    ext ⟨x, a⟩
    simp only [mem_inter_iff, mem_ofPred_eq, mem_iUnion, mem_iInter]
    refine ⟨fun ⟨ha, b, hb, hab, hne⟩ => ⟨ha, ?_⟩, fun ⟨ha, n, k, h⟩ => ⟨ha, ?_⟩⟩
    · obtain ⟨n, hn1, hn2⟩ : ∃ n, lo n ≤ b ∧ b ≤ 1 - lo n := by
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min hb.1 (sub_pos.2 hb.2))
        have h1 : lo n ≤ 1 / ((n : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by linarith)
        exact ⟨n, h1.trans (hn.le.trans (min_le_left _ _)), by
          have := h1.trans (hn.le.trans (min_le_right _ _)); linarith⟩
      obtain ⟨k, hk⟩ : ∃ k : ℕ, same → 1 / ((k : ℝ) + 1) < MoT.Pf.S18_N6.tailGap (A x, B x) (a, b) := by
        by_cases hs : same
        · have h0 : 0 < MoT.Pf.S18_N6.tailGap (A x, B x) (a, b) := dist_pos.2 (hne hs)
          obtain ⟨k, hk⟩ := exists_nat_one_div_lt h0
          exact ⟨k, fun _ => hk⟩
        · exact ⟨0, fun h => absurd h hs⟩
      refine ⟨n, k, fun j => ?_⟩
      have hj : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
      set O : Set ℝ := Ioo (b - 1 / ((j : ℝ) + 1)) (b + 1 / ((j : ℝ) + 1)) ∩
        {q | dist ((A x).run a) ((B x).run q) < 1 / ((j : ℝ) + 1)} ∩
        {q | same → 1 / ((k : ℝ) + 1) < MoT.Pf.S18_N6.tailGap (A x, B x) (a, q)} with hO
      have hOo : IsOpen O := by
        refine (isOpen_Ioo.inter (isOpen_lt (continuous_const.dist (N17_2Window.continuous_run (B x)))
          continuous_const)).inter ?_
        by_cases hs : same
        · simp only [hs, forall_const]
          exact isOpen_lt continuous_const ((MoT.Pf.S18_N6.continuous_tailGap (A x, B x)).comp
            (continuous_const.prodMk continuous_id))
        · simp [hs]
      have hbO : b ∈ O := ⟨⟨⟨by linarith, by linarith⟩, by simpa [hab] using hj⟩, hk⟩
      obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open hOo ⟨b, hbO⟩
      exact ⟨q, by linarith [hq.1.1.1], by linarith [hq.1.1.2], hq.1.2, hq.2⟩
    · choose q hq using h
      have hmem : ∀ j, (q j : ℝ) ∈ Icc (-1 : ℝ) 2 := fun j => by
        have h1 : 1 / ((j : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
        have h2 : 0 ≤ lo n := by positivity
        exact ⟨by linarith [(hq j).1], by linarith [(hq j).2.1]⟩
      obtain ⟨b, -, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hmem
      have h0 : Tendsto (fun m => 1 / ((φ m : ℝ) + 1)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
      have h1 : lo n ≤ b := by
        have := le_of_tendsto_of_tendsto' ((tendsto_const_nhds (x := lo n)).sub h0) hlim fun m => (hq (φ m)).1
        simpa using this
      have h2 : b ≤ 1 - lo n := by
        have := le_of_tendsto_of_tendsto' hlim ((tendsto_const_nhds (x := 1 - lo n)).add h0) fun m => (hq (φ m)).2.1
        simpa using this
      have hlo : 0 < lo n := by positivity
      have hrb : (A x).run a = (B x).run b := by
        have h3 : Tendsto (fun m => dist ((A x).run a) ((B x).run (q (φ m)))) atTop
            (𝓝 (dist ((A x).run a) ((B x).run b))) :=
          (tendsto_const_nhds).dist (((N17_2Window.continuous_run (B x)).tendsto b).comp hlim)
        have h4 := le_of_tendsto_of_tendsto' h3 h0 fun m => (hq (φ m)).2.2.1.le
        exact dist_le_zero.1 h4
      refine ⟨b, ⟨lt_of_lt_of_le hlo h1, by linarith⟩, hrb, fun hs heq => ?_⟩
      have h3 : Tendsto (fun m => MoT.Pf.S18_N6.tailGap (A x, B x) (a, q (φ m))) atTop
          (𝓝 (MoT.Pf.S18_N6.tailGap (A x, B x) (a, b))) :=
        ((MoT.Pf.S18_N6.continuous_tailGap (A x, B x)).tendsto (a, b)).comp (tendsto_const_nhds.prodMk_nhds hlim)
      have h4 := ge_of_tendsto' h3 fun m => ((hq (φ m)).2.2.2 hs).le
      have h5 : MoT.Pf.S18_N6.tailGap (A x, B x) (a, b) = 0 := dist_eq_zero.2 heq
      have h6 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
  rw [key]
  exact (measurableSet_Ioo.preimage measurable_snd).inter (MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun k =>
    MeasurableSet.iInter fun j => MeasurableSet.iUnion fun q => hSm n k j q)

/-- A measurable family of sets of times is null for a measurable family of lengths on a measurable set of parameters. -/
lemma exists_null_set {X : Type*} [MeasurableSpace X] {μ : Measure X} {ν : X → Measure ℝ} (hν : AEMeasurable ν μ)
    {E : Set (X × ℝ)} (hE : MeasurableSet E) (h1 : ∀ x a, (x, a) ∈ E → a < 1) :
    ∃ S : Set X, MeasurableSet S ∧ ∀ᵐ x ∂μ, (∀ b < (1 : ℝ), ν x (Iic b) < ⊤) → (x ∈ S ↔ ν x (Prod.mk x ⁻¹' E) = 0) := by
  set ν' := hν.mk ν with hν'
  have hm : Measurable ν' := hν.measurable_mk
  let I : ℕ → Set ℝ := fun n => Iic (1 - 1 / ((n : ℝ) + 1))
  let D : ℕ → ℕ → Set X := fun n m => {x | ν' x (I n) < ((m : ℝ≥0∞) + 1)}
  have hD : ∀ n m, MeasurableSet (D n m) := fun n m =>
    measurableSet_lt ((Measure.measurable_coe measurableSet_Iic).comp hm) measurable_const
  let κ : ℕ → ℕ → Kernel X ℝ := fun n m =>
    Kernel.piecewise (hD n m) ⟨fun x => (ν' x).restrict (I n), Measure.measurable_of_measurable_coe _ fun s hs => by
      simp_rw [Measure.restrict_apply hs]
      exact (Measure.measurable_coe (hs.inter measurableSet_Iic)).comp hm⟩ 0
  have hκ : ∀ n m, IsFiniteKernel (κ n m) := fun n m => by
    refine ⟨⟨(m : ℝ≥0∞) + 1, ENNReal.add_lt_top.2 ⟨ENNReal.natCast_lt_top m, ENNReal.one_lt_top⟩, fun x => ?_⟩⟩
    rw [Kernel.piecewise_apply]
    split
    · rename_i hx
      change (ν' x).restrict (I n) univ ≤ _
      rw [Measure.restrict_apply_univ]
      exact le_of_lt hx
    · simp
  refine ⟨⋂ n, ⋂ m, {x | κ n m x (Prod.mk x ⁻¹' E) = 0}, ?_, ?_⟩
  · refine MeasurableSet.iInter fun n => MeasurableSet.iInter fun m => ?_
    have := hκ n m
    exact Kernel.measurable_kernel_prodMk_left hE (measurableSet_singleton 0)
  filter_upwards [hν.ae_eq_mk] with x hx hfin
  rw [← hν'] at hx
  have happ : ∀ n m, κ n m x (Prod.mk x ⁻¹' E) = if x ∈ D n m then ν' x (Prod.mk x ⁻¹' E ∩ I n) else 0 := by
    intro n m
    rw [Kernel.piecewise_apply]
    split
    · exact Measure.restrict_apply (measurable_prodMk_left hE)
    · rfl
  simp only [mem_iInter, mem_ofPred_eq, hx]
  constructor
  · intro h
    have h2 : ∀ n, ν' x (Prod.mk x ⁻¹' E ∩ I n) = 0 := fun n => by
      have hlt : ν' x (I n) < ⊤ := by
        rw [← hx]
        refine hfin _ ?_
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      obtain ⟨m, hm'⟩ := ENNReal.exists_nat_gt hlt.ne
      have h3 : x ∈ D n m := hm'.trans_le le_self_add
      have h4 := h n m
      rwa [happ, if_pos h3] at h4
    refine measure_mono_null (t := ⋃ n, Prod.mk x ⁻¹' E ∩ I n) (fun a ha => ?_) (measure_iUnion_null h2)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (h1 x a ha))
    exact mem_iUnion.2 ⟨n, ha, show a ≤ 1 - 1 / ((n : ℝ) + 1) by linarith⟩
  · intro h n m
    rw [happ]
    split
    · exact measure_mono_null inter_subset_left h
    · rfl

lemma walkAngle_colour (i : Side) : WalkAngle (MoT.colourAngle i) := by
  cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma apart_colour {i j : Side} (h : j ≠ i) :
    N29_11Fin.Apart (MoT.colourAngle i) (MoT.colourAngle j) := by
  intro n hn
  have h2 : MoT.colourAngle j - MoT.colourAngle i = π ∨
      MoT.colourAngle j - MoT.colourAngle i = -π := by
    cases i <;> cases j
    · exact absurd rfl h
    · right
      change -π / 2 - π / 2 = -π
      ring
    · left
      change π / 2 - -π / 2 = π
      ring
    · exact absurd rfl h
  have h3 : (2 * n : ℝ) = 1 ∨ (2 * n : ℝ) = -1 := by
    rcases h2 with h2 | h2 <;> rw [h2] at hn
    · left
      exact mul_right_cancel₀ Real.pi_ne_zero (by linear_combination -hn)
    · right
      exact mul_right_cancel₀ Real.pi_ne_zero (by linear_combination -hn)
  rcases h3 with h3 | h3 <;> norm_cast at h3 <;> omega

/-- **The contacts of the walk of a mark with the walk of a point have no length.** -/
theorem null_point (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (hR : GateNullChart γ) (z0 w : ℂ) (i j : Side)
    [IsProbabilityMeasure (coneField γ (4 - γ ^ 2))] [IsProbabilityMeasure (curveLaw γ)] :
    ∀ᵐ p ∂(coneField γ (4 - γ ^ 2)).prod (curveLaw γ),
      wallLen γ p.1 (walk (γ ^ 2) p.2 (p.2.through z0) i)
        (contacts (walk (γ ^ 2) p.2 (p.2.through z0) i) (pwalk γ p.2 w j) (j = i)) = 0 := by
  have hk : flowing (γ ^ 2) := flowing_sq hγ
  set μ := (coneField γ (4 - γ ^ 2)).prod (curveLaw γ) with hμ
  have hC : Coupled γ μ Prod.fst Prod.snd :=
    ⟨inferInstance, ⟨measurable_fst.aemeasurable, measurePreserving_fst.map_eq⟩,
      ⟨measurable_snd.aemeasurable, measurePreserving_snd.map_eq⟩, indepFun_prod measurable_id measurable_id⟩
  have hm0 := MoT.Pf.S18_N6.aemeasurable_walk γ hγ z0 i
  have hm1 := MoT.Pf.S18_N6.aemeasurable_walk γ hγ w j
  set A := hm0.mk _ with hA
  set L := hm1.mk _ with hL
  have hAm : Measurable A := hm0.measurable_mk
  have hLm : Measurable L := hm1.measurable_mk
  have hAL : ∀ᵐ c ∂curveLaw γ, walk (γ ^ 2) c (c.through z0) i = A c ∧ pwalk γ c w j = L c :=
    hm0.ae_eq_mk.and hm1.ae_eq_mk
  -- what is known of the walk of the mark, for the pair
  have hfacts : ∀ᵐ p ∂μ, (walk (γ ^ 2) p.2 (p.2.through z0) i = A p.2 ∧ pwalk γ p.2 w j = L p.2) ∧
      ((A p.2).finish = pole ∧ IsCommonLength γ p.1 (A p.2) (wallLen γ p.1 (A p.2)) ∧
        (∀ a, wallLen γ p.1 (A p.2) {a} = 0) ∧ ∀ b < (1 : ℝ), wallLen γ p.1 (A p.2) (Iic b) < ⊤) ∧
      (∀ (s : Side) (F : SphereMap) (J : Set ℝ) (u : ℝ → ℝ), ShoreChart (A p.2) s F J u →
        MoT.Anc.EdgeRule γ hWin J (chg γ hWin (localCoord F) p.1)) := by
    filter_upwards [MoT.Pf.S18_N4.n18_4 γ hγ μ Prod.fst Prod.snd hC (fun _ => z0) (fun _ => 0),
      MoT.Pf.S18_N4.n18_4_edge γ hγ μ Prod.fst Prod.snd hC (fun _ => z0) (fun _ => 0),
      ae_clock γ hγ μ Prod.fst Prod.snd hC, measurePreserving_snd.quasiMeasurePreserving.ae hAL]
      with p hlen hedge hclock heq
    obtain ⟨hmd, τ, hτ⟩ := hclock
    set η := quantumCurve γ p.1 p.2 with hη
    have ht : η.through z0 ∈ markTimes η (fun _ => z0) ∪ range (fun _ : ℕ => (0 : ℝ)) := Or.inl ⟨0, rfl⟩
    have hw : walk (γ ^ 2) η (η.through z0) i = A p.2 := by
      rw [hτ, walk_through_retime hmd τ z0 i]
      exact heq.1
    have h1 := hlen.1 _ ht i
    have h2 := hedge.1 _ ht i
    unfold MoT.Pf.S18_N4.WalkLength at h1
    unfold MoT.Pf.S18_N4.WalkEdge at h2
    simp only [hw] at h1 h2
    exact ⟨heq, ⟨h1.1.2.1, h1.2.1.1, h1.2.1.2.1, h1.2.1.2.2.2.1⟩, h2⟩
  have hlenm : AEMeasurable (fun p : PlaneField × Contour => wallLen γ p.1 (A p.2)) μ :=
    MoT.Pf.S18_N7m.aemeasurable_wallLen μ hγ measurable_fst (hAm.comp measurable_snd)
      (hfacts.mono fun p h => ⟨h.2.1.1, _, h.2.1.2.1⟩)
  set E : Set ((PlaneField × Contour) × ℝ) := {q | q.2 ∈ contacts (A q.1.2) (L q.1.2) (j = i)} with hE
  have hEm : MeasurableSet E :=
    measurable_contacts (A := fun p : PlaneField × Contour => A p.2) (B := fun p => L p.2) (hAm.comp measurable_snd)
      (hLm.comp measurable_snd) (j = i)
  obtain ⟨S, hSm, hS⟩ := exists_null_set hlenm hEm fun x a ha => ha.1.2
  suffices h : ∀ᵐ p ∂μ, p ∈ S by
    filter_upwards [h, hS, hfacts] with p h1 h2 h3
    rw [h3.1.1, h3.1.2]
    exact (h2 h3.2.1.2.2.2).1 h1
  suffices h : ∀ᵐ c ∂curveLaw γ, ∀ᵐ h' ∂coneField γ (4 - γ ^ 2), (h', c) ∈ S by
    exact (Measure.ae_prod_iff_ae_ae hSm).2
      (ae_ae_swap (μ := coneField γ (4 - γ ^ 2)) (ν := curveLaw γ) (Z := S) hSm.nullMeasurableSet h)
  -- the curve is the curve of a plane field
  have hCm : MeasurableSet {c : Contour | ∀ᵐ h' ∂coneField γ (4 - γ ^ 2), (h', c) ∈ S} :=
    measurable_measure_prodMk_right (μ := coneField γ (4 - γ ^ 2)) hSm.compl (measurableSet_singleton 0)
  have hΦ := MoT.Pf.S17_N17_2b.contour_preserving hk
  have hiter : ∀ᵐ c ∂curveLaw γ, ∀ᵐ h' ∂coneField γ (4 - γ ^ 2),
      (walk (γ ^ 2) c (c.through z0) i = A c ∧ pwalk γ c w j = L c) ∧
      ((A c).finish = pole ∧ IsCommonLength γ h' (A c) (wallLen γ h' (A c)) ∧
        (∀ a, wallLen γ h' (A c) {a} = 0) ∧ ∀ b < (1 : ℝ), wallLen γ h' (A c) (Iic b) < ⊤) ∧
      (∀ (s : Side) (F : SphereMap) (J : Set ℝ) (u : ℝ → ℝ), ShoreChart (A c) s F J u →
        MoT.Anc.EdgeRule γ hWin J (chg γ hWin (localCoord F) h')) ∧
      ((∀ b < (1 : ℝ), wallLen γ h' (A c) (Iic b) < ⊤) →
        ((h', c) ∈ S ↔ wallLen γ h' (A c) (Prod.mk (h', c) ⁻¹' E) = 0)) := by
    have h1 := hfacts.and hS
    have h2 := Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap (μ := curveLaw γ)
      (ν := coneField γ (4 - γ ^ 2))).quasiMeasurePreserving.ae h1)
    exact h2.mono fun c hc => hc.mono fun h' h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩
  change ∀ᵐ c ∂contourLaw (γ ^ 2), ∀ᵐ h' ∂coneField γ (4 - γ ^ 2), (h', c) ∈ S
  rw [← hΦ.map_eq]
  refine (ae_map_iff hΦ.measurable.aemeasurable hCm).2 ?_
  obtain ⟨Fp, hF⟩ := N29_1.exists_planeVersion_of_good (N28_4Fin.good hk) hk.2
  have h27 : IGBlueprint.Lib.N28_4Fin.Frozen27_5 := @IGBlueprint.n27_5
  have h28 : IGBlueprint.Lib.N28_4Fin.Frozen28_2 := @IGBlueprint.n28_2
  have hG := (graph28_3 h27 h28 hk).1
  obtain ⟨S0, -, hS0, -⟩ := exists_ray_sample hk hF (MoT.colourAngle i) z0
  obtain ⟨S1, -, hS1, -⟩ := exists_ray_sample hk hF (MoT.colourAngle j) w
  have hid : HasLawOn (plaw (sd (γ ^ 2))) (fun H : PlaneField => H) (plaw (sd (γ ^ 2))) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hrule : ∀ᵐ h ∂plaw (sd (γ ^ 2)),
      (j = i → ∀ s t, ln Fp (MoT.colourAngle i) z0 h s = ln Fp (MoT.colourAngle j) w h t →
        CR (ln Fp (MoT.colourAngle i) z0 h) (ln Fp (MoT.colourAngle j) w h) s t) ∧
      (¬ j = i → ∀ s t, ln Fp (MoT.colourAngle i) z0 h s = ln Fp (MoT.colourAngle j) w h t →
        ¬ Co (ln Fp (MoT.colourAngle i) z0 h) (ln Fp (MoT.colourAngle j) w h) s t) := by
    by_cases hs : j = i
    · subst hs
      filter_upwards [ae_contact h27 h28 hk hG hF (MoT.colourAngle j) z0 w] with h hc
      exact ⟨fun _ s t he => (hc s t he).1, fun h' => absurd rfl h'⟩
    · filter_upwards [N29_11Fin.ae_nr h27 h28 hk hF (apart_colour hs) z0 w] with h hc
      exact ⟨fun h' => absurd h' hs, fun _ s t he => (hc s t he).out⟩
  filter_upwards [hΦ.quasiMeasurePreserving.ae hiter,
    MoT.Pf.S18_N6.walk_read hk hF z0 i S0 (sample_ray hk hF (h := fun H => H) hid (hS0)),
    MoT.Pf.S18_N6.walk_read hk hF w j S1 (sample_ray hk hF (h := fun H => H) hid (hS1)),
    sample_ray hk hF (h := fun H => H) hid (hS0), sample_ray hk hF (h := fun H => H) hid (hS1),
    ae_ray hk hF (MoT.colourAngle i) z0, ae_ray hk hF (MoT.colourAngle j) w, hrule,
    null_lines hR hk hF (walkAngle_colour i) (walkAngle_colour j) z0 w]
    with h hit r0 r1 s0 s1 n0 n1 hcr hnull
  set c := planeContour (γ ^ 2) (reduceField (period (γ ^ 2)) h) with hc
  set x := ln Fp (MoT.colourAngle i) z0 h with hx
  set y := ln Fp (MoT.colourAngle j) w h with hy
  have e0 : walk (γ ^ 2) c (c.through z0) i = crv x z0 := by
    obtain ⟨m, hm⟩ := s0
    rw [r0, hm, n0.limitPath]
    rfl
  have e1 : pwalk γ c w j = crv y w := by
    obtain ⟨m, hm⟩ := s1
    unfold pwalk
    rw [r1, hm, n1.limitPath]
    rfl
  have hxr : Ridge x z0 := n0.ridge z0
  have hyr : Ridge y w := n1.ridge w
  choose T hT using fun s : Side => exists_readCharts (crv x z0) s
  have charts : ∀ᵐ h' ∂coneField γ (4 - γ ^ 2), ∀ s, ∀ ch ∈ T s,
      MoT.Anc.EdgeRule γ hWin ch.2.1 (chg γ hWin (localCoord ch.1) h') →
      qLenOn γ ch.2.1 (chg γ hWin (localCoord ch.1) h') (ch.2.1 ∩ ch.2.2 ⁻¹' contacts (crv x z0) (crv y w) (j = i)) = 0 :=
    ae_all_iff.2 fun s => (ae_ball_iff (hT s).countable).2 fun ch hch =>
      contacts_chart hxr hyr (j = i) hcr.1 hcr.2 hnull ((hT s).chart ch hch)
  filter_upwards [charts, hit] with h' h1 h2
  obtain ⟨⟨a0, a1⟩, ⟨-, hlen, hat, hfin⟩, hedge, hiff⟩ := h2
  have hEs : Prod.mk (h', c) ⁻¹' E = contacts (crv x z0) (crv y w) (j = i) := by
    rw [← e0, ← e1, a0, a1]
    rfl
  have hAc : A c = crv x z0 := a0.symm.trans e0
  refine (hiff hfin).2 ?_
  rw [hEs]
  refine SideNull.null (γ := γ) (h := h') (A := A c) ?_ hlen hat
  rw [hAc]
  refine ⟨fun _ => contacts (crv x z0) (crv y w) (j = i), ∅, countable_empty,
    fun a ha => Or.inl (Or.inl ha), fun _ => hEs ▸ measurable_prodMk_left hEm, fun s => ⟨T s, hT s, fun ch hch => ?_⟩⟩
  exact h1 s ch hch (hedge s _ _ _ (hAc.symm ▸ (hT s).chart ch hch))

/-- **The property of the time of a mark**, for almost every pair of a cone field and an independent curve. -/
theorem good_point (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (hR : GateNullChart γ) (z0 : ℂ)
    [IsProbabilityMeasure (coneField γ (4 - γ ^ 2))] :
    ∀ᵐ p ∂(coneField γ (4 - γ ^ 2)).prod (curveLaw γ), GoodAt γ p.1 p.2 (p.2.through z0) := by
  have := MoT.Pf.S18_N8.isProb_curve hγ
  set μ := (coneField γ (4 - γ ^ 2)).prod (curveLaw γ) with hμ
  have hC : Coupled γ μ Prod.fst Prod.snd :=
    ⟨inferInstance, ⟨measurable_fst.aemeasurable, measurePreserving_fst.map_eq⟩,
      ⟨measurable_snd.aemeasurable, measurePreserving_snd.map_eq⟩, indepFun_prod measurable_id measurable_id⟩
  have hnull : ∀ᵐ p ∂μ, ∀ m : ℕ, ∀ i j : Side, wallLen γ p.1 (walk (γ ^ 2) p.2 (p.2.through z0) i)
      (contacts (walk (γ ^ 2) p.2 (p.2.through z0) i) (pwalk γ p.2 (dpt m) j) (j = i)) = 0 :=
    ae_all_iff.2 fun m => ae_all_iff.2 fun i => ae_all_iff.2 fun j => null_point γ hγ hR z0 (dpt m) i j
  have hcurve : ∀ᵐ c ∂curveLaw γ, c ∈ MoT.Pf.S17_N17_2.Md ∧ DenseAt γ c (c.through z0) ∧
      (∀ i, Thin (walk (γ ^ 2) c (c.through z0) i)) ∧ (CutAt γ c (c.through z0) ∧ SingleAt c (c.through z0)) ∧
      (∀ m i, Thin (pwalk γ c (dpt m) i)) ∧ MoT.Pf.S18_N5s.Points γ c ∧
      ∀ᵐ w : ℂ, ∀ j : Side, ∀ δ > (0 : ℝ), ∃ m ∈ {m | dpt m ≠ z0},
        ∃ x ∈ (pwalk γ c w j).tailPairs (pwalk γ c (dpt m) j), x.1 < δ := by
    filter_upwards [ae_mem_md hγ, dense_mark γ hγ μ Prod.fst Prod.snd hC z0, thin_mark γ hγ z0, cut_single_mark γ hγ z0,
      ae_all_iff.2 fun m => thin_mark γ hγ (dpt m), MoT.Pf.S18_N5p.points_law γ hγ,
      absorb γ hγ μ Prod.fst Prod.snd hC z0] with c h1 h2 h3 h4 h5 h6 h7
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  filter_upwards [hnull, measurePreserving_snd.quasiMeasurePreserving.ae hcurve] with p hn hc
  obtain ⟨hmd, hdense, hthin, ⟨hcut, hsingle⟩, hthinm, hpts, habs⟩ := hc
  refine ⟨?_, hdense, hthin, hcut, hsingle⟩
  unfold NullAt
  filter_upwards [hpts.1, habs] with w hw ha i j
  refine measure_mono_null (contacts_subset (L := fun m => pwalk γ p.2 (dpt m) j) (S := {m | dpt m ≠ z0}) (hw j)
    (fun m => hthinm m j) (ha j)) ?_
  exact (measure_biUnion_null_iff (to_countable _)).2 fun m _ => hn m i j

/-- The property of the time `0`, the mark at the root. -/
theorem good_zero (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (hR : GateNullChart γ)
    [IsProbabilityMeasure (coneField γ (4 - γ ^ 2))] :
    ∀ᵐ p ∂(coneField γ (4 - γ ^ 2)).prod (curveLaw γ), GoodAt γ p.1 p.2 0 := by
  have := MoT.Pf.S18_N8.isProb_curve hγ
  filter_upwards [good_point γ hγ hR 0, measurePreserving_snd.quasiMeasurePreserving.ae (ae_mem_md hγ)] with p h1 h2
  rwa [through_zero_of_md h2] at h1

end MoT.Pf.S18_N5s
