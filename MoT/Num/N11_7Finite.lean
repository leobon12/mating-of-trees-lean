import MoT.Num.N11_7Stopped
/-! # Statement 11.7: convergence of the chord stopped at a finite time -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint InteractingSLE
open InteractingSLE.Ito InteractingSLE.Girsanov
open InteractingSLE.Bessel (IsBesselPath besselProc besselPath)
open scoped NNReal ENNReal Real BoundedContinuousFunction
namespace MoT.Num.N11_7

attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable

namespace Stop

theorem dist_integral_le_of_bad {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) {A C ε : ℝ} {S : Set α} (h : ∀ᵐ x ∂μ, x ∉ S → |f x - g x| ≤ A)
    (hC : ∀ x, |f x - g x| ≤ C) (hA : 0 ≤ A) (hC0 : 0 ≤ C) (hS : μ.real S ≤ ε) :
    dist (∫ x, f x ∂μ) (∫ x, g x ∂μ) ≤ A + C * ε := by
  set U := toMeasurable μ S with hU
  have hUm : MeasurableSet U := measurableSet_toMeasurable _ _
  have hUr : μ.real U ≤ ε := by rw [measureReal_def, hU, measure_toMeasurable]; exact hS
  have i3 : Integrable (U.indicator fun _ => C) μ := (integrable_const C).indicator hUm
  have hpt : ∀ᵐ x ∂μ, ‖f x - g x‖ ≤ A + U.indicator (fun _ => C) x := by
    filter_upwards [h] with x hx
    rw [Real.norm_eq_abs]
    by_cases hxU : x ∈ U
    · rw [indicator_of_mem hxU]; linarith [hC x]
    · rw [indicator_of_notMem hxU, add_zero]
      exact hx fun hxS => hxU (subset_toMeasurable _ _ hxS)
  have hint : Integrable (fun x => A + U.indicator (fun _ => C) x) μ := (integrable_const A).add i3
  rw [dist_eq_norm, ← integral_sub hf hg]
  refine (norm_integral_le_of_norm_le hint hpt).trans ?_
  rw [integral_add (integrable_const _) i3, integral_const, probReal_univ, one_smul, integral_indicator_const _ hUm,
    smul_eq_mul, mul_comm (μ.real U)]
  gcongr

/-- Convergence in law may be tested on bounded Lipschitz functions. -/
theorem tendsto_integral_of_lipschitz {α E ι : Type*} [MeasurableSpace α] [PseudoMetricSpace E] [MeasurableSpace E]
    [BorelSpace E] {l : Filter ι} [l.IsCountablyGenerated] {μ : ι → Measure α} {ν : Measure α} [IsProbabilityMeasure ν]
    (hμ : ∀ᶠ i in l, IsProbabilityMeasure (μ i)) {X : α → E} (hXμ : ∀ᶠ i in l, AEMeasurable X (μ i))
    (hXν : AEMeasurable X ν)
    (h : ∀ (G : E → ℝ) (C : ℝ), (∀ x y, dist (G x) (G y) ≤ C) → ∀ L : ℝ≥0, LipschitzWith L G →
      Tendsto (fun i => ∫ a, G (X a) ∂μ i) l (𝓝 (∫ a, G (X a) ∂ν))) (F : E →ᵇ ℝ) :
    Tendsto (fun i => ∫ a, F (X a) ∂μ i) l (𝓝 (∫ a, F (X a) ∂ν)) := by
  classical
  have : IsProbabilityMeasure (ν.map X) := (Measure.isProbabilityMeasure_map_iff hXν).2 inferInstance
  let P : ι → ProbabilityMeasure E := fun i =>
    if h : IsProbabilityMeasure (μ i) ∧ AEMeasurable X (μ i) then
      ⟨(μ i).map X, (Measure.isProbabilityMeasure_map_iff h.2).2 h.1⟩
    else ⟨ν.map X, this⟩
  let Q : ProbabilityMeasure E := ⟨ν.map X, this⟩
  have hP : ∀ᶠ i in l, (P i : Measure E) = (μ i).map X := by
    filter_upwards [hμ, hXμ] with i h1 h2
    have h : IsProbabilityMeasure (μ i) ∧ AEMeasurable X (μ i) := ⟨h1, h2⟩
    have e : P i = ⟨(μ i).map X, (Measure.isProbabilityMeasure_map_iff h2).2 h1⟩ := dite_eq_left h
    exact congrArg Subtype.val e
  have hmain : Tendsto P l (𝓝 Q) := by
    refine tendsto_iff_forall_lipschitz_integral_tendsto.2 fun G hb hlip => ?_
    obtain ⟨C, hC⟩ := hb
    obtain ⟨L, hL⟩ := hlip
    have hGm : Measurable G := hL.continuous.measurable
    have hmap : ∀ m : Measure α, AEMeasurable X m → ∫ x, G x ∂m.map X = ∫ a, G (X a) ∂m := fun m hm =>
      integral_map hm hGm.aestronglyMeasurable
    change Tendsto (fun i => ∫ x, G x ∂(P i : Measure E)) l (𝓝 (∫ x, G x ∂ν.map X))
    rw [hmap ν hXν]
    refine (h G C hC L hL).congr' ?_
    filter_upwards [hP, hXμ] with i h1 h2
    rw [h1, hmap _ h2]
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hmain F
  have h' : Tendsto (fun i => ∫ x, F x ∂(P i : Measure E)) l (𝓝 (∫ x, F x ∂ν.map X)) := h
  rw [integral_map hXν F.continuous.aestronglyMeasurable] at h'
  refine h'.congr' ?_
  filter_upwards [hP, hXμ] with i h1 h2
  rw [h1, integral_map h2 F.continuous.aestronglyMeasurable]

set_option maxHeartbeats 1000000 in
theorem tendsto_stopped_lip {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) (T : ℕ) (G : C(ℝ≥0∞, Sph) → ℝ) (C : ℝ)
    (hC : ∀ x y, dist (G x) (G y) ≤ C) (L : ℝ≥0) (hL : LipschitzWith L G) :
    Tendsto (fun ρ => ∫ a, G (stopAt T (chord a)) ∂stageLaw (γ ^ 2) (.adjacent ρ 0)) (𝓝[>] (γ ^ 2 / 2 - 2))
      (𝓝 (∫ a, G (stopAt T (chord a)) ∂stageLaw (γ ^ 2) (.adjacent (γ ^ 2 / 2 - 2) 0))) := by
  have hγ0 := hγ.1
  have hγ2 : 0 < γ ^ 2 := pow_pos hγ0 2
  have hk : ordinary (γ ^ 2) := ⟨hγ2, by nlinarith [hγ.1, hγ.2]⟩
  set ρc : ℝ := γ ^ 2 / 2 - 2 with hρc
  have hρc0 : ρc < 0 := by rw [hρc]; nlinarith [hγ.1, hγ.2]
  have hcc : (ρc + 2) / γ ^ 2 = 1 / 2 := by
    rw [hρc]; field_simp <;> ring
  have hcpos : ∀ ρ, ρc ≤ ρ → 0 < (ρ + 2) / γ ^ 2 := fun ρ h => div_pos (by rw [hρc] at h; linarith) hγ2
  set A : ℝ → ℝ := fun ρ => ∫ a, G (stopAt T (chord a)) ∂stageLaw (γ ^ 2) (.adjacent ρ 0) with hA
  change Tendsto A (𝓝[>] ρc) (𝓝 (A ρc))
  obtain ⟨Ω0, _, P0, X0, 𝓕0, B0, hc0, hP0, hB0, hnull0, -, hgood0⟩ := exists_run (ρ := ρc) hγ le_rfl
  set x0 : Ω0 → Pth := path B0 hc0 with hx0
  have hB0m : ∀ t, Measurable (B0 t) := fun t => (hB0.2.1 t).mono (𝓕0.le t) le_rfl
  have hx0m : Measurable x0 := measurable_path hc0 hB0m
  set N : ℝ≥0 := T + 1 with hN
  have hTN : (T : ℝ≥0) ≤ N := le_add_of_nonneg_right zero_le_one
  set d : ℕ → ℝ≥0 := TopologicalSpace.denseSeq ℝ≥0 with hd
  have hdd : DenseRange d := TopologicalSpace.denseRange_denseSeq ℝ≥0
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  have hC0 : 0 ≤ C := dist_nonneg.trans (hC (ContinuousMap.const _ pole) (ContinuousMap.const _ pole))
  set δ0 : ℝ := η / (8 * (L + 1)) with hδ0d
  have hδ0 : 0 < δ0 := by positivity
  obtain ⟨r0, hr0, hclose⟩ := cur_close hδ0
  set K : ℝ := 48 * γ + 96 / γ * (1 + 2 / γ ^ 2 + 4) + 16 with hK
  have hK0 : 0 < K := by positivity
  set s : ℝ := r0 / K with hs
  have hs0 : 0 < s := div_pos hr0 hK0
  have hKs : K * s ≤ r0 := by rw [hs, mul_div_cancel₀ _ hK0.ne']
  set ε1 : ℝ := η / (16 * (C + 1)) with hε1d
  have hε1 : 0 < ε1 := by positivity
  obtain ⟨τ, hτ, hbm⟩ := bm_small hs0 hε1
  set a : ℝ≥0 := (min (min τ (s ^ 2)) (1 / 2)).toNNReal with had
  have hamin : 0 < min (min τ (s ^ 2)) (1 / 2) := lt_min (lt_min hτ (pow_pos hs0 2)) one_half_pos
  have haco : (a : ℝ) = min (min τ (s ^ 2)) (1 / 2) := Real.coe_toNNReal _ hamin.le
  have ha : 0 < a := Real.toNNReal_pos.2 hamin
  have haτ : (a : ℝ) ≤ τ := by rw [haco]; exact (min_le_left _ _).trans (min_le_left _ _)
  have haN : a < N := by
    have h1 : a < 1 := by
      rw [← NNReal.coe_lt_coe, haco, NNReal.coe_one]
      exact lt_of_le_of_lt (min_le_right _ _) one_half_lt_one
    exact h1.trans_le (le_add_of_nonneg_left zero_le)
  have hsa : √(a : ℝ) ≤ s := by
    have h : (a : ℝ) ≤ s ^ 2 := by rw [haco]; exact (min_le_left _ _).trans (min_le_right _ _)
    have h1 := Real.sqrt_le_sqrt h
    rwa [Real.sqrt_sq hs0.le] at h1
  -- the level below which the critical Bessel path rarely comes
  obtain ⟨δ, hδ, hlowsmall⟩ : ∃ δ : ℝ, 0 < δ ∧ P0.real (x0 ⁻¹' Low (1 / 2) δ a N d) ≤ ε1 := by
    set S : ℕ → Set Ω0 := fun k => x0 ⁻¹' Low (1 / 2) (1 / ((k : ℝ) + 1)) a N d with hS
    have hSm : ∀ k, MeasurableSet (S k) := fun k => (measurableSet_Low one_half_pos _ a N d).preimage hx0m
    have hanti : Antitone S := fun i j hij => by
      refine preimage_mono (iUnion_mono fun n => iUnion_mono fun _ => fun x hx => ?_)
      exact lt_of_lt_of_le (show zt (1 / 2) x (d n) < 1 / ((j : ℝ) + 1) from hx)
        (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1))
    have hnull : P0 (⋂ k, S k) = 0 := by
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [hgood0] with ω hω
      obtain ⟨-, -, -, -, hAl, hZ, -⟩ := hω
      rw [hcc] at hZ
      set z := zt (1 / 2) (x0 ω) with hz
      have hzc : Continuous z := hZ.1
      obtain ⟨u, hu, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 haN.le) hzc.continuousOn
      have hzu : 0 < z u := bessel_pos le_rfl (hc0 ω) hZ hAl (ha.trans_le hu.1)
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hzu
      refine fun h => ?_
      have h1 : x0 ω ∈ Low (1 / 2) (1 / ((k : ℝ) + 1)) a N d := mem_iInter.1 h k
      obtain ⟨n, h2⟩ := mem_iUnion.1 h1
      obtain ⟨hdn, h3⟩ := mem_iUnion.1 h2
      have h4 : z u ≤ z (d n) := hmin ⟨hdn.1.le, hdn.2.le⟩
      exact (lt_irrefl _) (((show z (d n) < 1 / ((k : ℝ) + 1) from h3).trans hk).trans_le h4)
    have ht := tendsto_measure_iInter_atTop (μ := P0) (fun k => (hSm k).nullMeasurableSet) hanti
      ⟨0, measure_ne_top _ _⟩
    rw [hnull] at ht
    obtain ⟨k, hk⟩ := (ht.eventually_le_const (ENNReal.ofReal_pos.2 hε1)).exists
    exact ⟨1 / ((k : ℝ) + 1), by positivity, ENNReal.toReal_le_of_le_ofReal hε1.le hk⟩
  set Y : ℝ → Pth → Pth := fun ρ x =>
    if h : 0 < (ρ + 2) / γ ^ 2 then Yd h hδ (ρ / γ ^ 2) a N x else x with hY
  have hYd : ∀ ρ (h : 0 < (ρ + 2) / γ ^ 2), Y ρ = Yd h hδ (ρ / γ ^ 2) a N := fun ρ h => by
    funext x; simp only [hY, dite_eq_left h]
  set h0 : Pth → ℝ := fun x => G (cur T (scale γ x)) with hh0
  have hh0m : Measurable h0 := hL.continuous.measurable.comp ((measurable_cur T).comp (measurable_scale γ))
  set M : ℝ := ‖G (ContinuousMap.const _ pole)‖ + C with hM
  have hGb : ∀ f, ‖G f‖ ≤ M := fun f => by
    have h1 := hC f (ContinuousMap.const _ pole)
    rw [dist_eq_norm] at h1
    have h2 := norm_le_insert' (G f) (G (ContinuousMap.const _ pole))
    linarith
  set I : ℝ → ℝ := fun ρ => ∫ ω, h0 (Y ρ (x0 ω)) ∂P0 with hI
  -- a run is close to the drifted motion
  have hAI : ∀ ρ ∈ Icc ρc 0, dist (A ρ) (I ρ) ≤ η / 4 := fun ρ hρ => by
    have hρ2 : -2 < ρ := by have := hρ.1; rw [hρc] at this; linarith
    have hc1 := hcpos ρ hρ.1
    obtain ⟨Ω, _, P, X, 𝓕, B, hc, hP, hB, hnull, hlaw, hgood⟩ := exists_run (ρ := ρ) hγ hρ.1
    have hBm : ∀ t, Measurable (B t) := fun t => (hB.2.1 t).mono (𝓕.le t) le_rfl
    have hstage := stage_facts hk hρ2 (by norm_num : (-2 : ℝ) < 0)
    have hch : @AEMeasurable _ _ (borel C(ℝ≥0∞, Sph)) _ chord (stageLaw (γ ^ 2) (.adjacent ρ 0)) :=
      aemeasurable_chord (hstage.2.mono fun a ha => ha.2)
    have hGc : AEMeasurable (fun a => G (stopAt T (chord a))) (stageLaw (γ ^ 2) (.adjacent ρ 0)) :=
      hL.continuous.measurable.comp_aemeasurable ((continuous_stopAt T).measurable.comp_aemeasurable hch)
    have eA : A ρ = ∫ ω, G (stopAt T (chord (X ω))) ∂P := by
      simp only [hA]
      rw [← hlaw.2, integral_map hlaw.1]
      rw [hlaw.2]
      exact hGc.aestronglyMeasurable
    have hGX : AEMeasurable (fun ω => G (stopAt T (chord (X ω)))) P := by
      have h1 : AEMeasurable (fun a => G (stopAt T (chord a))) (P.map X) := by rwa [hlaw.2]
      exact h1.comp_aemeasurable hlaw.1
    have hYm : Measurable fun x => h0 (Yd hc1 hδ (ρ / γ ^ 2) a N x) := hh0m.comp (measurable_Yd hc1 hδ _ a N)
    have eI : I ρ = ∫ ω, h0 (Yd hc1 hδ (ρ / γ ^ 2) a N (path B hc ω)) ∂P := by
      simp only [hI, hYd ρ hc1]
      exact integral_path_eq (P := P0) (P' := P) hB0.1.toIsPreBrownianReal hB.1.toIsPreBrownianReal hB0m hBm hc0 hc hYm
    rw [eA, eI]
    set E1 : Set Ω := {ω | ∃ t : ℝ≥0, (t : ℝ) ≤ τ ∧ s < |B t ω|} with hE1
    set E2 : Set Ω := path B hc ⁻¹' Low (1 / 2) δ a N d with hE2
    have hE1r : P.real E1 ≤ ε1 := hbm Ω P B hB.1.toIsPreBrownianReal hBm hc
    have hE2r : P.real E2 ≤ ε1 := by
      have hm := measurableSet_Low (c := 1 / 2) one_half_pos δ a N d
      have e : P E2 = P0 (x0 ⁻¹' Low (1 / 2) δ a N d) := by
        rw [hE2, hx0, ← Measure.map_apply (measurable_path hc hBm) hm, ← Measure.map_apply (measurable_path hc0 hB0m) hm,
          map_path_eq (P := P) (P' := P0) hB.1.toIsPreBrownianReal hB0.1.toIsPreBrownianReal hBm hB0m hc hc0]
      rw [measureReal_def, e]
      exact hlowsmall
    have hEr : P.real (E1 ∪ E2) ≤ 2 * ε1 := by
      refine (measureReal_union_le _ _).trans ?_
      linarith
    have htr := ae_trace_Yd hB hc hnull hc1 hδ (ρ / γ ^ 2) a N hγ0
    have hZc := InteractingSLE.Bessel.ae_isBesselPath hB.1.toIsPreBrownianReal hc hBm (one_half_pos (α := ℝ))
      (le_refl (0 : ℝ))
    have hclose' : ∀ᵐ ω ∂P, ω ∉ E1 ∪ E2 →
        |G (stopAt T (chord (X ω))) - h0 (Yd hc1 hδ (ρ / γ ^ 2) a N (path B hc ω))| ≤ L * δ0 := by
      filter_upwards [hgood, htr, hZc] with ω hg ht hz hbad
      have hm : ∀ r ≤ a, |B r ω| ≤ s := fun r hr => not_lt.1 fun hlt =>
        hbad (Or.inl ⟨r, (NNReal.coe_le_coe.2 hr).trans haτ, hlt⟩)
      have hz' : IsBesselPath (1 / 2) 0 (fun t => B t ω) (zt (1 / 2) (path B hc ω)) := hz
      have hlow := le_of_notMem_Low hdd hz'.1 haN fun h => hbad (Or.inr h)
      have hd := dist_le_of_good hγ hρ hg ha haN hTN hδ hm hsa (le_refl s) hKs hclose hc1 hz' hlow ht
      rw [← Real.dist_eq]
      exact (hL.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hd L.2)
    have i1 : Integrable (fun ω => G (stopAt T (chord (X ω)))) P :=
      (integrable_const M).mono' hGX.aestronglyMeasurable (Eventually.of_forall fun ω => hGb _)
    have i2 : Integrable (fun ω => h0 (Yd hc1 hδ (ρ / γ ^ 2) a N (path B hc ω))) P :=
      (integrable_const M).mono' (hYm.comp (measurable_path hc hBm)).aestronglyMeasurable
        (Eventually.of_forall fun ω => hGb _)
    refine (dist_integral_le_of_bad i1 i2 hclose' (C := C) (fun ω => ?_) (mul_nonneg L.2 hδ0.le) hC0 hEr).trans ?_
    · rw [← Real.dist_eq]; exact hC _ _
    have h1 : (L : ℝ) * δ0 ≤ η / 8 := by
      rw [hδ0d, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [L.2]
    have h2 : C * (2 * ε1) ≤ η / 8 := by
      have e : C * (2 * ε1) = η * C / (8 * (C + 1)) := by rw [hε1d]; field_simp <;> ring
      rw [e, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  -- the drifted motion depends continuously on the weight
  have hIc : Tendsto I (𝓝[>] ρc) (𝓝 (I ρc)) := by
    refine tendsto_of_seq_tendsto fun u hu => ?_
    obtain ⟨n0, hn0⟩ := eventually_atTop.1 (hu.eventually (Ioo_mem_nhdsGT hρc0))
    refine (tendsto_add_atTop_iff_nat n0).1 ?_
    set v : ℕ → ℝ := fun n => u (n + n0) with hv
    have hvm : ∀ n, v n ∈ Ioo ρc 0 := fun n => hn0 _ (Nat.le_add_left _ _)
    have hvt : Tendsto v atTop (𝓝 ρc) :=
      (tendsto_nhds_of_tendsto_nhdsWithin hu).comp (tendsto_add_atTop_nat n0)
    show Tendsto (fun n => I (v n)) atTop (𝓝 (I ρc))
    have hcc0 := hcpos ρc le_rfl
    have hcs : ∀ n, 0 < (v n + 2) / γ ^ 2 := fun n => hcpos _ (hvm n).1.le
    set Yn : ℕ → Ω0 → Pth := fun n ω => Yd (hcs n) hδ (v n / γ ^ 2) a N (x0 ω) with hYn
    set Yc : Ω0 → Pth := fun ω => Yd hcc0 hδ (ρc / γ ^ 2) a N (x0 ω) with hYc
    have eIn : ∀ n, I (v n) = ∫ ω, h0 (Yn n ω) ∂P0 := fun n => by simp only [hI, hYd _ (hcs n), hYn]
    have eIc : I ρc = ∫ ω, h0 (Yc ω) ∂P0 := by simp only [hI, hYd _ hcc0, hYc]
    have hYnm : ∀ n, Measurable (Yn n) := fun n => (measurable_Yd (hcs n) hδ _ a N).comp hx0m
    have hYcm : Measurable Yc := (measurable_Yd hcc0 hδ _ a N).comp hx0m
    have hlim : ∀ᵐ ω ∂P0, Tendsto (fun n => Yn n ω) atTop (𝓝 (Yc ω)) := by
      have hZn : ∀ᵐ ω ∂P0, ∀ n, IsBesselPath ((v n + 2) / γ ^ 2) 0 (fun t => B0 t ω)
          (zt ((v n + 2) / γ ^ 2) (x0 ω)) := ae_all_iff.2 fun n =>
        InteractingSLE.Bessel.ae_isBesselPath hB0.1.toIsPreBrownianReal hc0 hB0m (hcs n) (le_refl (0 : ℝ))
      filter_upwards [hgood0, hZn] with ω hg hz
      obtain ⟨-, -, -, -, -, hZ, -⟩ := hg
      refine tendsto_Yd (L := 2 / γ ^ 2) hcc0 hδ a N hcs (fun n => ?_) ?_ ?_ (fun n => ?_) hZ hz
      · exact div_le_div_of_nonneg_right (by linarith [(hvm n).1]) hγ2.le
      · exact (hvt.add_const 2).div_const _
      · exact hvt.div_const _
      · rw [abs_div, abs_of_pos hγ2]
        refine div_le_div_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) hγ2.le
        · have := (hvm n).1; rw [hρc] at this; linarith only [this, hγ2]
        · linarith only [(hvm n).2]
    refine Metric.tendsto_nhds.2 fun η' hη' => ?_
    set Eb : ℝ := Real.exp ((2 / γ ^ 2 / δ) ^ 2 * N) with hEb
    have hEb0 : 0 < Eb := Real.exp_pos _
    set κ : ℝ := η' / (3 * Eb) with hκd
    have hκ : 0 < κ := by positivity
    set ν : Measure Pth := P0.map x0 with hν
    have hh0p : MemLp h0 (ENNReal.ofReal 2) ν :=
      MemLp.of_bound hh0m.aestronglyMeasurable M (Eventually.of_forall fun x => hGb _)
    obtain ⟨g, hg, -⟩ := hh0p.exists_boundedContinuous_integral_rpow_sub_le two_pos
      (show 0 < κ * η' / 6 by positivity)
    set hf : Pth → ℝ := fun x => |h0 x - g x| with hhf
    have hgm : Measurable g := g.continuous.measurable
    have hfm : Measurable hf := (hh0m.sub hgm).norm
    have hfb : ∀ x, hf x ≤ M + ‖g‖ := fun x =>
      (abs_sub _ _).trans (add_le_add (hGb _) (g.norm_coe_le_norm x))
    have hf2 : ∫ ω, hf (x0 ω) ^ 2 ∂P0 ≤ κ * η' / 6 := by
      have e : ∫ ω, hf (x0 ω) ^ 2 ∂P0 = ∫ x, ‖h0 x - g x‖ ^ (2 : ℝ) ∂ν := by
        rw [hν, integral_map hx0m.aemeasurable]
        · simp only [hhf, Real.rpow_two, Real.norm_eq_abs]
        · exact ((hh0m.sub hgm).norm.pow_const (2 : ℝ)).aestronglyMeasurable
      rw [e]; exact hg
    -- the error of replacing `h0` by `g`
    have herr : ∀ (c : ℝ) (hc : 0 < c) (lam : ℝ), |lam| ≤ 2 / γ ^ 2 →
        dist (∫ ω, h0 (Yd hc hδ lam a N (x0 ω)) ∂P0) (∫ ω, g (Yd hc hδ lam a N (x0 ω)) ∂P0) ≤ η' / 4 := by
      intro c hc lam hlam
      have hm : Measurable fun ω => Yd hc hδ lam a N (x0 ω) := (measurable_Yd hc hδ _ a N).comp hx0m
      have i1 : Integrable (fun ω => h0 (Yd hc hδ lam a N (x0 ω))) P0 :=
        (integrable_const M).mono' (hh0m.comp hm).aestronglyMeasurable (Eventually.of_forall fun ω => hGb _)
      have i2 : Integrable (fun ω => g (Yd hc hδ lam a N (x0 ω))) P0 :=
        (integrable_const ‖g‖).mono' (hgm.comp hm).aestronglyMeasurable
          (Eventually.of_forall fun ω => g.norm_coe_le_norm _)
      rw [dist_eq_norm, ← integral_sub i1 i2]
      refine (norm_integral_le_integral_norm _).trans ?_
      have h1 := integral_Yd_le hB0 hc0 hnull0 hc hδ lam a N hfm (fun x => abs_nonneg _) hfb hκ
      refine le_trans (le_of_eq rfl) (h1.trans ?_)
      have h2 : Real.exp ((lam / δ) ^ 2 * N) ≤ Eb := by
        refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ N.coe_nonneg)
        refine sq_le_sq.2 ?_
        rw [abs_div, abs_of_pos hδ, abs_of_pos (show (0 : ℝ) < 2 / γ ^ 2 / δ by positivity)]
        exact div_le_div_of_nonneg_right hlam hδ.le
      have h3 : (∫ ω, hf (x0 ω) ^ 2 ∂P0) / (2 * κ) ≤ η' / 12 := by
        rw [div_le_iff₀ (by positivity)]
        refine hf2.trans (le_of_eq ?_)
        ring
      have h4 : κ * Real.exp ((lam / δ) ^ 2 * N) / 2 ≤ η' / 6 := by
        have h5 : κ * Eb = η' / 3 := by rw [hκd]; field_simp <;> ring
        have := mul_le_mul_of_nonneg_left h2 hκ.le
        linarith
      change (∫ ω, hf (x0 ω) ^ 2 ∂P0) / (2 * κ) + κ * Real.exp ((lam / δ) ^ 2 * N) / 2 ≤ η' / 4
      linarith
    have hgl : Tendsto (fun n => ∫ ω, g (Yn n ω) ∂P0) atTop (𝓝 (∫ ω, g (Yc ω) ∂P0)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => ‖g‖)
        (fun n => (hgm.comp (hYnm n)).aestronglyMeasurable) (integrable_const _)
        (fun n => Eventually.of_forall fun ω => g.norm_coe_le_norm _) ?_
      filter_upwards [hlim] with ω h
      exact (g.continuous.tendsto _).comp h
    have hlam : ∀ ρ, ρc ≤ ρ → ρ ≤ 0 → |ρ / γ ^ 2| ≤ 2 / γ ^ 2 := fun ρ h1 h2 => by
      rw [abs_div, abs_of_pos hγ2]
      refine div_le_div_of_nonneg_right (abs_le.2 ⟨?_, by linarith⟩) hγ2.le
      rw [hρc] at h1; nlinarith
    filter_upwards [Metric.tendsto_nhds.1 hgl (η' / 4) (by positivity)] with n hn
    have e1 := herr _ (hcs n) _ (hlam _ (hvm n).1.le (hvm n).2.le)
    have e2 := herr _ hcc0 _ (hlam ρc le_rfl hρc0.le)
    rw [dist_comm] at e2
    have t := dist_triangle4 (∫ ω, h0 (Yn n ω) ∂P0) (∫ ω, g (Yn n ω) ∂P0) (∫ ω, g (Yc ω) ∂P0) (∫ ω, h0 (Yc ω) ∂P0)
    rw [eIn n, eIc]
    change dist (∫ ω, h0 (Yn n ω) ∂P0) (∫ ω, g (Yn n ω) ∂P0) ≤ η' / 4 at e1
    change dist (∫ ω, g (Yc ω) ∂P0) (∫ ω, h0 (Yc ω) ∂P0) ≤ η' / 4 at e2
    linarith
  filter_upwards [Ioo_mem_nhdsGT hρc0, Metric.tendsto_nhds.1 hIc (η / 4) (by positivity)] with ρ hρ hρI
  have h1 := hAI ρ ⟨hρ.1.le, hρ.2.le⟩
  have h2 := hAI ρc ⟨le_rfl, hρc0.le⟩
  rw [dist_comm] at h2
  have t := dist_triangle4 (A ρ) (I ρ) (I ρc) (A ρc)
  linarith

end Stop

/-- The chord stopped at any finite time converges in law as the weight decreases to the critical one. -/
theorem tendsto_stopped {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) (T : ℕ) (F : C(ℝ≥0∞, Sph) →ᵇ ℝ) :
    Tendsto (fun ρ => ∫ a, F (stopAt T (chord a)) ∂stageLaw (γ ^ 2) (.adjacent ρ 0)) (𝓝[>] (γ ^ 2 / 2 - 2))
      (𝓝 (∫ a, F (stopAt T (chord a)) ∂stageLaw (γ ^ 2) (.adjacent (γ ^ 2 / 2 - 2) 0))) := by
  have hγ2 : 0 < γ ^ 2 := pow_pos hγ.1 2
  have hk : ordinary (γ ^ 2) := ⟨hγ2, by nlinarith [hγ.1, hγ.2]⟩
  have h0 : (-2 : ℝ) < 0 := by norm_num
  have hρ : ∀ ρ, γ ^ 2 / 2 - 2 ≤ ρ → -2 < ρ := fun ρ h => by linarith
  have hprob : ∀ ρ, γ ^ 2 / 2 - 2 ≤ ρ → IsProbabilityMeasure (stageLaw (γ ^ 2) (.adjacent ρ 0)) := fun ρ h =>
    Lib.StageLaw.isProbabilityMeasure_stageLaw hk.1 (Lib.N7_1.legal_adj (hρ ρ h) h0).1
  have hmeas : ∀ ρ, γ ^ 2 / 2 - 2 ≤ ρ → @AEMeasurable _ _ (borel C(ℝ≥0∞, Sph)) _ (fun a => stopAt T (chord a))
      (stageLaw (γ ^ 2) (.adjacent ρ 0)) := fun ρ h =>
    (continuous_stopAt T).measurable.comp_aemeasurable
      (aemeasurable_chord ((stage_facts hk (hρ ρ h) h0).2.mono fun a ha => ha.2))
  have := hprob _ le_rfl
  refine Stop.tendsto_integral_of_lipschitz (X := fun a => stopAt T (chord a)) ?_ ?_ (hmeas _ le_rfl)
    (fun G C hC L hL => Stop.tendsto_stopped_lip hγ T G C hC L hL) F
  · filter_upwards [self_mem_nhdsWithin] with ρ h
    exact hprob ρ (le_of_lt h)
  · filter_upwards [self_mem_nhdsWithin] with ρ h
    exact hmeas ρ (le_of_lt h)

end MoT.Num.N11_7
