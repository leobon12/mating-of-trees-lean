import MoT.Pf.S02_C8bb
import MoT.Pf.S02_C8ba

/-!
2.C8b, third file: the mean over the gaps as an integral against the gap measure, the gap of one grid point under `P`, the
Markov property (a), and the age law (b).
-/

open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE MoT.Lev MoT.Sec2C8b MoT.Pf.S02_C8ba
  MoT.Pf.S02_C8bb
open scoped NNReal ENNReal Real

namespace MoT.Pf.S02_C8bc

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
  {σ ρ β : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ} {ℓ : ℝ≥0 → Ω → ℝ≥0} {n : Measure (C(ℝ≥0, ℂ) × ℝ≥0)}

/-! ## The mean over the gaps -/

lemma measurableSet_long (u : ℝ≥0) : MeasurableSet {q : C(ℝ≥0, ℂ) × ℝ≥0 | u < q.2} :=
  measurableSet_lt measurable_const measurable_snd

/-- The mean over the gaps with label at most one and longer than `u` is the gap measure. -/
lemma mean_lintegral (h : IsGapMeasure 𝓕 σ ρ Z β ℓ n P) {u : ℝ≥0} (hu : 0 < u) {f : C(ℝ≥0, ℂ) × ℝ≥0 → ℝ≥0∞}
    (hf : Measurable f) :
    AEMeasurable (fun ω => ∫⁻ x in Iic 1 ×ˢ {q | u < q.2}, f x.2 ∂gaps σ ρ Z ℓ ω) P ∧
      ∫⁻ ω, ∫⁻ x in Iic 1 ×ˢ {q | u < q.2}, f x.2 ∂gaps σ ρ Z ℓ ω ∂P = ∫⁻ q in {q | u < q.2}, f q ∂n := by
  set S : Set (ℝ≥0 × (C(ℝ≥0, ℂ) × ℝ≥0)) := Iic 1 ×ˢ {q | u < q.2} with hS
  have hfs : ∀ g : C(ℝ≥0, ℂ) × ℝ≥0 → ℝ≥0∞, Measurable g → Measurable fun x : ℝ≥0 × (C(ℝ≥0, ℂ) × ℝ≥0) => g x.2 :=
    fun g hg => hg.comp measurable_snd
  refine Measurable.ennreal_induction (motive := fun f => AEMeasurable (fun ω => ∫⁻ x in S, f x.2 ∂gaps σ ρ Z ℓ ω) P ∧
    ∫⁻ ω, ∫⁻ x in S, f x.2 ∂gaps σ ρ Z ℓ ω ∂P = ∫⁻ q in {q | u < q.2}, f q ∂n) ?_ ?_ ?_ hf
  · intro c s hs
    have hA : MeasurableSet (s ∩ {q : C(ℝ≥0, ℂ) × ℝ≥0 | u < q.2}) := hs.inter (measurableSet_long u)
    have hfin : n (s ∩ {q | u < q.2}) ≠ ⊤ := ne_top_of_le_ne_top (finite_long h hu) (measure_mono inter_subset_right)
    have e : ∀ ω, ∫⁻ x in S, s.indicator (fun _ => c) x.2 ∂gaps σ ρ Z ℓ ω =
        c * gaps σ ρ Z ℓ ω (Iic 1 ×ˢ (s ∩ {q | u < q.2})) := by
      intro ω
      have e1 : (fun x : ℝ≥0 × (C(ℝ≥0, ℂ) × ℝ≥0) => s.indicator (fun _ => c) x.2) =
          (Prod.snd ⁻¹' s).indicator fun _ => c := rfl
      rw [e1, lintegral_indicator_const (hs.preimage measurable_snd),
        Measure.restrict_apply (hs.preimage measurable_snd)]
      congr 2
      ext x
      simp only [hS, mem_inter_iff, mem_preimage, mem_prod]
      tauto
    have hm := mean_count h hA hfin
    refine ⟨(hm.1.const_mul c).congr (.of_forall fun ω => (e ω).symm), ?_⟩
    rw [lintegral_congr e, lintegral_const_mul'' c hm.1, hm.2, lintegral_indicator_const hs,
      Measure.restrict_apply hs]
  · intro f g _ hf hg ihf ihg
    have e : ∀ ω, ∫⁻ x in S, (f + g) x.2 ∂gaps σ ρ Z ℓ ω =
        (∫⁻ x in S, f x.2 ∂gaps σ ρ Z ℓ ω) + ∫⁻ x in S, g x.2 ∂gaps σ ρ Z ℓ ω :=
      fun ω => lintegral_add_left (hfs f hf) _
    refine ⟨(ihf.1.add ihg.1).congr (.of_forall fun ω => (e ω).symm), ?_⟩
    rw [lintegral_congr e, lintegral_add_left' ihf.1, ihf.2, ihg.2]
    exact (lintegral_add_left hf _).symm
  · intro f hf hmono ih
    have e : ∀ ω, ∫⁻ x in S, (⨆ k, f k x.2) ∂gaps σ ρ Z ℓ ω = ⨆ k, ∫⁻ x in S, f k x.2 ∂gaps σ ρ Z ℓ ω :=
      fun ω => lintegral_iSup (fun k => hfs _ (hf k)) fun i j hij x => hmono hij x.2
    refine ⟨(AEMeasurable.iSup fun k => (ih k).1).congr (.of_forall fun ω => (e ω).symm), ?_⟩
    rw [lintegral_congr e, lintegral_iSup' (fun k => (ih k).1)
      (.of_forall fun ω i j hij => lintegral_mono fun x => hmono hij x.2)]
    simp only [(ih _).2]
    exact (lintegral_iSup hf hmono).symm

/-- The same integral as a sum over the labels. -/
lemma lintegral_gaps (f : C(ℝ≥0, ℂ) × ℝ≥0 → ℝ≥0∞) (hf : Measurable f) (u : ℝ≥0) (ω : Ω)
    [∀ v : gapLabels (path ℓ ω), Decidable ((v : ℝ≥0) ≤ 1 ∧ u < (gapMark (path ℓ ω) (path (white σ ρ Z) ω) v).2)] :
    ∫⁻ x in Iic 1 ×ˢ {q | u < q.2}, f x.2 ∂gaps σ ρ Z ℓ ω =
      ∑' v : gapLabels (path ℓ ω),
        if (v : ℝ≥0) ≤ 1 ∧ u < (gapMark (path ℓ ω) (path (white σ ρ Z) ω) v).2 then
          f (gapMark (path ℓ ω) (path (white σ ρ Z) ω) v) else 0 := by
  classical
  have hS : MeasurableSet (Iic (1 : ℝ≥0) ×ˢ {q : C(ℝ≥0, ℂ) × ℝ≥0 | u < q.2}) :=
    measurableSet_Iic.prod (measurableSet_long u)
  rw [gaps, markMeasure, Measure.restrict_sum _ hS, lintegral_sum_measure]
  refine tsum_congr fun v => ?_
  have hg : Measurable fun x : ℝ≥0 × (C(ℝ≥0, ℂ) × ℝ≥0) => f x.2 := hf.comp measurable_snd
  rw [setLIntegral_dirac' hg hS]
  exact if_congr (by simp only [mem_prod, mem_Iic, mem_ofPred_eq]) rfl rfl

/-! ## Sector and quadrant -/

lemma whiten_mem_sector (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (w : ℝ × ℝ) :
    whiten σ ρ w ∈ sector (angle ρ) ↔ w ∈ quadrant := by
  rw [← MoT.Pf.S02_C0.whiten_image_quadrant hσ hρ]
  refine Function.Injective.mem_set_image fun a b e => ?_
  have hs := MoT.Pf.S02_C0.sin_angle_pos hρ
  have h2 : a.2 = b.2 := by
    have := congrArg Complex.im e
    rw [whiten_im, whiten_im] at this
    exact (div_left_inj' hσ.ne').1 this
  have h1 : a.1 = b.1 := by
    have := congrArg Complex.re e
    rw [whiten_re, whiten_re, h2] at this
    exact add_right_cancel ((div_left_inj' (mul_pos hσ hs).ne').1 this)
  exact Prod.ext h1 h2

lemma sub_mem_quadrant (a b : ℝ × ℝ) : b - a ∈ quadrant ↔ a.1 < b.1 ∧ a.2 < b.2 :=
  and_congr sub_pos sub_pos

/-! ## Paths that stay in the sector -/

/-- `v` is in `U` at all times of `(0, u]`. -/
def stays (U : Set ℂ) (u : ℝ≥0) : Set C(ℝ≥0, ℂ) := {v | ∀ r ∈ Ioc 0 u, v r ∈ U}

lemma measurableSet_stays {U : Set ℂ} (hU : IsOpen U) {u : ℝ≥0} (hu : 0 < u) : MeasurableSet (stays U u) := by
  have e : stays U u = ⋂ k : ℕ, {v : C(ℝ≥0, ℂ) | MapsTo v (Icc (u / (k + 1)) u) U} := by
    ext v
    simp only [stays, mem_ofPred_eq, mem_iInter]
    constructor
    · exact fun h k r hr => h r ⟨lt_of_lt_of_le (div_pos hu (by positivity)) hr.1, hr.2⟩
    · intro h r hr
      obtain ⟨k, hk⟩ := exists_nat_gt (u / r)
      refine h k ⟨?_, hr.2⟩
      rw [div_le_iff₀ (by positivity)]
      have := (div_lt_iff₀ hr.1).1 hk
      refine this.le.trans ?_
      rw [mul_comm]
      exact mul_le_mul le_rfl le_self_add zero_le zero_le
  rw [e]
  exact .iInter fun k => (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc hU).measurableSet

/-! ## Measurability of the run to the exit -/

lemma measurable_path {α : Type*} [MeasurableSpace α] (g : α → C(ℝ≥0, ℂ)) (hg : ∀ t, Measurable fun a => g a t) :
    Measurable g := ContinuousMap.measurable_iff_eval.2 hg

lemma measurable_eval₂ : Measurable fun p : C(ℝ≥0, ℂ) × ℝ≥0 => p.1 p.2 :=
  (by fun_prop : Continuous fun p : C(ℝ≥0, ℂ) × ℝ≥0 => p.1 p.2).measurable

lemma measurable_exitAge {θ : ℝ} (hθ : θ ∈ Ioo 0 π) : Measurable fun p : ℂ × C(ℝ≥0, ℂ) => exitAge θ p.1 p.2 :=
  ENNReal.measurable_toNNReal.comp (MoT.Pf.S02_C8b2.measurable_exit (MoT.Pf.S02_C1.isOpen_sector hθ))

lemma exitRun_fst (θ : ℝ) (y : ℂ) (w : C(ℝ≥0, ℂ)) (s : ℝ≥0) : (exitRun θ y w).1 s = y + w (min s (exitAge θ y w)) := by
  have hc : Continuous fun s => y + w (min s (exitAge θ y w)) :=
    continuous_const.add (w.continuous.comp (continuous_id.min continuous_const))
  show toC (fun s => y + w (min s (exitAge θ y w))) s = _
  rw [toC, dite_eq_left hc]
  rfl

lemma measurable_exitRun {θ : ℝ} (hθ : θ ∈ Ioo 0 π) : Measurable fun p : ℂ × C(ℝ≥0, ℂ) => exitRun θ p.1 p.2 := by
  refine Measurable.prodMk (measurable_path _ fun s => ?_) (measurable_exitAge hθ)
  have e : (fun p : ℂ × C(ℝ≥0, ℂ) => toC (fun s => p.1 + p.2 (min s (exitAge θ p.1 p.2))) s) =
      fun p => p.1 + p.2 (min s (exitAge θ p.1 p.2)) := funext fun p => exitRun_fst θ p.1 p.2 s
  change Measurable fun p : ℂ × C(ℝ≥0, ℂ) => toC (fun s => p.1 + p.2 (min s (exitAge θ p.1 p.2))) s
  rw [e]
  exact measurable_fst.add (measurable_eval₂.comp
    (measurable_snd.prodMk (measurable_const.min (measurable_exitAge hθ))))

/-! ## The gap of one grid point -/

/-- The label of a gap met by the grid. -/
lemma grid_label {z : ℝ≥0 → ℝ × ℝ} (hz : Continuous z) (hF : ¬ BddAbove (ancFree z))
    (h0 : ∀ b, ¬ IsGap (ancFree z) 0 b) {ℓ : ℝ≥0 → ℝ≥0} (hcl : IsClock (ancFree z) ℓ) {u : ℝ≥0} {j : ℕ}
    (hj : Grid z u j) : ∃ b, IsGap (ancFree z) (MoT.Pf.S02_C4.ancOrigin z (j * (u / 2))) b ∧
      MoT.Pf.S02_C4.ancOrigin z (j * (u / 2)) + u < b ∧ ℓ (j * (u / 2)) ∈ gapLabels ℓ ∧
      invL ℓ (ℓ (j * (u / 2))) = MoT.Pf.S02_C4.ancOrigin z (j * (u / 2)) ∧ invR ℓ (ℓ (j * (u / 2))) = b := by
  obtain ⟨b, hg, hq, hD⟩ := grid_gap hz hF h0 hj
  have e1 := (MoT.Pf.S02_B7.gap_iff hcl MoT.Pf.S02_C4.zero_mem_ancFree _ _).1 hg
  have e2 : ℓ (j * (u / 2)) = ℓ b := by
    refine le_antisymm (hcl.mono hq.2.le) ?_
    rw [← MoT.Pf.S02_B7.clock_gap_eq hcl hg]
    exact hcl.mono hq.1.le
  refine ⟨b, hg, hD, ?_⟩
  rw [e2]
  exact ⟨e1.1, e1.2.1.symm, e1.2.2.symm⟩

/-- What is seen of the gap of the grid point `j u / 2`: an event and a path up to the age `u`, and an independent Brownian
motion after that age. -/
lemma grid_point (h : IsGapMeasure 𝓕 σ ρ Z β ℓ n P) {u : ℝ≥0} (hu : 0 < u) (j : ℕ) :
    ∃ (E : Set Ω) (V W : Ω → C(ℝ≥0, ℂ)), MeasurableSet E ∧ Measurable V ∧ Measurable W ∧
      IndepFun (fun ω => (E.indicator (1 : Ω → ℝ≥0∞) ω, V ω)) W P ∧ P.map W = wienerC ∧
      ∀ᵐ ω ∂P, (Grid (path Z ω) u j ∧ path ℓ ω (j * (u / 2)) ≤ 1 ↔ ω ∈ E) ∧ (ω ∈ E →
        ∀ m, m = gapMark (path ℓ ω) (path (white σ ρ Z) ω) (path ℓ ω (j * (u / 2))) →
          u < m.2 ∧ window (fun s => m.1 s) 0 u = V ω ∧ m.1 u = V ω u ∧
            ((toC fun s => m.1 (u + s)), m.2 - u) = exitRun (angle ρ) (V ω u) (W ω)) := by
  classical
  have hθ := angle_mem h.rho_mem
  set θ := angle ρ with hθdef
  set q : ℝ≥0 := j * (u / 2) with hqdef
  obtain ⟨B, hB, hB0, hBw⟩ := MoT.Pf.S02_C0.isPlanarBrownian_whiten h.sigma_pos h.rho_mem h.bm h.filt
  obtain ⟨g, hgm, hga⟩ := MoT.Pf.S02_C4.observed_ancOrigin h.bm h.filt q
  have hg0 : Measurable g := hgm.mono (𝓕.le q) le_rfl
  set T : Ω → ℝ≥0 := fun ω => max (g ω + u) q with hTdef
  have hT : IsStoppingTime 𝓕 fun ω => (T ω : WithTop ℝ≥0) := by
    intro t
    have e : {ω | (T ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} = {ω | g ω + u ≤ t ∧ q ≤ t} := by
      ext ω
      simp only [mem_ofPred_eq, WithTop.coe_le_coe, hTdef, max_le_iff]
    rw [e]
    by_cases hqt : q ≤ t
    · have e' : {ω | g ω + u ≤ t ∧ q ≤ t} = g ⁻¹' {x | x + u ≤ t} := by
        ext ω; simp [hqt]
      rw [e']
      exact hgm.mono (𝓕.mono hqt) le_rfl (measurableSet_le (measurable_id.add_const u) measurable_const)
    · have e' : {ω | g ω + u ≤ t ∧ q ≤ t} = ∅ := by
        ext ω; simp [hqt]
      rw [e']
      exact @MeasurableSet.empty Ω (𝓕 t)
  have hqT : 𝓕 q ≤ hT.measurableSpace := by
    rw [← IsStoppingTime.measurableSpace_const 𝓕 q]
    exact IsStoppingTime.measurableSpace_mono _ hT fun ω => WithTop.coe_le_coe.2 (le_max_right _ _)
  have hprog : IsStronglyProgressive 𝓕 B :=
    StronglyAdapted.isStronglyProgressive_of_continuous (fun t => (hB.measurable t).stronglyMeasurable) hB.continuous
  have hstop : ∀ t : ℝ≥0, Measurable[hT.measurableSpace] fun ω => B (min t (T ω)) ω := by
    intro t
    have hτ : IsStoppingTime 𝓕 fun ω => ((min t (T ω) : ℝ≥0) : WithTop ℝ≥0) := by
      have := (isStoppingTime_const 𝓕 t).min hT
      exact this
    have h1 := measurable_stoppedValue hprog hτ
    exact h1.mono (hτ.measurableSpace_mono hT fun ω => WithTop.coe_le_coe.2 (min_le_right _ _)) le_rfl
  have hBc : ∀ ω, Continuous fun t => B t ω := hB.continuous
  have hSc : ∀ ω, Continuous fun t => B (min t (T ω)) ω := fun ω => (hBc ω).comp (continuous_id.min continuous_const)
  set S : Ω → C(ℝ≥0, ℂ) := fun ω => ⟨fun t => B (min t (T ω)) ω, hSc ω⟩ with hSdef
  have hVc : ∀ ω, Continuous fun r => B (g ω + min r u) ω - B (g ω) ω := fun ω =>
    ((hBc ω).comp (continuous_const.add (continuous_id.min continuous_const))).sub continuous_const
  set V : Ω → C(ℝ≥0, ℂ) := fun ω => ⟨fun r => B (g ω + min r u) ω - B (g ω) ω, hVc ω⟩ with hVdef
  have hWc : ∀ ω, Continuous fun r => B (T ω + r) ω - B (T ω) ω := fun ω =>
    ((hBc ω).comp (continuous_const.add continuous_id)).sub continuous_const
  set W : Ω → C(ℝ≥0, ℂ) := fun ω => ⟨fun r => B (T ω + r) ω - B (T ω) ω, hWc ω⟩ with hWdef
  have hgT : Measurable[hT.measurableSpace] g := hgm.mono hqT le_rfl
  have hSm : Measurable[hT.measurableSpace] S := @measurable_path Ω hT.measurableSpace _ fun t => hstop t
  have hVm : Measurable[hT.measurableSpace] V := by
    refine @measurable_path Ω hT.measurableSpace V fun r => ?_
    have e : (fun ω => V ω r) = fun ω => S ω (g ω + min r u) - S ω (g ω) := by
      funext ω
      have h1 : g ω + min r u ≤ T ω := (add_le_add le_rfl (min_le_right _ _)).trans (le_max_left _ _)
      have h2 : g ω ≤ T ω := le_self_add.trans (le_max_left _ _)
      show _ = B (min (g ω + min r u) (T ω)) ω - B (min (g ω) (T ω)) ω
      rw [min_eq_left h1, min_eq_left h2]
      rfl
    rw [e]
    exact (measurable_eval₂.comp (hSm.prodMk (hgT.add_const _))).sub (measurable_eval₂.comp (hSm.prodMk hgT))
  set E : Set Ω := {ω | 0 < g ω ∧ q - u / 2 ≤ g ω ∧ g ω < q ∧ V ω ∈ stays (sector θ) u ∧ ℓ q ω ≤ 1} with hEdef
  have hEm : MeasurableSet[hT.measurableSpace] E := by
    have hℓ : Measurable[hT.measurableSpace] (ℓ q) := (h.localTime.adapted q).mono hqT le_rfl
    exact (measurableSet_lt measurable_const hgT).inter ((measurableSet_le measurable_const hgT).inter
      ((measurableSet_lt hgT measurable_const).inter
        ((hVm (measurableSet_stays (MoT.Pf.S02_C1.isOpen_sector hθ) hu)).inter
          (hℓ (measurableSet_Iic (a := (1 : ℝ≥0)))))))
  have hTle : hT.measurableSpace ≤ mΩ := hT.measurableSpace_le
  have hrest := MoT.Pf.S02_C0.isPlanarBrownian_restart hB T hT
  have hWlaw : P.map W = wienerC := by
    have := map_pathC hrest (fun ω => by simp)
    exact this
  have hWm : Measurable W := measurable_path _ fun r => by
    exact (hrest.measurable r).mono ((InteractingSLE.Sec2.Restart.restartFiltration 𝓕 T hT).le r) le_rfl
  have hind : IndepFun (fun ω => (E.indicator (1 : Ω → ℝ≥0∞) ω, V ω)) W P := by
    rw [IndepFun_iff_Indep]
    refine indep_of_indep_of_le_right (indep_of_indep_of_le_left (MoT.Pf.S02_C0.indep_restart hB T hT) ?_) ?_
    · exact Measurable.comap_le ((Measurable.indicator (measurable_const (a := (1 : ℝ≥0∞))) hEm).prodMk hVm)
    · exact Measurable.comap_le (@measurable_path Ω
        (MeasurableSpace.comap (fun ω (u : ℝ≥0) => B (T ω + u) ω - B (T ω) ω) MeasurableSpace.pi) W fun r =>
          (measurable_pi_apply r).comp (comap_measurable fun ω (u : ℝ≥0) => B (T ω + u) ω - B (T ω) ω))
  refine ⟨E, V, W, hTle _ hEm, hVm.mono hTle le_rfl, hWm, hind, hWlaw, ?_⟩
  filter_upwards [h.localTime.clock, h.bm.cont, MoT.Pf.S02_C4.ae_no_gap_zero h.sigma_pos h.bm,
    MoT.Pf.S02_C4.ae_unbounded_ancFree h.sigma_pos h.bm, hBw, hga] with ω hcl hz h0 hF hw hor
  set z := path Z ω with hzdef
  have hwc : Continuous (path (white σ ρ Z) ω) := continuous_whiten.comp hz
  have hBz : ∀ a b, B b ω - B a ω = whiten σ ρ (z b - z a) := fun a b => by
    rw [hw, hw, whiten_sub]
    rfl
  -- ancestors
  have hanc : IsAnc z (g ω) (g ω + u) ↔ V ω ∈ stays (sector θ) u := by
    constructor
    · intro ha r hr
      show B (g ω + min r u) ω - B (g ω) ω ∈ sector θ
      rw [min_eq_left hr.2, hBz, whiten_mem_sector h.sigma_pos h.rho_mem, sub_mem_quadrant]
      exact ha.2 _ ⟨lt_add_of_pos_right _ hr.1, add_le_add le_rfl hr.2⟩
    · intro hv
      refine ⟨lt_add_of_pos_right _ hu, fun r hr => ?_⟩
      have h1 : 0 < r - g ω := tsub_pos_of_lt hr.1
      have h2 : r - g ω ≤ u := tsub_le_iff_left.2 hr.2
      have h3 : B (g ω + min (r - g ω) u) ω - B (g ω) ω ∈ sector θ := hv _ ⟨h1, h2⟩
      rw [min_eq_left h2, add_tsub_cancel_of_le hr.1.le, hBz, whiten_mem_sector h.sigma_pos h.rho_mem,
        sub_mem_quadrant] at h3
      exact h3
  have hiff : Grid z u j ∧ path ℓ ω q ≤ 1 ↔ ω ∈ E := by
    show Grid z u j ∧ ℓ q ω ≤ 1 ↔ 0 < g ω ∧ q - u / 2 ≤ g ω ∧ g ω < q ∧ V ω ∈ stays (sector θ) u ∧ ℓ q ω ≤ 1
    unfold Grid
    rw [← hqdef, hor, hanc]
    simp only [and_assoc]
  refine ⟨hiff, fun hE m hm => ?_⟩
  have hG := hiff.2 hE
  obtain ⟨b, hg, hD, -, hL, hR⟩ := grid_label hz hF h0 hcl hG.1
  rw [← hqdef, hor] at hg hD hL
  rw [← hqdef] at hR
  set a := g ω with hadef
  have ha0 : 0 < a := hE.1
  have hab : a < b := hg.lt
  have huba : u < b - a := lt_tsub_iff_left.2 hD
  have hpc : Continuous (piece (path (white σ ρ Z) ω) a b) :=
    (hwc.comp (continuous_const.add (continuous_id.min continuous_const))).sub continuous_const
  have hm1 : ∀ s, m.1 s = B (a + min s (b - a)) ω - B a ω := by
    intro s
    rw [hm]
    show toC (piece (path (white σ ρ Z) ω) (invL (path ℓ ω) (path ℓ ω q)) (invR (path ℓ ω) (path ℓ ω q))) s = _
    rw [hL, hR, toC, dite_eq_left hpc]
    show path (white σ ρ Z) ω (a + min s (b - a)) - path (white σ ρ Z) ω a = _
    rw [hBz, whiten_sub]
    rfl
  have hm2 : m.2 = b - a := by
    rw [hm]
    show invR (path ℓ ω) (path ℓ ω q) - invL (path ℓ ω) (path ℓ ω q) = b - a
    rw [hL, hR]
  have hqle : q ≤ a + u := by
    refine (tsub_le_iff_right.1 hE.2.1).trans (add_le_add le_rfl (half_le_self zero_le))
  have hTv : T ω = a + u := max_eq_left hqle
  have hVu : V ω u = B (a + u) ω - B a ω := by
    show B (a + min u u) ω - B a ω = _
    rw [min_self]
  have hy : ∀ r, V ω u + W ω r = B (a + u + r) ω - B a ω := by
    intro r
    rw [hVu]
    show _ + (B (T ω + r) ω - B (T ω) ω) = _
    rw [hTv]
    ring
  have hlen : a + u + (b - a - u) = b := by
    rw [tsub_tsub, add_tsub_cancel_of_le hD.le]
  have hexit : exitAge θ (V ω u) (W ω) = b - a - u := by
    have key : exitTime (sector θ) (fun r => V ω u + W ω r) = ((b - a - u : ℝ≥0) : ℝ≥0∞) := by
      refine le_antisymm (iInf₂_le (b - a - u) ?_) (le_iInf₂ fun r hr => ENNReal.coe_le_coe.2 ?_)
      · show V ω u + W ω (b - a - u) ∉ sector θ
        rw [hy, hlen, hBz, whiten_mem_sector h.sigma_pos h.rho_mem, sub_mem_quadrant]
        intro hq
        refine hg.right a ha0 ⟨hab, fun x hx => ?_⟩
        rcases hx.2.lt_or_eq with hxb | rfl
        · exact ((MoT.Pf.S02_C4.gap_isAnc hz hg ha0).1 x ⟨hx.1, hxb⟩).2 x ⟨hx.1, le_rfl⟩
        · exact hq
      · refine not_lt.1 fun hlt => hr ?_
        show V ω u + W ω r ∈ sector θ
        have hxb : a + u + r < b := hlen ▸ add_lt_add_of_le_of_lt le_rfl hlt
        have hax : a < a + u + r := lt_of_lt_of_le (lt_add_of_pos_right a hu) le_self_add
        rw [hy, hBz, whiten_mem_sector h.sigma_pos h.rho_mem, sub_mem_quadrant]
        exact ((MoT.Pf.S02_C4.gap_isAnc hz hg ha0).1 _ ⟨hax, hxb⟩).2 _ ⟨hax, le_rfl⟩
    rw [exitAge, key, ENNReal.toNNReal_coe]
  refine ⟨hm2 ▸ huba, ?_, ?_, ?_⟩
  · have hc : Continuous fun r => m.1 (0 + min r u) :=
      m.1.continuous.comp (continuous_const.add (continuous_id.min continuous_const))
    ext r
    rw [window, toC, dite_eq_left hc]
    show m.1 (0 + min r u) = B (a + min r u) ω - B a ω
    rw [zero_add, hm1, min_eq_left ((min_le_right r u).trans huba.le)]
  · rw [hm1, min_eq_left huba.le, hVu]
  · refine Prod.ext ?_ (by show m.2 - u = exitAge θ (V ω u) (W ω); rw [hexit, hm2])
    have hc : Continuous fun s => m.1 (u + s) := m.1.continuous.comp (continuous_const.add continuous_id)
    ext s
    rw [exitRun_fst, hexit, hy]
    show toC (fun s => m.1 (u + s)) s = _
    rw [toC, dite_eq_left hc]
    show m.1 (u + s) = B (a + u + min s (b - a - u)) ω - B a ω
    rw [hm1, add_assoc]
    congr 3
    rw [← min_add_add_left, add_tsub_cancel_of_le huba.le]

/-! ## (a) The Markov property -/

/-- Integrating out a variable which is independent of the other. -/
lemma lintegral_indep {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ] {Y : Ω → α} {W : Ω → γ} (hY : Measurable Y)
    (hW : Measurable W) (hi : IndepFun Y W P) {F : α → γ → ℝ≥0∞} (hF : Measurable fun p : α × γ => F p.1 p.2) :
    ∫⁻ ω, F (Y ω) (W ω) ∂P = ∫⁻ ω, ∫⁻ w, F (Y ω) w ∂(P.map W) ∂P := by
  have h1 := lintegral_map (μ := P) hF (hY.prodMk hW)
  rw [(indepFun_iff_map_prod_eq_prod_map_map hY.aemeasurable hW.aemeasurable).1 hi,
    lintegral_prod _ hF.aemeasurable, lintegral_map hF.lintegral_prod_right' hY] at h1
  exact h1.symm

lemma window_apply (q : C(ℝ≥0, ℂ)) (u r : ℝ≥0) : window (fun s => q s) 0 u r = q (min r u) := by
  have hc : Continuous fun r => q (0 + min r u) :=
    q.continuous.comp (continuous_const.add (continuous_id.min continuous_const))
  rw [window, toC, dite_eq_left hc]
  show q (0 + min r u) = _
  rw [zero_add]

lemma shift_apply (q : C(ℝ≥0, ℂ)) (u s : ℝ≥0) : (toC fun s => q (u + s)) s = q (u + s) := by
  have hc : Continuous fun s => q (u + s) := q.continuous.comp (continuous_const.add continuous_id)
  rw [toC, dite_eq_left hc]
  rfl

lemma measurable_window (u : ℝ≥0) : Measurable fun q : C(ℝ≥0, ℂ) × ℝ≥0 => window (fun s => q.1 s) 0 u := by
  refine measurable_path _ fun r => ?_
  simp only [window_apply]
  exact MoT.Pf.S02_C8b2.measurable_eval_fst _

lemma measurable_shift (u : ℝ≥0) :
    Measurable fun q : C(ℝ≥0, ℂ) × ℝ≥0 => ((toC fun s => q.1 (u + s)), q.2 - u) := by
  refine Measurable.prodMk (measurable_path _ fun s => ?_) (measurable_snd.sub_const u)
  simp only [shift_apply]
  exact MoT.Pf.S02_C8b2.measurable_eval_fst _

theorem markov (h : IsGapMeasure 𝓕 σ ρ Z β ℓ n P) (u : ℝ≥0) (hu : 0 < u)
    (Φ : C(ℝ≥0, ℂ) × (C(ℝ≥0, ℂ) × ℝ≥0) → ℝ≥0∞) (hΦ : Measurable Φ) :
    ∫⁻ q in {q | u < q.2}, Φ (window (fun s => q.1 s) 0 u, (toC fun s => q.1 (u + s), q.2 - u)) ∂n =
      ∫⁻ q in {q | u < q.2}, ∫⁻ w, Φ (window (fun s => q.1 s) 0 u, exitRun (angle ρ) (q.1 u) w) ∂wienerC ∂n := by
  classical
  have hθ := angle_mem h.rho_mem
  set θ := angle ρ with hθdef
  set f : C(ℝ≥0, ℂ) × ℝ≥0 → ℝ≥0∞ := fun q =>
    Φ (window (fun s => q.1 s) 0 u, (toC fun s => q.1 (u + s), q.2 - u)) with hfdef
  set g : C(ℝ≥0, ℂ) × ℝ≥0 → ℝ≥0∞ := fun q =>
    ∫⁻ w, Φ (window (fun s => q.1 s) 0 u, exitRun θ (q.1 u) w) ∂wienerC with hgdef
  change ∫⁻ q in {q | u < q.2}, f q ∂n = ∫⁻ q in {q | u < q.2}, g q ∂n
  have hf : Measurable f := hΦ.comp ((measurable_window u).prodMk (measurable_shift u))
  have hg : Measurable g := by
    have : Measurable fun p : (C(ℝ≥0, ℂ) × ℝ≥0) × C(ℝ≥0, ℂ) =>
        Φ (window (fun s => p.1.1 s) 0 u, exitRun θ (p.1.1 u) p.2) :=
      hΦ.comp (((measurable_window u).comp measurable_fst).prodMk ((measurable_exitRun hθ).comp
        (((MoT.Pf.S02_C8b2.measurable_eval_fst u).comp measurable_fst).prodMk measurable_snd)))
    exact this.lintegral_prod_right'
  -- the grid point `j`
  have key : ∀ j : ℕ,
      let t : (C(ℝ≥0, ℂ) × ℝ≥0 → ℝ≥0∞) → Ω → ℝ≥0∞ := fun k ω =>
        if Grid (path Z ω) u j ∧ path ℓ ω (j * (u / 2)) ≤ 1 then
          k (gapMark (path ℓ ω) (path (white σ ρ Z) ω) (path ℓ ω (j * (u / 2)))) else 0
      AEMeasurable (t f) P ∧ AEMeasurable (t g) P ∧ ∫⁻ ω, t f ω ∂P = ∫⁻ ω, t g ω ∂P := by
    intro j t
    obtain ⟨E, V, W, hE, hV, hW, hi, hlaw, hae⟩ := grid_point h hu j
    set F : ℝ≥0∞ × C(ℝ≥0, ℂ) → C(ℝ≥0, ℂ) → ℝ≥0∞ := fun c w => c.1 * Φ (c.2, exitRun θ (c.2 u) w) with hFdef
    have hF : Measurable fun p : (ℝ≥0∞ × C(ℝ≥0, ℂ)) × C(ℝ≥0, ℂ) => F p.1 p.2 :=
      (measurable_fst.comp measurable_fst).mul (hΦ.comp ((measurable_snd.comp measurable_fst).prodMk
        ((measurable_exitRun hθ).comp (((ContinuousMap.measurable_eval u).comp
          (measurable_snd.comp measurable_fst)).prodMk measurable_snd))))
    have hY : Measurable fun ω => (E.indicator (1 : Ω → ℝ≥0∞) ω, V ω) :=
      (Measurable.indicator (measurable_const (a := (1 : ℝ≥0∞))) hE).prodMk hV
    have e1 : t f =ᵐ[P] fun ω => F (E.indicator 1 ω, V ω) (W ω) := by
      filter_upwards [hae] with ω ⟨hiff, hm⟩
      by_cases hω : ω ∈ E
      · obtain ⟨-, h1, h2, h3⟩ := hm hω _ rfl
        show (if _ then _ else _) = E.indicator 1 ω * _
        rw [ite_eq_left (hiff.2 hω), indicator_of_mem hω, Pi.one_apply, one_mul]
        simp only [hfdef, h1, h3]
        rfl
      · show (if _ then _ else _) = E.indicator 1 ω * _
        rw [ite_eq_right (fun c => hω (hiff.1 c)), indicator_of_notMem hω, zero_mul]
    have e2 : t g =ᵐ[P] fun ω => ∫⁻ w, F (E.indicator 1 ω, V ω) w ∂wienerC := by
      filter_upwards [hae] with ω ⟨hiff, hm⟩
      by_cases hω : ω ∈ E
      · obtain ⟨-, h1, h2, -⟩ := hm hω _ rfl
        show (if _ then _ else _) = ∫⁻ w, E.indicator 1 ω * _ ∂wienerC
        rw [ite_eq_left (hiff.2 hω), indicator_of_mem hω]
        simp only [hgdef, h1, h2, Pi.one_apply, one_mul]
      · show (if _ then _ else _) = ∫⁻ w, E.indicator 1 ω * _ ∂wienerC
        rw [ite_eq_right (fun c => hω (hiff.1 c)), indicator_of_notMem hω]
        simp only [zero_mul, lintegral_zero]
    have m1 : Measurable fun ω => F (E.indicator 1 ω, V ω) (W ω) := hF.comp (hY.prodMk hW)
    have m2 : Measurable fun ω => ∫⁻ w, F (E.indicator 1 ω, V ω) w ∂wienerC :=
      (hF.lintegral_prod_right' (ν := wienerC)).comp hY
    refine ⟨m1.aemeasurable.congr e1.symm, m2.aemeasurable.congr e2.symm, ?_⟩
    rw [lintegral_congr_ae e1, lintegral_congr_ae e2, lintegral_indep hY hW hi hF, hlaw]
  -- both sides are the sums over the grid
  have side : ∀ k : C(ℝ≥0, ℂ) × ℝ≥0 → ℝ≥0∞, Measurable k →
      ∫⁻ q in {q | u < q.2}, k q ∂n = ∫⁻ ω, ∑' j : ℕ,
        (if Grid (path Z ω) u j ∧ path ℓ ω (j * (u / 2)) ≤ 1 then
          k (gapMark (path ℓ ω) (path (white σ ρ Z) ω) (path ℓ ω (j * (u / 2)))) else 0) ∂P := by
    intro k hk
    rw [← (mean_lintegral h hu hk).2]
    refine lintegral_congr_ae ?_
    filter_upwards [h.localTime.clock, h.bm.cont, MoT.Pf.S02_C4.ae_no_gap_zero h.sigma_pos h.bm,
      MoT.Pf.S02_C4.ae_unbounded_ancFree h.sigma_pos h.bm] with ω hcl hz h0 hF
    rw [lintegral_gaps k hk, sum_marks_eq_grid hz hF h0 hcl _ hu]
  rw [side f hf, side g hg, lintegral_tsum fun j => (key j).1, lintegral_tsum fun j => (key j).2.1]
  exact tsum_congr fun j => (key j).2.2

/-! ## (b) The age law -/

/-- Fubini between the gaps older than `u` and the age law. -/
lemma swap_age (n : Measure (C(ℝ≥0, ℂ) × ℝ≥0)) [SFinite n] (u : ℝ≥0) (K : ℂ → ℂ → ℝ≥0∞)
    (hK : Measurable fun q : ℂ × ℂ => K q.1 q.2) (ν : Measure ℂ) [SFinite ν] (A : Set ℂ) :
    ∫⁻ q in {q | u < q.2}, ∫⁻ z in A, K (q.1 u) z ∂ν ∂n = ∫⁻ z in A, ∫⁻ y, K y z ∂ageMeas n u ∂ν := by
  have hu : Measurable fun q : C(ℝ≥0, ℂ) × ℝ≥0 => q.1 u := MoT.Pf.S02_C8b2.measurable_eval_fst u
  rw [lintegral_lintegral_swap (f := fun (q : C(ℝ≥0, ℂ) × ℝ≥0) z => K (q.1 u) z)]
  · refine lintegral_congr fun z => ?_
    exact (lintegral_map (hK.comp (measurable_prodMk_right (y := z))) hu).symm
  · exact (hK.comp ((hu.comp measurable_fst).prodMk measurable_snd)).aemeasurable

theorem ageMeas_add (h : IsGapMeasure 𝓕 σ ρ Z β ℓ n P) (u t : ℝ≥0) (hu : 0 < u) (ht : 0 < t) :
    ageMeas n (u + t) = (volume.restrict (sector (angle ρ))).withDensity fun z =>
      ∫⁻ y, ENNReal.ofReal (MoT.Pf.S02_C2i.coneKernel (angle ρ) t y z) ∂ageMeas n u := by
  have := h.sfinite
  have hθ := angle_mem h.rho_mem
  set θ := angle ρ with hθdef
  have hk : Measurable fun q : ℂ × ℂ => ENNReal.ofReal (MoT.Pf.S02_C2i.coneKernel θ t q.1 q.2) :=
    (MoT.Pf.S02_C8b2.measurable_coneKernel₂ hθ).ennreal_ofReal
  ext A hA
  set Φ : C(ℝ≥0, ℂ) × (C(ℝ≥0, ℂ) × ℝ≥0) → ℝ≥0∞ := fun p =>
    {r : C(ℝ≥0, ℂ) × ℝ≥0 | t < r.2 ∧ r.1 t ∈ A}.indicator 1 p.2 with hΦdef
  have hS : MeasurableSet {r : C(ℝ≥0, ℂ) × ℝ≥0 | t < r.2 ∧ r.1 t ∈ A} :=
    (MoT.Pf.S02_C8b2.measurableSet_alive t).inter (MoT.Pf.S02_C8b2.measurable_eval_fst t hA)
  have hΦ : Measurable Φ := (measurable_one.indicator hS).comp measurable_snd
  have hm := markov h u hu Φ hΦ
  have hL : ∫⁻ q in {q | u < q.2}, Φ (window (fun s => q.1 s) 0 u, (toC fun s => q.1 (u + s), q.2 - u)) ∂n =
      ageMeas n (u + t) A := by
    have hT : MeasurableSet ((fun q : C(ℝ≥0, ℂ) × ℝ≥0 => q.1 (u + t)) ⁻¹' A ∩ {q | u + t < q.2}) :=
      (MoT.Pf.S02_C8b2.measurable_eval_fst _ hA).inter (MoT.Pf.S02_C8b2.measurableSet_alive _)
    have e : ∀ q : C(ℝ≥0, ℂ) × ℝ≥0, Φ (window (fun s => q.1 s) 0 u, (toC fun s => q.1 (u + s), q.2 - u)) =
        ((fun q : C(ℝ≥0, ℂ) × ℝ≥0 => q.1 (u + t)) ⁻¹' A ∩ {q | u + t < q.2}).indicator 1 q := by
      intro q
      have hiff : ((toC fun s => q.1 (u + s)), q.2 - u) ∈ {r : C(ℝ≥0, ℂ) × ℝ≥0 | t < r.2 ∧ r.1 t ∈ A} ↔
          q ∈ (fun q : C(ℝ≥0, ℂ) × ℝ≥0 => q.1 (u + t)) ⁻¹' A ∩ {q | u + t < q.2} := by
        simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, shift_apply, lt_tsub_iff_left]
        exact and_comm
      show {r : C(ℝ≥0, ℂ) × ℝ≥0 | t < r.2 ∧ r.1 t ∈ A}.indicator 1 ((toC fun s => q.1 (u + s)), q.2 - u) = _
      by_cases hq : q ∈ (fun q : C(ℝ≥0, ℂ) × ℝ≥0 => q.1 (u + t)) ⁻¹' A ∩ {q | u + t < q.2}
      · rw [indicator_of_mem (hiff.2 hq), indicator_of_mem hq]
        rfl
      · rw [indicator_of_notMem (mt hiff.1 hq), indicator_of_notMem hq]
    rw [lintegral_congr e, lintegral_indicator_one hT, Measure.restrict_apply hT,
      MoT.Pf.S02_C8b2.ageMeas_apply n _ hA, inter_assoc]
    congr 2
    refine inter_eq_left.2 fun q hq => ?_
    exact lt_of_le_of_lt le_self_add (show u + t < q.2 from hq)
  have hR : ∀ᵐ q ∂n.restrict {q | u < q.2},
      ∫⁻ w, Φ (window (fun s => q.1 s) 0 u, exitRun θ (q.1 u) w) ∂wienerC =
        ∫⁻ z in A, ENNReal.ofReal (MoT.Pf.S02_C2i.coneKernel θ t (q.1 u) z) ∂(volume.restrict (sector θ)) := by
    rw [ae_restrict_iff' (measurableSet_long u)]
    filter_upwards [ae_good h] with q hq huq
    have hy : q.1 u ∈ sector θ := hq.2.2.1 u ⟨hu, huq⟩
    have hC : MeasurableSet {w : C(ℝ≥0, ℂ) | (t : ℝ≥0∞) < exitTime (sector θ) fun s => q.1 u + w s} :=
      measurableSet_lt measurable_const
        (MoT.Pf.S02_C8b2.measurable_exit_right (MoT.Pf.S02_C1.isOpen_sector hθ) _)
    have hev : Measurable fun w : C(ℝ≥0, ℂ) => q.1 u + w t :=
      measurable_const.add (ContinuousMap.measurable_eval t)
    have e : ∀ᵐ w ∂wienerC, Φ (window (fun s => q.1 s) 0 u, exitRun θ (q.1 u) w) =
        ({w : C(ℝ≥0, ℂ) | (t : ℝ≥0∞) < exitTime (sector θ) fun s => q.1 u + w s} ∩
          (fun w : C(ℝ≥0, ℂ) => q.1 u + w t) ⁻¹' A).indicator 1 w := by
      filter_upwards [MoT.Pf.S02_C8b2.ae_exit_wiener hθ hy] with w hw
      have hage : t < exitAge θ (q.1 u) w ↔ (t : ℝ≥0∞) < exitTime (sector θ) fun s => q.1 u + w s := by
        rw [exitAge, ← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal hw.ne]
      have hiff : exitRun θ (q.1 u) w ∈ {r : C(ℝ≥0, ℂ) × ℝ≥0 | t < r.2 ∧ r.1 t ∈ A} ↔
          w ∈ {w : C(ℝ≥0, ℂ) | (t : ℝ≥0∞) < exitTime (sector θ) fun s => q.1 u + w s} ∩
            (fun w : C(ℝ≥0, ℂ) => q.1 u + w t) ⁻¹' A := by
        show t < exitAge θ (q.1 u) w ∧ (exitRun θ (q.1 u) w).1 t ∈ A ↔ _
        rw [mem_inter_iff, mem_ofPred_eq, mem_preimage, ← hage]
        refine and_congr_right fun hlt => ?_
        rw [exitRun_fst, min_eq_left hlt.le]
      show {r : C(ℝ≥0, ℂ) × ℝ≥0 | t < r.2 ∧ r.1 t ∈ A}.indicator 1 (exitRun θ (q.1 u) w) = _
      by_cases hq : w ∈ {w : C(ℝ≥0, ℂ) | (t : ℝ≥0∞) < exitTime (sector θ) fun s => q.1 u + w s} ∩
          (fun w : C(ℝ≥0, ℂ) => q.1 u + w t) ⁻¹' A
      · rw [indicator_of_mem (hiff.2 hq), indicator_of_mem hq]
        rfl
      · rw [indicator_of_notMem (mt hiff.1 hq), indicator_of_notMem hq]
    rw [lintegral_congr_ae e, lintegral_indicator_one (hC.inter (hev hA)), inter_comm,
      ← Measure.restrict_apply (hev hA), ← Measure.map_apply hev hA, MoT.Pf.S02_C8b2.killed_wiener hθ hy ht,
      withDensity_apply _ hA]
  rw [← hL, hm, lintegral_congr_ae hR, withDensity_apply _ hA]
  exact swap_age n u (fun y z => ENNReal.ofReal (MoT.Pf.S02_C2i.coneKernel θ t y z)) hk (volume.restrict (sector θ)) A

end MoT.Pf.S02_C8bc
