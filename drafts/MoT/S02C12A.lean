import MoT.Pf.S02_C7

/-!
# Lemma 2.5 (2.C12), part A: records accumulate, for every correlation for which they exist

`Pf/S02_C7` proves for `ρ > 0` that the set of simultaneous running minima accumulates at `0` and has no isolated point. The
only use of `ρ > 0` there is that a record in `[1,2]` has positive probability. Here this is the hypothesis (`HasRec`), and
`ρ` is arbitrary; the proofs are those of `Pf/S02_C7`. If the hypothesis fails, scaling shows that there is almost surely no
record at a positive time (`no_record`). So Lemma 2.5 does not need the case `θ ≤ π/2` of Theorem 2.4.
-/

universe u

set_option autoImplicit false
noncomputable section

namespace MoT.S02C12

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open MoT.Lev InteractingSLE MoT.Pf.S02_C7

/-- Every motion on `(Ω,P)` with continuous paths has with positive probability a simultaneous record in `[1,2]`. -/
def HasRec (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) (σ ρ : ℝ) : Prop :=
  ∀ W : ℝ≥0 → Ω → ℝ × ℝ, IsPlanarBM σ ρ W P → (∀ t, Measurable (W t)) → (∀ ω, Continuous fun t => W t ω) →
    0 < P {ω | defect 1 2 (fun t => W t ω) = 0}

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ}

lemma zero_lim_good (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (hH : HasRec Ω P σ ρ) {W : ℝ≥0 → Ω → ℝ × ℝ} (hW : IsPlanarBM σ ρ W P)
    {𝓕 : Filtration ℝ≥0 mΩ} (hW𝓕 : IsIncrFilt 𝓕 W P) (hWc : ∀ ω, Continuous fun t => W t ω) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ≥0, 0 < ε → ∃ u ∈ simMin (path W ω), 0 < u ∧ u < ε := by
  have hWm : ∀ t, Measurable (W t) := fun t => (hW𝓕.adapted t).mono (𝓕.le t) le_rfl
  obtain ⟨B, hB, hB0, haeB⟩ := MoT.Pf.S02_C0.isPlanarBrownian_whiten hσ hρ hW hW𝓕
  set h : ℕ → ℝ≥0 := fun k => ((k : ℝ≥0) + 1)⁻¹ with hh
  have hpos : ∀ k, 0 < h k := fun k => by positivity
  have hanti : Antitone h := fun a b hab => by
    simp only [hh]
    gcongr
  have h2 : (1 : ℝ≥0) ≤ 2 := by norm_num
  have hle : ∀ c : ℝ≥0, c ≤ 2 * c := fun c => le_mul_of_one_le_left zero_le h2
  set E : ℕ → Set Ω := fun k => {ω | defect (h k / 2) (h k) (fun t => W t ω) = 0} with hE
  have h2h : ∀ k, h k / 2 ≤ h k := fun k => NNReal.half_le_self _
  have hEm : ∀ k, MeasurableSet (E k) := fun k =>
    ((measurable_defect _ _).comp (measurable_path hWm)) (measurableSet_singleton 0)
  set p0 : ℝ≥0∞ := P {ω | defect 1 2 (fun t => W t ω) = 0} with hp0
  have hp0pos : 0 < p0 := hH W hW hWm hWc
  -- scaling: every `E k` has the probability `p0`
  have hPE : ∀ k, P (E k) = p0 := by
    intro k
    set c : ℝ≥0 := h k / 2 with hc
    have hc0 : 0 < c := half_pos (hpos k)
    have h2c : h k = 2 * c := by rw [hc, mul_div_cancel₀ _ two_ne_zero]
    set r : ℝ := (Real.sqrt c)⁻¹ with hr
    have hr0 : 0 < r := inv_pos.2 (Real.sqrt_pos.2 (by exact_mod_cast hc0))
    set V : ℝ≥0 → Ω → ℝ × ℝ := fun t ω => r • W (c * t) ω with hV
    have hVb : IsPlanarBM σ ρ V P := MoT.Pf.S02_C0.isPlanarBM_scale hW hc0.ne'
    have hVm : ∀ t, Measurable (V t) := fun t => (hWm _).const_smul r
    have hVc : ∀ ω, Continuous fun t => V t ω := fun ω =>
      ((hWc ω).comp (continuous_const.mul continuous_id)).const_smul r
    have hid := MoT.Pf.S02_C5.identDistrib_process hVb hW hVm hWm
    have h1 : P {ω | defect 1 2 (fun t => V t ω) = 0} = p0 :=
      hid.measure_mem_eq ((measurable_defect 1 2) (measurableSet_singleton 0))
    rw [← h1]
    congr 1
    ext ω
    simp only [hE, mem_ofPred_eq]
    rw [← hc, h2c, defect_eq_zero_iff (hle c) (hWc ω), defect_eq_zero_iff h2 (hVc ω)]
    constructor
    · rintro ⟨t, ht, htc⟩
      have e : c * (c⁻¹ * t) = t := mul_inv_cancel_left₀ hc0.ne' t
      refine ⟨c⁻¹ * t, (simMin_scale (fun u => W u ω) hr0 hc0 _).2 (by rwa [e]), ?_, ?_⟩
      · have := mul_le_mul_of_nonneg_left htc.1 (zero_le : 0 ≤ c⁻¹)
        rwa [inv_mul_cancel₀ hc0.ne'] at this
      · have := mul_le_mul_of_nonneg_left htc.2 (zero_le : 0 ≤ c⁻¹)
        rwa [mul_left_comm, inv_mul_cancel₀ hc0.ne', mul_one] at this
    · rintro ⟨t, ht, ht12⟩
      refine ⟨c * t, (simMin_scale (fun u => W u ω) hr0 hc0 t).1 ht, ?_, ?_⟩
      · exact le_mul_of_one_le_right zero_le ht12.1
      · rw [mul_comm 2 c]
        exact mul_le_mul_of_nonneg_left ht12.2 zero_le
  set L : Set Ω := ⋂ m, ⋃ k, E (k + m) with hL
  have hLp : p0 ≤ P L := by
    have hmono : Antitone fun m => ⋃ k, E (k + m) := by
      intro a b hab ω hω
      obtain ⟨k, hk⟩ := mem_iUnion.1 hω
      refine mem_iUnion.2 ⟨k + (b - a), ?_⟩
      rwa [show k + (b - a) + a = k + b by omega]
    rw [hL, hmono.measure_iInter (fun m => (MeasurableSet.iUnion fun k => hEm _).nullMeasurableSet)
      ⟨0, measure_ne_top _ _⟩]
    refine le_iInf fun m => ?_
    rw [← hPE m]
    exact measure_mono (subset_iUnion_of_subset 0 (by rw [zero_add]))
  -- the germ law
  have haeW : ∀ᵐ ω ∂P, ∀ t, MoT.Pf.S02_C0.unwhiten σ ρ (B t ω) = W t ω := by
    filter_upwards [haeB] with ω hω t
    rw [hω, MoT.Pf.S02_C0.unwhiten_whiten hσ hρ]
  have hgerm : ∀ n : ℕ, ∃ A' : Set Ω, MeasurableSet[MeasurableSpace.comap
      (fun ω (u : Iic (((n : ℝ≥0) + 1)⁻¹)) => B u ω) MeasurableSpace.pi] A' ∧ L =ᵐ[P] A' := by
    intro n
    set E' : ℕ → Set Ω := fun k =>
      {ω | defect (h k / 2) (h k) (fun t => MoT.Pf.S02_C0.unwhiten σ ρ (B (min t (h k)) ω)) = 0} with hE'
    refine ⟨⋂ m, ⋃ k, E' (k + m + n), ?_, ?_⟩
    · refine MeasurableSet.iInter fun m => MeasurableSet.iUnion fun k => ?_
      set j := k + m + n with hj
      have hjn : h j ≤ h n := hanti (by omega)
      set g : (Iic (h n) → ℂ) → (ℝ≥0 → ℝ × ℝ) := fun f t =>
        MoT.Pf.S02_C0.unwhiten σ ρ (f ⟨min t (h j), (min_le_right _ _).trans hjn⟩) with hg
      have hgm : Measurable g := Measurable.of_eval fun t =>
        (MoT.Pf.S02_C0.measurable_unwhiten σ ρ).comp (measurable_pi_apply _)
      exact ⟨(fun f => defect (h j / 2) (h j) (g f)) ⁻¹' {0},
        ((measurable_defect _ _).comp hgm) (measurableSet_singleton 0), rfl⟩
    · have hEE : ∀ᵐ ω ∂P, ∀ k, ω ∈ E k ↔ ω ∈ E' k := by
        filter_upwards [haeW] with ω hω k
        have e : defect (h k / 2) (h k) (fun t => MoT.Pf.S02_C0.unwhiten σ ρ (B (min t (h k)) ω))
            = defect (h k / 2) (h k) (fun t => W t ω) := by
          refine defect_congr (h2h k) fun t ht => ?_
          rw [min_eq_left ht, hω]
        simp only [hE, hE', mem_ofPred_eq, e]
      filter_upwards [hEE] with ω hω
      refine propext ?_
      simp only [hL, mem_iInter, mem_iUnion]
      constructor
      · intro H m
        obtain ⟨k, hk⟩ := H (m + n)
        refine ⟨k, (hω _).1 ?_⟩
        rwa [show k + m + n = k + (m + n) by omega]
      · intro H m
        obtain ⟨k, hk⟩ := H m
        refine ⟨k + n, ?_⟩
        rw [show k + n + m = k + m + n by omega]
        exact (hω _).2 hk
  have hL1 : P L = 1 := by
    rcases MoT.Pf.S02_C0.germ_zero_one hB hB0 L hgerm with h0 | h1
    · exact absurd (h0 ▸ hLp) (not_le.2 hp0pos)
    · exact h1
  have hLm : MeasurableSet L := MeasurableSet.iInter fun m => MeasurableSet.iUnion fun k => hEm _
  have haeL : ∀ᵐ ω ∂P, ω ∈ L := (mem_ae_iff_prob_eq_one hLm).2 hL1
  filter_upwards [haeL] with ω hω ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ε by exact_mod_cast hε)
  have hnε : h n < ε := by
    rw [← NNReal.coe_lt_coe]
    simpa [hh, one_div] using hn
  obtain ⟨k, hk⟩ := mem_iUnion.1 (mem_iInter.1 hω n)
  obtain ⟨t, ht, htI⟩ := (defect_eq_zero_iff (h2h _) (hWc ω)).1 hk
  refine ⟨t, ht, lt_of_lt_of_le (half_pos (hpos _)) htI.1, ?_⟩
  exact htI.2.trans_lt ((hanti (Nat.le_add_left n k)).trans_lt hnε)

variable {Z : ℝ≥0 → Ω → ℝ × ℝ}

theorem simMin_zero_lim (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (hH : HasRec Ω P σ ρ) (hZ : IsPlanarBM σ ρ Z P) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ≥0, 0 < ε → ∃ u ∈ simMin (path Z ω), 0 < u ∧ u < ε := by
  obtain ⟨Z', 𝓖, hZ', hZf, haeZ⟩ := MoT.Pf.S02_C0.exists_isIncrFilt hσ hρ hZ
  obtain ⟨W, hW, hW𝓕, hWc, hae⟩ := MoT.Pf.S02_C5.exists_good_version hZ' hZf
  filter_upwards [zero_lim_good hσ hρ hH hW hW𝓕 hWc, haeZ, hae] with ω h h1 h2
  have e : path Z ω = path W ω := by
    rw [← h2]
    funext t
    exact (h1 t).symm
  rwa [e]

/-! ## After a stopping time -/

theorem simMin_lim_stopping (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (hH : HasRec Ω P σ ρ) (hZ : IsPlanarBM σ ρ Z P)
    {𝓕 : Filtration ℝ≥0 mΩ} (h𝓕 : IsIncrFilt 𝓕 Z P)
    (S : Ω → ℝ≥0) (hS : IsStoppingTime 𝓕 fun ω => (S ω : WithTop ℝ≥0)) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ≥0, 0 < ε → ∃ u ∈ simMin (fun t => Z (S ω + t) ω - Z (S ω) ω), 0 < u ∧ u < ε := by
  obtain ⟨W, hW, hW𝓕, hWc, hae⟩ := MoT.Pf.S02_C5.exists_good_version hZ h𝓕
  obtain ⟨hY, -, -⟩ := MoT.Pf.S02_C0.isPlanarBM_restart hσ hρ hW hW𝓕 hWc S hS
  filter_upwards [simMin_zero_lim hσ hρ hH hY, hae] with ω h h1
  have e : (fun t => Z (S ω + t) ω - Z (S ω) ω) = path (fun u ω => W (S ω + u) ω - W (S ω) ω) ω := by
    funext t
    have h2 : ∀ r, Z r ω = W r ω := fun r => congrFun h1 r
    simp only [path, h2]
  rwa [e]

/-! ## No isolated point -/

theorem simMin_no_isolated (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (hH : HasRec Ω P σ ρ) (hZ : IsPlanarBM σ ρ Z P) :
    ∀ᵐ ω ∂P, ∀ t ∈ simMin (path Z ω), ∀ ε : ℝ≥0, 0 < ε →
      ∃ u ∈ simMin (path Z ω), u ≠ t ∧ u < t + ε ∧ t < u + ε := by
  obtain ⟨Z', 𝓖, hZ', hZf, haeZ⟩ := MoT.Pf.S02_C0.exists_isIncrFilt hσ hρ hZ
  obtain ⟨W, hW, hW𝓕, hWc, hae⟩ := MoT.Pf.S02_C5.exists_good_version hZ' hZf
  set d : ℕ → ℝ≥0 := TopologicalSpace.denseSeq ℝ≥0 with hd
  set T : ℕ → ℕ → Ω → Set ℝ≥0 := fun n N ω => (simMin (path W ω) ∩ Ici (d n)) ∪ {(N : ℝ≥0)} with hT
  set S : ℕ → ℕ → Ω → ℝ≥0 := fun n N ω => sInf (T n N ω) with hSd
  have hSmem : ∀ n N ω, S n N ω ∈ T n N ω := by
    intro n N ω
    have hcl : IsClosed (T n N ω) :=
      ((isClosed_simMin (z := path W ω) (hWc ω)).inter isClosed_Ici).union isClosed_singleton
    exact hcl.csInf_mem ⟨N, Or.inr rfl⟩ (OrderBot.bddBelow _)
  have hSst : ∀ n N, IsStoppingTime 𝓖 fun ω => (S n N ω : WithTop ℝ≥0) := by
    intro n N t
    have e : {ω | (S n N ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)}
        = {ω | (N : ℝ≥0) ≤ t} ∪ {ω | (simMin (path W ω) ∩ Icc (d n) t).Nonempty} := by
      ext ω
      simp only [mem_ofPred_eq, mem_union, WithTop.coe_le_coe]
      constructor
      · intro h
        rcases hSmem n N ω with h1 | h1
        · exact Or.inr ⟨_, h1.1, h1.2, h⟩
        · exact Or.inl ((mem_singleton_iff.1 h1) ▸ h)
      · rintro (h | ⟨v, hv, hv1, hv2⟩)
        · exact (csInf_le (OrderBot.bddBelow _) (show (N : ℝ≥0) ∈ T n N ω from Or.inr rfl)).trans h
        · exact (csInf_le (OrderBot.bddBelow _) (show v ∈ T n N ω from Or.inl ⟨hv, hv1⟩)).trans hv2
    change MeasurableSet[𝓖 t] {ω | (S n N ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)}
    rw [e]
    refine MeasurableSet.union (MeasurableSet.const _) ?_
    rcases le_or_gt (d n) t with hdt | hdt
    · have e2 : {ω | (simMin (path W ω) ∩ Icc (d n) t).Nonempty}
          = (fun ω u => W (min u t) ω) ⁻¹' (defect (d n) t ⁻¹' {0}) := by
        ext ω
        have h1 : defect (d n) t (fun u => W (min u t) ω) = defect (d n) t (fun u => W u ω) :=
          defect_congr hdt fun u hu => by rw [min_eq_left hu]
        simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff, h1]
        exact (defect_eq_zero_iff hdt (hWc ω)).symm
      rw [e2]
      have hm : Measurable[𝓖 t] fun ω u => W (min u t) ω :=
        @Measurable.of_eval _ _ _ (𝓖 t) _ _ fun u => (hW𝓕.adapted _).mono (𝓖.mono (min_le_right _ _)) le_rfl
      exact hm ((measurable_defect _ _) (measurableSet_singleton 0))
    · have e2 : {ω | (simMin (path W ω) ∩ Icc (d n) t).Nonempty} = ∅ := by
        refine eq_empty_of_forall_notMem fun ω h => ?_
        obtain ⟨v, -, hv⟩ := h
        exact not_le.2 hdt (hv.1.trans hv.2)
      rw [e2]
      exact @MeasurableSet.empty Ω (𝓖 t)
  have hlim : ∀ᵐ ω ∂P, ∀ n N, ∀ ε : ℝ≥0, 0 < ε →
      ∃ u ∈ simMin (fun t => W (S n N ω + t) ω - W (S n N ω) ω), 0 < u ∧ u < ε :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun N =>
      simMin_lim_stopping hσ hρ hH hW hW𝓕 (S n N) (hSst n N)
  filter_upwards [hlim, zero_lim_good hσ hρ hH hW hW𝓕 hWc, haeZ, hae] with ω h h0 h1 h2
  have e : path Z ω = path W ω := by
    rw [← h2]
    funext t
    exact (h1 t).symm
  rw [e]
  intro t ht ε hε
  rcases eq_zero_or_pos t with rfl | ht0
  · obtain ⟨u, hu, hu0, huε⟩ := h0 ε hε
    exact ⟨u, hu, hu0.ne', by rwa [zero_add], lt_of_lt_of_le hε le_add_self⟩
  by_contra hne
  have honly : ∀ v ∈ simMin (path W ω), v < t + ε → t < v + ε → v = t := by
    intro v hv h3 h4
    by_contra hv'
    exact hne ⟨v, hv, hv', h3, h4⟩
  obtain ⟨q, ⟨n, rfl⟩, hq1, hq2⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_between
    (tsub_lt_self ht0 hε)
  change t - ε < d n at hq1
  change d n < t at hq2
  obtain ⟨N, hN⟩ := exists_nat_gt t
  have hSle : S n N ω ≤ t :=
    csInf_le (OrderBot.bddBelow _) (show t ∈ T n N ω from Or.inl ⟨ht, hq2.le⟩)
  have hSeq : S n N ω = t := by
    rcases hSmem n N ω with h3 | h3
    · refine honly _ h3.1 (hSle.trans_lt (lt_add_of_pos_right _ hε)) ?_
      exact lt_add_of_tsub_lt_right (hq1.trans_le h3.2)
    · rw [mem_singleton_iff] at h3
      exact absurd (h3 ▸ hSle) (not_le.2 hN)
  obtain ⟨u, hu, hu0, huε⟩ := h n N ε hε
  rw [hSeq] at hu
  have h3 : t + u ∈ simMin (path W ω) := add_mem_simMin ht hu
  have h4 := honly _ h3 (add_lt_add_right huε t) (lt_of_le_of_lt le_self_add (lt_add_of_pos_right _ hε))
  exact hu0.ne' (add_eq_left.1 h4)

/-! ## The other case: no records at all -/

/-- If some motion has almost surely no record in `[1,2]`, no motion has a record at a positive time. -/
theorem no_record (hH : ¬ HasRec Ω P σ ρ) (hZ : IsPlanarBM σ ρ Z P) :
    ∀ᵐ ω ∂P, ∀ t ∈ simMin (path Z ω), t = 0 := by
  obtain ⟨V, hV, hVm, hVc, hV0⟩ : ∃ V : ℝ≥0 → Ω → ℝ × ℝ, IsPlanarBM σ ρ V P ∧ (∀ t, Measurable (V t)) ∧
      (∀ ω, Continuous fun t => V t ω) ∧ P {ω | defect 1 2 (fun t => V t ω) = 0} = 0 := by
    unfold HasRec at hH
    push Not at hH
    obtain ⟨V, h1, h2, h3, h4⟩ := hH
    exact ⟨V, h1, h2, h3, nonpos_iff_eq_zero.1 h4⟩
  obtain ⟨W, hWm, hWc, -, hae⟩ := MoT.Pf.S02_C0.exists_cont_version hZ
  have hW : IsPlanarBM σ ρ W P := MoT.Pf.S02_C0.isPlanarBM_congr hZ hae
  have h12 : (1 : ℝ≥0) ≤ 2 := by norm_num
  have key : ∀ k : ℤ, ∀ᵐ ω ∂P, ¬ (simMin (fun t => W t ω) ∩ Icc ((2 : ℝ≥0) ^ k) (2 ^ (k + 1))).Nonempty := by
    intro k
    set c : ℝ≥0 := 2 ^ k with hc
    have hc0 : 0 < c := by positivity
    have hc2 : (2 : ℝ≥0) ^ (k + 1) = c * 2 := zpow_add_one₀ two_ne_zero k
    set r : ℝ := (Real.sqrt c)⁻¹ with hr
    have hr0 : 0 < r := inv_pos.2 (Real.sqrt_pos.2 (by exact_mod_cast hc0))
    set Y : ℝ≥0 → Ω → ℝ × ℝ := fun t ω => r • W (c * t) ω with hY
    have hYb : IsPlanarBM σ ρ Y P := MoT.Pf.S02_C0.isPlanarBM_scale hW hc0.ne'
    have hYm : ∀ t, Measurable (Y t) := fun t => (hWm _).const_smul r
    have hYc : ∀ ω, Continuous fun t => Y t ω := fun ω =>
      ((hWc ω).comp (continuous_const.mul continuous_id)).const_smul r
    have h1 : P {ω | defect 1 2 (fun t => Y t ω) = 0} = 0 :=
      ((MoT.Pf.S02_C5.identDistrib_process hYb hV hYm hVm).measure_mem_eq
        ((measurable_defect 1 2) (measurableSet_singleton 0))).trans hV0
    refine measure_mono_null ?_ h1
    intro ω hω
    obtain ⟨t, ht, ht1, ht2⟩ := not_not.1 hω
    have e : c * (c⁻¹ * t) = t := mul_inv_cancel_left₀ hc0.ne' t
    refine (defect_eq_zero_iff h12 (hYc ω)).2
      ⟨c⁻¹ * t, (simMin_scale (fun u => W u ω) hr0 hc0 _).2 (by rwa [e]), ?_, ?_⟩
    · have := mul_le_mul_of_nonneg_left ht1 (zero_le : 0 ≤ c⁻¹)
      rwa [inv_mul_cancel₀ hc0.ne'] at this
    · rw [hc2] at ht2
      have := mul_le_mul_of_nonneg_left ht2 (zero_le : 0 ≤ c⁻¹)
      rwa [inv_mul_cancel_left₀ hc0.ne'] at this
  filter_upwards [ae_all_iff.2 key, hae] with ω h h1 t ht
  have e : path Z ω = fun t => W t ω := funext fun t => (h1 t).symm
  rw [e] at ht
  by_contra h0
  obtain ⟨k, hk1, hk2⟩ := exists_mem_Ico_zpow (pos_iff_ne_zero.2 h0) (one_lt_two (α := ℝ≥0))
  exact h k ⟨t, ht, hk1, hk2.le⟩

end MoT.S02C12
