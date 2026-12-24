import MoT.Pf.S24_N1a
import MoT.Pf.S22_C2
import MoT.Pf.S02_B6
import MoT.LevRecord

/-!
# Number 24.N1 (a): the simultaneous running minima are regenerative of index `1 - p/2`

`F = simMin Z` with `(F,Z)` satisfies the hypotheses of Lemma 2.1: it is closed, unbounded and observed, scaling gives
dilation invariance, and at a stopping time in `F` the records of the path after it are the records of the increments.
The index is read off `P(F ∩ [1,1+ε] ≠ ∅)`: it is of order `ε^{p/2}` by the estimates of `S24_N1a`, and of order
`ε^{1-β}` for the closed range of a stable subordinator of index `β` (22.C2).
-/

set_option autoImplicit false

universe u

noncomputable section

namespace MoT.Pf.S24_N1

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real
open MoT.Lev InteractingSLE MoT.Pf.S02_C0 MoT.Pf.S02_C5

/-! ## The next record is a Borel function of the path -/

/-- `next` of the set of records, on the path space. -/
def nx (y : C(ℝ≥0, ℝ × ℝ)) : ℝ≥0 → ℝ≥0 := next (simMin y)

lemma measurable_nx : Measurable nx := by
  refine measurable_pi_iff.2 fun d => measurable_of_Iic fun t => ?_
  have e : (fun y => nx y d) ⁻¹' Iic t = meets d t ∪ (⋃ m : ℕ, meets d (d + m))ᶜ := by
    ext y
    have hcl : IsClosed (simMin y ∩ Ici d) :=
      (MoT.Pf.S02_C7.isClosed_simMin (z := y) y.continuous).inter isClosed_Ici
    change sInf (simMin y ∩ Ici d) ≤ t ↔ _
    constructor
    · intro h
      rcases (simMin y ∩ Ici d).eq_empty_or_nonempty with h0 | h0
      · refine Or.inr fun hm => ?_
        obtain ⟨m, v, hv, hv1⟩ := mem_iUnion.1 hm
        exact eq_empty_iff_forall_notMem.1 h0 v ⟨hv, hv1.1⟩
      · have := hcl.csInf_mem h0 (OrderBot.bddBelow _)
        exact Or.inl ⟨_, this.1, this.2, h⟩
    · rintro (⟨v, hv, hv1, hv2⟩ | h)
      · exact (csInf_le (OrderBot.bddBelow _) (show v ∈ simMin y ∩ Ici d from ⟨hv, hv1⟩)).trans hv2
      · have h0 : simMin y ∩ Ici d = ∅ := by
          refine eq_empty_of_forall_notMem fun v hv => h ?_
          obtain ⟨m, hm⟩ := exists_nat_ge v
          exact mem_iUnion.2 ⟨m, v, hv.1, hv.2, hm.trans le_add_self⟩
        rw [h0, NNReal.sInf_empty]
        exact zero_le
  rw [e]
  exact (isClosed_meets _ _).measurableSet.union
    (MeasurableSet.iUnion fun m => (isClosed_meets _ _).measurableSet).compl

lemma measurable_nx_pair : Measurable fun f : C(ℝ≥0, ℝ × ℝ) => (nx f, fun t => f t) :=
  measurable_nx.prodMk (measurable_pi_iff.2 fun t => (continuous_eval_const t).measurable)

/-! ## The hypotheses of Lemma 2.1 -/

section Regen

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ}
  {Z : ℝ≥0 → Ω → ℝ × ℝ} {𝓕 : Filtration ℝ≥0 mΩ}

lemma isRegen_simMin (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P) :
    IsRegen 𝓕 (fun ω => simMin (path Z ω)) Z P := by
  have hρ' : -1 < ρ ∧ ρ < 1 := ⟨by linarith [hρ.1], hρ.2⟩
  obtain ⟨W, hW, hW𝓕, hWc, hae⟩ := exists_good_version hZ h𝓕
  have hWm : ∀ t, Measurable (W t) := fun t => (hW𝓕.adapted t).mono (𝓕.le t) le_rfl
  have eU : ∀ᵐ ω ∂P, (nx (pathC W hWc ω), fun t => pathC W hWc ω t) = (next (simMin (path Z ω)), path Z ω) := by
    filter_upwards [hae] with ω hω
    rw [hω]
    rfl
  refine
    { null := h𝓕.null
      closed := ?_
      zero_mem := ae_of_all _ fun ω s hs => ?_
      unbdd := ?_
      dilation := fun c hc => ?_
      observed := fun s t _ => ⟨_, measurableSet_meets_path hW𝓕 hWc s t, ?_⟩
      adapted := h𝓕.adapted
      cadlag := ?_
      zero := MoT.Pf.S02_C0.ae_eval_zero hZ
      restart := fun S hS hSF => ?_ }
  · filter_upwards [hZ.cont] with ω hω
    exact MoT.Pf.S02_C7.isClosed_simMin hω
  · rw [nonpos_iff_eq_zero.1 hs]
    exact ⟨le_rfl, le_rfl⟩
  · filter_upwards [ae_unbounded hσ hρ hW hW𝓕 hWc, hae] with ω h h1
    rwa [h1]
  · have hc' : c⁻¹ ≠ 0 := inv_ne_zero hc.ne'
    set k : ℝ := (Real.sqrt (c⁻¹ : ℝ≥0))⁻¹ with hk
    have hk0 : 0 < k := by
      rw [hk]
      refine inv_pos.2 (Real.sqrt_pos.2 ?_)
      exact_mod_cast pos_iff_ne_zero.2 hc'
    set Y : ℝ≥0 → Ω → ℝ × ℝ := fun t ω => k • W (c⁻¹ * t) ω with hYdef
    have hY : IsPlanarBM σ ρ Y P := isPlanarBM_scale hW hc'
    have hYm : ∀ t, Measurable (Y t) := fun t => (hWm _).const_smul k
    have hYc : ∀ ω, Continuous fun t => Y t ω := fun ω =>
      ((hWc ω).comp (continuous_const.mul continuous_id)).const_smul k
    have h := (identDistrib_pathC hY hW hYm hWm hYc hWc).comp measurable_nx
    have eY : ∀ᵐ ω ∂P, nx (pathC Y hYc ω) = next ((fun t => c * t) '' simMin (path Z ω)) := by
      filter_upwards [hae] with ω hω
      have e : simMin (pathC Y hYc ω) = (fun t => c * t) '' simMin (path W ω) := by
        ext t
        have e1 := MoT.Pf.S02_C7.simMin_scale (path W ω) hk0 (inv_pos.2 hc) t
        refine e1.trans ⟨fun ht => ⟨c⁻¹ * t, ht, mul_inv_cancel_left₀ hc.ne' t⟩, ?_⟩
        rintro ⟨v, hv, rfl⟩
        rwa [inv_mul_cancel_left₀ hc.ne']
      rw [hω]
      exact congrArg next e
    have eW : ∀ᵐ ω ∂P, nx (pathC W hWc ω) = next (simMin (path Z ω)) := by
      filter_upwards [hae] with ω hω
      rw [hω]
      rfl
    exact (IdentDistrib.of_ae_eq h.aemeasurable_fst eY).symm.trans
      (h.trans (IdentDistrib.of_ae_eq h.aemeasurable_snd eW))
  · filter_upwards [hae] with ω hω
    refine propext ?_
    change (simMin (path Z ω) ∩ Icc s t).Nonempty ↔ (simMin (path W ω) ∩ Icc s t).Nonempty
    rw [hω]
  · filter_upwards [hZ.cont] with ω hω
    exact hω.isCadlag
  · obtain ⟨hY, hY𝓕, hind⟩ := isPlanarBM_restart hσ hρ' hW hW𝓕 hWc S hS
    set Y : ℝ≥0 → Ω → ℝ × ℝ := fun u ω => W (S ω + u) ω - W (S ω) ω with hYdef
    have hYm : ∀ t, Measurable (Y t) := fun t =>
      (hY𝓕.adapted t).mono ((InteractingSLE.Sec2.Restart.restartFiltration 𝓕 S hS).le t) le_rfl
    have hYc : ∀ ω, Continuous fun t => Y t ω := fun ω =>
      ((hWc ω).comp (continuous_const.add continuous_id)).sub continuous_const
    have h := (identDistrib_pathC hY hW hYm hWm hYc hWc).comp measurable_nx_pair
    set V : Ω → (ℝ≥0 → ℝ≥0) × (ℝ≥0 → ℝ × ℝ) := fun ω =>
      (next (shiftSet (simMin (path Z ω)) (S ω)), fun t => Z (S ω + t) ω - Z (S ω) ω) with hV
    have eV : ∀ᵐ ω ∂P, V ω = (nx (pathC Y hYc ω), fun t => pathC Y hYc ω t) := by
      filter_upwards [hae, hSF] with ω hω hmem
      have e1 : ∀ t, Z t ω = W t ω := fun t => congrFun hω t
      have hmem' : S ω ∈ simMin (path W ω) := hω ▸ hmem
      have hs : shiftSet (simMin (path W ω)) (S ω) = simMin (pathC Y hYc ω) := by
        ext t
        constructor
        · intro ht s hs
          have h1 : (W (S ω + t) ω).1 ≤ (W (S ω + s) ω).1 ∧ (W (S ω + t) ω).2 ≤ (W (S ω + s) ω).2 :=
            ht (S ω + s) (add_le_add le_rfl hs)
          change (W (S ω + t) ω).1 - (W (S ω) ω).1 ≤ (W (S ω + s) ω).1 - (W (S ω) ω).1 ∧
            (W (S ω + t) ω).2 - (W (S ω) ω).2 ≤ (W (S ω + s) ω).2 - (W (S ω) ω).2
          exact ⟨sub_le_sub_right h1.1 _, sub_le_sub_right h1.2 _⟩
        · intro ht
          exact MoT.Pf.S02_C7.add_mem_simMin hmem' ht
      simp only [hV, hω]
      rw [hs]
      refine Prod.ext rfl (funext fun t => ?_)
      change _ = W (S ω + t) ω - W (S ω) ω
      simp only [e1]
    refine ⟨(IdentDistrib.of_ae_eq h.aemeasurable_fst (eV.mono fun ω h => h.symm)).symm.trans
      (h.trans (IdentDistrib.of_ae_eq h.aemeasurable_snd eU)), fun G' hG' A hA => ?_⟩
    change P (G' ∩ V ⁻¹' A) = P G' * P (V ⁻¹' A)
    set V' : Ω → (ℝ≥0 → ℝ≥0) × (ℝ≥0 → ℝ × ℝ) := fun ω => (nx (pathC Y hYc ω), fun t => pathC Y hYc ω t) with hV'
    have hVA : V ⁻¹' A =ᵐ[P] V' ⁻¹' A := by
      filter_upwards [eV] with ω hω
      show (V ω ∈ A) = (V' ω ∈ A)
      rw [hω]
    have hGA : (G' ∩ V ⁻¹' A : Set Ω) =ᵐ[P] (G' ∩ V' ⁻¹' A : Set Ω) := by
      filter_upwards [eV] with ω hω
      show (ω ∈ G' ∧ V ω ∈ A) = (ω ∈ G' ∧ V' ω ∈ A)
      rw [hω]
    rw [measure_congr hVA, measure_congr hGA]
    obtain ⟨B, hB, hBA⟩ := measurableSpace_le_comap_coe _ (measurable_nx_pair hA)
    refine (Indep_iff _ _ _).1 hind G' (V' ⁻¹' A) hG' ⟨B, hB, ?_⟩
    show (fun ω (u : ℝ≥0) => W (S ω + u) ω - W (S ω) ω) ⁻¹' B =
      pathC Y hYc ⁻¹' ((fun f => (nx f, fun t => f t)) ⁻¹' A)
    rw [← hBA]
    rfl

/-! ## The index -/

/-- Comparison of two powers near zero. -/
lemma le_of_rpow_le {a b c C ε₀ : ℝ} (hc : 0 < c) (hε₀ : 0 < ε₀)
    (h : ∀ ε : ℝ, 0 < ε → ε < ε₀ → c * ε ^ a ≤ C * ε ^ b) : b ≤ a := by
  by_contra hab
  rw [not_le] at hab
  have h0 : Tendsto (fun ε : ℝ => C * ε ^ (b - a)) (𝓝[>] 0) (𝓝 0) := by
    have h1 := (Real.continuousAt_rpow_const (0 : ℝ) (b - a) (Or.inr (sub_pos.2 hab).le)).tendsto
    rw [Real.zero_rpow (sub_pos.2 hab).ne'] at h1
    simpa only [mul_zero] using (h1.mono_left nhdsWithin_le_nhds).const_mul C
  have h2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, c ≤ C * ε ^ (b - a) := by
    filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
    have h3 := h ε hε.1 hε.2
    have h4 : 0 < ε ^ a := Real.rpow_pos_of_pos hε.1 a
    refine le_of_mul_le_mul_right (h3.trans_eq ?_) h4
    rw [mul_assoc, ← Real.rpow_add hε.1, sub_add_cancel]
  exact not_le.2 hc (ge_of_tendsto h0 h2)

lemma expo_mem (hρ : 0 < ρ ∧ ρ < 1) : expo ρ ∈ Ioo (1 : ℝ) 2 := by
  have hθ := MoT.Pf.S02_C0.angle_mem (ρ := ρ) ⟨by linarith [hρ.1], hρ.2⟩
  have h1 : angle ρ = π - Real.arccos ρ := by rw [angle, Real.arccos_neg]
  have h2 := Real.arccos_lt_pi_div_two.2 hρ.1
  refine ⟨?_, ?_⟩
  · rw [expo, lt_div_iff₀ hθ.1, one_mul]
    exact hθ.2
  · rw [expo, div_lt_iff₀ hθ.1]
    linarith

lemma index (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P)
    {β : ℝ} {ℓ : ℝ≥0 → Ω → ℝ≥0} (hβ : 0 < β ∧ β ≤ 1)
    (hℓ : IsLocalTime 𝓕 (fun ω => simMin (path Z ω)) Z β ℓ P) : β = 1 - expo ρ / 2 := by
  obtain ⟨W, hW, hW𝓕, hWc, hae⟩ := exists_good_version hZ h𝓕
  obtain ⟨C, -, hle⟩ := meets_le hσ hρ hW hW𝓕 hWc
  obtain ⟨c, ε₀, hc, hε₀, hge⟩ := meets_ge hσ hρ hW hW𝓕 hWc
  have hp := expo_mem hρ
  set T : ℝ≥0 → Ω → ℝ := fun v ω => (invR (path ℓ ω) v : ℝ) with hT
  have hcl : ∀ᵐ ω ∂P, closure (range fun v => T v ω)
      = ((↑) : ℝ≥0 → ℝ) '' simMin (path W ω) := by
    filter_upwards [hℓ.range, hae] with ω h1 h2
    rw [← h2, h1, ← NNReal.isClosedEmbedding_coe.closure_image_eq, ← range_comp]
    rfl
  have hev : ∀ ε : ℝ, 0 < ε → {ω | (closure (range fun v => T v ω) ∩ Icc 1 (1 + ε)).Nonempty}
      =ᵐ[P] (pathC W hWc ⁻¹' meets 1 (1 + ε.toNNReal) : Set Ω) := by
    intro ε hε
    filter_upwards [hcl] with ω h
    refine propext ?_
    change (closure (range fun v => T v ω) ∩ Icc 1 (1 + ε)).Nonempty ↔
      (simMin (path W ω) ∩ Icc 1 (1 + ε.toNNReal)).Nonempty
    have e : ((↑) : ℝ≥0 → ℝ) ⁻¹' Icc 1 (1 + ε) = Icc 1 (1 + ε.toNNReal) := by
      ext t
      simp only [mem_preimage, mem_Icc, ← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_one,
        Real.coe_toNNReal ε hε.le]
    rw [h, ← e]
    exact ⟨fun ⟨x, ⟨t, ht, htx⟩, hx⟩ => ⟨t, ht, show (t : ℝ) ∈ Icc 1 (1 + ε) from htx ▸ hx⟩,
      fun ⟨t, ht, hx⟩ => ⟨t, ⟨t, ht, rfl⟩, hx⟩⟩
  have hcoe : ∀ ε : ℝ, 0 < ε → (ε.toNNReal : ℝ) = ε := fun ε hε => Real.coe_toNNReal ε hε.le
  have hup : ∀ ε : ℝ, 0 < ε →
      P.real (pathC W hWc ⁻¹' meets 1 (1 + ε.toNNReal)) ≤ C * ε ^ (expo ρ / 2) := by
    intro ε hε
    have := hle ε.toNNReal (Real.toNNReal_pos.2 hε)
    rwa [hcoe ε hε] at this
  have hlo : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      c * ε ^ (expo ρ / 2) ≤ P.real (pathC W hWc ⁻¹' meets 1 (1 + ε.toNNReal)) := by
    intro ε hε h
    have := hge ε.toNNReal (Real.toNNReal_pos.2 hε) (by rwa [hcoe ε hε])
    rwa [hcoe ε hε] at this
  rcases hβ.2.lt_or_eq with h1 | rfl
  · obtain ⟨c₂, C₂, hc₂, -, h⟩ := MoT.Pf.S22_C2.overshoot.{u} (β := β) ⟨hβ.1, h1⟩
    have h' := fun ε hε (hε2 : ε < 1 / 2) => h P 1 T one_pos hℓ.sub ε hε hε2
    have a1 : expo ρ / 2 ≤ 1 - β := by
      refine le_of_rpow_le hc₂ (ε₀ := 1 / 2) (C := C) (by norm_num) fun ε hε hε2 => ?_
      refine (h' ε hε hε2).1.trans ?_
      rw [measureReal_congr (hev ε hε)]
      exact hup ε hε
    have a2 : 1 - β ≤ expo ρ / 2 := by
      refine le_of_rpow_le hc (ε₀ := min (1 / 2) ε₀) (C := C₂) (lt_min (by norm_num) hε₀) fun ε hε hε2 => ?_
      refine (hlo ε hε (hε2.le.trans (min_le_right _ _))).trans ?_
      rw [← measureReal_congr (hev ε hε)]
      exact (h' ε hε (hε2.trans_le (min_le_left _ _))).2
    linarith
  · exfalso
    have hT1 : ∀ᵐ ω ∂P, T 1 ω = 1 := by
      have hm : AEMeasurable (T 1) P := hℓ.sub.meas 1
      have hT0 : ∀ ω, 0 ≤ T 1 ω := fun ω => NNReal.coe_nonneg _
      have hint : ∀ q : ℝ, 0 ≤ q → Integrable (fun ω => Real.exp (-q * T 1 ω)) P := by
        intro q hq
        refine Integrable.of_bound (Real.measurable_exp.comp_aemeasurable
          (hm.const_mul _)).aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
        rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_one_iff, neg_mul, neg_nonpos]
        exact mul_nonneg hq (hT0 ω)
      have hL : ∀ q : ℝ, 0 ≤ q → ∫ ω, Real.exp (-q * T 1 ω) ∂P = Real.exp (-q) := by
        intro q hq
        rw [hℓ.sub.laplace 1 q hq, NNReal.coe_one, one_mul, one_mul, Real.rpow_one]
      have e : (fun ω => (Real.exp (-1 * T 1 ω) - Real.exp (-1)) ^ 2) = fun ω =>
          Real.exp (-2 * T 1 ω) - 2 * Real.exp (-1) * Real.exp (-1 * T 1 ω) + Real.exp (-1) ^ 2 := by
        funext ω
        have : Real.exp (-2 * T 1 ω) = Real.exp (-1 * T 1 ω) ^ 2 := by
          rw [sq, ← Real.exp_add]
          ring_nf
        rw [this]
        ring
      have hi : Integrable (fun ω => (Real.exp (-1 * T 1 ω) - Real.exp (-1)) ^ 2) P := by
        rw [e]
        exact ((hint 2 zero_le_two).sub ((hint 1 zero_le_one).const_mul _)).add (integrable_const _)
      have h0 : ∫ ω, (Real.exp (-1 * T 1 ω) - Real.exp (-1)) ^ 2 ∂P = 0 := by
        have h3 := (hint 1 zero_le_one).const_mul (2 * Real.exp (-1))
        rw [e, integral_add _ (integrable_const _), integral_sub (hint 2 zero_le_two) h3, integral_const_mul,
          integral_const, probReal_univ, one_smul, hL 2 zero_le_two, hL 1 zero_le_one]
        · have : Real.exp (-2) = Real.exp (-1) ^ 2 := by
            rw [sq, ← Real.exp_add]
            norm_num
          rw [this]
          ring
        · exact (hint 2 zero_le_two).sub h3
      filter_upwards [(integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) hi).1 h0] with ω h
      have h2 := Real.exp_injective (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h))
      linarith
    have h1 : ∀ ε : ℝ, 0 < ε → P.real (pathC W hWc ⁻¹' meets 1 (1 + ε.toNNReal)) = 1 := by
      intro ε hε
      rw [← measureReal_congr (hev ε hε)]
      refine (measureReal_congr (eventuallyEq_univ.2 ?_)).trans probReal_univ
      filter_upwards [hT1] with ω h
      exact ⟨1, subset_closure ⟨1, h⟩, le_rfl, le_add_of_nonneg_right hε.le⟩
    have a : expo ρ / 2 ≤ 0 := by
      refine le_of_rpow_le one_pos (ε₀ := 1) (C := C) one_pos fun ε hε _ => ?_
      rw [Real.rpow_zero, mul_one, ← h1 ε hε]
      exact hup ε hε
    linarith [hp.1]

end Regen

/-! ## The typed statements -/

variable {Ω : Type u} [mΩ : MeasurableSpace Ω]

theorem simMin_regen {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ}
    {𝓕 : Filtration ℝ≥0 mΩ} (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P) :
    IsRegen 𝓕 (fun ω => simMin (path Z ω)) Z P ∧
      ∀ (β : ℝ) (ℓ : ℝ≥0 → Ω → ℝ≥0), 0 < β ∧ β ≤ 1 → IsLocalTime 𝓕 (fun ω => simMin (path Z ω)) Z β ℓ P →
        β = 1 - expo ρ / 2 :=
  ⟨isRegen_simMin hσ hρ hZ h𝓕, fun _ _ hβ hℓ => index hσ hρ hZ h𝓕 hβ hℓ⟩

theorem simMin_localTime {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ}
    {𝓕 : Filtration ℝ≥0 mΩ} (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P) :
    (0 < 1 - expo ρ / 2 ∧ 1 - expo ρ / 2 < 1 / 2) ∧
      ∃ ℓ : ℝ≥0 → Ω → ℝ≥0, IsLocalTime 𝓕 (fun ω => simMin (path Z ω)) Z (1 - expo ρ / 2) ℓ P := by
  have hp := expo_mem hρ
  refine ⟨⟨by linarith [hp.2], by linarith [hp.1]⟩, ?_⟩
  obtain ⟨β, hβ0, hβ1, ℓ, hℓ⟩ := MoT.Pf.S02_B6.lemma_2_1 (isRegen_simMin hσ hρ hZ h𝓕)
  have e := index hσ hρ hZ h𝓕 ⟨hβ0, hβ1⟩ hℓ
  exact ⟨ℓ, e ▸ hℓ⟩

end MoT.Pf.S24_N1
