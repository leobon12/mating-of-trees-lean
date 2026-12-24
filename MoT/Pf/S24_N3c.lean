import MoT.Pf.S24_N3b
import MoT.Pf.S02_C3
import MoT.LevRecordDef

/-!
# 24.N3, part c: the identity for one continuous test function
-/

set_option autoImplicit false
noncomputable section

namespace MoT.Sec24N3

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev MoT.Sec24N2 InteractingSLE MoT.Pf.S02_C2i
open scoped NNReal ENNReal Real

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-! ## Constants and densities -/

lemma angle_mem {ρ : ℝ} (hρ : 0 < ρ ∧ ρ < 1) : angle ρ ∈ Ioo 0 π :=
  ⟨Real.arccos_pos.2 (by linarith [hρ.1]), Real.arccos_lt_pi.2 (by linarith [hρ.2])⟩

lemma harm_real_mul (p : ℝ) {δ : ℝ} (hδ : 0 < δ) (w : ℂ) : harm p ((δ : ℂ) * w) = δ ^ p * harm p w := by
  unfold harm
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le, Complex.arg_real_mul w hδ,
    Real.mul_rpow hδ.le (norm_nonneg _), mul_assoc]

lemma entrance_pos {θ t : ℝ} (hθ : θ ∈ Ioo 0 π) (ht : 0 < t) {y : ℂ} (hy : y ∈ sector θ) : 0 < entrance (π / θ) t y := by
  have hp0 : 0 < π / θ := div_pos Real.pi_pos hθ.1
  have hb : 0 < bConst (π / θ) := by
    unfold bConst
    have := Real.Gamma_pos_of_pos (show 0 < π / θ + 1 by linarith)
    have := Real.pi_pos
    positivity
  unfold entrance
  exact mul_pos (mul_pos (mul_pos hb (Real.rpow_pos_of_pos ht _)) (MoT.Pf.S02_C3.harm_pos hθ hy)) (Real.exp_pos _)

lemma integrable_entrance {θ t : ℝ} (hθ : θ ∈ Ioo 0 π) (ht : 0 < t) :
    Integrable (entrance (π / θ) t) (volume.restrict (sector θ)) := by
  have hSm := (isOpen_sector θ hθ).measurableSet
  obtain ⟨C, c, _, hc, h⟩ := MoT.Pf.S02_C3.abs_coneKernel_le_harm hθ ht le_rfl
  have hC := h t ⟨le_rfl, le_rfl⟩
  have hgauss : Integrable (fun y : ℂ => C * Real.exp (-c * ‖y‖ ^ 2)) (volume.restrict (sector θ)) :=
    ((integrable_gauss_complex hc).const_mul C).integrableOn
  refine hgauss.mono' (MoT.Pf.S02_C3.measurable_entrance _ _).aestronglyMeasurable ((ae_restrict_iff' hSm).2
    (Eventually.of_forall fun y hy => ?_))
  rw [Real.norm_eq_abs]
  exact (MoT.Pf.S02_C3.abs_entrance_le hθ ht hC hy).2

/-- The densities from the interior start `x`, divided by `h(x)`, are integrable for `‖x‖ ≤ 1`. -/
lemma integrable_ratio {θ t : ℝ} (hθ : θ ∈ Ioo 0 π) (ht : 0 < t) {x : ℂ} (hx : x ∈ sector θ) (hx1 : ‖x‖ ≤ 1) :
    Integrable (fun y => coneKernel θ t x y / harm (π / θ) x) (volume.restrict (sector θ)) := by
  obtain ⟨C, c, _, hc, h⟩ := MoT.Pf.S02_C3.abs_coneKernel_le_harm hθ ht le_rfl
  have hC := h t ⟨le_rfl, le_rfl⟩ x hx hx1
  have hh := MoT.Pf.S02_C3.harm_pos hθ hx
  have hgauss : Integrable (fun y : ℂ => C * Real.exp (-c * ‖y‖ ^ 2)) (volume.restrict (sector θ)) :=
    ((integrable_gauss_complex hc).const_mul C).integrableOn
  refine hgauss.mono' ((measurable_coneKernel hθ x).div_const _).aestronglyMeasurable (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hh, div_le_iff₀ hh]
  calc |coneKernel θ t x y| ≤ C * harm (π / θ) x * Real.exp (-c * ‖y‖ ^ 2) := hC y
    _ = C * Real.exp (-c * ‖y‖ ^ 2) * harm (π / θ) x := by ring

/-! ## Two general limit facts -/

lemma tendsto_lintegral_of_sq [IsFiniteMeasure P] (Y : ℕ → Ω → ℝ≥0∞) (Yl : Ω → ℝ≥0∞) (hY : ∀ j, Measurable (Y j))
    (hYl : Measurable Yl) (h : ∀ᵐ ω ∂P, Tendsto (fun j => Y j ω) atTop (𝓝 (Yl ω))) {K : ℝ≥0∞} (hK : K ≠ ⊤)
    (h2 : ∀ j, ∫⁻ ω, Y j ω ^ 2 ∂P ≤ K) :
    Tendsto (fun j => ∫⁻ ω, Y j ω ∂P) atTop (𝓝 (∫⁻ ω, Yl ω ∂P)) := by
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
  · have e : ∫⁻ ω, Yl ω ∂P = ∫⁻ ω, liminf (fun j => Y j ω) atTop ∂P :=
      lintegral_congr_ae (h.mono fun ω hω => hω.liminf_eq.symm)
    rw [e]
    exact lintegral_liminf_le hY
  · have key : ∀ R : ℕ, 0 < R → limsup (fun j => ∫⁻ ω, Y j ω ∂P) atTop ≤ (∫⁻ ω, Yl ω ∂P) + K / R := by
      intro R hR
      have hR0 : (R : ℝ≥0∞) ≠ 0 := by exact_mod_cast hR.ne'
      have hle : ∀ j, ∫⁻ ω, Y j ω ∂P ≤ (∫⁻ ω, min (Y j ω) R ∂P) + K / R := by
        intro j
        have pt : ∀ ω, Y j ω ≤ min (Y j ω) R + Y j ω ^ 2 / R := by
          intro ω
          rcases le_total (Y j ω) R with hle | hle
          · rw [min_eq_left hle]; exact le_self_add
          · refine le_trans ?_ le_add_self
            rw [ENNReal.le_div_iff_mul_le (Or.inl hR0) (Or.inl (ENNReal.natCast_ne_top R)), sq]
            exact mul_le_mul_right hle _
        calc ∫⁻ ω, Y j ω ∂P ≤ ∫⁻ ω, (min (Y j ω) R + Y j ω ^ 2 / R) ∂P := lintegral_mono pt
          _ = (∫⁻ ω, min (Y j ω) R ∂P) + ∫⁻ ω, Y j ω ^ 2 / R ∂P :=
            lintegral_add_left ((hY j).min measurable_const) _
          _ ≤ _ := by
            refine add_le_add le_rfl ?_
            simp only [div_eq_mul_inv]
            rw [lintegral_mul_const _ ((hY j).pow_const 2)]
            exact mul_le_mul_left (h2 j) _
      have t1 : Tendsto (fun j => ∫⁻ ω, min (Y j ω) R ∂P) atTop (𝓝 (∫⁻ ω, min (Yl ω) R ∂P)) := by
        refine tendsto_lintegral_of_dominated_convergence (fun _ => (R : ℝ≥0∞))
          (fun j => (hY j).min measurable_const) (fun j => ae_of_all _ fun ω => min_le_right _ _) ?_ ?_
        · rw [lintegral_const]; exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top R) (measure_ne_top _ _)
        · exact h.mono fun ω hω => hω.min tendsto_const_nhds
      refine (limsup_le_limsup (Eventually.of_forall hle)).trans ?_
      rw [(t1.add_const (K / R)).limsup_eq]
      exact add_le_add (lintegral_mono fun ω => min_le_left _ _) le_rfl
    have t2 : Tendsto (fun R : ℕ => (∫⁻ ω, Yl ω ∂P) + K / R) atTop (𝓝 ((∫⁻ ω, Yl ω ∂P) + 0)) := by
      refine tendsto_const_nhds.add ?_
      have := ENNReal.Tendsto.const_div (a := K) ENNReal.tendsto_nat_nhds_top (Or.inr hK)
      rwa [ENNReal.div_top] at this
    rw [add_zero] at t2
    exact ge_of_tendsto t2 (eventually_atTop.2 ⟨1, fun R hR => key R hR⟩)

/-- One sequence of widths along which the occupations converge almost surely at all rational times. -/
lemma exists_widths [IsProbabilityMeasure P] (f : ℚ≥0 → ℝ → Ω → ℝ) (g : ℚ≥0 → Ω → ℝ)
    (h : ∀ q, TendstoInMeasure P (f q) (𝓝[>] (0 : ℝ)) (g q)) :
    ∃ δ : ℕ → ℝ, (∀ j, 0 < δ j ∧ δ j ≤ 1) ∧ Tendsto δ atTop (𝓝[>] (0 : ℝ)) ∧
      ∀ᵐ ω ∂P, ∀ q, Tendsto (fun j => f q (δ j) ω) atTop (𝓝 (g q ω)) := by
  obtain ⟨e, he⟩ := exists_surjective_nat ℚ≥0
  set d : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2) with hd
  have hd0 : ∀ n, 0 < d n := fun n => by positivity
  have hdt : Tendsto d atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hd0⟩
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    refine this.congr fun n => ?_
    simp only [hd, Function.comp]
    push_cast
    ring
  have hm : ∀ k (ε : ℝ), 0 < ε → Tendsto (fun n => P {ω | ε ≤ dist (f (e k) (d n) ω) (g (e k) ω)}) atTop (𝓝 0) :=
    fun k ε hε => (tendstoInMeasure_iff_dist.1 (h (e k)) ε hε).comp hdt
  have hch : ∀ j : ℕ, ∃ n, j ≤ n ∧ ∀ k ∈ Finset.range (j + 1),
      P {ω | 1 / ((j : ℝ) + 1) ≤ dist (f (e k) (d n) ω) (g (e k) ω)} ≤ (2⁻¹ : ℝ≥0∞) ^ j / ((j : ℝ≥0∞) + 1) := by
    intro j
    have hpos : (0 : ℝ≥0∞) < (2⁻¹ : ℝ≥0∞) ^ j / ((j : ℝ≥0∞) + 1) :=
      ENNReal.div_pos (ENNReal.pow_ne_zero (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top) _)
        (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top j, ENNReal.one_ne_top⟩)
    have hev : ∀ᶠ n in atTop, j ≤ n ∧ ∀ k ∈ Finset.range (j + 1),
        P {ω | 1 / ((j : ℝ) + 1) ≤ dist (f (e k) (d n) ω) (g (e k) ω)} ≤ (2⁻¹ : ℝ≥0∞) ^ j / ((j : ℝ≥0∞) + 1) := by
      refine (eventually_ge_atTop j).and ((Finset.eventually_all _).2 fun k _ => ?_)
      exact (hm k _ (by positivity)).eventually (eventually_le_nhds hpos)
    exact hev.exists
  choose n hn hnP using hch
  refine ⟨fun j => d (n j), fun j => ⟨hd0 _, ?_⟩, hdt.comp (tendsto_atTop_mono hn tendsto_id), ?_⟩
  · rw [hd]
    refine (div_le_one (by positivity)).2 ?_
    have : (0 : ℝ) ≤ (n j : ℝ) := Nat.cast_nonneg _
    linarith
  set A : ℕ → Set Ω := fun j =>
    ⋃ k ∈ Finset.range (j + 1), {ω | 1 / ((j : ℝ) + 1) ≤ dist (f (e k) (d (n j)) ω) (g (e k) ω)} with hA
  have hPA : ∀ j, P (A j) ≤ (2⁻¹ : ℝ≥0∞) ^ j := by
    intro j
    refine (measure_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_sum (hnP j)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    exact ENNReal.mul_div_cancel (by positivity) (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top j, ENNReal.one_ne_top⟩)
  have hsum : ∑' j, P (A j) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hPA)
    rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.ofNat_ne_top
  filter_upwards [ae_eventually_notMem hsum] with ω hω q
  obtain ⟨k, rfl⟩ := he q
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [hω, eventually_ge_atTop k] with j hj hk
  simp only [hA, mem_iUnion, not_exists, mem_setOf_eq, not_le] at hj
  exact (hj k (Finset.mem_range.2 (by omega))).le

/-! ## The sets of near minima -/

lemma measurableSet_nearMin {Z : ℝ≥0 → Ω → ℝ × ℝ} (hc : ∀ ω, Continuous fun t => Z t ω) (hm : ∀ t, Measurable (Z t))
    (δ : ℝ) : MeasurableSet {q : Ω × ℝ≥0 | q.2 ∈ nearMin (path Z q.1) δ} := by
  have hZj : Measurable fun p : ℝ≥0 × Ω => Z p.1 p.2 :=
    (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable (u := Z) hc fun t =>
      (hm t).stronglyMeasurable).measurable
  set h : Ω × ℝ≥0 → ℝ≥0 → ℝ := fun q u =>
    max ((Z q.2 q.1).1 - (Z (u * q.2) q.1).1) ((Z q.2 q.1).2 - (Z (u * q.2) q.1).2) with hh
  have hhm : ∀ u, Measurable fun q => h q u := fun u => by
    have h1 : Measurable fun q : Ω × ℝ≥0 => Z q.2 q.1 := hZj.comp (measurable_snd.prodMk measurable_fst)
    have h2 : Measurable fun q : Ω × ℝ≥0 => Z (u * q.2) q.1 :=
      hZj.comp ((measurable_snd.const_mul u).prodMk measurable_fst)
    exact (h1.fst.sub h2.fst).max (h1.snd.sub h2.snd)
  have hhc : ∀ q, Continuous (h q) := fun q => by
    have c2 : Continuous fun u => Z (u * q.2) q.1 := (hc q.1).comp (continuous_id.mul continuous_const)
    exact (continuous_const.sub c2.fst).max (continuous_const.sub c2.snd)
  have hmem : ∀ q : Ω × ℝ≥0, q.2 ∈ nearMin (path Z q.1) δ ↔ ∀ u ∈ Icc (0 : ℝ≥0) 1, h q u < δ := by
    intro q
    constructor
    · intro H u hu
      have := H (u * q.2) (mul_le_of_le_one_left zero_le hu.2)
      exact max_lt this.1 this.2
    · intro H r hr
      have hu : r / q.2 ∈ Icc (0 : ℝ≥0) 1 := ⟨zero_le, div_le_one_of_le₀ hr zero_le⟩
      have e : r / q.2 * q.2 = r := by
        rcases eq_or_ne q.2 0 with h0 | h0
        · rw [h0] at hr ⊢
          rw [nonpos_iff_eq_zero.1 hr, mul_zero]
        · exact div_mul_cancel₀ _ h0
      have := H _ hu
      simp only [hh, e] at this
      exact max_lt_iff.1 this
  have : Nonempty (Icc (0 : ℝ≥0) 1) := ⟨⟨0, le_rfl, zero_le_one⟩⟩
  set D := TopologicalSpace.denseSeq (Icc (0 : ℝ≥0) 1) with hD
  have e : {q : Ω × ℝ≥0 | q.2 ∈ nearMin (path Z q.1) δ}
      = ⋃ n : ℕ, ⋂ i : ℕ, {q | h q (D i) ≤ δ - 1 / ((n : ℝ) + 1)} := by
    ext q
    simp only [mem_setOf_eq, mem_iUnion, mem_iInter, hmem]
    constructor
    · intro H
      obtain ⟨u₀, hu₀, hmax⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := 1)).exists_isMaxOn
        ⟨0, le_rfl, zero_le_one⟩ (hhc q).continuousOn
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (H u₀ hu₀))
      refine ⟨n, fun i => ?_⟩
      have : h q (D i) ≤ h q u₀ := hmax (D i).2
      linarith
    · rintro ⟨n, H⟩ u hu
      have hcl : IsClosed {v : Icc (0 : ℝ≥0) 1 | h q v ≤ δ - 1 / ((n : ℝ) + 1)} :=
        isClosed_le ((hhc q).comp continuous_subtype_val) continuous_const
      have := (TopologicalSpace.denseRange_denseSeq (Icc (0 : ℝ≥0) 1)).induction_on
        (p := fun v : Icc (0 : ℝ≥0) 1 => h q v ≤ δ - 1 / ((n : ℝ) + 1)) ⟨u, hu⟩ hcl H
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  rw [e]
  exact MeasurableSet.iUnion fun n => MeasurableSet.iInter fun i => measurableSet_le (hhm _) measurable_const

/-! ## The identity for one test function -/

/-- The paths which stay in the sector. -/
def live (θ : ℝ) : Set C(ℝ≥0, ℂ) := {f | ∀ u, f u ∈ sector θ}

lemma measurableSet_live {θ : ℝ} (hθ : θ ∈ Ioo 0 π) : MeasurableSet (live θ) := by
  have e : live θ = ⋂ n : ℕ, {f : C(ℝ≥0, ℂ) | MapsTo f (Icc 0 (n : ℝ≥0)) (sector θ)} := by
    ext f
    simp only [live, mem_setOf_eq, mem_iInter]
    constructor
    · intro h n u _
      exact h u
    · intro h u
      obtain ⟨n, hn⟩ := exists_nat_ge u
      exact h n ⟨zero_le, hn⟩
  rw [e]
  exact MeasurableSet.iInter fun n =>
    (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc (isOpen_sector θ hθ)).measurableSet

lemma stopAdd_mem_live (θ : ℝ) (t : ℝ≥0) (y : ℂ) (w : C(ℝ≥0, ℂ)) :
    stopAdd t y w ∈ live θ ↔ ∀ u ≤ t, y + w u ∈ sector θ := by
  constructor
  · intro h u hu
    have := h u
    change y + w (min u t) ∈ sector θ at this
    rwa [min_eq_left hu] at this
  · intro h u
    exact h _ (min_le_right _ _)

lemma continuous_stopAdd' (s : ℝ≥0) :
    Continuous fun p : ℝ≥0 × ℂ × C(ℝ≥0, ℂ) => stopAdd (p.1 - s) p.2.1 p.2.2 := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  change Continuous fun q : (ℝ≥0 × ℂ × C(ℝ≥0, ℂ)) × ℝ≥0 => q.1.2.1 + q.1.2.2 (min q.2 (q.1.1 - s))
  refine (continuous_fst.comp (continuous_snd.comp continuous_fst)).add ?_
  refine ContinuousEval.continuous_eval.comp
    ((continuous_snd.comp (continuous_snd.comp continuous_fst)).prodMk ?_)
  exact continuous_snd.min ((continuous_fst.comp continuous_fst).sub continuous_const)

/-- The path `E` on `[s,T]`. -/
def win (σ ρ : ℝ) (Z : ℝ≥0 → Ω → ℝ × ℝ) (hc : ∀ ω, Continuous fun t => Z t ω) (s : ℝ≥0) (ω : Ω) (T : ℝ≥0) :
    C(ℝ≥0, ℂ) :=
  ⟨fun u => whiten σ ρ (Z (T - (s + min u (T - s))) ω - Z T ω),
    (MoT.Pf.S02_C0.continuous_whiten σ ρ).comp
      (((hc ω).comp (continuous_const.sub (continuous_const.add (continuous_id.min continuous_const)))).sub
        continuous_const)⟩

lemma window_backPath (σ ρ : ℝ) {Z : ℝ≥0 → Ω → ℝ × ℝ} (hc : ∀ ω, Continuous fun t => Z t ω) (s : ℝ≥0) (ω : Ω)
    (T : ℝ≥0) : window (backPath σ ρ (path Z ω) T) s (T - s) = win σ ρ Z hc s ω T := by
  have : Continuous fun u => backPath σ ρ (path Z ω) T (s + min u (T - s)) := (win σ ρ Z hc s ω T).continuous
  simp only [window, toC, dite_eq_left this]
  rfl

lemma continuous_win (σ ρ : ℝ) {Z : ℝ≥0 → Ω → ℝ × ℝ} (hc : ∀ ω, Continuous fun t => Z t ω) (s : ℝ≥0) (ω : Ω) :
    Continuous (win σ ρ Z hc s ω) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  change Continuous fun q : ℝ≥0 × ℝ≥0 => whiten σ ρ (Z (q.1 - (s + min q.2 (q.1 - s))) ω - Z q.1 ω)
  refine (MoT.Pf.S02_C0.continuous_whiten σ ρ).comp
    (((hc ω).comp (continuous_fst.sub (continuous_const.add ?_))).sub ((hc ω).comp continuous_fst))
  exact continuous_snd.min (continuous_fst.sub continuous_const)

lemma measurable_win (σ ρ : ℝ) {Z : ℝ≥0 → Ω → ℝ × ℝ} (hc : ∀ ω, Continuous fun t => Z t ω)
    (hm : ∀ t, Measurable (Z t)) (s : ℝ≥0) : Measurable fun q : Ω × ℝ≥0 => win σ ρ Z hc s q.1 q.2 := by
  have hZj : Measurable fun p : ℝ≥0 × Ω => Z p.1 p.2 :=
    (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable (u := Z) hc fun t =>
      (hm t).stronglyMeasurable).measurable
  refine ContinuousMap.measurable_iff_eval.2 fun u => ?_
  have h1 : Measurable fun q : Ω × ℝ≥0 => Z (q.2 - (s + min u (q.2 - s))) q.1 := by
    have h0 : Measurable fun q : Ω × ℝ≥0 => q.2 - (s + min u (q.2 - s)) :=
      (show Continuous fun T : ℝ≥0 => T - (s + min u (T - s)) from
        continuous_id.sub (continuous_const.add (continuous_const.min (continuous_id.sub continuous_const)))).measurable.comp
        measurable_snd
    exact hZj.comp (h0.prodMk measurable_fst)
  have h2 : Measurable fun q : Ω × ℝ≥0 => Z q.2 q.1 := hZj.comp (measurable_snd.prodMk measurable_fst)
  exact (MoT.Pf.S02_C0.continuous_whiten σ ρ).measurable.comp (h1.sub h2)

set_option maxHeartbeats 1600000 in
theorem core [IsProbabilityMeasure P] {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) {Z : ℝ≥0 → Ω → ℝ × ℝ}
    (hZ : IsPlanarBM σ ρ Z P) (hm : ∀ t, Measurable (Z t)) (hc : ∀ ω, Continuous fun t => Z t ω) (h0 : ∀ ω, Z 0 ω = 0)
    {ℓ : Ω → ℝ≥0 → ℝ≥0} (hℓ : ∀ ω, GoodClock (ℓ ω)) (hℓm : ∀ t, Measurable fun ω => ℓ ω t) {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hT : ∀ t : ℝ≥0, TendstoInMeasure P (fun δ ω => occ (expo ρ) (path Z ω) δ t) (𝓝[>] (0 : ℝ))
      (fun ω => C₀ * (ℓ ω t : ℝ)))
    (h2 : ∀ M : ℝ≥0, ∃ K : ℝ≥0∞, K < ⊤ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∫⁻ ω, ENNReal.ofReal (occ (expo ρ) (path Z ω) δ M ^ 2) ∂P ≤ K)
    {s : ℝ≥0} (hs : 0 < s) (F : ℝ≥0 × C(ℝ≥0, ℂ) → ℝ≥0) (hF : Continuous F) {B : ℝ≥0} (hFB : ∀ q, F q ≤ B) {b : ℕ}
    (hb : 0 < b) (hFs : ∀ T w, T ≤ s → F (T, w) = 0) (hFb : ∀ T w, (b : ℝ≥0) ≤ T → F (T, w) = 0) :
    ENNReal.ofReal C₀ * ∫⁻ ω, ∫⁻ T, F (T, window (backPath σ ρ (path Z ω) T) s (T - s)) ∂clockMeas (ℓ ω) ∂P
      = ENNReal.ofReal (harm (expo ρ) (whiten σ ρ (1, 1))) *
        ∫⁻ T in Ioi s, (∫⁻ y in sector (angle ρ), ENNReal.ofReal (entrance (expo ρ) s y) *
          killedInt (angle ρ) (T - s) y (fun x => (F (T, x) : ℝ≥0∞))) ∂leb := by
  have hθ := angle_mem hρ
  have hρ' : -1 < ρ ∧ ρ < 1 := ⟨by linarith [hρ.1], hρ.2⟩
  set θ : ℝ := angle ρ with hθdef
  have hp : expo ρ = π / θ := rfl
  set w0 : ℂ := whiten σ ρ (1, 1) with hw0
  have hw : w0 ∈ sector θ := (whiten_mem_sector_iff hσ hρ' hθ _).2 ⟨one_pos, one_pos⟩
  have hSm := (isOpen_sector θ hθ).measurableSet
  have hsr : (0 : ℝ) < s := by exact_mod_cast hs
  have hharm0 : 0 < harm (π / θ) w0 := MoT.Pf.S02_C3.harm_pos hθ hw
  obtain ⟨δ, hδ, hδt, hae⟩ := exists_widths (P := P)
    (fun q δ ω => occ (expo ρ) (path Z ω) δ (q : ℝ≥0)) (fun q ω => C₀ * (ℓ ω q : ℝ)) (fun q => hT q)
  -- the test function along the path
  set G : Ω → ℝ≥0 → ℝ≥0 := fun ω T => F (T, win σ ρ Z hc s ω T) with hG
  have Gm : Measurable fun q : Ω × ℝ≥0 => (G q.1 q.2 : ℝ≥0∞) :=
    measurable_coe_nnreal_ennreal.comp
      (hF.measurable.comp (measurable_snd.prodMk (measurable_win σ ρ hc hm s)))
  have Gc : ∀ ω, Continuous fun T => (G ω T : ℝ) := fun ω =>
    NNReal.continuous_coe.comp (hF.comp (continuous_id.prodMk (continuous_win σ ρ hc s ω)))
  have eW : ∀ ω T, F (T, window (backPath σ ρ (path Z ω) T) s (T - s)) = G ω T := fun ω T => by
    rw [hG, window_backPath σ ρ hc]
  simp only [eW]
  -- the approximating measures
  set μ : ℕ → Ω → Measure ℝ≥0 := fun j ω =>
    ENNReal.ofReal (δ j ^ (-expo ρ)) • leb.restrict (nearMin (path Z ω) (δ j)) with hμ
  have Am : ∀ j, MeasurableSet {q : Ω × ℝ≥0 | q.2 ∈ nearMin (path Z q.1) (δ j)} := fun j =>
    measurableSet_nearMin hc hm (δ j)
  have Aω : ∀ j ω, MeasurableSet (nearMin (path Z ω) (δ j)) := fun j ω => measurable_prodMk_left (Am j)
  have lebfin : ∀ t : ℝ≥0, leb (Iic t) ≠ ⊤ := fun t => by
    refine ne_top_of_le_ne_top ?_ (measure_mono (Iic_subset_Iio.2 (lt_add_one t)))
    rw [leb_Iio]; exact ENNReal.coe_ne_top
  have μfin : ∀ j ω t, μ j ω (Iic t) ≠ ⊤ := fun j ω t => by
    simp only [hμ, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top (lebfin t) (Measure.restrict_apply_le _ _))
  have μocc : ∀ j ω t, (μ j ω).real (Iic t) = occ (expo ρ) (path Z ω) (δ j) t := fun j ω t => by
    simp only [hμ, measureReal_def, Measure.smul_apply, smul_eq_mul, occ]
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg (hδ j).1.le _),
      Measure.restrict_apply measurableSet_Iic, inter_comm]
  have Gsupp : ∀ ω, (Function.support fun T => (G ω T : ℝ≥0∞)) ⊆ Iic (b : ℝ≥0) := fun ω T hT' => by
    by_contra h
    refine hT' ?_
    simp only [hG, hFb T _ (not_le.1 h).le, ENNReal.coe_zero]
  have bound : ∀ (ν : Measure ℝ≥0) ω, ∫⁻ T, (G ω T : ℝ≥0∞) ∂ν ≤ B * ν (Iic (b : ℝ≥0)) := fun ν ω => by
    rw [← setLIntegral_eq_of_support_subset (Gsupp ω)]
    refine (lintegral_mono fun T => ?_).trans_eq (setLIntegral_const _ _)
    exact ENNReal.coe_le_coe.2 (hFB _)
  have toR : ∀ (ν : Measure ℝ≥0) ω, ν (Iic (b : ℝ≥0)) ≠ ⊤ →
      ∫⁻ T, (G ω T : ℝ≥0∞) ∂ν = ENNReal.ofReal (∫ T, (G ω T : ℝ) ∂ν) := by
    intro ν ω hν
    refine lintegral_coe_eq_integral _ ?_
    have hon : IntegrableOn (fun T => (G ω T : ℝ)) (Iic (b : ℝ≥0)) ν :=
      IntegrableOn.of_bound hν.lt_top (Gc ω).aestronglyMeasurable (B : ℝ)
        (ae_of_all _ fun T => by
          rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
          exact_mod_cast hFB _)
    refine hon.integrable_of_forall_notMem_eq_zero fun T hT' => ?_
    simp only [hG, hFb T _ (not_le.1 hT').le, NNReal.coe_zero]
  set Y : ℕ → Ω → ℝ≥0∞ := fun j ω => ∫⁻ T, (G ω T : ℝ≥0∞) ∂μ j ω with hY
  set Yl : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal C₀ * ∫⁻ T, (G ω T : ℝ≥0∞) ∂clockMeas (ℓ ω) with hYl
  have eY : ∀ j ω, Y j ω = ENNReal.ofReal (δ j ^ (-expo ρ)) *
      ∫⁻ T, {q : Ω × ℝ≥0 | q.2 ∈ nearMin (path Z q.1) (δ j)}.indicator (fun q => (G q.1 q.2 : ℝ≥0∞)) (ω, T) ∂leb := by
    intro j ω
    simp only [hY, hμ, lintegral_smul_measure, smul_eq_mul]
    rw [← lintegral_indicator (Aω j ω)]
    rfl
  have Ym : ∀ j, Measurable (Y j) := fun j => by
    rw [show Y j = _ from funext (eY j)]
    exact ((Gm.indicator (Am j)).lintegral_prod_right').const_mul _
  have Ylm : Measurable Yl := by
    have e : ∀ ω, ∫⁻ T, (G ω T : ℝ≥0∞) ∂clockMeas (ℓ ω) = ∫⁻ v, (G ω (invR (ℓ ω) v) : ℝ≥0∞) ∂leb := fun ω =>
      lintegral_map (Gm.comp (measurable_const.prodMk measurable_id)) (measurable_invR (hℓ ω))
    simp only [hYl, e]
    have : Measurable fun q : Ω × ℝ≥0 => (G q.1 (invR (ℓ q.1) q.2) : ℝ≥0∞) :=
      Gm.comp (measurable_fst.prodMk (measurable_invR_prod hℓ hℓm))
    exact (this.lintegral_prod_right').const_mul _
  have conv : ∀ᵐ ω ∂P, Tendsto (fun j => Y j ω) atTop (𝓝 (Yl ω)) := by
    filter_upwards [hae] with ω hω
    set m : Measure ℝ≥0 := ENNReal.ofReal C₀ • clockMeas (ℓ ω) with hmdef
    have mfin : ∀ t, m (Iic t) ≠ ⊤ := fun t => by
      rw [hmdef, Measure.smul_apply, smul_eq_mul, clockMeas_Iic (hℓ ω)]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top
    have mreal : ∀ t : ℝ≥0, m.real (Iic t) = C₀ * (ℓ ω t : ℝ) := fun t => by
      rw [hmdef, measureReal_def, Measure.smul_apply, smul_eq_mul, clockMeas_Iic (hℓ ω), ENNReal.toReal_mul,
        ENNReal.toReal_ofReal hC₀.le, ENNReal.coe_toReal]
    have t1 := tendsto_integral_of_Iic (fun j => μ j ω) m (fun j t => μfin j ω t) mfin (Gc ω)
      (by simp only [hG, hFs 0 _ zero_le, NNReal.coe_zero]) hb
      (fun T hbT => by simp only [hG, hFb T _ hbT, NNReal.coe_zero])
      (fun q => by simp only [μocc, mreal]; exact hω q)
    have eYl : Yl ω = ENNReal.ofReal (∫ T, (G ω T : ℝ) ∂m) := by
      rw [← toR m ω (mfin _), hmdef, lintegral_smul_measure, smul_eq_mul]
    rw [eYl]
    refine (ENNReal.tendsto_ofReal t1).congr fun j => ?_
    exact (toR _ ω (μfin j ω _)).symm
  obtain ⟨K, hK, hK2⟩ := h2 b
  have sq : ∀ j, ∫⁻ ω, Y j ω ^ 2 ∂P ≤ (B : ℝ≥0∞) ^ 2 * K := by
    intro j
    have pt : ∀ ω, Y j ω ^ 2 ≤ (B : ℝ≥0∞) ^ 2 * ENNReal.ofReal (occ (expo ρ) (path Z ω) (δ j) b ^ 2) := by
      intro ω
      have e : μ j ω (Iic (b : ℝ≥0)) = ENNReal.ofReal (occ (expo ρ) (path Z ω) (δ j) b) := by
        rw [← μocc, measureReal_def, ENNReal.ofReal_toReal (μfin j ω _)]
      have h1 : Y j ω ≤ B * ENNReal.ofReal (occ (expo ρ) (path Z ω) (δ j) b) := e ▸ bound (μ j ω) ω
      have h3 : 0 ≤ occ (expo ρ) (path Z ω) (δ j) b := by rw [← μocc]; exact measureReal_nonneg
      rw [ENNReal.ofReal_pow h3, ← mul_pow]
      gcongr
    refine (lintegral_mono pt).trans ?_
    rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.coe_ne_top)]
    exact mul_le_mul_right (hK2 _ (hδ j).1 (hδ j).2) _
  have lim1 := tendsto_lintegral_of_sq (P := P) Y Yl Ym Ylm conv
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) hK.ne) sq
  have eLHS : ∫⁻ ω, Yl ω ∂P = ENNReal.ofReal C₀ * ∫⁻ ω, ∫⁻ T, (G ω T : ℝ≥0∞) ∂clockMeas (ℓ ω) ∂P :=
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  rw [eLHS] at lim1
  refine tendsto_nhds_unique lim1 ?_
  -- the other side: reversal at a fixed time and the Markov property at `s`
  obtain ⟨𝓖, h𝓖⟩ := MoT.Pf.S02_C0.exists_filt hZ hm
  obtain ⟨Bm, hBm, hB0, hBe⟩ := MoT.Pf.S02_C0.isPlanarBrownian_whiten hσ hρ' hZ h𝓖
  have hlaw : ∀ V : Ω → C(ℝ≥0, ℂ), (∀ ω t, V ω t = Bm t ω) → P.map V = wienerC := by
    intro V hV
    rw [← map_toC_whiten hσ hρ' hZ hm hc]
    refine Measure.map_congr ?_
    filter_upwards [hBe] with ω hω
    ext t
    rw [hV, hω t]
    rfl
  set x : ℕ → ℂ := fun j => (δ j : ℂ) * w0 with hx
  have hxS : ∀ j, x j ∈ sector θ := fun j => (MoT.Pf.S02_C3.smul_mem_sector_iff (hδ j).1 w0).2 hw
  have hx0 : Tendsto x atTop (𝓝 0) := by
    have h1 : Tendsto δ atTop (𝓝 0) := hδt.mono_right nhdsWithin_le_nhds
    have h2' := (Complex.continuous_ofReal.continuousAt.tendsto.comp h1).mul_const w0
    simpa only [Function.comp_def, Complex.ofReal_zero, zero_mul] using h2'
  have hxt : Tendsto x atTop (𝓝[sector θ] 0) := tendsto_nhdsWithin_iff.2 ⟨hx0, Eventually.of_forall hxS⟩
  set Kf : ℂ → ℝ≥0 × ℂ × C(ℝ≥0, ℂ) → ℝ≥0∞ := fun z p =>
    (live θ).indicator (fun f => (F (p.1, f - ContinuousMap.const _ z) : ℝ≥0∞)) (stopAdd (p.1 - s) p.2.1 p.2.2) with hKf
  have Km : ∀ z, Measurable (Kf z) := by
    intro z
    have e : Kf z = ((fun p : ℝ≥0 × ℂ × C(ℝ≥0, ℂ) => stopAdd (p.1 - s) p.2.1 p.2.2) ⁻¹' live θ).indicator
        (fun p => (F (p.1, stopAdd (p.1 - s) p.2.1 p.2.2 - ContinuousMap.const _ z) : ℝ≥0∞)) := rfl
    rw [e]
    refine Measurable.indicator ?_ ((continuous_stopAdd' s).measurable (measurableSet_live hθ))
    exact (ENNReal.continuous_coe.comp
      (hF.comp (continuous_fst.prodMk ((continuous_stopAdd' s).sub continuous_const)))).measurable
  have KB : ∀ z p, Kf z p ≤ B := fun z p => by
    simp only [hKf]
    exact indicator_le' (fun _ _ => ENNReal.coe_le_coe.2 (hFB _)) (fun _ _ => zero_le) _
  set H : ℂ → ℝ≥0 → ℂ → ℝ≥0∞ := fun z T y => ∫⁻ w, Kf z (T, y, w) ∂wienerC with hH
  have Hm : ∀ z, Measurable fun q : ℝ≥0 × ℂ => H z q.1 q.2 := by
    intro z
    have : Measurable fun q : (ℝ≥0 × ℂ) × C(ℝ≥0, ℂ) => Kf z (q.1.1, q.1.2, q.2) :=
      (Km z).comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    exact this.lintegral_prod_right'
  have HB : ∀ z T y, H z T y ≤ B := fun z T y => by
    refine (lintegral_mono fun w => KB z _).trans_eq ?_
    rw [lintegral_const, measure_univ, mul_one]
  have HymT : ∀ z T, Measurable (H z T) := fun z T => (Hm z).comp (measurable_const.prodMk measurable_id)
  have eK : ∀ T y, killedInt θ (T - s) y (fun x => (F (T, x) : ℝ≥0∞)) = H 0 T y := by
    intro T y
    unfold killedInt
    refine lintegral_congr fun w => ?_
    have e0 : ∀ f : C(ℝ≥0, ℂ), f - ContinuousMap.const _ (0 : ℂ) = f := fun f => by
      ext u; simp
    simp only [hKf, e0, toC_stop]
    by_cases hw' : stopAdd (T - s) y w ∈ live θ
    · rw [indicator_of_mem hw', indicator_of_mem (show w ∈ {w : C(ℝ≥0, ℂ) | ∀ u ≤ T - s, y + w u ∈ sector θ} from
        (stopAdd_mem_live _ _ _ _).1 hw')]
    · rw [indicator_of_notMem hw', indicator_of_notMem (show w ∉ {w : C(ℝ≥0, ℂ) | ∀ u ≤ T - s, y + w u ∈ sector θ} from
        fun h => hw' ((stopAdd_mem_live _ _ _ _).2 h))]
  -- one time `T`
  have oneT : ∀ j T, ∫⁻ ω, {q : Ω × ℝ≥0 | q.2 ∈ nearMin (path Z q.1) (δ j)}.indicator
        (fun q => (G q.1 q.2 : ℝ≥0∞)) (ω, T) ∂P
      = (Ioi s).indicator (fun T => ∫⁻ y in sector θ, ENNReal.ofReal (coneKernel θ s (x j) y) * H (x j) T y) T := by
    intro j T
    by_cases hsT : s < T
    swap
    · rw [indicator_of_notMem (show T ∉ Ioi s from hsT)]
      have : ∀ ω, (G ω T : ℝ≥0∞) = 0 := fun ω => by
        simp only [hG, hFs T _ (not_lt.1 hsT), ENNReal.coe_zero]
      have e0 : (fun ω => {q : Ω × ℝ≥0 | q.2 ∈ nearMin (path Z q.1) (δ j)}.indicator
          (fun q => (G q.1 q.2 : ℝ≥0∞)) (ω, T)) = fun _ => 0 := by
        funext ω
        by_cases h : (ω, T) ∈ {q : Ω × ℝ≥0 | q.2 ∈ nearMin (path Z q.1) (δ j)}
        · rw [indicator_of_mem h]; exact this ω
        · rw [indicator_of_notMem h]
      rw [e0, lintegral_zero]
    rw [indicator_of_mem (show T ∈ Ioi s from hsT)]
    obtain ⟨V, hVm, hVlaw, hV⟩ := exists_reversed hσ hρ' hZ hm hc h0 T
    set g : ℂ → C(ℝ≥0, ℂ) → ℝ≥0∞ := fun y w => Kf (x j) (T, y, w) with hg
    have gm : Measurable fun q : ℂ × C(ℝ≥0, ℂ) => g q.1 q.2 :=
      (Km (x j)).comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))
    set h' : C(ℝ≥0, ℂ) → ℝ≥0∞ := fun w =>
      {w : C(ℝ≥0, ℂ) | ∀ u ≤ s, x j + w u ∈ sector θ}.indicator (fun w => g (x j + w s) (shiftC s w)) w with hh'
    have h'm : Measurable h' := by
      have hset : MeasurableSet {w : C(ℝ≥0, ℂ) | ∀ u ≤ s, x j + w u ∈ sector θ} :=
        (show Measurable fun w : C(ℝ≥0, ℂ) => (x j, w) from measurable_const.prodMk measurable_id)
          (isOpen_staySet hθ s).measurableSet
      have hsh : Continuous (shiftC s) :=
        (ContinuousMap.continuous_precomp _).sub
          (ContinuousMap.continuous_const'.comp (continuous_eval_const s))
      refine Measurable.indicator ?_ hset
      exact gm.comp (((continuous_const.add (continuous_eval_const s)).measurable).prodMk hsh.measurable)
    have key : ∀ ω, {q : Ω × ℝ≥0 | q.2 ∈ nearMin (path Z q.1) (δ j)}.indicator (fun q => (G q.1 q.2 : ℝ≥0∞)) (ω, T)
        = h' (V ω) := by
      intro ω
      have hmemT : T ∈ nearMin (path Z ω) (δ j) ↔ ∀ u ≤ T, x j + V ω u ∈ sector θ := by
        rw [mem_nearMin_iff hσ hρ' hθ (path Z ω) (δ j) T]
        refine forall₂_congr fun u hu => ?_
        rw [hV ω u hu]
        rfl
      have hst : ∀ u, s + min u (T - s) ≤ T := fun u =>
        (add_le_add le_rfl (min_le_right _ _)).trans_eq (add_tsub_cancel_of_le hsT.le)
      have eS : stopAdd (T - s) (x j + V ω s) (shiftC s (V ω))
          = ContinuousMap.const _ (x j) + win σ ρ Z hc s ω T := by
        ext u
        change x j + V ω s + (V ω (s + min u (T - s)) - V ω s) = x j + win σ ρ Z hc s ω T u
        have : win σ ρ Z hc s ω T u = V ω (s + min u (T - s)) := (hV ω _ (hst u)).symm
        rw [this]; ring
      have eg : g (x j + V ω s) (shiftC s (V ω))
          = (live θ).indicator (fun _ => (G ω T : ℝ≥0∞)) (ContinuousMap.const _ (x j) + win σ ρ Z hc s ω T) := by
        simp only [hg, hKf, eS]
        by_cases hl : ContinuousMap.const _ (x j) + win σ ρ Z hc s ω T ∈ live θ
        · rw [indicator_of_mem hl, indicator_of_mem hl, add_sub_cancel_left]
        · rw [indicator_of_notMem hl, indicator_of_notMem hl]
      have hsplit : (∀ u ≤ T, x j + V ω u ∈ sector θ) ↔
          (∀ u ≤ s, x j + V ω u ∈ sector θ) ∧ ContinuousMap.const _ (x j) + win σ ρ Z hc s ω T ∈ live θ := by
        rw [← eS, stopAdd_mem_live]
        constructor
        · intro H1
          refine ⟨fun u hu => H1 u (hu.trans hsT.le), fun u hu => ?_⟩
          have hsu : s + u ≤ T := (add_le_add le_rfl hu).trans_eq (add_tsub_cancel_of_le hsT.le)
          have := H1 _ hsu
          change x j + V ω s + (V ω (s + u) - V ω s) ∈ sector θ
          rwa [show x j + V ω s + (V ω (s + u) - V ω s) = x j + V ω (s + u) by ring]
        · rintro ⟨H1, H3⟩ u hu
          rcases le_total u s with h | h
          · exact H1 u h
          · have := H3 (u - s) (tsub_le_tsub_right hu s)
            change x j + V ω s + (V ω (s + (u - s)) - V ω s) ∈ sector θ at this
            rwa [add_tsub_cancel_of_le h, show x j + V ω s + (V ω u - V ω s) = x j + V ω u by ring] at this
      by_cases hA : T ∈ nearMin (path Z ω) (δ j)
      · obtain ⟨a1, a2⟩ := hsplit.1 (hmemT.1 hA)
        rw [indicator_of_mem (show (ω, T) ∈ {q : Ω × ℝ≥0 | q.2 ∈ nearMin (path Z q.1) (δ j)} from hA), hh']
        simp only
        rw [indicator_of_mem (show V ω ∈ {w : C(ℝ≥0, ℂ) | ∀ u ≤ s, x j + w u ∈ sector θ} from a1), eg,
          indicator_of_mem a2]
      · rw [indicator_of_notMem (show (ω, T) ∉ {q : Ω × ℝ≥0 | q.2 ∈ nearMin (path Z q.1) (δ j)} from hA), hh']
        simp only
        by_cases a1 : ∀ u ≤ s, x j + V ω u ∈ sector θ
        · rw [indicator_of_mem (show V ω ∈ {w : C(ℝ≥0, ℂ) | ∀ u ≤ s, x j + w u ∈ sector θ} from a1), eg,
            indicator_of_notMem fun a2 => hA (hmemT.2 (hsplit.2 ⟨a1, a2⟩))]
        · rw [indicator_of_notMem (show V ω ∉ {w : C(ℝ≥0, ℂ) | ∀ u ≤ s, x j + w u ∈ sector θ} from a1)]
    simp only [key]
    rw [← lintegral_map h'm hVm, hVlaw]
    exact wienerC_markov hBm hB0 hlaw hθ (hxS j) hs gm
  -- the sequence on the other side
  set k : ℕ → ℂ → ℝ := fun j y => coneKernel θ s (x j) y / harm (π / θ) (x j) with hk
  set f : ℂ → ℝ := entrance (π / θ) s with hf
  set A : ℕ → ℝ≥0 → ℝ≥0∞ := fun j T => ∫⁻ y in sector θ, ENNReal.ofReal (k j y) * H (x j) T y with hA
  set Al : ℝ≥0 → ℝ≥0∞ := fun T => ∫⁻ y in sector θ, ENNReal.ofReal (f y) * H 0 T y with hAl
  have km : ∀ j, Measurable (k j) := fun j => (measurable_coneKernel hθ (x j)).div_const _
  have fm : Measurable f := MoT.Pf.S02_C3.measurable_entrance _ _
  have eI : ∀ j, ∫⁻ ω, Y j ω ∂P = ENNReal.ofReal (harm (π / θ) w0) * ∫⁻ T in Ioi s, A j T ∂leb := by
    intro j
    simp only [eY]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_lintegral_swap (f := fun ω T => {q : Ω × ℝ≥0 | q.2 ∈ nearMin (path Z q.1) (δ j)}.indicator
        (fun q => (G q.1 q.2 : ℝ≥0∞)) (ω, T)) (Gm.indicator (Am j)).aemeasurable]
    simp only [oneT]
    rw [lintegral_indicator measurableSet_Ioi, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun T => ?_
    simp only [hA]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun y => ?_
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg (hδ j).1.le _),
      ← ENNReal.ofReal_mul hharm0.le]
    congr 2
    have hxh : harm (π / θ) (x j) = δ j ^ (π / θ) * harm (π / θ) w0 := harm_real_mul _ (hδ j).1 _
    have hd : 0 < δ j ^ (π / θ) := Real.rpow_pos_of_pos (hδ j).1 _
    simp only [hk, hxh, hp]
    rw [Real.rpow_neg (hδ j).1.le]
    field_simp
  -- its limit
  have fint : Integrable f (volume.restrict (sector θ)) := integrable_entrance hθ hsr
  have fpos : ∀ y ∈ sector θ, 0 ≤ f y := fun y hy => (entrance_pos hθ hsr hy).le
  set Jf : ℝ≥0∞ := ∫⁻ y in sector θ, ENNReal.ofReal (f y) with hJf
  have Jfin : Jf ≠ ⊤ := fint.lintegral_lt_top.ne
  set er : ℕ → ℝ≥0∞ := fun j => ∫⁻ y in sector θ, ENNReal.ofReal |k j y - f y| with her
  have hxn : ∀ᶠ j in atTop, ‖x j‖ ≤ 1 := by
    have := (hx0.norm)
    rw [norm_zero] at this
    exact this.eventually (eventually_le_nhds one_pos)
  have ert : Tendsto er atTop (𝓝 0) := by
    have t1 := (MoT.Pf.S02_C3.tendsto_integral_coneKernel_div_harm hθ hsr).comp hxt
    have t2 := ENNReal.tendsto_ofReal t1
    rw [ENNReal.ofReal_zero] at t2
    refine t2.congr' ?_
    filter_upwards [hxn] with j hj
    exact ofReal_integral_eq_lintegral_ofReal ((integrable_ratio hθ hsr (hxS j) hj).sub fint).abs
      (ae_of_all _ fun y => abs_nonneg _)
  have Ht : ∀ T y, Tendsto (fun j => H (x j) T y) atTop (𝓝 (H 0 T y)) := by
    intro T y
    refine tendsto_lintegral_of_dominated_convergence (fun _ => (B : ℝ≥0∞))
      (fun j => (Km (x j)).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
      (fun j => ae_of_all _ fun w => KB _ _) ?_ (ae_of_all _ fun w => ?_)
    · rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.coe_ne_top
    · simp only [hKf]
      by_cases hl : stopAdd (T - s) y w ∈ live θ
      · simp only [indicator_of_mem hl]
        have c : Continuous fun z : ℂ => (F (T, stopAdd (T - s) y w - ContinuousMap.const _ z) : ℝ≥0∞) :=
          ENNReal.continuous_coe.comp (hF.comp (continuous_const.prodMk
            (continuous_const.sub ContinuousMap.continuous_const')))
        exact (c.tendsto 0).comp hx0
      · simp only [indicator_of_notMem hl]
        exact tendsto_const_nhds
  have At : ∀ T, Tendsto (fun j => A j T) atTop (𝓝 (Al T)) := by
    intro T
    set a : ℕ → ℝ≥0∞ := fun j => ∫⁻ y in sector θ, ENNReal.ofReal (f y) * H (x j) T y with ha
    have at1 : Tendsto a atTop (𝓝 (Al T)) := by
      refine tendsto_lintegral_of_dominated_convergence (fun y => ENNReal.ofReal (f y) * B)
        (fun j => fm.ennreal_ofReal.mul (HymT (x j) T))
        (fun j => ae_of_all _ fun y => mul_le_mul_right (HB _ _ _) _) ?_ (ae_of_all _ fun y => ?_)
      · rw [lintegral_mul_const _ fm.ennreal_ofReal]; exact ENNReal.mul_ne_top Jfin ENNReal.coe_ne_top
      · exact ENNReal.Tendsto.const_mul (Ht T y) (Or.inr ENNReal.ofReal_ne_top)
    have Alfin : Al T ≠ ⊤ := by
      refine ne_top_of_le_ne_top (ENNReal.mul_ne_top Jfin (ENNReal.coe_ne_top (r := B))) ?_
      rw [hJf, ← lintegral_mul_const _ fm.ennreal_ofReal]
      exact lintegral_mono fun y => mul_le_mul_right (HB _ _ _) _
    have c1 : ∀ j, A j T ≤ a j + er j * B := by
      intro j
      have pt : ∀ y, ENNReal.ofReal (k j y) * H (x j) T y
          ≤ ENNReal.ofReal (f y) * H (x j) T y + ENNReal.ofReal |k j y - f y| * B := by
        intro y
        have h1 : ENNReal.ofReal (k j y) ≤ ENNReal.ofReal (f y) + ENNReal.ofReal |k j y - f y| :=
          (ENNReal.ofReal_le_ofReal (show k j y ≤ f y + |k j y - f y| by
            have := le_abs_self (k j y - f y); linarith)).trans ENNReal.ofReal_add_le
        refine (mul_le_mul_left h1 _).trans ?_
        rw [add_mul]
        exact add_le_add le_rfl (mul_le_mul_right (HB _ _ _) _)
      refine (lintegral_mono pt).trans_eq ?_
      rw [lintegral_add_left (f := fun y => ENNReal.ofReal (f y) * H (x j) T y)
          (fm.ennreal_ofReal.mul (HymT (x j) T)),
        lintegral_mul_const (f := fun y => ENNReal.ofReal |k j y - f y|) _
          (continuous_abs.measurable.comp ((km j).sub fm)).ennreal_ofReal]
    have c2 : ∀ j, a j ≤ A j T + er j * B := by
      intro j
      have pt : ∀ y, ENNReal.ofReal (f y) * H (x j) T y
          ≤ ENNReal.ofReal (k j y) * H (x j) T y + ENNReal.ofReal |k j y - f y| * B := by
        intro y
        have h1 : ENNReal.ofReal (f y) ≤ ENNReal.ofReal (k j y) + ENNReal.ofReal |k j y - f y| :=
          (ENNReal.ofReal_le_ofReal (show f y ≤ k j y + |k j y - f y| by
            have := neg_abs_le (k j y - f y); linarith)).trans ENNReal.ofReal_add_le
        refine (mul_le_mul_left h1 _).trans ?_
        rw [add_mul]
        exact add_le_add le_rfl (mul_le_mul_right (HB _ _ _) _)
      refine (lintegral_mono pt).trans_eq ?_
      rw [lintegral_add_left (f := fun y => ENNReal.ofReal (k j y) * H (x j) T y)
          ((km j).ennreal_ofReal.mul (HymT (x j) T)),
        lintegral_mul_const (f := fun y => ENNReal.ofReal |k j y - f y|) _
          (continuous_abs.measurable.comp ((km j).sub fm)).ennreal_ofReal]
    have te : Tendsto (fun j => er j * B) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.mul_const (b := (B : ℝ≥0∞)) ert (Or.inr ENNReal.coe_ne_top)
      rwa [zero_mul] at this
    have up : Tendsto (fun j => a j + er j * B) atTop (𝓝 (Al T)) := by
      have := at1.add te
      rwa [add_zero] at this
    have lo : Tendsto (fun j => a j - er j * B) atTop (𝓝 (Al T)) := by
      have := ENNReal.Tendsto.sub at1 te (Or.inl Alfin)
      rwa [tsub_zero] at this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le lo up (fun j => tsub_le_iff_right.2 (c2 j)) c1
  have Am' : ∀ j, Measurable (A j) := by
    intro j
    have : Measurable fun q : ℝ≥0 × ℂ => ENNReal.ofReal (k j q.2) * H (x j) q.1 q.2 :=
      ((km j).comp measurable_snd).ennreal_ofReal.mul (Hm (x j))
    exact this.lintegral_prod_right'
  have H0 : ∀ z T y, (b : ℝ≥0) ≤ T → H z T y = 0 := by
    intro z T y hbT
    have : ∀ w, Kf z (T, y, w) = 0 := fun w => by
      simp only [hKf, hFb T _ hbT, ENNReal.coe_zero]
      exact indicator_apply_eq_zero.2 fun _ => rfl
    simp only [hH, this, lintegral_zero]
  have limA : Tendsto (fun j => ∫⁻ T in Ioi s, A j T ∂leb) atTop (𝓝 (∫⁻ T in Ioi s, Al T ∂leb)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence
      ((Iio (b : ℝ≥0)).indicator fun _ => (B : ℝ≥0∞) * (Jf + 1))
      (Eventually.of_forall Am') ?_ ?_ (ae_of_all _ At)
    · filter_upwards [ert.eventually (eventually_le_nhds (zero_lt_one' ℝ≥0∞))] with j hj
      refine ae_of_all _ fun T => ?_
      by_cases hTb : T < (b : ℝ≥0)
      swap
      · have : A j T = 0 := by
          simp only [hA, H0 _ T _ (not_lt.1 hTb), mul_zero, lintegral_zero]
        rw [this]; exact zero_le
      rw [indicator_of_mem (show T ∈ Iio (b : ℝ≥0) from hTb)]
      have h1 : A j T ≤ (∫⁻ y in sector θ, ENNReal.ofReal (k j y)) * B := by
        rw [← lintegral_mul_const _ (km j).ennreal_ofReal]
        exact lintegral_mono fun y => mul_le_mul_right (HB _ _ _) _
      have h3 : ∫⁻ y in sector θ, ENNReal.ofReal (k j y) ≤ Jf + er j := by
        rw [hJf, her]
        simp only
        rw [← lintegral_add_left fm.ennreal_ofReal]
        refine lintegral_mono fun y => (ENNReal.ofReal_le_ofReal (show k j y ≤ f y + |k j y - f y| by
          have := le_abs_self (k j y - f y); linarith)).trans ENNReal.ofReal_add_le
      refine h1.trans ?_
      rw [mul_comm]
      exact mul_le_mul_right (h3.trans (add_le_add le_rfl hj)) _
    · refine ne_top_of_le_ne_top ?_ (setLIntegral_le_lintegral _ _)
      rw [lintegral_indicator_const measurableSet_Iio, leb_Iio]
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
        (ENNReal.add_ne_top.2 ⟨Jfin, ENNReal.one_ne_top⟩)) ENNReal.coe_ne_top
  have eR : ∫⁻ T in Ioi s, (∫⁻ y in sector θ, ENNReal.ofReal (entrance (expo ρ) s y) *
      killedInt θ (T - s) y (fun x => (F (T, x) : ℝ≥0∞))) ∂leb = ∫⁻ T in Ioi s, Al T ∂leb := by
    refine lintegral_congr fun T => lintegral_congr fun y => ?_
    rw [eK]
    rfl
  rw [eR]
  simp only [eI]
  exact ENNReal.Tendsto.const_mul limA (Or.inr ENNReal.ofReal_ne_top)

end MoT.Sec24N3
