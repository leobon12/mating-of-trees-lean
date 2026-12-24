import MoT.LevRecord
import MoT.Pf.S24_N2Def
import MoT.Pf.S24_N3a

/-!
# 24.N3, part b: the measure of a clock, convergence from distribution functions, and time reversal at a fixed time
-/

set_option autoImplicit false
noncomputable section

namespace MoT.Sec24N3

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev MoT.Sec24N2
open scoped NNReal ENNReal Real

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-! ## Clocks -/

/-- Lebesgue measure of an interval of `[0,∞)`. -/
lemma leb_Iio (c : ℝ≥0) : leb (Iio c) = c := by
  have e : Real.toNNReal ⁻¹' Iio c ∩ Ici (0 : ℝ) = Ico (0 : ℝ) c := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_Iio, mem_Ici, mem_Ico]
    constructor
    · rintro ⟨h, h0⟩
      exact ⟨h0, (Real.toNNReal_lt_iff_lt_coe h0).1 h⟩
    · rintro ⟨h0, h⟩
      exact ⟨(Real.toNNReal_lt_iff_lt_coe h0).2 h, h0⟩
  rw [leb, Measure.map_apply measurable_real_toNNReal measurableSet_Iio,
    Measure.restrict_apply (measurable_real_toNNReal measurableSet_Iio), e, Real.volume_Ico, sub_zero,
    ENNReal.ofReal_coe_nnreal]

instance : SFinite leb := by unfold leb; infer_instance

/-- A continuous non-decreasing clock from `0` to `∞`. -/
structure GoodClock (l : ℝ≥0 → ℝ≥0) : Prop where
  cont : Continuous l
  mono : Monotone l
  zero : l 0 = 0
  top : Tendsto l atTop atTop

lemma invR_lt_iff {l : ℝ≥0 → ℝ≥0} (h : GoodClock l) (v a : ℝ≥0) : invR l v < a ↔ v < l a := by
  have hne : {t | v < l t}.Nonempty := (h.top.eventually_gt_atTop v).exists
  unfold invR
  constructor
  · intro hlt
    obtain ⟨t, ht, hta⟩ := (csInf_lt_iff (OrderBot.bddBelow _) hne).1 hlt
    exact lt_of_lt_of_le ht (h.mono hta.le)
  · intro hv
    have ha : 0 < a := by
      refine pos_iff_ne_zero.2 fun h0 => ?_
      rw [h0, h.zero] at hv
      exact not_lt_zero hv
    have ho : {t | v < l t} ∈ 𝓝 a := (isOpen_lt continuous_const h.cont).mem_nhds hv
    have : (𝓝[<] a).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ha⟩
    obtain ⟨t, ht, hta⟩ := (Filter.Eventually.and (mem_nhdsWithin_of_mem_nhds ho)
      (self_mem_nhdsWithin : Iio a ∈ 𝓝[<] a)).exists
    exact lt_of_le_of_lt (csInf_le (OrderBot.bddBelow _) ht) hta

lemma measurable_invR {l : ℝ≥0 → ℝ≥0} (h : GoodClock l) : Measurable (invR l) := by
  refine measurable_of_Iio fun a => ?_
  have e : invR l ⁻¹' Iio a = Iio (l a) := Set.ext fun v => invR_lt_iff h v a
  rw [e]; exact measurableSet_Iio

lemma measurable_invR_prod {l : Ω → ℝ≥0 → ℝ≥0} (h : ∀ ω, GoodClock (l ω)) (hm : ∀ t, Measurable fun ω => l ω t) :
    Measurable fun p : Ω × ℝ≥0 => invR (l p.1) p.2 := by
  refine measurable_of_Iio fun a => ?_
  have e : (fun p : Ω × ℝ≥0 => invR (l p.1) p.2) ⁻¹' Iio a = {p | p.2 < l p.1 a} :=
    Set.ext fun p => invR_lt_iff (h p.1) p.2 a
  rw [e]; exact measurableSet_lt measurable_snd ((hm a).comp measurable_fst)

/-- The measure `dℓ`. -/
def clockMeas (l : ℝ≥0 → ℝ≥0) : Measure ℝ≥0 := leb.map (invR l)

lemma clockMeas_Iio {l : ℝ≥0 → ℝ≥0} (h : GoodClock l) (a : ℝ≥0) : clockMeas l (Iio a) = l a := by
  have e : invR l ⁻¹' Iio a = Iio (l a) := Set.ext fun v => invR_lt_iff h v a
  rw [clockMeas, Measure.map_apply (measurable_invR h) measurableSet_Iio, e, leb_Iio]

lemma clockMeas_Iic {l : ℝ≥0 → ℝ≥0} (h : GoodClock l) (a : ℝ≥0) : clockMeas l (Iic a) = l a := by
  refine le_antisymm ?_ ?_
  · have : (𝓝[>] a).NeBot := inferInstance
    have t : Tendsto (fun b => (l b : ℝ≥0∞)) (𝓝[>] a) (𝓝 (l a : ℝ≥0∞)) :=
      (ENNReal.continuous_coe.comp h.cont).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto t (eventually_nhdsWithin_of_forall fun b hb => ?_)
    rw [← clockMeas_Iio h b]
    exact measure_mono (Iic_subset_Iio.2 hb)
  · rw [← clockMeas_Iio h a]; exact measure_mono Iio_subset_Iic_self

/-! ## Convergence of integrals from convergence of distribution functions -/

lemma tendsto_integral_of_Iic (μ : ℕ → Measure ℝ≥0) (m : Measure ℝ≥0) (hμ : ∀ n t, μ n (Iic t) ≠ ⊤)
    (hm : ∀ t, m (Iic t) ≠ ⊤) {G : ℝ≥0 → ℝ} (hG : Continuous G) (h0 : G 0 = 0) {b : ℕ} (hb0 : 0 < b)
    (hb : ∀ T, (b : ℝ≥0) ≤ T → G T = 0)
    (h : ∀ q : ℚ≥0, Tendsto (fun n => (μ n).real (Iic (q : ℝ≥0))) atTop (𝓝 (m.real (Iic (q : ℝ≥0))))) :
    Tendsto (fun n => ∫ T, G T ∂μ n) atTop (𝓝 (∫ T, G T ∂m)) := by
  -- integrability
  obtain ⟨B, hB⟩ : ∃ B, ∀ T ∈ Icc (0 : ℝ≥0) b, ‖G T‖ ≤ B :=
    isCompact_Icc.exists_bound_of_continuousOn hG.continuousOn
  have hGi : ∀ ν : Measure ℝ≥0, ν (Iic (b : ℝ≥0)) ≠ ⊤ → Integrable G ν := by
    intro ν hν
    have hon : IntegrableOn G (Iic (b : ℝ≥0)) ν :=
      IntegrableOn.of_bound hν.lt_top hG.aestronglyMeasurable B
        ((ae_restrict_iff' measurableSet_Iic).2 (ae_of_all _ fun T hT => hB T ⟨zero_le, hT⟩))
    refine hon.integrable_of_forall_notMem_eq_zero fun T hT => hb T ?_
    exact (not_le.1 hT).le
  rw [Metric.tendsto_atTop]
  intro ε hε
  set M : ℝ := m.real (Iic (b : ℝ≥0)) with hM
  have hM0 : 0 ≤ M := measureReal_nonneg
  set η : ℝ := ε / (2 * (2 * M + 2)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := (0 : ℝ≥0)) (b := b)).uniformContinuousOn_of_continuous hG.continuousOn) η hη0
  obtain ⟨N, hN⟩ := exists_nat_gt ((b : ℝ) / δ)
  have hN0 : 0 < N := by
    have : (0 : ℝ) < N := lt_trans (by positivity) hN
    exact_mod_cast this
  set q : ℕ → ℚ≥0 := fun i => (i : ℚ≥0) * b / N with hq
  set r : ℕ → ℝ≥0 := fun i => (q i : ℝ≥0) with hr
  have hrv : ∀ i, r i = (i : ℝ≥0) * b / N := fun i => by simp [hr, hq]
  have hr0 : r 0 = 0 := by simp [hrv]
  have hrN : r N = b := by
    have : (N : ℝ≥0) ≠ 0 := by exact_mod_cast hN0.ne'
    rw [hrv, mul_div_cancel_left₀ _ this]
  have hrm : Monotone r := fun i j hij => by
    rw [hrv, hrv]
    gcongr
  set g : ℝ≥0 → ℝ := fun T => ∑ i ∈ Finset.range N, (Ioc (r i) (r (i + 1))).indicator (fun _ => G (r i)) T with hg
  have hclose : ∀ T, ‖G T - g T‖ ≤ (Iic (b : ℝ≥0)).indicator (fun _ => η) T := by
    intro T
    by_cases hT : T ∈ Ioc (0 : ℝ≥0) b
    · have hex : ∃ k, T ≤ r k := ⟨N, hrN.symm ▸ hT.2⟩
      classical
      set k := Nat.find hex with hk
      have hkT : T ≤ r k := Nat.find_spec hex
      have hk0 : k ≠ 0 := fun h0' => by
        rw [h0', hr0] at hkT
        exact absurd hkT (not_le.2 hT.1)
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      have hjT : r j < T := not_le.1 (Nat.find_min hex (show j < k by omega))
      have hjN : j < N := by
        have : k ≤ N := Nat.find_le (hrN.symm ▸ hT.2)
        omega
      have hTj : T ∈ Ioc (r j) (r (j + 1)) := ⟨hjT, by rw [hj] at hkT; exact hkT⟩
      have hgT : g T = G (r j) := by
        simp only [hg]
        rw [Finset.sum_eq_single j, indicator_of_mem hTj]
        · intro i _ hij
          refine indicator_of_notMem (fun hTi => ?_) _
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · exact absurd hTi.2 (not_le.2 (lt_of_le_of_lt (hrm (show i + 1 ≤ j by omega)) hjT))
          · exact absurd hTj.2 (not_le.2 (lt_of_le_of_lt (hrm (show j + 1 ≤ i by omega)) hTi.1))
        · intro hn
          exact absurd (Finset.mem_range.2 hjN) hn
      have hrj : r j ∈ Icc (0 : ℝ≥0) b := ⟨zero_le, hjT.le.trans hT.2⟩
      have hstep : ((r (j + 1) : ℝ≥0) : ℝ) - r j = b / N := by
        rw [hrv, hrv]
        push_cast
        ring
      have hdist : dist T (r j) < δ := by
        have h1 : ((b : ℝ) / N) < δ := by
          rw [div_lt_iff₀ (by exact_mod_cast hN0 : (0 : ℝ) < N)]
          rw [div_lt_iff₀ hδ] at hN
          linarith
        have h2 : (r j : ℝ) ≤ T := by exact_mod_cast hjT.le
        have h3 : (T : ℝ) ≤ r (j + 1) := by exact_mod_cast hTj.2
        rw [NNReal.dist_eq, abs_of_nonneg (by linarith)]
        linarith
      have := hu T ⟨zero_le, hT.2⟩ (r j) hrj hdist
      rw [indicator_of_mem (show T ∈ Iic (b : ℝ≥0) from hT.2), hgT, ← dist_eq_norm]
      exact this.le
    · have hg0 : g T = 0 := by
        simp only [hg]
        refine Finset.sum_eq_zero fun i hi => indicator_of_notMem (fun hTi => hT ?_) _
        refine ⟨lt_of_le_of_lt zero_le hTi.1, hTi.2.trans ?_⟩
        rw [← hrN]
        exact hrm (Finset.mem_range.1 hi)
      have hG0 : G T = 0 := by
        rcases eq_or_ne T 0 with rfl | hT0
        · exact h0
        · refine hb T (le_of_lt (not_le.1 fun hle => hT ⟨pos_iff_ne_zero.2 hT0, hle⟩))
      rw [hg0, hG0, sub_zero, norm_zero]
      exact indicator_nonneg (fun _ _ => hη0.le) _
  -- the integrals of the step function
  have hint : ∀ ν : Measure ℝ≥0, (∀ t, ν (Iic t) ≠ ⊤) →
      Integrable g ν ∧ ∫ T, g T ∂ν = ∑ i ∈ Finset.range N, G (r i) * (ν.real (Iic (r (i + 1))) - ν.real (Iic (r i))) := by
    intro ν hν
    have hfin : ∀ i, ν (Ioc (r i) (r (i + 1))) ≠ ⊤ := fun i =>
      ne_top_of_le_ne_top (hν (r (i + 1))) (measure_mono Ioc_subset_Iic_self)
    have hi : ∀ i, Integrable ((Ioc (r i) (r (i + 1))).indicator fun _ => G (r i)) ν := fun i =>
      (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (hfin i))
    refine ⟨integrable_finsetSum _ fun i _ => hi i, ?_⟩
    simp only [hg]
    rw [integral_finsetSum _ fun i _ => hi i]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : Ioc (r i) (r (i + 1)) = Iic (r (i + 1)) \ Iic (r i) := by
      ext x; simp [and_comm]
    rw [integral_indicator_const _ measurableSet_Ioc, smul_eq_mul, mul_comm, e,
      measureReal_sdiff (Iic_subset_Iic.2 (hrm (Nat.le_succ i))) measurableSet_Iic (hν _)]
  have herr : ∀ ν : Measure ℝ≥0, (∀ t, ν (Iic t) ≠ ⊤) →
      |(∫ T, G T ∂ν) - ∫ T, g T ∂ν| ≤ η * ν.real (Iic (b : ℝ≥0)) := by
    intro ν hν
    rw [← integral_sub (hGi ν (hν _)) (hint ν hν).1, ← Real.norm_eq_abs]
    have hi : Integrable ((Iic (b : ℝ≥0)).indicator fun _ => η) ν :=
      (integrable_indicator_iff measurableSet_Iic).2 (integrableOn_const (hν _))
    refine (norm_integral_le_of_norm_le hi (ae_of_all _ hclose)).trans_eq ?_
    rw [integral_indicator_const _ measurableSet_Iic, smul_eq_mul, mul_comm]
  have hstep : Tendsto (fun n => ∫ T, g T ∂μ n) atTop (𝓝 (∫ T, g T ∂m)) := by
    rw [(hint m hm).2]
    simp only [fun n => (hint (μ n) (hμ n)).2]
    exact tendsto_finsetSum _ fun i _ => ((h (q (i + 1))).sub (h (q i))).const_mul _
  have hmass : ∀ᶠ n in atTop, (μ n).real (Iic (b : ℝ≥0)) < M + 1 := by
    have := h (b : ℚ≥0)
    simp only [NNRat.cast_natCast] at this
    exact this.eventually_lt_const (by linarith)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hmass.and (Metric.tendsto_nhds.1 hstep (ε / 2) (half_pos hε)))
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨h1, h2⟩ := hn₀ n hn
  have e1 := herr (μ n) (hμ n)
  have e2 := herr m hm
  rw [Real.dist_eq] at h2 ⊢
  have e3 : η * (μ n).real (Iic (b : ℝ≥0)) + η * M ≤ η * (2 * M + 2) := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith) hη0.le
  have e4 : η * (2 * M + 2) = ε / 2 := by rw [hη]; field_simp
  rw [abs_le] at e1 e2
  rw [abs_lt] at h2 ⊢
  rw [← hM] at e2
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, h2.1, h2.2]

/-! ## The sector and the reversed path -/

lemma whiten_mem_sector_iff {σ ρ : ℝ} (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (hθ : angle ρ ∈ Ioo 0 π) (z : ℝ × ℝ) :
    whiten σ ρ z ∈ sector (angle ρ) ↔ 0 < z.1 ∧ 0 < z.2 := by
  have hsin : 0 < Real.sin (angle ρ) := Real.sin_pos_of_mem_Ioo hθ
  rw [MoT.Pf.S02_C0.mem_sector_iff hθ]
  have e1 : (whiten σ ρ z).im = z.2 / σ := MoT.Pf.S02_C0.whiten_im σ ρ z
  have e2 : (whiten σ ρ z).re = (z.1 + z.2 * Real.cos (angle ρ)) / (σ * Real.sin (angle ρ)) := by
    simp only [whiten, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
  have e3 : (whiten σ ρ z).im * Real.cos (angle ρ) - (whiten σ ρ z).re * Real.sin (angle ρ) = -(z.1 / σ) := by
    rw [e1, e2]
    field_simp
    ring
  rw [e3, e1, neg_lt_zero, div_pos_iff_of_pos_right hσ, div_pos_iff_of_pos_right hσ, and_comm]

lemma whiten_add (σ ρ : ℝ) (a b : ℝ × ℝ) : whiten σ ρ (a + b) = whiten σ ρ a + whiten σ ρ b := by
  have := MoT.Pf.S02_C0.whiten_sub σ ρ (a + b) b
  rw [add_sub_cancel_right] at this
  rw [this, sub_add_cancel]

lemma whiten_smul_one (σ ρ δ : ℝ) : whiten σ ρ (δ, δ) = (δ : ℂ) * whiten σ ρ (1, 1) := by
  simp only [whiten]
  push_cast
  ring

/-- Both heights at `T` are below `δ` exactly if the whitened reversed path, started at `δ w₀`, stays in the sector. -/
lemma mem_nearMin_iff {σ ρ : ℝ} (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (hθ : angle ρ ∈ Ioo 0 π) (z : ℝ≥0 → ℝ × ℝ)
    (δ : ℝ) (T : ℝ≥0) : T ∈ nearMin z δ ↔
      ∀ u ≤ T, (δ : ℂ) * whiten σ ρ (1, 1) + whiten σ ρ (z (T - u) - z T) ∈ sector (angle ρ) := by
  have key : ∀ u, (δ : ℂ) * whiten σ ρ (1, 1) + whiten σ ρ (z (T - u) - z T) ∈ sector (angle ρ) ↔
      (z T).1 - (z (T - u)).1 < δ ∧ (z T).2 - (z (T - u)).2 < δ := by
    intro u
    rw [← whiten_smul_one, ← whiten_add, whiten_mem_sector_iff hσ hρ hθ]
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
    constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
  simp only [key]
  constructor
  · intro h u _
    exact h _ tsub_le_self
  · intro h r hr
    have := h (T - r) tsub_le_self
    rwa [tsub_tsub_cancel_of_le hr] at this

/-- The path reversed at `T` and continued, a planar Brownian motion again. -/
def revProc (Z : ℝ≥0 → Ω → ℝ × ℝ) (T u : ℝ≥0) (ω : Ω) : ℝ × ℝ :=
  Z (if u ≤ T then T - u else u) ω - (if u ≤ T then (1 : ℝ) else 2) • Z T ω

lemma isPlanarBM_revProc [IsProbabilityMeasure P] {σ ρ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ} (hZ : IsPlanarBM σ ρ Z P)
    (hc : ∀ ω, Continuous fun t => Z t ω) (h0 : ∀ ω, Z 0 ω = 0) (T : ℝ≥0) : IsPlanarBM σ ρ (revProc Z T) P := by
  set f : ℝ≥0 → ℝ≥0 := fun u => if u ≤ T then T - u else u with hf
  set g : ℝ≥0 → ℝ := fun u => if u ≤ T then 1 else 2 with hg
  have hR : ∀ u ω, revProc Z T u ω = Z (f u) ω - g u • Z T ω := fun u ω => rfl
  have L : ∀ t, MemLp (Z t) 2 P := fun t => (hZ.gauss.hasGaussianLaw_eval t).memLp_two
  have L1 : ∀ t, MemLp (fun ω => (Z t ω).1) 2 P := fun t => (L t).fst
  have L2 : ∀ t, MemLp (fun ω => (Z t ω).2) 2 P := fun t => (L t).snd
  have I1 : ∀ t, Integrable (fun ω => (Z t ω).1) P := fun t => (L1 t).integrable one_le_two
  have I2 : ∀ t, Integrable (fun ω => (Z t ω).2) P := fun t => (L2 t).integrable one_le_two
  -- the covariance of the combinations
  have cv : ∀ (X Y : ℝ≥0 → Ω → ℝ) (_ : ∀ t, MemLp (X t) 2 P) (_ : ∀ t, MemLp (Y t) 2 P) (κ : ℝ)
      (_ : ∀ s t, cov[X s, Y t; P] = κ * min (s : ℝ) t) (a b : ℝ≥0),
      cov[fun ω => X (f a) ω - g a * X T ω, fun ω => Y (f b) ω - g b * Y T ω; P] = κ * min (a : ℝ) b := by
    intro X Y hX hY κ hκ a b
    have e1 : (fun ω => X (f a) ω - g a * X T ω) = X (f a) - g a • X T := rfl
    have e2 : (fun ω => Y (f b) ω - g b * Y T ω) = Y (f b) - g b • Y T := rfl
    rw [e1, e2, covariance_sub_left (hX _) ((hX T).const_smul _) ((hY _).sub ((hY T).const_smul _)),
      covariance_sub_right (hX _) (hY _) ((hY T).const_smul _),
      covariance_sub_right ((hX T).const_smul _) (hY _) ((hY T).const_smul _)]
    simp only [covariance_smul_left, covariance_smul_right, hκ]
    have key : min (f a : ℝ) (f b) - g b * min (f a : ℝ) T - (g a * min (T : ℝ) (f b) - g a * (g b * min (T : ℝ) T))
        = min (a : ℝ) b := by
      simp only [hf, hg]
      by_cases ha : a ≤ T <;> by_cases hb : b ≤ T <;> simp only [ha, hb, if_true, if_false, min_self]
      · have ha' : (a : ℝ) ≤ T := by exact_mod_cast ha
        have hb' : (b : ℝ) ≤ T := by exact_mod_cast hb
        rw [NNReal.coe_sub ha, NNReal.coe_sub hb]
        have a0 := a.coe_nonneg
        have b0 := b.coe_nonneg
        rw [min_eq_left (by linarith : (T : ℝ) - a ≤ T), min_eq_right (by linarith : (T : ℝ) - b ≤ T)]
        rcases le_total (a : ℝ) b with h | h
        · rw [min_eq_left h, min_eq_right (by linarith : (T : ℝ) - b ≤ T - a)]; ring
        · rw [min_eq_right h, min_eq_left (by linarith : (T : ℝ) - a ≤ T - b)]; ring
      · have ha' : (a : ℝ) ≤ T := by exact_mod_cast ha
        have hb' : (T : ℝ) < b := by exact_mod_cast not_le.1 hb
        have a0 := a.coe_nonneg
        rw [NNReal.coe_sub ha, min_eq_left (by linarith : (T : ℝ) - a ≤ b), min_eq_left (by linarith : (T : ℝ) - a ≤ T),
          min_eq_left (by linarith : (T : ℝ) ≤ b), min_eq_left (by linarith : (a : ℝ) ≤ b)]
        ring
      · have hb' : (b : ℝ) ≤ T := by exact_mod_cast hb
        have ha' : (T : ℝ) < a := by exact_mod_cast not_le.1 ha
        have b0 := b.coe_nonneg
        rw [NNReal.coe_sub hb, min_eq_right (by linarith : (T : ℝ) - b ≤ a), min_eq_right (by linarith : (T : ℝ) ≤ a),
          min_eq_right (by linarith : (T : ℝ) - b ≤ T), min_eq_right (by linarith : (b : ℝ) ≤ a)]
        ring
      · have ha' : (T : ℝ) < a := by exact_mod_cast not_le.1 ha
        have hb' : (T : ℝ) < b := by exact_mod_cast not_le.1 hb
        rw [min_eq_right (by linarith : (T : ℝ) ≤ a), min_eq_left (by linarith : (T : ℝ) ≤ b)]
        ring
    linear_combination κ * key
  have bm : ∀ s t : ℝ≥0, bmCov (s : ℝ) t = min (s : ℝ) t := fun s t => by
    unfold bmCov
    rw [abs_of_nonneg s.coe_nonneg, abs_of_nonneg t.coe_nonneg]
    rcases le_total (s : ℝ) t with h | h
    · rw [abs_of_nonneg (by linarith), min_eq_left h]; ring
    · rw [abs_of_nonpos (by linarith), min_eq_right h]; ring
  have r1 : ∀ u, (fun ω => (revProc Z T u ω).1) = fun ω => (Z (f u) ω).1 - g u * (Z T ω).1 := fun u => rfl
  have r2 : ∀ u, (fun ω => (revProc Z T u ω).2) = fun ω => (Z (f u) ω).2 - g u * (Z T ω).2 := fun u => rfl
  refine ⟨?_, fun t => ?_, fun t => ?_, fun a b => ?_, fun a b => ?_, fun a b => ?_, ae_of_all _ fun ω => ?_⟩
  · refine hZ.gauss.of_isGaussianProcess fun u => ?_
    classical
    refine ⟨{f u, T}, ContinuousLinearMap.proj (R := ℝ) (⟨f u, by simp⟩ : ({f u, T} : Finset ℝ≥0))
      - g u • ContinuousLinearMap.proj (R := ℝ) (⟨T, by simp⟩ : ({f u, T} : Finset ℝ≥0)), fun ω => ?_⟩
    rfl
  · rw [r1, integral_sub (I1 _) ((I1 T).const_mul _), integral_const_mul, hZ.mean₁, hZ.mean₁, mul_zero, sub_zero]
  · rw [r2, integral_sub (I2 _) ((I2 T).const_mul _), integral_const_mul, hZ.mean₂, hZ.mean₂, mul_zero, sub_zero]
  · rw [r1, r1, bm]
    exact cv _ _ L1 L1 _ (fun s t => by rw [hZ.cov₁₁, bm]) a b
  · rw [r2, r2, bm]
    exact cv _ _ L2 L2 _ (fun s t => by rw [hZ.cov₂₂, bm]) a b
  · rw [r1, r2, bm]
    exact cv _ _ L1 L2 _ (fun s t => by rw [hZ.cov₁₂, bm]) a b
  · change Continuous fun u => revProc Z T u ω
    have e : (fun u => revProc Z T u ω) = fun u => if u ≤ T then Z (T - u) ω - Z T ω else Z u ω - (2 : ℝ) • Z T ω := by
      funext u
      by_cases hu : u ≤ T
      · simp only [revProc, if_pos hu, one_smul]
      · simp only [revProc, if_neg hu]
    rw [e]
    refine Continuous.if_le (((hc ω).comp (continuous_const.sub continuous_id)).sub continuous_const)
      ((hc ω).sub continuous_const) continuous_id continuous_const fun u hu => ?_
    subst hu
    rw [tsub_self, h0, two_smul]
    abel

/-- At a fixed time the whitened reversed path is the beginning of a path of law `wienerC`. -/
lemma exists_reversed [IsProbabilityMeasure P] {σ ρ : ℝ} (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1)
    {Z : ℝ≥0 → Ω → ℝ × ℝ} (hZ : IsPlanarBM σ ρ Z P) (hm : ∀ t, Measurable (Z t))
    (hc : ∀ ω, Continuous fun t => Z t ω) (h0 : ∀ ω, Z 0 ω = 0) (T : ℝ≥0) :
    ∃ V : Ω → C(ℝ≥0, ℂ), Measurable V ∧ P.map V = wienerC ∧
      ∀ ω, ∀ u ≤ T, V ω u = whiten σ ρ (Z (T - u) ω - Z T ω) := by
  have hR := isPlanarBM_revProc hZ hc h0 T
  have mR : ∀ u, Measurable (revProc Z T u) := fun u => by
    have h1 := hm (if u ≤ T then T - u else u)
    have h2 := hm T
    unfold revProc
    fun_prop
  have cR : ∀ ω, Continuous fun u => revProc Z T u ω := by
    intro ω
    have e : (fun u => revProc Z T u ω) = fun u => if u ≤ T then Z (T - u) ω - Z T ω else Z u ω - (2 : ℝ) • Z T ω := by
      funext u
      by_cases hu : u ≤ T
      · simp only [revProc, if_pos hu, one_smul]
      · simp only [revProc, if_neg hu]
    rw [e]
    refine Continuous.if_le (((hc ω).comp (continuous_const.sub continuous_id)).sub continuous_const)
      ((hc ω).sub continuous_const) continuous_id continuous_const fun u hu => ?_
    subst hu
    rw [tsub_self, h0, two_smul]
    abel
  refine ⟨fun ω => ⟨fun u => whiten σ ρ (revProc Z T u ω), (MoT.Pf.S02_C0.continuous_whiten σ ρ).comp (cR ω)⟩,
    ContinuousMap.measurable_iff_eval.2 fun u => (MoT.Pf.S02_C0.continuous_whiten σ ρ).measurable.comp (mR u),
    map_toC_whiten hσ hρ hR mR cR, fun ω u hu => ?_⟩
  simp only [ContinuousMap.coe_mk, revProc, if_pos hu, one_smul]

end MoT.Sec24N3
