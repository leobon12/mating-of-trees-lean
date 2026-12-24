import MoT.Pf.S24_N2c
import MoT.POIA

/-!
# Number 24.N2, fourth part: the limit of the occupation times

The occupation time before the inverse clock `T_v` has, by scaling, the law of a multiple of the occupation time at scale `1` before
`T_{v δ^{-2β}}`, and the latter is a sum over the Poisson marks. So its Laplace transform is explicit and converges to that of the constant
`v C₀`, where `C₀` is the mean occupation time of an excursion.
-/

set_option autoImplicit false

noncomputable section

namespace MoT.Pf.S24_N2

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real
open MoT.Lev MoT.Sec24N2 MoT.POIA MoT.Pf.S02_C5 MoT.Pf.S24_N1 MoT.Pf.S02_B6b

universe u

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ β : ℝ}
  {W : ℝ≥0 → Ω → ℝ × ℝ} {hWc : ∀ ω, Continuous fun t => W t ω} {𝓕 : Filtration ℝ≥0 mΩ} {ℓ : ℝ≥0 → Ω → ℝ≥0}
  {n : Measure (C(ℝ≥0, ℝ × ℝ) × ℝ≥0)}

/-- What the limit argument uses: a continuous version of the Brownian motion, the index `β = 1 - p/2`, a clock of the set of
simultaneous minima and the Poisson marks of its gaps. -/
structure Core (σ ρ β : ℝ) (W : ℝ≥0 → Ω → ℝ × ℝ) (hWc : ∀ ω, Continuous fun t => W t ω) (𝓕 : Filtration ℝ≥0 mΩ)
    (ℓ : ℝ≥0 → Ω → ℝ≥0) (n : Measure (C(ℝ≥0, ℝ × ℝ) × ℝ≥0)) (P : Measure Ω) : Prop where
  hσ : 0 < σ
  hρ : 0 < ρ ∧ ρ < 1
  bm : IsPlanarBM σ ρ W P
  filt : IsIncrFilt 𝓕 W P
  zero : ∀ ω, W 0 ω = 0
  index : β = 1 - expo ρ / 2
  meas : ∀ t, Measurable (ℓ t)
  clock : ∀ᵐ ω ∂P, IsClock (simMin (pathC W hWc ω)) (path ℓ ω)
  gaps : ∀ᵐ ω ∂P, GapClock β (simMin (pathC W hWc ω)) (path ℓ ω)
  poisson : IsPoisson (fun ω => markMeasure (gapLabels (path ℓ ω)) (gapMark (path ℓ ω) (pathC W hWc ω))) (leb.prod n) P

lemma expo_bounds (hρ : 0 < ρ ∧ ρ < 1) : 1 < expo ρ ∧ expo ρ < 2 := by
  have h1 : angle ρ = π - Real.arccos ρ := Real.arccos_neg ρ
  have h2 : 0 < Real.arccos ρ := Real.arccos_pos.2 hρ.2
  have h3 : Real.arccos ρ < π / 2 := Real.arccos_lt_pi_div_two.2 hρ.1
  have h4 : 0 < angle ρ := by rw [h1]; linarith [Real.pi_pos]
  unfold expo
  constructor
  · rw [lt_div_iff₀ h4]; linarith
  · rw [div_lt_iff₀ h4]; linarith

/-- The inverse clock. -/
def Tinv (ℓ : ℝ≥0 → Ω → ℝ≥0) (v : ℝ≥0) (ω : Ω) : ℝ≥0 := invR (path ℓ ω) v

/-- The factor `a = δ^{2-p}`. -/
def aδ (ρ δ : ℝ) : ℝ := δ ^ (2 - expo ρ)

/-- The occupation time before `T_v`, written through the scaled path. -/
def Yv (ρ β : ℝ) (W : ℝ≥0 → Ω → ℝ × ℝ) (hWc : ∀ ω, Continuous fun t => W t ω) (δ : ℝ) (v : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (aδ ρ δ) * Gfun β (v / (aδ ρ δ).toNNReal) (dil δ.toNNReal (pathC W hWc ω))

lemma measurableZ (C : Core σ ρ β W hWc 𝓕 ℓ n P) : Measurable (pathC W hWc) :=
  measurable_pathC hWc fun t => (C.filt.adapted t).mono (𝓕.le t) le_rfl

lemma dil_one (z : C(ℝ≥0, ℝ × ℝ)) : dil 1 z = z := by
  ext u <;> simp [dil]

lemma dil_eq (C : Core σ ρ β W hWc 𝓕 ℓ n P) (δ : ℝ≥0) (ω : Ω) :
    dil δ (pathC W hWc ω) = pathC (after W 0 (δ ^ 2)) (continuous_after hWc 0 (δ ^ 2)) ω := by
  ext1 u
  change (δ : ℝ)⁻¹ • W (δ ^ 2 * u) ω = (Real.sqrt ((δ ^ 2 : ℝ≥0) : ℝ))⁻¹ • (W (0 + δ ^ 2 * u) ω - W 0 ω)
  rw [zero_add, C.zero, sub_zero, NNReal.coe_pow, Real.sqrt_sq δ.coe_nonneg]

lemma measurable_dil_path (C : Core σ ρ β W hWc 𝓕 ℓ n P) {δ : ℝ≥0} (hδ : δ ≠ 0) :
    Measurable fun ω => dil δ (pathC W hWc ω) := by
  have h := (after_law C.hσ ⟨by linarith [C.hρ.1], C.hρ.2⟩ C.bm C.filt hWc 0 (pow_ne_zero 2 hδ)).1
  rwa [show (fun ω => dil δ (pathC W hWc ω)) = pathC (after W 0 (δ ^ 2)) (continuous_after hWc 0 (δ ^ 2)) from
    funext (dil_eq C δ)]

/-- Scaling: the scaled path has the law of the path. -/
lemma lintegral_dil (C : Core σ ρ β W hWc 𝓕 ℓ n P) {δ : ℝ≥0} (hδ : δ ≠ 0) {f : C(ℝ≥0, ℝ × ℝ) → ℝ≥0∞}
    (hf : Measurable f) : ∫⁻ ω, f (dil δ (pathC W hWc ω)) ∂P = ∫⁻ ω, f (pathC W hWc ω) ∂P := by
  have h := (after_law C.hσ ⟨by linarith [C.hρ.1], C.hρ.2⟩ C.bm C.filt hWc 0 (pow_ne_zero 2 hδ)).2.2
  rw [← lintegral_map hf (measurable_dil_path C hδ), ← lintegral_map hf (measurableZ C)]
  congr 1
  rwa [show (fun ω => dil δ (pathC W hWc ω)) = pathC (after W 0 (δ ^ 2)) (continuous_after hWc 0 (δ ^ 2)) from
    funext (dil_eq C δ)]

/-! ## The set of simultaneous minima is null -/

lemma ae_null (C : Core σ ρ β W hWc 𝓕 ℓ n P) : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, leb (simMin (pathC W hWc ω) ∩ Iic T) = 0 := by
  have hWm : ∀ t, Measurable (W t) := fun t => (C.filt.adapted t).mono (𝓕.le t) le_rfl
  obtain ⟨K, hK, hmom⟩ := moments.{u} C.hσ (ρ := ρ) ⟨by linarith [C.hρ.1], C.hρ.2⟩
  have hp := expo_bounds C.hρ
  have key : ∀ M : ℕ, ∀ᵐ ω ∂P, leb (simMin (pathC W hWc ω) ∩ Iic (M : ℝ≥0)) = 0 := by
    intro M
    set d : ℕ → ℝ≥0 := fun k => 1 / ((k : ℝ≥0) + 1) with hd
    have hd0 : ∀ k, d k ≠ 0 := fun k => by simp [hd]
    set g : Ω → ℝ≥0∞ := fun ω => ⨅ k, time W (d k) M ω with hg
    have hgm : Measurable g := by
      rw [hg]; exact Measurable.iInf fun k => measurable_time hWm hWc (hd0 k) measurable_const
    have hle : ∀ k, ∫⁻ ω, g ω ∂P ≤ ENNReal.ofReal (K * (d k : ℝ) ^ expo ρ) * Ip (expo ρ) M := fun k =>
      (lintegral_mono fun ω => iInf_le _ k).trans
        (hmom Ω mΩ P W 𝓕 C.bm C.filt hWc C.zero (d k) (hd0 k) M).1
    have hlim : Tendsto (fun k => ENNReal.ofReal (K * (d k : ℝ) ^ expo ρ) * Ip (expo ρ) M) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k => (d k : ℝ)) atTop (𝓝 0) := by
        refine (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun k => ?_
        simp [hd]
      have h2 : Tendsto (fun k => K * (d k : ℝ) ^ expo ρ) atTop (𝓝 (K * 0 ^ expo ρ)) :=
        (h1.rpow_const (Or.inr (by linarith [hp.1]))).const_mul K
      rw [Real.zero_rpow (by linarith [hp.1]), mul_zero] at h2
      have h3 := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h2) (b := Ip (expo ρ) M)
        (Or.inr (Ip_lt_top hp.2 M).ne)
      simpa using h3
    have h0 : ∫⁻ ω, g ω ∂P = 0 := le_antisymm (ge_of_tendsto' hlim hle) zero_le
    filter_upwards [(lintegral_eq_zero_iff hgm).1 h0] with ω hω
    refine le_antisymm (le_trans (le_iInf fun k => ?_) (le_of_eq hω)) zero_le
    refine measure_mono (inter_subset_inter_left _ fun s hs r hr => ?_)
    have hdk : (0 : ℝ) < d k := NNReal.coe_pos.2 (pos_iff_ne_zero.2 (hd0 k))
    have h := hs r hr
    exact ⟨(sub_nonpos.2 h.1).trans_lt hdk, (sub_nonpos.2 h.2).trans_lt hdk⟩
  filter_upwards [ae_all_iff.2 key] with ω hω T
  exact measure_mono_null (inter_subset_inter_right _ (Iic_subset_Iic.2 (Nat.le_ceil T))) (hω ⌈T⌉₊)

/-! ## The representation at scale 1 and at scale `δ` -/

/-- The good event: the clock is a clock with the gap count formula and the set of minima is null. -/
def Good (β : ℝ) (W : ℝ≥0 → Ω → ℝ × ℝ) (hWc : ∀ ω, Continuous fun t => W t ω) (ℓ : ℝ≥0 → Ω → ℝ≥0) (ω : Ω) : Prop :=
  IsClock (simMin (pathC W hWc ω)) (path ℓ ω) ∧ GapClock β (simMin (pathC W hWc ω)) (path ℓ ω) ∧
    ∀ T : ℝ≥0, leb (simMin (pathC W hWc ω) ∩ Iic T) = 0

lemma ae_good (C : Core σ ρ β W hWc 𝓕 ℓ n P) : ∀ᵐ ω ∂P, Good β W hWc ℓ ω := by
  filter_upwards [C.clock, C.gaps, ae_null C] with ω h1 h2 h3
  exact ⟨h1, h2, h3⟩

lemma beta_lt (C : Core σ ρ β W hWc 𝓕 ℓ n P) : β < 1 := by
  rw [C.index]; linarith [(expo_bounds C.hρ).1]

lemma Gfun_marks (C : Core σ ρ β W hWc 𝓕 ℓ n P) {ω : Ω} (h : Good β W hWc ℓ ω) (w : ℝ≥0) :
    Gfun β w (pathC W hWc ω) =
      ∫⁻ x, fw w x ∂markMeasure (gapLabels (path ℓ ω)) (gapMark (path ℓ ω) (pathC W hWc ω)) := by
  have e := Gfun_dil (beta_lt C) (one_ne_zero : (1 : ℝ≥0) ≠ 0) h.2.1 h.1.mono h.1.top w
  rw [dil_one] at e
  simp only [one_pow, ENNReal.coe_one, inv_one, one_mul, NNReal.coe_one, Real.one_rpow, Real.toNNReal_coe] at e
  rw [e]
  exact leb_near_eq_sum h.1 (h.2.2 _)

lemma aδ_pos {δ : ℝ} (hδ : 0 < δ) : 0 < aδ ρ δ := Real.rpow_pos_of_pos hδ _

/-- `Yv` is `δ^{-p}` times the occupation time before `T_v`. -/
lemma Yv_eq (C : Core σ ρ β W hWc 𝓕 ℓ n P) {ω : Ω} (h : Good β W hWc ℓ ω) {δ : ℝ} (hδ : 0 < δ) (v : ℝ≥0) :
    Yv ρ β W hWc δ v ω =
      ENNReal.ofReal (δ ^ (-expo ρ)) * leb (nearMin (pathC W hWc ω) δ ∩ Iic (Tinv ℓ v ω)) := by
  have hδ' : δ.toNNReal ≠ 0 := (Real.toNNReal_pos.2 hδ).ne'
  have hc : ((δ.toNNReal : ℝ≥0) : ℝ) = δ := Real.coe_toNNReal _ hδ.le
  have ha := aδ_pos (ρ := ρ) hδ
  have e1 : ((δ.toNNReal : ℝ) ^ 2) ^ β = aδ ρ δ := by
    rw [hc, aδ, ← Real.rpow_natCast, ← Real.rpow_mul hδ.le, C.index]
    congr 1
    push_cast
    ring
  have e2 : (((δ.toNNReal : ℝ) ^ 2) ^ β * ((v / (aδ ρ δ).toNNReal : ℝ≥0) : ℝ)).toNNReal = v := by
    rw [e1, NNReal.coe_div, Real.coe_toNNReal _ ha.le, mul_div_cancel₀ _ ha.ne', Real.toNNReal_coe]
  have e3 : ENNReal.ofReal (aδ ρ δ) * ((δ.toNNReal ^ 2 : ℝ≥0) : ℝ≥0∞)⁻¹ = ENNReal.ofReal (δ ^ (-expo ρ)) := by
    have h2 : ((δ.toNNReal ^ 2 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (δ ^ 2) := by
      rw [ENNReal.coe_pow, ENNReal.ofReal_pow hδ.le]; rfl
    rw [h2, ← ENNReal.ofReal_inv_of_pos (pow_pos hδ 2), ← ENNReal.ofReal_mul ha.le]
    congr 1
    rw [aδ, ← Real.rpow_natCast δ 2, ← Real.rpow_neg hδ.le, ← Real.rpow_add hδ]
    congr 1
    push_cast
    ring
  unfold Yv
  rw [Gfun_dil (beta_lt C) hδ' h.2.1 h.1.mono h.1.top, e2, hc, ← mul_assoc, e3]
  rfl

lemma measurable_Yv (C : Core σ ρ β W hWc 𝓕 ℓ n P) {δ : ℝ} (hδ : 0 < δ) (v : ℝ≥0) :
    Measurable (Yv ρ β W hWc δ v) :=
  ((measurable_Gfun β _).comp (measurable_dil_path C (Real.toNNReal_pos.2 hδ).ne')).const_mul _

/-! ## The Laplace transform -/

/-- `G(c) = ∫ (1 - e^{-c r}) dn`. -/
def Gn (n : Measure (C(ℝ≥0, ℝ × ℝ) × ℝ≥0)) (c : ℝ) : ℝ≥0∞ := ∫⁻ y, (1 - nexp (ENNReal.ofReal c * rexc y)) ∂n

/-- The mean occupation time of an excursion. -/
def Ir (n : Measure (C(ℝ≥0, ℝ × ℝ) × ℝ≥0)) : ℝ≥0∞ := ∫⁻ y, rexc y ∂n

/-- The exponent of the Laplace transform. -/
def Psi (ρ : ℝ) (n : Measure (C(ℝ≥0, ℝ × ℝ) × ℝ≥0)) (lam δ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (aδ ρ δ)⁻¹ * Gn n (lam * aδ ρ δ)

lemma laplace_Yv [SigmaFinite n] (C : Core σ ρ β W hWc 𝓕 ℓ n P) {δ : ℝ} (hδ : 0 < δ) (v : ℝ≥0) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    ∫⁻ ω, nexp (ENNReal.ofReal lam * Yv ρ β W hWc δ v ω) ∂P = nexp (v * Psi ρ n lam δ) := by
  have hδ' : δ.toNNReal ≠ 0 := (Real.toNNReal_pos.2 hδ).ne'
  have ha := aδ_pos (ρ := ρ) hδ
  have : SFinite leb := by unfold leb; infer_instance
  set w : ℝ≥0 := v / (aδ ρ δ).toNNReal with hw
  set c : ℝ≥0∞ := ENNReal.ofReal (lam * aδ ρ δ) with hc
  have hm : Measurable fun z => nexp (c * Gfun β w z) := measurable_nexp.comp ((measurable_Gfun β w).const_mul c)
  have e1 : ∀ ω, nexp (ENNReal.ofReal lam * Yv ρ β W hWc δ v ω) = nexp (c * Gfun β w (dil δ.toNNReal (pathC W hWc ω))) := by
    intro ω
    rw [Yv, ← mul_assoc, ← ENNReal.ofReal_mul hlam]
  have e2 : ∀ᵐ ω ∂P, nexp (c * Gfun β w (pathC W hWc ω)) =
      nexp (∫⁻ x, c * fw w x ∂markMeasure (gapLabels (path ℓ ω)) (gapMark (path ℓ ω) (pathC W hWc ω))) := by
    filter_upwards [ae_good C] with ω hω
    rw [Gfun_marks C hω, lintegral_const_mul _ (measurable_fw w)]
  simp_rw [e1]
  rw [lintegral_dil C hδ' hm, lintegral_congr_ae e2, laplace C.poisson ((measurable_fw w).const_mul c)]
  congr 1
  have e3 : ∀ x : ℝ≥0 × (C(ℝ≥0, ℝ × ℝ) × ℝ≥0), 1 - nexp (c * fw w x) =
      (Iic w).indicator 1 x.1 * (1 - nexp (c * rexc x.2)) := by
    intro x
    unfold fw
    by_cases hx : x.1 ∈ Iic w
    · simp only [indicator_of_mem hx, Pi.one_apply, one_mul]
    · simp only [indicator_of_notMem hx, zero_mul, mul_zero, nexp_zero, tsub_self]
  have e4 : (w : ℝ≥0∞) = v * ENNReal.ofReal (aδ ρ δ)⁻¹ := by
    have h : (aδ ρ δ).toNNReal ≠ 0 := (Real.toNNReal_pos.2 ha).ne'
    rw [hw, ENNReal.coe_div h, ENNReal.ofReal_inv_of_pos ha, div_eq_mul_inv]
    rfl
  have hg : Measurable fun y : C(ℝ≥0, ℝ × ℝ) × ℝ≥0 => 1 - nexp (c * rexc y) :=
    measurable_const.sub (measurable_nexp.comp (measurable_rexc.const_mul c))
  calc ∫⁻ x, (1 - nexp (c * fw w x)) ∂leb.prod n
      = ∫⁻ x, (Iic w).indicator 1 x.1 * (1 - nexp (c * rexc x.2)) ∂leb.prod n := lintegral_congr e3
    _ = (∫⁻ u, (Iic w).indicator 1 u ∂leb) * ∫⁻ y, (1 - nexp (c * rexc y)) ∂n :=
        lintegral_prod_mul (measurable_one.indicator measurableSet_Iic).aemeasurable hg.aemeasurable
    _ = v * Psi ρ n lam δ := by
        rw [lintegral_indicator_one measurableSet_Iic, leb_Iic, e4, Psi, Gn, mul_assoc]

/-! ## The limit of the exponent -/

lemma one_sub_nexp_le (x : ℝ≥0∞) : 1 - nexp x ≤ x := by
  rcases eq_or_ne x ⊤ with h | h
  · rw [h]; exact le_top
  have h1 : 1 - x.toReal ≤ Real.exp (-x.toReal) := by linarith [Real.add_one_le_exp (-x.toReal)]
  rw [nexp_of_ne_top h, tsub_le_iff_right]
  calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
    _ ≤ ENNReal.ofReal (x.toReal + Real.exp (-x.toReal)) := ENNReal.ofReal_le_ofReal (by linarith)
    _ = x + ENNReal.ofReal (Real.exp (-x.toReal)) := by
        rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (Real.exp_pos _).le, ENNReal.ofReal_toReal h]

lemma Psi_le {lam δ : ℝ} (hlam : 0 ≤ lam) (hδ : 0 < δ) : Psi ρ n lam δ ≤ ENNReal.ofReal lam * Ir n := by
  have ha := aδ_pos (ρ := ρ) hδ
  calc Psi ρ n lam δ ≤ ENNReal.ofReal (aδ ρ δ)⁻¹ * ∫⁻ y, ENNReal.ofReal (lam * aδ ρ δ) * rexc y ∂n :=
        mul_le_mul_right (lintegral_mono fun y => one_sub_nexp_le _) _
    _ = ENNReal.ofReal lam * Ir n := by
        rw [lintegral_const_mul _ measurable_rexc, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 ha.le), Ir]
        congr 2
        field_simp

lemma tendsto_aδ (hρ : 0 < ρ ∧ ρ < 1) : Tendsto (aδ ρ) (𝓝[>] 0) (𝓝[>] 0) := by
  have hp : 0 < 2 - expo ρ := by linarith [(expo_bounds hρ).2]
  refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun δ hδ => aδ_pos hδ⟩
  have h := (Real.continuousAt_rpow_const 0 (2 - expo ρ) (Or.inr hp.le)).tendsto
  rw [Real.zero_rpow hp.ne'] at h
  exact h.mono_left nhdsWithin_le_nhds

lemma tendsto_slope_nexp {lam : ℝ} (hlam : 0 ≤ lam) (r : ℝ≥0∞) (hr : r ≠ ⊤) :
    Tendsto (fun a : ℝ => ENNReal.ofReal a⁻¹ * (1 - nexp (ENNReal.ofReal (lam * a) * r))) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal lam * r)) := by
  set s := r.toReal with hs
  have hs0 : 0 ≤ s := ENNReal.toReal_nonneg
  have hd : HasDerivAt (fun a : ℝ => 1 - Real.exp (-(lam * a * s))) (lam * s) 0 := by
    have h := ((((hasDerivAt_id (0 : ℝ)).const_mul lam).mul_const s).neg.exp).const_sub 1
    simpa using h
  have h := hd.tendsto_slope_zero_right
  simp only [zero_add, mul_zero, zero_mul, neg_zero, Real.exp_zero, sub_self, sub_zero, smul_eq_mul] at h
  have h' := ENNReal.tendsto_ofReal h
  have e : ENNReal.ofReal (lam * s) = ENNReal.ofReal lam * r := by
    rw [ENNReal.ofReal_mul hlam, hs, ENNReal.ofReal_toReal hr]
  rw [e] at h'
  refine h'.congr' (eventually_mem_nhdsWithin.mono fun a (ha : 0 < a) => ?_)
  have h1 : ENNReal.ofReal (lam * a) * r = ENNReal.ofReal (lam * a * s) := by
    rw [ENNReal.ofReal_mul (mul_nonneg hlam ha.le), hs, ENNReal.ofReal_toReal hr]
  change _ = ENNReal.ofReal a⁻¹ * (1 - nexp (ENNReal.ofReal (lam * a) * r))
  rw [h1, nexp_ofReal (mul_nonneg (mul_nonneg hlam ha.le) hs0), ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (Real.exp_pos _).le, ← ENNReal.ofReal_mul (inv_nonneg.2 ha.le)]

lemma tendsto_Psi (hρ : 0 < ρ ∧ ρ < 1) {lam : ℝ} (hlam : 0 ≤ lam) :
    Tendsto (Psi ρ n lam) (𝓝[>] 0) (𝓝 (ENNReal.ofReal lam * Ir n)) := by
  refine tendsto_iff_seq_tendsto.2 fun d hd => ?_
  have hpos : ∀ᶠ k in atTop, 0 < d k := hd.eventually (eventually_mem_nhdsWithin)
  have ha := (tendsto_aδ hρ).comp hd
  set f : ℕ → C(ℝ≥0, ℝ × ℝ) × ℝ≥0 → ℝ≥0∞ := fun k y =>
    ENNReal.ofReal (aδ ρ (d k))⁻¹ * (1 - nexp (ENNReal.ofReal (lam * aδ ρ (d k)) * rexc y)) with hf
  have hfm : ∀ k, Measurable (f k) := fun k =>
    (measurable_const.sub (measurable_nexp.comp (measurable_rexc.const_mul _))).const_mul _
  have hF : ∀ k, Psi ρ n lam (d k) = ∫⁻ y, f k y ∂n := fun k => by
    rw [Psi, Gn, ← lintegral_const_mul]
    exact measurable_const.sub (measurable_nexp.comp (measurable_rexc.const_mul _))
  have hlow : ENNReal.ofReal lam * Ir n ≤ liminf (fun k => ∫⁻ y, f k y ∂n) atTop := by
    have e : ∀ y, liminf (fun k => f k y) atTop = ENNReal.ofReal lam * rexc y := fun y =>
      ((tendsto_slope_nexp hlam _ (rexc_ne_top y)).comp ha).liminf_eq
    refine le_of_eq_of_le ?_ (lintegral_liminf_le hfm)
    simp_rw [e]
    rw [lintegral_const_mul _ measurable_rexc, Ir]
  change Tendsto (fun k => Psi ρ n lam (d k)) atTop _
  simp_rw [hF]
  refine tendsto_of_le_liminf_of_limsup_le hlow (limsup_le_of_le (h := hpos.mono fun k hk => ?_))
  rw [← hF]
  exact Psi_le hlam hk

/-! ## The constant -/

lemma measure_le_clock (C : Core σ ρ β W hWc 𝓕 ℓ n P) (c : ℝ≥0) :
    Tendsto (fun k : ℕ => P {ω | ℓ k ω ≤ c}) atTop (𝓝 0) := by
  have hm : ∀ k : ℕ, MeasurableSet {ω | ℓ k ω ≤ c} := fun k => measurableSet_le (C.meas _) measurable_const
  have h := tendsto_lintegral_of_dominated_convergence (μ := P) (F := fun k : ℕ => {ω | ℓ k ω ≤ c}.indicator 1)
    (f := 0) (fun _ => 1) (fun k => measurable_one.indicator (hm k))
    (fun k => Eventually.of_forall fun ω => indicator_le_self' (fun _ _ => zero_le) ω) (by simp) ?_
  · simpa only [lintegral_indicator_one (hm _), Pi.zero_apply, lintegral_zero] using h
  · filter_upwards [C.clock] with ω hω
    have h1 : ∀ᶠ k : ℕ in atTop, c < ℓ k ω :=
      (hω.top.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop c
    refine tendsto_const_nhds.congr' (h1.mono fun k hk => ?_)
    exact (indicator_of_notMem (show ω ∉ {ω | ℓ k ω ≤ c} from not_le.2 hk) 1).symm

lemma measure_ge_clock (C : Core σ ρ β W hWc 𝓕 ℓ n P) (M : ℝ≥0) :
    Tendsto (fun k : ℕ => P {ω | (k : ℝ≥0) ≤ ℓ M ω}) atTop (𝓝 0) := by
  have h := tendsto_measure_iInter_atTop (μ := P) (s := fun k : ℕ => {ω | (k : ℝ≥0) ≤ ℓ M ω})
    (fun k => (measurableSet_le measurable_const (C.meas M)).nullMeasurableSet)
    (fun i j hij ω (hω : (j : ℝ≥0) ≤ ℓ M ω) => le_trans (Nat.cast_le.2 hij) hω) ⟨0, measure_ne_top _ _⟩
  have e : ⋂ k : ℕ, {ω | (k : ℝ≥0) ≤ ℓ M ω} = ∅ := by
    refine eq_empty_of_forall_notMem fun ω hω => ?_
    obtain ⟨k, hk⟩ := exists_nat_gt (ℓ M ω)
    exact absurd (mem_iInter.1 hω k) (not_le.2 hk)
  rwa [e, measure_empty] at h

lemma Ir_ne_top [SigmaFinite n] (C : Core σ ρ β W hWc 𝓕 ℓ n P) : Ir n ≠ ⊤ := by
  intro htop
  have hWm : ∀ t, Measurable (W t) := fun t => (C.filt.adapted t).mono (𝓕.le t) le_rfl
  obtain ⟨K, hK, hmom⟩ := moments.{u} C.hσ (ρ := ρ) ⟨by linarith [C.hρ.1], C.hρ.2⟩
  have hp := expo_bounds C.hρ
  have h4 : (0 : ℝ≥0∞) < 4⁻¹ := ENNReal.inv_pos.2 (by norm_num)
  obtain ⟨M, hM⟩ := ((measure_le_clock C 1).eventually_lt_const h4).exists
  set B : ℝ≥0∞ := ENNReal.ofReal K * Ip (expo ρ) M with hB
  have hBtop : B ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Ip_lt_top hp.2 _).ne
  set L : ℝ≥0 := 4 * B.toNNReal + 1 with hL
  have hL0 : (L : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 (by positivity)
  have hBL : B / L ≤ 4⁻¹ := by
    refine ENNReal.div_le_of_le_mul ?_
    have h1 : (4 : ℝ≥0∞) * B ≤ L := by
      rw [hL, ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_toNNReal hBtop]
      exact le_self_add
    calc B = 4⁻¹ * (4 * B) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
      _ ≤ 4⁻¹ * L := mul_le_mul_right h1 _
  have half : ∀ δ : ℝ, 0 < δ →
      nexp L * 2⁻¹ ≤ ∫⁻ ω, nexp (ENNReal.ofReal 1 * Yv ρ β W hWc δ 1 ω) ∂P := by
    intro δ hδ
    have hδ' : δ.toNNReal ≠ 0 := (Real.toNNReal_pos.2 hδ).ne'
    set S : Set Ω := {ω | Yv ρ β W hWc δ 1 ω ≤ L} with hS
    set X : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (δ ^ (-expo ρ)) * time W δ.toNNReal M ω with hX
    have hXm : Measurable X := (measurable_time hWm hWc hδ' measurable_const).const_mul _
    have hXint : ∫⁻ ω, X ω ∂P ≤ B := by
      have h1 := (hmom Ω mΩ P W 𝓕 C.bm C.filt hWc C.zero δ.toNNReal hδ' M).1
      rw [hX, lintegral_const_mul _ (measurable_time hWm hWc hδ' measurable_const)]
      refine (mul_le_mul_right h1 _).trans_eq ?_
      rw [Real.coe_toNNReal _ hδ.le, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hδ.le _), hB, mul_left_comm,
        ← Real.rpow_add hδ, neg_add_cancel, Real.rpow_zero, mul_one]
    have hmk : P {ω | (L : ℝ≥0∞) ≤ X ω} ≤ 4⁻¹ := by
      refine le_trans ?_ hBL
      rw [ENNReal.le_div_iff_mul_le (Or.inl hL0) (Or.inl ENNReal.coe_ne_top), mul_comm]
      exact (mul_meas_ge_le_lintegral hXm _).trans hXint
    have hcover : ∀ᵐ ω ∂P, ω ∈ S ∪ {ω | ℓ M ω ≤ 1} ∪ {ω | (L : ℝ≥0∞) ≤ X ω} := by
      filter_upwards [ae_good C] with ω hω
      by_cases h1 : ℓ M ω ≤ 1
      · exact Or.inl (Or.inr h1)
      by_cases h2 : (L : ℝ≥0∞) ≤ X ω
      · exact Or.inr h2
      refine Or.inl (Or.inl ?_)
      have hT : Tinv ℓ 1 ω ≤ M := csInf_le (OrderBot.bddBelow _) (show (M : ℝ≥0) ∈ {t | 1 < path ℓ ω t} from not_le.1 h1)
      change Yv ρ β W hWc δ 1 ω ≤ L
      rw [Yv_eq C hω hδ]
      refine le_trans ?_ (not_le.1 h2).le
      refine mul_le_mul_right ?_ _
      unfold time
      rw [Real.coe_toNNReal _ hδ.le]
      exact measure_mono (inter_subset_inter_right _ (Iic_subset_Iic.2 hT))
    have hS2 : 2⁻¹ ≤ P S := by
      have h1 : (1 : ℝ≥0∞) ≤ P S + 4⁻¹ + 4⁻¹ := by
        calc (1 : ℝ≥0∞) = P univ := measure_univ.symm
          _ ≤ P (S ∪ {ω | ℓ M ω ≤ 1} ∪ {ω | (L : ℝ≥0∞) ≤ X ω}) :=
              measure_mono_ae (hcover.mono fun ω h _ => h)
          _ ≤ P S + P {ω | ℓ M ω ≤ 1} + P {ω | (L : ℝ≥0∞) ≤ X ω} :=
              (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
          _ ≤ P S + 4⁻¹ + 4⁻¹ := add_le_add (add_le_add_right hM.le _) hmk
      have h2 : (4⁻¹ : ℝ≥0∞) + 4⁻¹ = 2⁻¹ := by
        rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by norm_num) (by norm_num),
          ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
      rw [add_assoc, h2] at h1
      have h3 := tsub_le_iff_right.2 h1
      rwa [ENNReal.one_sub_inv_two] at h3
    have hSm : MeasurableSet S := measurableSet_le (measurable_Yv C hδ 1) measurable_const
    calc nexp L * 2⁻¹ ≤ nexp L * P S := mul_le_mul_right hS2 _
      _ = ∫⁻ ω, S.indicator (fun _ => nexp L) ω ∂P := (lintegral_indicator_const hSm _).symm
      _ ≤ _ := by
          refine lintegral_mono fun ω => ?_
          by_cases hω : ω ∈ S
          · rw [indicator_of_mem hω, ENNReal.ofReal_one, one_mul]
            exact nexp_antitone hω
          · rw [indicator_of_notMem hω]; exact zero_le
  have hlim : Tendsto (fun δ => nexp (((1 : ℝ≥0) : ℝ≥0∞) * Psi ρ n 1 δ)) (𝓝[>] 0) (𝓝 0) := by
    have h := tendsto_Psi (n := n) C.hρ (lam := 1) zero_le_one
    rw [htop, ENNReal.ofReal_one, one_mul] at h
    have h' := (continuous_nexp.tendsto _).comp h
    rw [nexp_top] at h'
    simpa only [Function.comp_def, ENNReal.coe_one, one_mul] using h'
  have h0 : nexp L * 2⁻¹ ≤ 0 := by
    refine ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun δ (hδ : 0 < δ) => ?_)
    rw [← laplace_Yv C hδ 1 zero_le_one]
    exact half δ hδ
  have h1 : nexp L * 2⁻¹ ≠ 0 :=
    mul_ne_zero (fun h => ENNReal.coe_ne_top (nexp_eq_zero.1 h)) (ENNReal.inv_ne_zero.2 (by norm_num))
  exact h1 (le_antisymm h0 zero_le)

lemma Ir_ne_zero [SigmaFinite n] (C : Core σ ρ β W hWc 𝓕 ℓ n P) : Ir n ≠ 0 := by
  intro h0
  have hPsi : Psi ρ n 1 1 = 0 := by
    refine le_antisymm ?_ zero_le
    refine (Psi_le zero_le_one one_pos).trans_eq ?_
    rw [h0, mul_zero]
  have h1 := laplace_Yv C one_pos 1 (lam := 1) zero_le_one
  rw [hPsi, mul_zero, nexp_zero] at h1
  have h2 : ∀ᵐ ω ∂P, Yv ρ β W hWc 1 1 ω = 0 := by
    have hm : Measurable fun ω => nexp (ENNReal.ofReal 1 * Yv ρ β W hWc 1 1 ω) :=
      measurable_nexp.comp ((measurable_Yv C one_pos 1).const_mul _)
    have h3 : ∫⁻ ω, (1 - nexp (ENNReal.ofReal 1 * Yv ρ β W hWc 1 1 ω)) ∂P = 0 := by
      rw [lintegral_sub hm (by rw [h1]; exact ENNReal.one_ne_top) (Eventually.of_forall fun ω => nexp_le_one _), h1,
        lintegral_const, measure_univ, mul_one, tsub_self]
    filter_upwards [(lintegral_eq_zero_iff (measurable_const.sub hm : Measurable fun ω =>
      1 - nexp (ENNReal.ofReal 1 * Yv ρ β W hWc 1 1 ω))).1 h3] with ω hω
    have h4 : 1 ≤ nexp (ENNReal.ofReal 1 * Yv ρ β W hWc 1 1 ω) := tsub_eq_zero_iff_le.1 hω
    rw [ENNReal.ofReal_one, one_mul, ← nexp_zero] at h4
    exact le_antisymm (nexp_strictAnti.le_iff_ge.1 h4) zero_le
  have h5 : ∀ᵐ ω ∂P, False := by
    filter_upwards [h2, ae_good C] with ω hω hg
    rw [Yv_eq C hg one_pos, Real.one_rpow, ENNReal.ofReal_one, one_mul] at hω
    have hT : 0 < Tinv ℓ 1 ω := by
      have hlim : Tendsto (path ℓ ω) (𝓝 0) (𝓝 0) := by
        have h := hg.1.cont.tendsto 0
        rwa [hg.1.zero] at h
      obtain ⟨ε, hε, hsub⟩ := NNReal.nhds_zero_basis.mem_iff.1 (hlim.eventually_lt_const zero_lt_one)
      refine lt_of_lt_of_le hε (le_csInf (hg.1.top.eventually_gt_atTop 1).exists fun t ht => le_of_not_gt fun htε => ?_)
      exact absurd (show path ℓ ω t < 1 from hsub htε) (not_lt.2 (le_of_lt ht))
    have hN : ∀ᶠ s in 𝓝 (0 : ℝ≥0), ‖pathC W hWc ω s‖ < 1 / 2 := by
      have h := (pathC W hWc ω).continuous.norm.tendsto 0
      have e : pathC W hWc ω 0 = 0 := C.zero ω
      rw [e, norm_zero] at h
      exact h.eventually_lt_const (by norm_num)
    obtain ⟨ε, hε, hsub⟩ := NNReal.nhds_zero_basis.mem_iff.1 hN
    set η := min (ε / 2) (Tinv ℓ 1 ω) with hη
    have hη0 : 0 < η := lt_min (half_pos hε) hT
    have hsubset : Iic η ⊆ nearMin (pathC W hWc ω) 1 ∩ Iic (Tinv ℓ 1 ω) := by
      intro s (hs : s ≤ η)
      refine ⟨fun r hr => ?_, hs.trans (min_le_right _ _)⟩
      have hsε : s < ε := (hs.trans (min_le_left _ _)).trans_lt (half_lt_self hε)
      have h1 : ‖pathC W hWc ω s‖ < 1 / 2 := hsub hsε
      have h2 : ‖pathC W hWc ω r‖ < 1 / 2 := hsub (hr.trans_lt hsε)
      have h3 : ‖pathC W hWc ω s - pathC W hWc ω r‖ < 1 := (norm_sub_le _ _).trans_lt (by linarith)
      have h4 := (norm_fst_le (pathC W hWc ω s - pathC W hWc ω r)).trans_lt h3
      have h5 := (norm_snd_le (pathC W hWc ω s - pathC W hWc ω r)).trans_lt h3
      exact ⟨(le_abs_self _).trans_lt h4, (le_abs_self _).trans_lt h5⟩
    have h6 := measure_mono_null hsubset hω
    rw [leb_Iic, ENNReal.coe_eq_zero] at h6
    exact hη0.ne' h6
  obtain ⟨_, h⟩ := h5.exists
  exact h

/-! ## Convergence before the inverse clock -/

/-- The constant. -/
def Cnst (n : Measure (C(ℝ≥0, ℝ × ℝ) × ℝ≥0)) : ℝ := (Ir n).toReal

lemma Cnst_pos [SigmaFinite n] (C : Core σ ρ β W hWc 𝓕 ℓ n P) : 0 < Cnst n :=
  ENNReal.toReal_pos (Ir_ne_zero C) (Ir_ne_top C)

/-- The set where `y` is not within `ε` of `y₀`. -/
def Far (y0 ε : ℝ) (y : ℝ≥0∞) : Prop := y = ⊤ ∨ ε ≤ |y.toReal - y0|

lemma Yv_tendsto [SigmaFinite n] (C : Core σ ρ β W hWc 𝓕 ℓ n P) (v : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun δ => P {ω | Far (v * Cnst n) ε (Yv ρ β W hWc δ v ω)}) (𝓝[>] 0) (𝓝 0) := by
  set y0 : ℝ := v * Cnst n with hy0
  have hy00 : 0 ≤ y0 := mul_nonneg v.coe_nonneg ENNReal.toReal_nonneg
  set c : ℝ := Real.exp (-y0) with hc
  set η : ℝ := c * (1 - Real.exp (-ε)) with hη
  have hη0 : 0 < η := mul_pos (Real.exp_pos _) (sub_pos.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 hε)))
  set U : ℝ → Ω → ℝ := fun δ ω => (nexp (Yv ρ β W hWc δ v ω)).toReal with hU
  have hUm : ∀ δ, 0 < δ → Measurable (U δ) := fun δ hδ =>
    (measurable_nexp.comp (measurable_Yv C hδ v)).ennreal_toReal
  have hU01 : ∀ δ ω, 0 ≤ U δ ω ∧ U δ ω ≤ 1 := fun δ ω =>
    ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact nexp_le_one _)⟩
  -- the first two moments of `U`
  have hlim : ∀ lam : ℝ, 0 ≤ lam →
      Tendsto (fun δ => (∫⁻ ω, nexp (ENNReal.ofReal lam * Yv ρ β W hWc δ v ω) ∂P).toReal) (𝓝[>] 0)
        (𝓝 (Real.exp (-(lam * y0)))) := by
    intro lam hlam
    have h := ENNReal.Tendsto.const_mul (a := (v : ℝ≥0∞)) (tendsto_Psi (n := n) C.hρ hlam) (Or.inr ENNReal.coe_ne_top)
    have h' := (continuous_nexp.tendsto _).comp h
    have e : (v : ℝ≥0∞) * (ENNReal.ofReal lam * Ir n) = ENNReal.ofReal (lam * y0) := by
      rw [hy0, ENNReal.ofReal_mul hlam, ENNReal.ofReal_mul v.coe_nonneg, ENNReal.ofReal_coe_nnreal, Cnst,
        ENNReal.ofReal_toReal (Ir_ne_top C), mul_left_comm]
    rw [e, nexp_ofReal (mul_nonneg hlam hy00)] at h'
    have h'' := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp h'
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at h''
    refine h''.congr' (eventually_mem_nhdsWithin.mono fun δ (hδ : 0 < δ) => ?_)
    simp only [Function.comp_apply, laplace_Yv C hδ v hlam]
  have h1 : Tendsto (fun δ => ∫ ω, U δ ω ∂P) (𝓝[>] 0) (𝓝 c) := by
    have h := hlim 1 zero_le_one
    rw [one_mul] at h
    refine h.congr' (eventually_mem_nhdsWithin.mono fun δ (hδ : 0 < δ) => ?_)
    have hm : Measurable fun ω => nexp (Yv ρ β W hWc δ v ω) := measurable_nexp.comp (measurable_Yv C hδ v)
    change _ = ∫ ω, (nexp (Yv ρ β W hWc δ v ω)).toReal ∂P
    rw [integral_toReal hm.aemeasurable (Eventually.of_forall fun ω => (nexp_ne_top _).lt_top)]
    simp only [ENNReal.ofReal_one, one_mul]
  have h2 : Tendsto (fun δ => ∫ ω, U δ ω ^ 2 ∂P) (𝓝[>] 0) (𝓝 (c ^ 2)) := by
    have h := hlim 2 zero_le_two
    have e : Real.exp (-(2 * y0)) = c ^ 2 := by
      rw [hc, sq, ← Real.exp_add]; congr 1; ring
    rw [e] at h
    refine h.congr' (eventually_mem_nhdsWithin.mono fun δ (hδ : 0 < δ) => ?_)
    have e2 : ∀ ω, U δ ω ^ 2 = (nexp (ENNReal.ofReal 2 * Yv ρ β W hWc δ v ω)).toReal := by
      intro ω
      rw [hU, show ENNReal.ofReal 2 = ((2 : ℕ) : ℝ≥0∞) by norm_num, nexp_nsmul, ENNReal.toReal_pow]
    simp_rw [e2]
    have hm : Measurable fun ω => nexp (ENNReal.ofReal 2 * Yv ρ β W hWc δ v ω) :=
      measurable_nexp.comp ((measurable_Yv C hδ v).const_mul _)
    rw [integral_toReal hm.aemeasurable (Eventually.of_forall fun ω => (nexp_ne_top _).lt_top)]
  have h3 : Tendsto (fun δ => ∫ ω, (U δ ω - c) ^ 2 ∂P) (𝓝[>] 0) (𝓝 0) := by
    have h := (h2.sub (h1.const_mul (2 * c))).add_const (c ^ 2)
    have e : c ^ 2 - 2 * c * c + c ^ 2 = 0 := by ring
    rw [e] at h
    refine h.congr' (eventually_mem_nhdsWithin.mono fun δ (hδ : 0 < δ) => ?_)
    have hi : Integrable (U δ) P := Integrable.of_bound (hUm δ hδ).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => by rw [Real.norm_of_nonneg (hU01 δ ω).1]; exact (hU01 δ ω).2)
    have hi2 : Integrable (fun ω => U δ ω ^ 2) P := Integrable.of_bound ((hUm δ hδ).pow_const 2).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_one₀ (hU01 δ ω).1 (hU01 δ ω).2)
    have e2 : ∀ ω, (U δ ω - c) ^ 2 = U δ ω ^ 2 - 2 * c * U δ ω + c ^ 2 := fun ω => by ring
    simp_rw [e2]
    rw [integral_add, integral_sub hi2 (hi.const_mul _), integral_const_mul, integral_const, probReal_univ, one_smul]
    exacts [hi2.sub (hi.const_mul _), integrable_const _]
  -- far values of `Y` are far values of `U`
  have hfar : ∀ δ ω, Far y0 ε (Yv ρ β W hWc δ v ω) → η ^ 2 ≤ (U δ ω - c) ^ 2 := by
    intro δ ω h
    have hle : η ≤ |U δ ω - c| := by
      rcases eq_or_ne (Yv ρ β W hWc δ v ω) ⊤ with ht | ht
      · have e : U δ ω = 0 := by simp [hU, ht]
        rw [e, zero_sub, abs_neg, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (by linarith [Real.exp_pos (-ε)])
      set y := (Yv ρ β W hWc δ v ω).toReal with hy
      have e : U δ ω = Real.exp (-y) := by
        simp only [hU, nexp_of_ne_top ht, ← hy]
        exact ENNReal.toReal_ofReal (Real.exp_pos _).le
      have hdist : ε ≤ |y - y0| := h.resolve_left ht
      rw [e]
      rcases le_abs.1 hdist with h' | h'
      · have h4 : Real.exp (-y) ≤ c * Real.exp (-ε) := by
          rw [hc, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
        refine le_trans ?_ (neg_le_abs _)
        rw [hη]; linarith
      · have h4 : c * Real.exp ε ≤ Real.exp (-y) := by
          rw [hc, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
        have h5 : 1 - Real.exp (-ε) ≤ Real.exp ε - 1 := by
          linarith [Real.add_one_le_exp ε, Real.add_one_le_exp (-ε)]
        refine le_trans ?_ (le_abs_self _)
        have h6 := mul_le_mul_of_nonneg_left h5 (Real.exp_pos (-y0)).le
        rw [← hc] at h6
        rw [hη]; linarith
    have h7 := pow_le_pow_left₀ hη0.le hle 2
    rwa [sq_abs] at h7
  have hbound : ∀ δ, 0 < δ → P {ω | Far y0 ε (Yv ρ β W hWc δ v ω)} ≤
      ENNReal.ofReal ((∫ ω, (U δ ω - c) ^ 2 ∂P) / η ^ 2) := by
    intro δ hδ
    have hi : Integrable (fun ω => (U δ ω - c) ^ 2) P := by
      refine Integrable.of_bound (((hUm δ hδ).sub_const c).pow_const 2).aestronglyMeasurable ((1 + c) ^ 2)
        (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hc0 : 0 ≤ c := (Real.exp_pos _).le
      exact sq_le_sq' (by linarith [(hU01 δ ω).1]) (by linarith [(hU01 δ ω).2])
    have hm := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun ω => sq_nonneg (U δ ω - c)) hi (η ^ 2)
    refine (measure_mono (show {ω | Far y0 ε (Yv ρ β W hWc δ v ω)} ⊆ {ω | η ^ 2 ≤ (U δ ω - c) ^ 2} from
      fun ω h => hfar δ ω h)).trans ?_
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ (pow_pos hη0 2), mul_comm]
    exact hm
  have h4 : Tendsto (fun δ => ENNReal.ofReal ((∫ ω, (U δ ω - c) ^ 2 ∂P) / η ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal (h3.div_const (η ^ 2))
    rwa [zero_div, ENNReal.ofReal_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h4 (Eventually.of_forall fun _ => zero_le)
    (eventually_mem_nhdsWithin.mono hbound)

/-! ## Uniform convergence and the second moment -/

/-- The sandwich between the grid points of the inverse clock. -/
lemma sandwich {l : ℝ≥0 → ℝ≥0} (hm : Monotone l) (htop : Tendsto l atTop atTop) {X : ℝ≥0 → ℝ} (hX : Monotone X)
    (hX0 : ∀ t, 0 ≤ X t) {C h ε : ℝ} (hC : 0 < C) (hh : 0 < h) (hCh : 2 * C * h < ε / 2) {N : ℕ} {M t : ℝ≥0} (ht : t ≤ M)
    (hM : (l M : ℝ) < N * h) (hgrid : ∀ i ≤ N, |X (invR l (((i : ℝ) * h).toNNReal)) - C * ((i : ℝ) * h)| < ε / 2) :
    |X t - C * (l t : ℝ)| < ε := by
  have hlt : (l t : ℝ) < N * h := lt_of_le_of_lt (NNReal.coe_le_coe.2 (hm ht)) hM
  set i : ℕ := ⌊(l t : ℝ) / h⌋₊ with hi
  have h1 : (i : ℝ) * h ≤ l t := (le_div_iff₀ hh).1 (Nat.floor_le (div_nonneg (l t).coe_nonneg hh.le))
  have h2 : (l t : ℝ) < ((i + 1 : ℕ) : ℝ) * h := by
    have h := (div_lt_iff₀ hh).1 (Nat.lt_floor_add_one ((l t : ℝ) / h))
    push_cast; exact h
  have hiN : i < N := by
    exact_mod_cast lt_of_mul_lt_mul_right (h1.trans_lt hlt) hh.le
  have up : X t ≤ X (invR l ((((i + 1 : ℕ) : ℝ) * h).toNNReal)) := by
    refine hX (le_csInf (htop.eventually_gt_atTop _).exists fun s hs => le_of_not_gt fun hst => ?_)
    have h3 : (((i + 1 : ℕ) : ℝ) * h).toNNReal < l t := lt_of_lt_of_le hs (hm hst.le)
    have h4 := NNReal.coe_lt_coe.2 h3
    rw [Real.coe_toNNReal _ (by positivity)] at h4
    exact lt_asymm h2 h4
  have hup := (abs_lt.1 (hgrid (i + 1) hiN)).2
  have hC1 : C * (((i + 1 : ℕ) : ℝ) * h) ≤ C * (l t : ℝ) + C * h := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by push_cast; linarith) hC.le
  have hCh0 : 0 < C * h := mul_pos hC hh
  have hlow : C * (l t : ℝ) - ε < X t := by
    have h3 : C * (l t : ℝ) ≤ C * (((i + 1 : ℕ) : ℝ) * h) := mul_le_mul_of_nonneg_left h2.le hC.le
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · rw [h0] at h3
      push_cast at h3
      rw [one_mul] at h3
      linarith [hX0 t]
    have h4 : (((i - 1 : ℕ) : ℝ)) = (i : ℝ) - 1 := by rw [Nat.cast_sub h0, Nat.cast_one]
    have h5 : X (invR l ((((i - 1 : ℕ) : ℝ) * h).toNNReal)) ≤ X t := by
      refine hX (csInf_le (OrderBot.bddBelow _) ?_)
      change (((i - 1 : ℕ) : ℝ) * h).toNNReal < l t
      rw [Real.toNNReal_lt_iff_lt_coe (by positivity), h4]
      nlinarith
    have h6 := (abs_lt.1 (hgrid (i - 1) (by omega))).1
    rw [h4] at h5 h6
    have h7 : C * (l t : ℝ) ≤ C * (((i : ℝ) - 1) * h) + 2 * (C * h) := by
      push_cast at h3
      nlinarith
    linarith
  exact abs_lt.2 ⟨by linarith, by linarith⟩

lemma occ_mono (p : ℝ) {z : ℝ≥0 → ℝ × ℝ} {δ : ℝ} (hδ : 0 < δ) : Monotone (occ p z δ) := fun s t hst =>
  mul_le_mul_of_nonneg_left (measureReal_mono (inter_subset_inter_right _ (Iic_subset_Iic.2 hst))
    (leb_Iic_ne_top _ _)) (Real.rpow_nonneg hδ.le _)

lemma occ_nonneg (p : ℝ) (z : ℝ≥0 → ℝ × ℝ) {δ : ℝ} (hδ : 0 < δ) (t : ℝ≥0) : 0 ≤ occ p z δ t :=
  mul_nonneg (Real.rpow_nonneg hδ.le _) measureReal_nonneg

lemma occ_Tinv (C : Core σ ρ β W hWc 𝓕 ℓ n P) {ω : Ω} (h : Good β W hWc ℓ ω) {δ : ℝ} (hδ : 0 < δ) (v : ℝ≥0) :
    occ (expo ρ) (pathC W hWc ω) δ (Tinv ℓ v ω) = (Yv ρ β W hWc δ v ω).toReal ∧ Yv ρ β W hWc δ v ω ≠ ⊤ := by
  rw [Yv_eq C h hδ]
  refine ⟨?_, ENNReal.mul_ne_top ENNReal.ofReal_ne_top (leb_Iic_ne_top _ _)⟩
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hδ.le _)]
  rfl

theorem core_uniform [SigmaFinite n] (C : Core σ ρ β W hWc 𝓕 ℓ n P) (M : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun δ : ℝ => P {ω | ∃ t ≤ M, ε ≤ |occ (expo ρ) (pathC W hWc ω) δ t - Cnst n * (ℓ t ω : ℝ)|})
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hC := Cnst_pos C
  set h : ℝ := ε / (8 * Cnst n) with hh
  have hh0 : 0 < h := div_pos hε (mul_pos (by norm_num) hC)
  have hCh : 2 * Cnst n * h < ε / 2 := by
    have e : 2 * Cnst n * h = ε / 4 := by
      rw [hh]; field_simp; ring
    rw [e]; linarith
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  have hη2 : (0 : ℝ≥0∞) < η / 2 := ENNReal.half_pos hη.ne'
  have htail : ∀ᶠ N : ℕ in atTop, P {ω | ((N : ℝ) * h) ≤ (ℓ M ω : ℝ)} < η / 2 := by
    have h1 := (measure_ge_clock C M).eventually_lt_const hη2
    obtain ⟨k, hk⟩ := h1.exists
    have h2 : ∀ᶠ N : ℕ in atTop, (k : ℝ) ≤ (N : ℝ) * h :=
      (tendsto_natCast_atTop_atTop.atTop_mul_const hh0).eventually_ge_atTop _
    refine h2.mono fun N hN => lt_of_le_of_lt (measure_mono fun ω hω => ?_) hk
    exact NNReal.coe_le_coe.1 (by exact_mod_cast hN.trans hω)
  obtain ⟨N, hN⟩ := htail.exists
  set v : ℕ → ℝ≥0 := fun i => ((i : ℝ) * h).toNNReal with hv
  have hvc : ∀ i, (v i : ℝ) = (i : ℝ) * h := fun i => Real.coe_toNNReal _ (by positivity)
  have hsum : Tendsto (fun δ => ∑ i ∈ Finset.range (N + 1),
      P {ω | Far (v i * Cnst n) (ε / 2) (Yv ρ β W hWc δ (v i) ω)}) (𝓝[>] 0) (𝓝 0) := by
    have h := tendsto_finset_sum (Finset.range (N + 1)) fun i _ => Yv_tendsto C (v i) (half_pos hε)
    simpa only [Finset.sum_const_zero] using h
  filter_upwards [hsum.eventually_le_const hη2, self_mem_nhdsWithin] with δ h1 (hδ : 0 < δ)
  have hcover : ∀ᵐ ω ∂P, ω ∈ {ω | ∃ t ≤ M, ε ≤ |occ (expo ρ) (pathC W hWc ω) δ t - Cnst n * (ℓ t ω : ℝ)|} →
      ω ∈ {ω | ((N : ℝ) * h) ≤ (ℓ M ω : ℝ)} ∪
        ⋃ i ∈ Finset.range (N + 1), {ω | Far (v i * Cnst n) (ε / 2) (Yv ρ β W hWc δ (v i) ω)} := by
    filter_upwards [ae_good C] with ω hω
    rintro ⟨t, ht, hbad⟩
    by_contra hc
    rw [mem_union, not_or] at hc
    obtain ⟨hc1, hc2⟩ := hc
    refine absurd hbad (not_le.2 (sandwich (l := path ℓ ω) hω.1.mono hω.1.top (occ_mono _ hδ) (occ_nonneg _ _ hδ)
      hC hh0 hCh ht (not_le.1 hc1) fun i hi => ?_))
    have h2 : ¬ Far (v i * Cnst n) (ε / 2) (Yv ρ β W hWc δ (v i) ω) := fun hf =>
      hc2 (mem_biUnion (Finset.mem_range.2 (Nat.lt_succ_of_le hi)) hf)
    have h3 := occ_Tinv C hω hδ (v i)
    change |occ (expo ρ) (pathC W hWc ω) δ (Tinv ℓ (v i) ω) - Cnst n * ((i : ℝ) * h)| < ε / 2
    rw [h3.1, ← hvc, mul_comm (Cnst n)]
    exact not_le.1 fun h4 => h2 (Or.inr h4)
  calc _ ≤ P ({ω | ((N : ℝ) * h) ≤ (ℓ M ω : ℝ)} ∪
          ⋃ i ∈ Finset.range (N + 1), {ω | Far (v i * Cnst n) (ε / 2) (Yv ρ β W hWc δ (v i) ω)}) :=
        measure_mono_ae hcover
    _ ≤ P {ω | ((N : ℝ) * h) ≤ (ℓ M ω : ℝ)} +
          ∑ i ∈ Finset.range (N + 1), P {ω | Far (v i * Cnst n) (ε / 2) (Yv ρ β W hWc δ (v i) ω)} :=
        (measure_union_le _ _).trans (add_le_add_right (measure_biUnion_finset_le _ _) _)
    _ ≤ η / 2 + η / 2 := add_le_add hN.le h1
    _ = η := ENNReal.add_halves η

theorem core_moment (C : Core σ ρ β W hWc 𝓕 ℓ n P) (M : ℝ≥0) :
    ∃ K < (⊤ : ℝ≥0∞), ∀ δ : ℝ, 0 < δ →
      ∫⁻ ω, ENNReal.ofReal (occ (expo ρ) (pathC W hWc ω) δ M ^ 2) ∂P ≤ K := by
  obtain ⟨K, hK, hmom⟩ := moments.{u} C.hσ (ρ := ρ) ⟨by linarith [C.hρ.1], C.hρ.2⟩
  have hWm : ∀ t, Measurable (W t) := fun t => (C.filt.adapted t).mono (𝓕.le t) le_rfl
  have hp := expo_bounds C.hρ
  refine ⟨2 * (ENNReal.ofReal K * Ip (expo ρ) M) ^ 2, ?_, fun δ hδ => ?_⟩
  · exact ENNReal.mul_lt_top (by norm_num)
      (ENNReal.pow_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Ip_lt_top hp.2 M)))
  have hδ' : δ.toNNReal ≠ 0 := (Real.toNNReal_pos.2 hδ).ne'
  set k : ℝ≥0∞ := ENNReal.ofReal (δ ^ (-expo ρ)) with hk
  have e : ∀ ω, ENNReal.ofReal (occ (expo ρ) (pathC W hWc ω) δ M ^ 2) = k ^ 2 * time W δ.toNNReal M ω ^ 2 := by
    intro ω
    have h1 : ENNReal.ofReal (occ (expo ρ) (pathC W hWc ω) δ M) = k * time W δ.toNNReal M ω := by
      unfold occ time
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg hδ.le _), measureReal_def,
        ENNReal.ofReal_toReal (leb_Iic_ne_top _ _), Real.coe_toNNReal _ hδ.le]
      rfl
    rw [ENNReal.ofReal_pow (occ_nonneg _ _ hδ _), h1, mul_pow]
  have h2 := (hmom Ω mΩ P W 𝓕 C.bm C.filt hWc C.zero δ.toNNReal hδ' M).2
  simp_rw [e]
  rw [lintegral_const_mul _ ((measurable_time hWm hWc hδ' measurable_const).pow_const 2)]
  refine (mul_le_mul_right h2 _).trans_eq ?_
  rw [Real.coe_toNNReal _ hδ.le]
  have h3 : k * ENNReal.ofReal (K * δ ^ expo ρ) = ENNReal.ofReal K := by
    rw [hk, ← ENNReal.ofReal_mul (Real.rpow_nonneg hδ.le _), mul_left_comm, ← Real.rpow_add hδ, neg_add_cancel,
      Real.rpow_zero, mul_one]
  rw [mul_left_comm, ← mul_pow, ← mul_assoc, h3]

end MoT.Pf.S24_N2
