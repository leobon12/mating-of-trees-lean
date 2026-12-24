import MoT.Pf.S24_N2Def
import MoT.Pf.S24_N1a

/-!
# Number 24.N2, first part: measurability of the set near the simultaneous minima, and the moment bounds

`E C^δ[0,M]` and `E (C^δ[0,M])²` are bounded uniformly in `δ`, from the survival bound `P(both heights at s are ≤ x) ≤ K (x/√s)^p`
and the independence of the increments after `s`.
-/

set_option autoImplicit false

universe u

noncomputable section

namespace MoT.Pf.S24_N2

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real
open MoT.Lev MoT.Sec24N2 MoT.Pf.S24_N1 MoT.Pf.S02_C0 MoT.Pf.S02_C5

/-! ## The set near the minima, on the path space -/

lemma isOpen_near : IsOpen {q : C(ℝ≥0, ℝ × ℝ) × ℝ≥0 | q.2 ∈ nearMin q.1 1} := by
  have h : ∀ (f : ℝ × ℝ → ℝ), Continuous f → IsClosed {q : C(ℝ≥0, ℝ × ℝ) × ℝ≥0 |
      ∃ θ : Icc (0 : ℝ≥0) 1, 1 ≤ f (q.1 q.2) - f (q.1 (θ * q.2))} := by
    intro f hf
    have hc : IsClosed {r : Icc (0 : ℝ≥0) 1 × (C(ℝ≥0, ℝ × ℝ) × ℝ≥0) |
        1 ≤ f (r.2.1 r.2.2) - f (r.2.1 (r.1 * r.2.2))} :=
      isClosed_le continuous_const (by fun_prop)
    have := isClosedMap_snd_of_compactSpace _ hc
    convert this using 1
    ext q; simp
  have e : {q : C(ℝ≥0, ℝ × ℝ) × ℝ≥0 | q.2 ∈ nearMin q.1 1} =
      ({q | ∃ θ : Icc (0 : ℝ≥0) 1, 1 ≤ (q.1 q.2).1 - (q.1 (θ * q.2)).1} ∪
        {q | ∃ θ : Icc (0 : ℝ≥0) 1, 1 ≤ (q.1 q.2).2 - (q.1 (θ * q.2)).2})ᶜ := by
    ext q
    simp only [mem_setOf_eq, mem_compl_iff, mem_union, not_or, not_exists, not_le, nearMin]
    constructor
    · intro hq
      exact ⟨fun θ => (hq _ (mul_le_of_le_one_left zero_le θ.2.2)).1,
        fun θ => (hq _ (mul_le_of_le_one_left zero_le θ.2.2)).2⟩
    · rintro ⟨h1, h2⟩ r hr
      have hθ : r / q.2 ∈ Icc (0 : ℝ≥0) 1 := ⟨zero_le, div_le_one_of_le₀ hr zero_le⟩
      have e : r / q.2 * q.2 = r := by
        rcases eq_or_ne q.2 0 with h0 | h0
        · rw [h0] at hr ⊢; rw [mul_zero]; exact (le_antisymm hr zero_le).symm
        · exact div_mul_cancel₀ r h0
      have a1 := h1 ⟨_, hθ⟩
      have a2 := h2 ⟨_, hθ⟩
      simp only [e] at a1 a2
      exact ⟨a1, a2⟩
  rw [e]
  exact ((h Prod.fst continuous_fst).union (h Prod.snd continuous_snd)).isOpen_compl

lemma measurableSet_near : MeasurableSet {q : C(ℝ≥0, ℝ × ℝ) × ℝ≥0 | q.2 ∈ nearMin q.1 1} := isOpen_near.measurableSet

/-- The dilated path `u ↦ z (δ² u) / δ`. -/
def dil (δ : ℝ≥0) (z : C(ℝ≥0, ℝ × ℝ)) : C(ℝ≥0, ℝ × ℝ) :=
  ⟨fun u => (δ : ℝ)⁻¹ • z (δ ^ 2 * u), by fun_prop⟩

lemma mem_near_dil {δ : ℝ≥0} (hδ : δ ≠ 0) (z : C(ℝ≥0, ℝ × ℝ)) (u : ℝ≥0) :
    u ∈ nearMin (dil δ z) 1 ↔ δ ^ 2 * u ∈ nearMin z δ := by
  have hδ0 : (0 : ℝ) < δ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hδ)
  have h2 : δ ^ 2 ≠ 0 := pow_ne_zero 2 hδ
  have key : ∀ a b : ℝ, (δ : ℝ)⁻¹ * a - (δ : ℝ)⁻¹ * b < 1 ↔ a - b < δ := fun a b => by
    rw [← mul_sub, inv_mul_lt_iff₀ hδ0, mul_one]
  simp only [nearMin, mem_setOf_eq, dil, ContinuousMap.coe_mk, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, key]
  constructor
  · intro h r hr
    have hr' : r / δ ^ 2 ≤ u := by
      rw [div_le_iff₀' (pos_iff_ne_zero.2 h2)]; exact hr
    simpa only [mul_div_cancel₀ r h2] using h _ hr'
  · intro h r hr
    exact h _ (by gcongr)

lemma near_subset_low {z : ℝ≥0 → ℝ × ℝ} {δ : ℝ} {s : ℝ≥0} (hs : s ∈ nearMin z δ) :
    ∀ r ≤ s, (z s).1 - (z r).1 ≤ δ ∧ (z s).2 - (z r).2 ≤ δ := fun r hr =>
  ⟨(hs r hr).1.le, (hs r hr).2.le⟩

/-! ## The measure of a set of times -/

lemma leb_apply {A : Set ℝ≥0} (hA : MeasurableSet A) : leb A = volume (Real.toNNReal ⁻¹' A ∩ Ici 0) := by
  rw [leb, Measure.map_apply measurable_real_toNNReal hA,
    Measure.restrict_apply (measurable_real_toNNReal hA)]

lemma leb_Iic (M : ℝ≥0) : leb (Iic M) = M := by
  have e : Real.toNNReal ⁻¹' Iic M ∩ Ici 0 = Icc (0 : ℝ) M := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ici, mem_Icc, Real.toNNReal_le_iff_le_coe]
    exact and_comm
  rw [leb_apply measurableSet_Iic, e, Real.volume_Icc, sub_zero, ENNReal.ofReal_coe_nnreal]

lemma leb_Iic_ne_top (A : Set ℝ≥0) (M : ℝ≥0) : leb (A ∩ Iic M) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.coe_ne_top ((measure_mono inter_subset_right).trans_eq (leb_Iic M))

lemma leb_inter_Iic {A : Set ℝ≥0} (hA : MeasurableSet A) (M : ℝ≥0) :
    leb (A ∩ Iic M) = ∫⁻ x in Ioc (0 : ℝ) M, A.indicator 1 x.toNNReal := by
  have e : Real.toNNReal ⁻¹' (A ∩ Iic M) ∩ Ici 0 = Real.toNNReal ⁻¹' A ∩ Icc (0 : ℝ) M := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ici, mem_Icc, Real.toNNReal_le_iff_le_coe]
    tauto
  have i : (fun x : ℝ => A.indicator (1 : ℝ≥0 → ℝ≥0∞) x.toNNReal) = (Real.toNNReal ⁻¹' A).indicator 1 := rfl
  rw [leb_apply (hA.inter measurableSet_Iic), e, i, setLIntegral_congr Ioc_ae_eq_Icc,
    lintegral_indicator_one (measurable_real_toNNReal hA), Measure.restrict_apply (measurable_real_toNNReal hA)]

/-! ## The integral of `s^{-p/2}` -/

def Ip (p : ℝ) (M : ℝ≥0) : ℝ≥0∞ := ∫⁻ x in Ioc (0 : ℝ) M, ENNReal.ofReal (x ^ (-(p / 2)))

lemma Ip_lt_top {p : ℝ} (hp : p < 2) (M : ℝ≥0) : Ip p M < ⊤ := by
  have h : IntervalIntegrable (fun x : ℝ => x ^ (-(p / 2))) volume 0 M :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  exact Integrable.lintegral_lt_top ((intervalIntegrable_iff_integrableOn_Ioc_of_le M.coe_nonneg).1 h)

lemma lintegral_shift_le (p : ℝ) {s M : ℝ} (hs : 0 ≤ s) :
    ∫⁻ t in Ioc s M, ENNReal.ofReal ((t - s) ^ (-(p / 2))) ≤ ∫⁻ x in Ioc (0 : ℝ) M, ENNReal.ofReal (x ^ (-(p / 2))) := by
  have h := (measurePreserving_sub_right (volume : Measure ℝ) s).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.subRight s).measurableEmbedding (fun x => ENNReal.ofReal (x ^ (-(p / 2)))) (Ioc 0 (M - s))
  have e : (fun t : ℝ => t - s) ⁻¹' Ioc 0 (M - s) = Ioc s M := by
    ext t
    simp only [mem_preimage, mem_Ioc, sub_pos, sub_le_sub_iff_right]
  rw [e] at h
  rw [h]
  exact lintegral_mono_set (Ioc_subset_Ioc_right (by linarith))

/-! ## The survival bounds -/

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ}
  {W : ℝ≥0 → Ω → ℝ × ℝ} {𝓕 : Filtration ℝ≥0 mΩ}

lemma prob_low (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (Ω : Type u) (mΩ : MeasurableSpace Ω) (P : Measure Ω) [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ × ℝ)
      (𝓕 : Filtration ℝ≥0 mΩ), IsPlanarBM σ ρ W P → IsIncrFilt 𝓕 W P →
      ∀ hWc : ∀ ω, Continuous fun t => W t ω, (∀ ω, W 0 ω = 0) → ∀ x : ℝ, 0 < x → ∀ s : ℝ≥0, 0 < s →
        P (pathC W hWc ⁻¹' low s x) ≤ ENNReal.ofReal (K * (x / Real.sqrt s) ^ expo ρ) := by
  obtain ⟨K, hK, h⟩ := low_le.{u} hσ hρ
  refine ⟨K, hK, fun Ω mΩ P _ W 𝓕 hW hW𝓕 hWc h0 x hx s hs => ?_⟩
  have hs' : (0 : ℝ) < Real.sqrt s := Real.sqrt_pos.2 (NNReal.coe_pos.2 hs)
  obtain ⟨hm, _, hlaw⟩ := after_law hσ hρ hW hW𝓕 hWc 0 hs.ne'
  have hsub : pathC W hWc ⁻¹' low s x ⊆
      pathC (after W 0 s) (continuous_after hWc 0 s) ⁻¹' low 1 (x / Real.sqrt s) := by
    intro ω hω u hu
    have hr : s * u ≤ s := mul_le_of_le_one_right zero_le hu
    have h1 := hω (s * u) hr
    change ((Real.sqrt s)⁻¹ • (W (0 + s * 1) ω - W 0 ω)).1 - ((Real.sqrt s)⁻¹ • (W (0 + s * u) ω - W 0 ω)).1
        ≤ x / Real.sqrt s ∧ ((Real.sqrt s)⁻¹ • (W (0 + s * 1) ω - W 0 ω)).2
        - ((Real.sqrt s)⁻¹ • (W (0 + s * u) ω - W 0 ω)).2 ≤ x / Real.sqrt s
    simp only [mul_one, zero_add, h0, sub_zero, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, ← mul_sub,
      div_eq_inv_mul x]
    exact ⟨mul_le_mul_of_nonneg_left h1.1 (inv_nonneg.2 hs'.le), mul_le_mul_of_nonneg_left h1.2 (inv_nonneg.2 hs'.le)⟩
  refine (measure_mono hsub).trans ?_
  rw [← Measure.map_apply hm (isClosed_low _ _).measurableSet, hlaw,
    Measure.map_apply (measurable_pathC _ fun t => (hW𝓕.adapted t).mono (𝓕.le t) le_rfl)
      (isClosed_low _ _).measurableSet]
  exact h Ω mΩ P W hW hWc _ (div_pos hx hs')

/-- The bound for two times. -/
lemma prob_low_two (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (hW : IsPlanarBM σ ρ W P) (hW𝓕 : IsIncrFilt 𝓕 W P)
    (hWc : ∀ ω, Continuous fun t => W t ω) {s t : ℝ≥0} (hst : s < t) (x : ℝ) :
    P (pathC W hWc ⁻¹' low s x ∩ pathC W hWc ⁻¹' low t x) ≤
      P (pathC W hWc ⁻¹' low s x) * P (pathC W hWc ⁻¹' low 1 (x / Real.sqrt (t - s : ℝ≥0))) := by
  have hc : t - s ≠ 0 := (tsub_pos_of_lt hst).ne'
  have hr : (0 : ℝ) < Real.sqrt (t - s : ℝ≥0) := Real.sqrt_pos.2 (NNReal.coe_pos.2 (tsub_pos_of_lt hst))
  have hsub : pathC W hWc ⁻¹' low s x ∩ pathC W hWc ⁻¹' low t x ⊆ pathC W hWc ⁻¹' low s x ∩
      pathC (after W s (t - s)) (continuous_after hWc s (t - s)) ⁻¹' low 1 (x / Real.sqrt (t - s : ℝ≥0)) := by
    rintro ω ⟨h1, h2⟩
    refine ⟨h1, fun u hu => ?_⟩
    have hr' : s + (t - s) * u ≤ t := by
      refine (add_le_add_right (mul_le_of_le_one_right zero_le hu) s).trans_eq (add_tsub_cancel_of_le hst.le)
    have h3 := h2 _ hr'
    change ((Real.sqrt (t - s : ℝ≥0))⁻¹ • (W (s + (t - s) * 1) ω - W s ω)).1
          - ((Real.sqrt (t - s : ℝ≥0))⁻¹ • (W (s + (t - s) * u) ω - W s ω)).1 ≤ x / Real.sqrt (t - s : ℝ≥0)
        ∧ ((Real.sqrt (t - s : ℝ≥0))⁻¹ • (W (s + (t - s) * 1) ω - W s ω)).2
          - ((Real.sqrt (t - s : ℝ≥0))⁻¹ • (W (s + (t - s) * u) ω - W s ω)).2 ≤ x / Real.sqrt (t - s : ℝ≥0)
    simp only [mul_one, add_tsub_cancel_of_le hst.le, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
      smul_eq_mul, ← mul_sub, sub_sub_sub_cancel_right, div_eq_inv_mul x]
    exact ⟨mul_le_mul_of_nonneg_left h3.1 (inv_nonneg.2 hr.le), mul_le_mul_of_nonneg_left h3.2 (inv_nonneg.2 hr.le)⟩
  refine (measure_mono hsub).trans_eq ?_
  rw [prob_inter_after hσ hρ hW hW𝓕 hWc s hc (measurableSet_low_path hW𝓕 hWc s x) (isClosed_low _ _).measurableSet,
    Measure.map_apply (measurable_pathC _ fun t => (hW𝓕.adapted t).mono (𝓕.le t) le_rfl)
      (isClosed_low _ _).measurableSet]

/-! ## The occupation times and their moments -/

/-- `Leb {s ≤ M : s is δ-near the minima}`. -/
def time (W : ℝ≥0 → Ω → ℝ × ℝ) (δ : ℝ) (M : ℝ≥0) (ω : Ω) : ℝ≥0∞ := leb (nearMin (path W ω) δ ∩ Iic M)

omit mΩ in
lemma time_mono (δ : ℝ) {M M' : ℝ≥0} (h : M ≤ M') (ω : Ω) : time W δ M ω ≤ time W δ M' ω :=
  measure_mono (inter_subset_inter_right _ (Iic_subset_Iic.2 h))

omit mΩ in
lemma time_ne_top (δ : ℝ) (M : ℝ≥0) (ω : Ω) : time W δ M ω ≠ ⊤ := leb_Iic_ne_top _ M

lemma measurableSet_near_joint (hWm : ∀ t, Measurable (W t)) (hWc : ∀ ω, Continuous fun t => W t ω) {δ : ℝ≥0}
    (hδ : δ ≠ 0) : MeasurableSet {q : Ω × ℝ≥0 | q.2 ∈ nearMin (path W q.1) δ} := by
  have h1 : Measurable fun q : Ω × ℝ≥0 => (dil δ (pathC W hWc q.1), (δ ^ 2)⁻¹ * q.2) := by
    have hd : Continuous (dil δ) := by
      refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      exact (by fun_prop : Continuous fun q : C(ℝ≥0, ℝ × ℝ) × ℝ≥0 => (δ : ℝ)⁻¹ • q.1 (δ ^ 2 * q.2))
    exact ((hd.measurable.comp (measurable_pathC _ hWm)).comp measurable_fst).prodMk (measurable_snd.const_mul _)
  convert h1 measurableSet_near using 1
  ext q
  change q.2 ∈ nearMin (path W q.1) δ ↔ (δ ^ 2)⁻¹ * q.2 ∈ nearMin (dil δ (pathC W hWc q.1)) 1
  rw [mem_near_dil hδ, mul_inv_cancel_left₀ (pow_ne_zero 2 hδ)]
  rfl

lemma measurableSet_near_time (hWm : ∀ t, Measurable (W t)) (hWc : ∀ ω, Continuous fun t => W t ω) {δ : ℝ≥0}
    (hδ : δ ≠ 0) (ω : Ω) : MeasurableSet (nearMin (path W ω) δ) :=
  (measurableSet_near_joint hWm hWc hδ).preimage (measurable_prodMk_left (x := ω))

/-- `time` at a random time is measurable. -/
lemma measurable_time (hWm : ∀ t, Measurable (W t)) (hWc : ∀ ω, Continuous fun t => W t ω) {δ : ℝ≥0}
    (hδ : δ ≠ 0) {T : Ω → ℝ≥0} (hT : Measurable T) : Measurable fun ω => time W δ (T ω) ω := by
  have h : MeasurableSet {q : Ω × ℝ≥0 | q.2 ∈ nearMin (path W q.1) δ ∩ Iic (T q.1)} :=
    (measurableSet_near_joint hWm hWc hδ).inter (measurableSet_le measurable_snd (hT.comp measurable_fst))
  have : SFinite leb := by unfold leb; infer_instance
  exact measurable_measure_prodMk_left h

/-- First and second moment of the occupation time. -/
lemma moments (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (Ω : Type u) (mΩ : MeasurableSpace Ω) (P : Measure Ω) [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ × ℝ)
      (𝓕 : Filtration ℝ≥0 mΩ), IsPlanarBM σ ρ W P → IsIncrFilt 𝓕 W P → (∀ ω, Continuous fun t => W t ω) →
      (∀ ω, W 0 ω = 0) → ∀ δ : ℝ≥0, δ ≠ 0 → ∀ M : ℝ≥0,
        ∫⁻ ω, time W δ M ω ∂P ≤ ENNReal.ofReal (K * (δ : ℝ) ^ expo ρ) * Ip (expo ρ) M ∧
        ∫⁻ ω, time W δ M ω ^ 2 ∂P ≤ 2 * (ENNReal.ofReal (K * (δ : ℝ) ^ expo ρ) * Ip (expo ρ) M) ^ 2 := by
  obtain ⟨K, hK, h⟩ := prob_low.{u} hσ hρ
  refine ⟨K, hK, fun Ω mΩ P _ W 𝓕 hW hW𝓕 hWc h0 δ hδ M => ?_⟩
  have hWm : ∀ t, Measurable (W t) := fun t => (hW𝓕.adapted t).mono (𝓕.le t) le_rfl
  have hδ0 : (0 : ℝ) < δ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hδ)
  set p := expo ρ with hp
  set a : ℝ≥0∞ := ENNReal.ofReal (K * (δ : ℝ) ^ p) with ha
  set f : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (x ^ (-(p / 2))) with hf
  have hfm : Measurable f := by
    rw [hf]; exact (measurable_id.pow_const _).ennreal_ofReal
  set E : ℝ → Set Ω := fun x => {ω | x.toNNReal ∈ nearMin (path W ω) δ} with hE
  have hEm : MeasurableSet {q : ℝ × Ω | q.2 ∈ E q.1} :=
    (measurableSet_near_joint hWm hWc hδ).preimage
      (measurable_snd.prodMk (measurable_real_toNNReal.comp measurable_fst))
  have hEm1 : ∀ x, MeasurableSet (E x) := fun x => hEm.preimage (measurable_prodMk_left (x := x))
  have hsub : ∀ x, E x ⊆ pathC W hWc ⁻¹' low x.toNNReal δ := fun x ω hω => near_subset_low hω
  -- one time
  have one : ∀ x : ℝ, 0 < x → ∀ s : ℝ≥0, (s : ℝ) = x → P (pathC W hWc ⁻¹' low s δ) ≤ a * f x := by
    intro x hx s hs
    have hs0 : 0 < s := NNReal.coe_pos.1 (hs ▸ hx)
    refine (h Ω mΩ P W 𝓕 hW hW𝓕 hWc h0 δ hδ0 s hs0).trans_eq ?_
    rw [ha, hf, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [hs, Real.div_rpow hδ0.le (Real.sqrt_nonneg x), Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le,
      Real.rpow_neg hx.le, div_eq_mul_inv, ← mul_assoc]
    ring_nf
  have htime : ∀ ω, time W δ M ω = ∫⁻ x in Ioc (0 : ℝ) M, (E x).indicator 1 ω := fun ω =>
    leb_inter_Iic (measurableSet_near_time hWm hWc hδ ω) M
  have hind : Measurable fun q : ℝ × Ω => (E q.1).indicator (1 : Ω → ℝ≥0∞) q.2 :=
    measurable_const.indicator hEm
  constructor
  · calc ∫⁻ ω, time W δ M ω ∂P = ∫⁻ ω, ∫⁻ x in Ioc (0 : ℝ) M, (E x).indicator 1 ω ∂volume ∂P := by
          simp_rw [htime]
      _ = ∫⁻ x in Ioc (0 : ℝ) M, ∫⁻ ω, (E x).indicator 1 ω ∂P :=
          lintegral_lintegral_swap ((hind.comp measurable_swap).aemeasurable)
      _ ≤ ∫⁻ x in Ioc (0 : ℝ) M, a * f x := by
          refine setLIntegral_mono (hfm.const_mul _) fun x hx => ?_
          rw [lintegral_indicator_one (hEm1 x)]
          exact (measure_mono (hsub x)).trans (one x hx.1 _ (Real.coe_toNNReal x hx.1.le))
      _ = a * Ip p M := lintegral_const_mul _ hfm
  · have hE2 : ∀ x y, (fun ω => (E x).indicator (1 : Ω → ℝ≥0∞) ω * (E y).indicator 1 ω) = (E x ∩ E y).indicator 1 := by
      intro x y
      funext ω
      rw [inter_indicator_one]
      rfl
    -- two ordered times
    have two : ∀ x y : ℝ, 0 < x → x < y → P (E x ∩ E y) ≤ a * a * (f x * f (y - x)) := by
      intro x y hx hxy
      have hst : x.toNNReal < y.toNNReal := (Real.toNNReal_lt_toNNReal_iff (hx.trans hxy)).2 hxy
      have e : (((y.toNNReal - x.toNNReal : ℝ≥0)) : ℝ) = y - x := by
        rw [NNReal.coe_sub hst.le, Real.coe_toNNReal y (hx.trans hxy).le, Real.coe_toNNReal x hx.le]
      refine (measure_mono (inter_subset_inter (hsub x) (hsub y))).trans
        ((prob_low_two hσ hρ hW hW𝓕 hWc hst _).trans ?_)
      have h2 : P (pathC W hWc ⁻¹' low 1 ((δ : ℝ) / Real.sqrt (y.toNNReal - x.toNNReal : ℝ≥0))) ≤ a * f (y - x) := by
        have hr : (0 : ℝ) < (δ : ℝ) / Real.sqrt (y.toNNReal - x.toNNReal : ℝ≥0) :=
          div_pos hδ0 (Real.sqrt_pos.2 (e ▸ sub_pos.2 hxy))
        refine (h Ω mΩ P W 𝓕 hW hW𝓕 hWc h0 _ hr 1 one_pos).trans_eq ?_
        rw [NNReal.coe_one, Real.sqrt_one, div_one, ha, hf, ← ENNReal.ofReal_mul (by positivity), e]
        congr 1
        have hyx : 0 ≤ y - x := (sub_pos.2 hxy).le
        rw [Real.div_rpow hδ0.le (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul hyx,
          Real.rpow_neg hyx, div_eq_mul_inv, ← mul_assoc]
        ring_nf
      refine (mul_le_mul' (one x hx _ (Real.coe_toNNReal x hx.le)) h2).trans_eq ?_
      ring
    set g : ℝ → ℝ → ℝ≥0∞ := fun x y => a * a * (f x * (Ioi x).indicator (fun y => f (y - x)) y) with hg
    have hgm : Measurable (Function.uncurry g) := by
      have : Measurable fun q : ℝ × ℝ => (Ioi q.1).indicator (fun y => f (y - q.1)) q.2 := by
        have e : (fun q : ℝ × ℝ => (Ioi q.1).indicator (fun y => f (y - q.1)) q.2) =
            {q : ℝ × ℝ | q.1 < q.2}.indicator fun q => f (q.2 - q.1) := by
          funext q
          by_cases hq : q.1 < q.2 <;> simp [hq]
        rw [e]
        exact (hfm.comp (measurable_snd.sub measurable_fst)).indicator (measurableSet_lt measurable_fst measurable_snd)
      exact ((hfm.comp measurable_fst).mul this).const_mul _
    have hgm1 : ∀ x, Measurable (g x) := fun x => hgm.of_uncurry_left
    have hgm2 : ∀ y, Measurable fun x => g x y := fun y => hgm.of_uncurry_right
    -- the sum of the two orders
    have bnd : ∀ᵐ x ∂volume.restrict (Ioc (0 : ℝ) M), ∀ᵐ y ∂volume.restrict (Ioc (0 : ℝ) M),
        P (E x ∩ E y) ≤ g x y + g y x := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae (Measure.ae_ne volume x)] with y hy hne
      rcases lt_or_gt_of_ne hne with hyx | hxy
      · refine le_trans ?_ le_add_self
        rw [inter_comm, hg]
        simp only [indicator_of_mem (mem_Ioi.2 hyx)]
        exact two y x hy.1 hyx
      · refine le_trans ?_ le_self_add
        rw [hg]
        simp only [indicator_of_mem (mem_Ioi.2 hxy)]
        exact two x y hx.1 hxy
    have half : ∫⁻ x in Ioc (0 : ℝ) M, ∫⁻ y in Ioc (0 : ℝ) M, g x y ≤ (a * Ip p M) ^ 2 := by
      have hin : ∀ x ∈ Ioc (0 : ℝ) M, ∫⁻ y in Ioc (0 : ℝ) M, g x y ≤ a * a * Ip p M * f x := by
        intro x hx
        have hm : Measurable ((Ioi x).indicator fun y => f (y - x)) :=
          (hfm.comp (measurable_id.sub_const x)).indicator measurableSet_Ioi
        rw [hg]
        simp only
        rw [lintegral_const_mul _ (hm.const_mul _), lintegral_const_mul _ hm, lintegral_indicator measurableSet_Ioi,
          Measure.restrict_restrict measurableSet_Ioi]
        have e : Ioi x ∩ Ioc (0 : ℝ) M = Ioc x M := by
          ext y
          simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
          exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hx.1.trans h.1, h.2⟩⟩
        rw [e, mul_assoc (a * a), mul_comm (Ip p M)]
        exact mul_le_mul_right (mul_le_mul_right (lintegral_shift_le p hx.1.le) _) _
      refine (setLIntegral_mono (hfm.const_mul _) hin).trans_eq ?_
      rw [lintegral_const_mul _ hfm]
      change a * a * Ip p M * Ip p M = _
      ring
    calc ∫⁻ ω, time W δ M ω ^ 2 ∂P
        = ∫⁻ ω, ∫⁻ x in Ioc (0 : ℝ) M, ∫⁻ y in Ioc (0 : ℝ) M, (E x ∩ E y).indicator 1 ω ∂volume ∂volume ∂P := by
          refine lintegral_congr fun ω => ?_
          have hm : Measurable fun x => (E x).indicator (1 : Ω → ℝ≥0∞) ω :=
            hind.comp (measurable_prodMk_right (y := ω))
          rw [htime, sq, ← lintegral_mul_const _ hm]
          refine lintegral_congr fun x => ?_
          rw [← lintegral_const_mul _ hm]
          exact lintegral_congr fun y => congrFun (hE2 x y) ω
      _ = ∫⁻ x in Ioc (0 : ℝ) M, ∫⁻ y in Ioc (0 : ℝ) M, P (E x ∩ E y) := by
          have h3 : Measurable fun q : (Ω × ℝ) × ℝ => (E q.1.2 ∩ E q.2).indicator (1 : Ω → ℝ≥0∞) q.1.1 := by
            have e : (fun q : (Ω × ℝ) × ℝ => (E q.1.2 ∩ E q.2).indicator (1 : Ω → ℝ≥0∞) q.1.1) =
                fun q => (E q.1.2).indicator 1 q.1.1 * (E q.2).indicator 1 q.1.1 :=
              funext fun q => (congrFun (hE2 q.1.2 q.2) q.1.1).symm
            rw [e]
            exact (hind.comp ((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_fst))).mul
              (hind.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst)))
          rw [lintegral_lintegral_swap (h3.lintegral_prod_right').aemeasurable]
          refine lintegral_congr fun x => ?_
          rw [lintegral_lintegral_swap (f := fun ω y => (E x ∩ E y).indicator (1 : Ω → ℝ≥0∞) ω)
            (h3.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)).aemeasurable]
          exact lintegral_congr fun y => lintegral_indicator_one ((hEm1 x).inter (hEm1 y))
      _ ≤ ∫⁻ x in Ioc (0 : ℝ) M, ∫⁻ y in Ioc (0 : ℝ) M, (g x y + g y x) :=
          lintegral_mono_ae (bnd.mono fun x hx => lintegral_mono_ae hx)
      _ = (∫⁻ x in Ioc (0 : ℝ) M, ∫⁻ y in Ioc (0 : ℝ) M, g x y) +
            ∫⁻ x in Ioc (0 : ℝ) M, ∫⁻ y in Ioc (0 : ℝ) M, g y x := by
          have hm : Measurable fun x => ∫⁻ y in Ioc (0 : ℝ) M, g x y := hgm.lintegral_prod_right'
          rw [← lintegral_add_left hm]
          exact lintegral_congr fun x => lintegral_add_left (hgm1 x) _
      _ ≤ 2 * (a * Ip p M) ^ 2 := by
          rw [lintegral_lintegral_swap (f := fun x y => g y x) (hgm.comp measurable_swap).aemeasurable, two_mul]
          exact add_le_add half half

end MoT.Pf.S24_N2
