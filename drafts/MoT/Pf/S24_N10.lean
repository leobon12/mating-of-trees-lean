import Mathlib
import QuantumZipper.Common.Basic

/-!
# 24.N10: the median chart of a rooted half-plane disk

A rooted disk is a field on `ℍ` up to `z ↦ a z + t` (`a > 0`, `t` real), root at `∞`. The chart is fixed by the area: half of it
lies in `{Re < 0}`, half in `{Im < 1}`. The medians exist and are unique because the area charges open sets and not the lines
`Re = c`, `Im = c`; they follow the affine maps, and they are continuous for weak convergence on the compact half-plane, tested
with compactly supported functions and the total mass.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace MoT.Pf.S24_N10

/-- The area measures for which the chart is defined. -/
def IsHalfArea (m : Measure ℂ) : Prop :=
  IsFiniteMeasure m ∧ m QuantumZipper.Hᶜ = 0 ∧ (∀ B ⊆ QuantumZipper.H, IsOpen B → B.Nonempty → 0 < m B) ∧
    (∀ c : ℝ, m {z | z.re = c} = 0) ∧ ∀ c : ℝ, m {z | z.im = c} = 0

/-- The automorphism `z ↦ a z + t` of `ℍ` which fixes `∞`. -/
def chart (a t : ℝ) (z : ℂ) : ℂ := a * z + t

/-- Half of the mass lies in `{Re < 0}` and half in `{Im < 1}`. -/
def IsBalanced (m : Measure ℂ) : Prop := m {z | z.re < 0} = m univ / 2 ∧ m {z | z.im < 1} = m univ / 2

/-- The smallest median of the real part. -/
def medRe (m : Measure ℂ) : ℝ := sInf {c : ℝ | m univ / 2 ≤ m {z | z.re ≤ c}}

/-- The smallest median of the imaginary part. -/
def medIm (m : Measure ℂ) : ℝ := sInf {c : ℝ | m univ / 2 ≤ m {z | z.im ≤ c}}

/-- `g_m(z) = (z - medRe m) / medIm m`. -/
def medianChart (m : Measure ℂ) : ℂ → ℂ := chart (medIm m)⁻¹ (-(medRe m) / medIm m)

/-! ## The smallest median of a height function -/

section Med

variable {m : Measure ℂ} {φ : ℂ → ℝ}

/-- The smallest median of `φ` under `m`. -/
def med (m : Measure ℂ) (φ : ℂ → ℝ) : ℝ := sInf {c : ℝ | m univ / 2 ≤ m {z | φ z ≤ c}}

lemma up_closed (m : Measure ℂ) (φ : ℂ → ℝ) {c d : ℝ} (h : c ≤ d) (hc : m univ / 2 ≤ m {z | φ z ≤ c}) :
    m univ / 2 ≤ m {z | φ z ≤ d} :=
  hc.trans (measure_mono fun _ (hz : _ ≤ c) => le_trans hz h)

lemma half_lt_univ [IsFiniteMeasure m] (h0 : m univ ≠ 0) : m univ / 2 < m univ :=
  ENNReal.half_lt_self h0 (measure_ne_top m univ)

lemma med_set_nonempty [IsFiniteMeasure m] (h0 : m univ ≠ 0) : {c : ℝ | m univ / 2 ≤ m {z | φ z ≤ c}}.Nonempty := by
  have hmono : Monotone fun n : ℕ => {z | φ z ≤ n} := fun a b hab z (hz : _ ≤ (a : ℝ)) => le_trans hz (Nat.cast_le.2 hab)
  have hU : ⋃ n : ℕ, {z | φ z ≤ n} = univ := by
    refine eq_univ_of_forall fun z => mem_iUnion.2 ?_
    exact exists_nat_ge (φ z)
  have h := tendsto_measure_iUnion_atTop (μ := m) hmono
  rw [hU] at h
  obtain ⟨n, hn⟩ := (h.eventually (eventually_gt_nhds (half_lt_univ h0))).exists
  exact ⟨n, hn.le⟩

lemma med_set_bddBelow [IsFiniteMeasure m] (hφ : Measurable φ) (h0 : m univ ≠ 0) :
    BddBelow {c : ℝ | m univ / 2 ≤ m {z | φ z ≤ c}} := by
  have hanti : Antitone fun n : ℕ => {z | φ z ≤ -n} := fun a b hab z (hz : _ ≤ -(b : ℝ)) =>
    le_trans hz (neg_le_neg (Nat.cast_le.2 hab))
  have hI : ⋂ n : ℕ, {z | φ z ≤ -n} = ∅ := by
    refine eq_empty_of_forall_notMem fun z hz => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (-φ z)
    have : φ z ≤ -n := mem_iInter.1 hz n
    linarith
  have h : Tendsto (fun n : ℕ => m {z | φ z ≤ -n}) atTop (𝓝 (m (⋂ n : ℕ, {z | φ z ≤ -n}))) :=
    tendsto_measure_iInter_atTop (μ := m) (fun n : ℕ => (hφ measurableSet_Iic).nullMeasurableSet (μ := m) :
      ∀ n : ℕ, NullMeasurableSet {z | φ z ≤ -n} m) hanti ⟨0, measure_ne_top _ _⟩
  rw [hI, measure_empty] at h
  have hpos : (0 : ℝ≥0∞) < m univ / 2 := ENNReal.half_pos h0
  obtain ⟨n, hn⟩ := (h.eventually (eventually_lt_nhds hpos)).exists
  refine ⟨-n, fun c hc => ?_⟩
  by_contra hlt
  exact absurd (up_closed m φ (not_le.1 hlt).le hc) (not_le.2 hn)

lemma lt_half_of_lt_med [IsFiniteMeasure m] (hφ : Measurable φ) (h0 : m univ ≠ 0) {c : ℝ} (hc : c < med m φ) :
    m {z | φ z ≤ c} < m univ / 2 :=
  not_le.1 fun h => (csInf_le (med_set_bddBelow hφ h0) h).not_gt hc

lemma half_le_med [IsFiniteMeasure m] (hφ : Measurable φ) (h0 : m univ ≠ 0) :
    m univ / 2 ≤ m {z | φ z ≤ med m φ} := by
  set u : ℕ → ℝ := fun n => med m φ + 1 / (n + 1) with hu
  have hanti : Antitone fun n => {z | φ z ≤ u n} := fun a b hab z (hz : _ ≤ u b) => by
    refine le_trans hz (add_le_add le_rfl ?_)
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hab)
  have hI : ⋂ n, {z | φ z ≤ u n} = {z | φ z ≤ med m φ} := by
    ext z
    simp only [mem_iInter, mem_ofPred_eq]
    refine ⟨fun h => ?_, fun h n => h.trans (le_add_of_nonneg_right (by positivity))⟩
    have ht : Tendsto u atTop (𝓝 (med m φ)) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (med m φ)
      rwa [add_zero] at this
    exact ge_of_tendsto' ht h
  have h : Tendsto (fun n => m {z | φ z ≤ u n}) atTop (𝓝 (m (⋂ n, {z | φ z ≤ u n}))) :=
    tendsto_measure_iInter_atTop (μ := m) (fun n => (hφ measurableSet_Iic).nullMeasurableSet (μ := m) :
      ∀ n, NullMeasurableSet {z | φ z ≤ u n} m) hanti ⟨0, measure_ne_top _ _⟩
  rw [hI] at h
  refine ge_of_tendsto' h fun n => ?_
  have hlt : med m φ < u n := lt_add_of_pos_right _ (by positivity)
  obtain ⟨c, hc, hcu⟩ := exists_lt_of_csInf_lt (med_set_nonempty (φ := φ) h0) hlt
  exact up_closed m φ hcu.le hc

lemma lt_med_le_half [IsFiniteMeasure m] (hφ : Measurable φ) (h0 : m univ ≠ 0) :
    m {z | φ z < med m φ} ≤ m univ / 2 := by
  set u : ℕ → ℝ := fun n => med m φ - 1 / (n + 1) with hu
  have hmono : Monotone fun n => {z | φ z ≤ u n} := fun a b hab z (hz : _ ≤ u a) => by
    refine le_trans hz (sub_le_sub le_rfl ?_)
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hab)
  have hU : ⋃ n, {z | φ z ≤ u n} = {z | φ z < med m φ} := by
    ext z
    simp only [mem_iUnion, mem_ofPred_eq]
    refine ⟨fun ⟨n, h⟩ => h.trans_lt (sub_lt_self _ (by positivity)), fun h => ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 h)
    exact ⟨n, by simp only [hu]; linarith⟩
  have h := tendsto_measure_iUnion_atTop (μ := m) hmono
  rw [hU] at h
  refine le_of_tendsto' h fun n => (lt_half_of_lt_med hφ h0 ?_).le
  exact sub_lt_self _ (by positivity)

/-- With a null level set and mass in every strip above the median, the median is the only level with half the mass below. -/
lemma lt_eq_half_iff [IsFiniteMeasure m] (hφ : Measurable φ) (h0 : m univ ≠ 0) (hnull : m {z | φ z = med m φ} = 0)
    (hpos : ∀ c, med m φ < c → 0 < m {z | med m φ < φ z ∧ φ z < c}) (c : ℝ) :
    m {z | φ z < c} = m univ / 2 ↔ c = med m φ := by
  have heq : m {z | φ z < med m φ} = m univ / 2 := by
    refine le_antisymm (lt_med_le_half hφ h0) ((half_le_med hφ h0).trans ?_)
    have hsub : {z | φ z ≤ med m φ} ⊆ {z | φ z < med m φ} ∪ {z | φ z = med m φ} :=
      fun z (hz : φ z ≤ _) => hz.lt_or_eq
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    rw [hnull, add_zero]
  refine ⟨fun h => ?_, fun h => h ▸ heq⟩
  rcases lt_trichotomy c (med m φ) with hc | hc | hc
  · exact absurd h (((measure_mono fun z (hz : φ z < c) => hz.le).trans_lt (lt_half_of_lt_med hφ h0 hc)).ne)
  · exact hc
  · have hdis : Disjoint {z | φ z ≤ med m φ} {z | med m φ < φ z ∧ φ z < c} :=
      disjoint_left.2 fun z (hz : φ z ≤ _) hz' => absurd hz'.1 (not_lt.2 hz)
    have hsub : {z | φ z ≤ med m φ} ∪ {z | med m φ < φ z ∧ φ z < c} ⊆ {z | φ z < c} := by
      rintro z (hz | hz)
      exacts [lt_of_le_of_lt (show φ z ≤ med m φ from hz) hc, hz.2]
    have hmeas : MeasurableSet {z | med m φ < φ z ∧ φ z < c} := hφ measurableSet_Ioo
    have hlt : m univ / 2 < m {z | φ z < c} := by
      refine lt_of_lt_of_le ?_ (measure_mono hsub)
      rw [measure_union hdis hmeas]
      have hfin : m univ / 2 ≠ ∞ := ENNReal.div_ne_top (measure_ne_top _ _) two_ne_zero
      exact lt_of_lt_of_le (ENNReal.lt_add_right hfin (hpos c hc).ne') (add_le_add (half_le_med hφ h0) le_rfl)
    exact absurd h hlt.ne'

end Med

/-! ## The two medians of an area -/

section Area

variable {m : Measure ℂ}

lemma medRe_eq_med (m : Measure ℂ) : medRe m = med m Complex.re := rfl
lemma medIm_eq_med (m : Measure ℂ) : medIm m = med m Complex.im := rfl

lemma univ_ne_zero (hm : IsHalfArea m) : m univ ≠ 0 := by
  have hH : QuantumZipper.H.Nonempty := ⟨Complex.I, show (0 : ℝ) < Complex.I.im by simp⟩
  have hopen : IsOpen QuantumZipper.H := isOpen_lt continuous_const Complex.continuous_im
  exact ((hm.2.2.1 _ Subset.rfl hopen hH).trans_le (measure_mono (subset_univ _))).ne'

lemma medIm_pos (hm : IsHalfArea m) : 0 < medIm m := by
  have := hm.1
  have h0 := univ_ne_zero hm
  by_contra h
  have h1 := half_le_med (m := m) (φ := Complex.im) Complex.measurable_im h0
  have h2 : m {z | z.im ≤ med m Complex.im} = 0 := by
    refine measure_mono_null (fun z (hz : z.im ≤ _) => ?_) hm.2.1
    exact fun (hz' : 0 < z.im) => h (hz'.trans_le hz)
  rw [h2] at h1
  exact (ENNReal.half_pos h0).not_ge h1

lemma re_lt_eq_half_iff (hm : IsHalfArea m) (c : ℝ) : m {z | z.re < c} = m univ / 2 ↔ c = medRe m := by
  have := hm.1
  refine lt_eq_half_iff Complex.measurable_re (univ_ne_zero hm) (hm.2.2.2.1 _) (fun d hd => ?_) c
  refine hm.2.2.1 {z | 0 < z.im} Subset.rfl (isOpen_lt continuous_const Complex.continuous_im)
    ⟨Complex.I, show (0 : ℝ) < Complex.I.im by simp⟩ |>.trans_le le_rfl |> fun _ => ?_
  have hsub : {z : ℂ | med m Complex.re < z.re ∧ z.re < d ∧ 0 < z.im} ⊆ {z | med m Complex.re < z.re ∧ z.re < d} :=
    fun z hz => ⟨hz.1, hz.2.1⟩
  refine (hm.2.2.1 {z : ℂ | med m Complex.re < z.re ∧ z.re < d ∧ 0 < z.im} (fun z hz => hz.2.2) ?_ ?_).trans_le
    (measure_mono hsub)
  · exact (isOpen_lt continuous_const Complex.continuous_re).and
      ((isOpen_lt Complex.continuous_re continuous_const).and (isOpen_lt continuous_const Complex.continuous_im))
  · refine ⟨⟨(med m Complex.re + d) / 2, 1⟩, ?_, ?_, one_pos⟩
    · show med m Complex.re < (med m Complex.re + d) / 2
      linarith
    · show (med m Complex.re + d) / 2 < d
      linarith

lemma strip_im_pos (hm : IsHalfArea m) {c d : ℝ} (hcd : c < d) (hd : 0 < d) : 0 < m {z | c < z.im ∧ z.im < d} := by
  have hmax : max c 0 < d := max_lt hcd hd
  have hsub : {z : ℂ | max c 0 < z.im ∧ z.im < d} ⊆ {z | c < z.im ∧ z.im < d} :=
    fun z hz => ⟨(le_max_left _ _).trans_lt hz.1, hz.2⟩
  refine (hm.2.2.1 {z : ℂ | max c 0 < z.im ∧ z.im < d} (fun z hz => (le_max_right _ _).trans_lt hz.1) ?_ ?_).trans_le
    (measure_mono hsub)
  · exact (isOpen_lt continuous_const Complex.continuous_im).and (isOpen_lt Complex.continuous_im continuous_const)
  · refine ⟨⟨0, (max c 0 + d) / 2⟩, ?_, ?_⟩
    · show max c 0 < (max c 0 + d) / 2
      linarith
    · show (max c 0 + d) / 2 < d
      linarith

lemma im_lt_eq_half_iff (hm : IsHalfArea m) (c : ℝ) : m {z | z.im < c} = m univ / 2 ↔ c = medIm m := by
  have := hm.1
  have hp : 0 < med m Complex.im := medIm_pos hm
  exact lt_eq_half_iff Complex.measurable_im (univ_ne_zero hm) (hm.2.2.2.2 _)
    (fun d hd => strip_im_pos hm hd (hp.trans hd)) c

end Area

/-! ## The affine maps -/

lemma continuous_chart_map (a t : ℝ) : Continuous (chart a t) := by
  unfold chart
  fun_prop

lemma chart_re (a t : ℝ) (z : ℂ) : (chart a t z).re = a * z.re + t := by simp [chart]

lemma chart_im (a t : ℝ) (z : ℂ) : (chart a t z).im = a * z.im := by simp [chart]

lemma map_univ (m : Measure ℂ) (a t : ℝ) : m.map (chart a t) univ = m univ := by
  rw [Measure.map_apply (continuous_chart_map a t).measurable MeasurableSet.univ, preimage_univ]

lemma map_re_lt (m : Measure ℂ) {a t : ℝ} (ha : 0 < a) (c : ℝ) :
    m.map (chart a t) {z | z.re < c} = m {z | z.re < (c - t) / a} := by
  have hs : MeasurableSet {z : ℂ | z.re < c} := Complex.measurable_re measurableSet_Iio
  rw [Measure.map_apply (continuous_chart_map a t).measurable hs]
  congr 1
  ext z
  simp only [mem_preimage, mem_ofPred_eq, chart_re]
  rw [lt_div_iff₀ ha]
  constructor <;> intro h <;> linarith

lemma map_im_lt (m : Measure ℂ) {a t : ℝ} (ha : 0 < a) (c : ℝ) :
    m.map (chart a t) {z | z.im < c} = m {z | z.im < c / a} := by
  have hs : MeasurableSet {z : ℂ | z.im < c} := Complex.measurable_im measurableSet_Iio
  rw [Measure.map_apply (continuous_chart_map a t).measurable hs]
  congr 1
  ext z
  simp only [mem_preimage, mem_ofPred_eq, chart_im]
  rw [lt_div_iff₀ ha, mul_comm]

lemma isHalfArea_map {m : Measure ℂ} (hm : IsHalfArea m) {a t : ℝ} (ha : 0 < a) : IsHalfArea (m.map (chart a t)) := by
  have := hm.1
  have hc := (continuous_chart_map a t).measurable
  have hH : MeasurableSet QuantumZipper.Hᶜ :=
    (isOpen_lt continuous_const Complex.continuous_im : IsOpen QuantumZipper.H).measurableSet.compl
  refine ⟨Measure.isFiniteMeasure_map m _, ?_, fun B hB hBo hBne => ?_, fun c => ?_, fun c => ?_⟩
  · rw [Measure.map_apply hc hH]
    refine measure_mono_null (fun z (hz : ¬ 0 < (chart a t z).im) => ?_) hm.2.1
    intro (hz' : 0 < z.im)
    exact hz (chart_im a t z ▸ mul_pos ha hz')
  · rw [Measure.map_apply hc hBo.measurableSet]
    refine hm.2.2.1 _ (fun z hz => ?_) (hBo.preimage (continuous_chart_map a t)) ?_
    · have h : 0 < (chart a t z).im := hB hz
      rw [chart_im] at h
      exact pos_of_mul_pos_right h ha.le
    · obtain ⟨w, hw⟩ := hBne
      refine ⟨(w - t) / a, ?_⟩
      have hac : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
      have e : chart a t ((w - t) / a) = w := by
        unfold chart
        field_simp
        ring
      show chart a t ((w - t) / a) ∈ B
      rwa [e]
  · have hs : MeasurableSet {z : ℂ | z.re = c} := Complex.measurable_re (measurableSet_singleton c)
    rw [Measure.map_apply hc hs]
    refine measure_mono_null (fun z (hz : (chart a t z).re = c) => ?_) (hm.2.2.2.1 ((c - t) / a))
    show z.re = (c - t) / a
    rw [chart_re] at hz
    rw [eq_div_iff ha.ne']
    linarith
  · have hs : MeasurableSet {z : ℂ | z.im = c} := Complex.measurable_im (measurableSet_singleton c)
    rw [Measure.map_apply hc hs]
    refine measure_mono_null (fun z (hz : (chart a t z).im = c) => ?_) (hm.2.2.2.2 (c / a))
    show z.im = c / a
    rw [chart_im] at hz
    rw [eq_div_iff ha.ne', mul_comm]
    exact hz

lemma medRe_map {m : Measure ℂ} (hm : IsHalfArea m) {a t : ℝ} (ha : 0 < a) :
    medRe (m.map (chart a t)) = a * medRe m + t := by
  refine ((re_lt_eq_half_iff (isHalfArea_map hm ha) _).1 ?_).symm
  have e : (a * medRe m + t - t) / a = medRe m := by
    rw [add_sub_cancel_right, mul_div_cancel_left₀ _ ha.ne']
  rw [map_re_lt m ha, map_univ, e]
  exact (re_lt_eq_half_iff hm _).2 rfl

lemma medIm_map {m : Measure ℂ} (hm : IsHalfArea m) {a t : ℝ} (ha : 0 < a) :
    medIm (m.map (chart a t)) = a * medIm m := by
  refine ((im_lt_eq_half_iff (isHalfArea_map hm ha) _).1 ?_).symm
  rw [map_im_lt m ha, map_univ, mul_div_cancel_left₀ _ ha.ne']
  exact (im_lt_eq_half_iff hm _).2 rfl

/-! ## The statements -/

theorem existsUnique_chart (m : Measure ℂ) (hm : IsHalfArea m) :
    0 < medIm m ∧ IsBalanced (m.map (medianChart m)) ∧
      ∀ a t : ℝ, 0 < a → IsBalanced (m.map (chart a t)) → a = (medIm m)⁻¹ ∧ t = -(medRe m) / medIm m := by
  have hd := medIm_pos hm
  refine ⟨hd, ?_, fun a t ha hb => ?_⟩
  · have hi : 0 < (medIm m)⁻¹ := inv_pos.2 hd
    refine ⟨?_, ?_⟩
    · have e : (0 - -(medRe m) / medIm m) / (medIm m)⁻¹ = medRe m := by
        field_simp
        ring
      rw [medianChart, map_re_lt m hi, map_univ, e]
      exact (re_lt_eq_half_iff hm _).2 rfl
    · have e : 1 / (medIm m)⁻¹ = medIm m := by rw [one_div, inv_inv]
      rw [medianChart, map_im_lt m hi, map_univ, e]
      exact (im_lt_eq_half_iff hm _).2 rfl
  · obtain ⟨h1, h2⟩ := hb
    rw [map_re_lt m ha, map_univ, re_lt_eq_half_iff hm] at h1
    rw [map_im_lt m ha, map_univ, im_lt_eq_half_iff hm] at h2
    have hae : a = (medIm m)⁻¹ := by rw [← h2, one_div, inv_inv]
    refine ⟨hae, ?_⟩
    rw [← h1, ← h2]
    field_simp
    ring

theorem equivariant_chart (m : Measure ℂ) (hm : IsHalfArea m) (a t : ℝ) (ha : 0 < a) :
    IsHalfArea (m.map (chart a t)) ∧ ∀ z, medianChart (m.map (chart a t)) (chart a t z) = medianChart m z := by
  refine ⟨isHalfArea_map hm ha, fun z => ?_⟩
  have hd := medIm_pos hm
  have hac : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  have hdc : (medIm m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hd.ne'
  unfold medianChart
  rw [medRe_map hm ha, medIm_map hm ha]
  unfold chart
  push_cast
  field_simp
  ring

theorem chart_rigid (m : Measure ℂ) (hm : IsHalfArea m) (a t : ℝ) (ha : 0 < a) (h : m.map (chart a t) = m) :
    a = 1 ∧ t = 0 := by
  have hd := medIm_pos hm
  have h1 := medIm_map (t := t) hm ha
  have h2 := medRe_map (t := t) hm ha
  rw [h] at h1 h2
  have ha1 : a = 1 := by
    have : a * medIm m = 1 * medIm m := by rw [one_mul, ← h1]
    exact mul_right_cancel₀ hd.ne' this
  refine ⟨ha1, ?_⟩
  rw [ha1, one_mul] at h2
  linarith

/-! ## Continuity -/

/-- Lower semicontinuity of the half: an open set with more than half of the limit mass keeps more than half. -/
lemma eventually_half_lt {m : Measure ℂ} [IsFiniteMeasure m] {mn : ℕ → Measure ℂ} (hfin : ∀ n, IsFiniteMeasure (mn n))
    (h : ∀ f : C(OnePoint ℂ, ℝ), Tendsto (fun n => ∫ z, f z ∂mn n) atTop (𝓝 (∫ z, f z ∂m))) {U : Set ℂ}
    (hU : IsOpen U) (hm : m univ / 2 < m U) : ∀ᶠ n in atTop, mn n univ / 2 < mn n U := by
  obtain ⟨K, hKU, hK, hmK⟩ := hU.exists_lt_isCompact hm
  obtain ⟨f, hf1, hf0, hfc, hf⟩ := exists_continuous_one_zero_of_isCompact hK hU.isClosed_compl
    (disjoint_compl_right_iff_subset.2 hKU)
  have hF : Tendsto f (coclosedCompact ℂ) (𝓝 0) := by
    rw [coclosedCompact_eq_cocompact]
    exact hfc.is_zero_at_infty
  have htot : Tendsto (fun n => (mn n).real univ) atTop (𝓝 (m.real univ)) := by
    have := h (ContinuousMap.const _ 1)
    simpa using this
  have hlim := h (OnePoint.continuousMapMk f 0 hF)
  change Tendsto (fun n => ∫ z, f z ∂mn n) atTop (𝓝 (∫ z, f z ∂m)) at hlim
  have hint : ∀ μ : Measure ℂ, IsFiniteMeasure μ → Integrable f μ := fun μ _ => f.continuous.integrable_of_hasCompactSupport hfc
  have hlow : m.real K ≤ ∫ z, f z ∂m := by
    rw [← integral_indicator_one hK.measurableSet]
    refine integral_mono ((integrable_const (1 : ℝ)).indicator hK.measurableSet) (hint m inferInstance) fun z => ?_
    by_cases hz : z ∈ K
    · rw [indicator_of_mem hz, hf1 hz]
    · rw [indicator_of_notMem hz]
      exact (hf z).1
  have hgt : m.real univ / 2 < ∫ z, f z ∂m := by
    refine lt_of_lt_of_le ?_ hlow
    have := (ENNReal.toReal_lt_toReal (ENNReal.div_ne_top (measure_ne_top _ _) two_ne_zero) (measure_ne_top _ _)).2 hmK
    simpa [measureReal_def, ENNReal.toReal_div] using this
  have hev : ∀ᶠ n in atTop, (mn n).real univ / 2 < ∫ z, f z ∂mn n :=
    (htot.div_const 2).eventually_lt hlim hgt
  filter_upwards [hev] with n hn
  have := hfin n
  have hup : ∫ z, f z ∂mn n ≤ (mn n).real U := by
    rw [← integral_indicator_one hU.measurableSet]
    refine integral_mono (hint _ (hfin n)) ((integrable_const (1 : ℝ)).indicator hU.measurableSet) fun z => ?_
    by_cases hz : z ∈ U
    · rw [indicator_of_mem hz]
      exact (hf z).2
    · rw [indicator_of_notMem hz, hf0 (show z ∈ Uᶜ from hz)]
      rfl
  have := hn.trans_le hup
  refine (ENNReal.toReal_lt_toReal (ENNReal.div_ne_top (measure_ne_top _ _) two_ne_zero) (measure_ne_top _ _)).1 ?_
  simpa [measureReal_def, ENNReal.toReal_div] using this

/-- The smallest medians converge as soon as, below and above the limit, open half planes keep more than half. -/
lemma tendsto_med {m : Measure ℂ} [IsFiniteMeasure m] {mn : ℕ → Measure ℂ} (hfin : ∀ n, IsFiniteMeasure (mn n))
    (h : ∀ f : C(OnePoint ℂ, ℝ), Tendsto (fun n => ∫ z, f z ∂mn n) atTop (𝓝 (∫ z, f z ∂m))) {φ : ℂ → ℝ}
    (hφ : Continuous φ) (hlo : ∀ c < med m φ, m univ / 2 < m {z | c < φ z})
    (hhi : ∀ c, med m φ < c → m univ / 2 < m {z | φ z < c}) :
    Tendsto (fun n => med (mn n) φ) atTop (𝓝 (med m φ)) := by
  have key : ∀ c₁ c₂, c₁ < med m φ → med m φ < c₂ → ∀ᶠ n in atTop, med (mn n) φ ∈ Icc c₁ c₂ := by
    intro c₁ c₂ h1 h2
    have e1 := eventually_half_lt hfin h (isOpen_lt continuous_const hφ) (hlo c₁ h1)
    have e2 := eventually_half_lt hfin h (isOpen_lt hφ continuous_const) (hhi c₂ h2)
    filter_upwards [e1, e2] with n n1 n2
    have := hfin n
    have hS2 : c₂ ∈ {c : ℝ | mn n univ / 2 ≤ mn n {z | φ z ≤ c}} :=
      n2.le.trans (measure_mono fun z (hz : φ z < c₂) => hz.le)
    have hS1 : ∀ c ∈ {c : ℝ | mn n univ / 2 ≤ mn n {z | φ z ≤ c}}, c₁ ≤ c := by
      intro c hc
      by_contra hcc
      have h1' : mn n univ / 2 ≤ mn n {z | φ z ≤ c₁} := up_closed (mn n) φ (not_le.1 hcc).le hc
      have hm : MeasurableSet {z | c₁ < φ z} := hφ.measurable measurableSet_Ioi
      have hsum : mn n {z | c₁ < φ z} + mn n {z | φ z ≤ c₁} = mn n univ := by
        have : {z | φ z ≤ c₁} = {z | c₁ < φ z}ᶜ := by ext z; simp
        rw [this]
        exact measure_add_measure_compl hm
      have hfin2 : mn n univ / 2 ≠ ∞ := ENNReal.div_ne_top (measure_ne_top _ _) two_ne_zero
      have := ENNReal.add_lt_add_of_lt_of_le hfin2 n1 h1'
      rw [ENNReal.add_halves, hsum] at this
      exact lt_irrefl _ this
    exact ⟨le_csInf ⟨c₂, hS2⟩ hS1, csInf_le ⟨c₁, hS1⟩ hS2⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [key (med m φ - ε / 2) (med m φ + ε / 2) (by linarith) (by linarith)] with n hn
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hn.1, hn.2]

theorem continuous_chart (m : Measure ℂ) (hm : IsHalfArea m) (mn : ℕ → Measure ℂ) (hfin : ∀ n, IsFiniteMeasure (mn n))
    (h : ∀ f : C(OnePoint ℂ, ℝ), Tendsto (fun n => ∫ z, f z ∂mn n) atTop (𝓝 (∫ z, f z ∂m))) :
    Tendsto (fun n => medRe (mn n)) atTop (𝓝 (medRe m)) ∧ Tendsto (fun n => medIm (mn n)) atTop (𝓝 (medIm m)) := by
  have := hm.1
  have h0 := univ_ne_zero hm
  have hfin2 : m univ / 2 ≠ ∞ := ENNReal.div_ne_top (measure_ne_top _ _) two_ne_zero
  have above : ∀ φ : ℂ → ℝ, Measurable φ → ∀ c, c < med m φ → m univ / 2 < m {z | c < φ z} := by
    intro φ hφ c hc
    have hlt := lt_half_of_lt_med hφ h0 hc
    have hms : MeasurableSet {z | φ z ≤ c} := hφ measurableSet_Iic
    have hsum : m {z | φ z ≤ c} + m {z | c < φ z} = m univ := by
      have : {z | c < φ z} = {z | φ z ≤ c}ᶜ := by ext z; simp
      rw [this]
      exact measure_add_measure_compl hms
    by_contra hle
    have := ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top hfin2 (not_lt.1 hle)) hlt (not_lt.1 hle)
    rw [ENNReal.add_halves, hsum] at this
    exact lt_irrefl _ this
  -- above the median the strip between has positive mass
  have below : ∀ φ : ℂ → ℝ, Measurable φ → ∀ c, med m φ < c → 0 < m {z | med m φ < φ z ∧ φ z < c} →
      m univ / 2 < m {z | φ z < c} := by
    intro φ hφ c hc hpos
    have hdis : Disjoint {z | φ z ≤ med m φ} {z | med m φ < φ z ∧ φ z < c} :=
      disjoint_left.2 fun z (hz : φ z ≤ _) hz' => absurd hz'.1 (not_lt.2 hz)
    have hsub : {z | φ z ≤ med m φ} ∪ {z | med m φ < φ z ∧ φ z < c} ⊆ {z | φ z < c} := by
      rintro z (hz | hz)
      exacts [lt_of_le_of_lt (show φ z ≤ med m φ from hz) hc, hz.2]
    have hmeas : MeasurableSet {z | med m φ < φ z ∧ φ z < c} := hφ measurableSet_Ioo
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [measure_union hdis hmeas]
    exact lt_of_lt_of_le (ENNReal.lt_add_right hfin2 hpos.ne') (add_le_add (half_le_med hφ h0) le_rfl)
  constructor
  · refine tendsto_med hfin h Complex.continuous_re (above _ Complex.measurable_re) fun c hc => ?_
    refine below _ Complex.measurable_re c hc ?_
    have hsub : {z : ℂ | med m Complex.re < z.re ∧ z.re < c ∧ 0 < z.im} ⊆ {z | med m Complex.re < z.re ∧ z.re < c} :=
      fun z hz => ⟨hz.1, hz.2.1⟩
    refine (hm.2.2.1 {z : ℂ | med m Complex.re < z.re ∧ z.re < c ∧ 0 < z.im} (fun z hz => hz.2.2) ?_ ?_).trans_le
      (measure_mono hsub)
    · exact (isOpen_lt continuous_const Complex.continuous_re).and
        ((isOpen_lt Complex.continuous_re continuous_const).and (isOpen_lt continuous_const Complex.continuous_im))
    · refine ⟨⟨(med m Complex.re + c) / 2, 1⟩, ?_, ?_, one_pos⟩
      · show med m Complex.re < (med m Complex.re + c) / 2
        linarith
      · show (med m Complex.re + c) / 2 < c
        linarith
  · refine tendsto_med hfin h Complex.continuous_im (above _ Complex.measurable_im) fun c hc => ?_
    have hp : 0 < med m Complex.im := medIm_pos hm
    exact below _ Complex.measurable_im c hc (strip_im_pos hm hc (hp.trans hc))

/-! ## Measurability -/

lemma measurable_med {φ : ℂ → ℝ} (hφ : Measurable φ) : Measurable fun m : Measure ℂ => med m φ := by
  classical
  set g : Measure ℂ → EReal := fun m => ⨅ q : ℚ, if m univ / 2 ≤ m {z | φ z ≤ (q : ℝ)} then ((q : ℝ) : EReal) else ⊤ with hg
  have hgm : Measurable g := by
    refine Measurable.iInf fun q => Measurable.ite ?_ measurable_const measurable_const
    exact measurableSet_le ((Measure.measurable_coe MeasurableSet.univ).div_const 2)
      (Measure.measurable_coe (show MeasurableSet {z | φ z ≤ (q : ℝ)} from hφ measurableSet_Iic))
  have key : ∀ m : Measure ℂ, med m φ = (g m).toReal := by
    intro m
    set S : Set ℝ := {c : ℝ | m univ / 2 ≤ m {z | φ z ≤ c}} with hS
    change sInf S = (g m).toReal
    have hup : ∀ c d : ℝ, c ≤ d → c ∈ S → d ∈ S := fun c d h hc => up_closed m φ h hc
    have hle : ∀ c ∈ S, ∀ q : ℚ, c < (q : ℝ) → g m ≤ ((q : ℝ) : EReal) := by
      intro c hc q hq
      refine iInf_le_of_le q ?_
      rw [ite_eq_left (show m univ / 2 ≤ m {z | φ z ≤ (q : ℝ)} from hup c q hq.le hc)]
    rcases S.eq_empty_or_nonempty with he | hne
    · have : g m = ⊤ := by
        refine iInf_eq_top.2 fun q => ite_eq_right fun hq => ?_
        have : (q : ℝ) ∈ S := hq
        rw [he] at this
        exact this
      rw [he, Real.sInf_empty, this, EReal.toReal_top]
    by_cases hb : BddBelow S
    · have : g m = ((sInf S : ℝ) : EReal) := by
        refine le_antisymm ?_ (le_iInf fun q => ?_)
        · refine le_of_forall_gt_imp_ge_of_dense fun x hx => ?_
          obtain ⟨r, hr1, hr2⟩ := EReal.lt_iff_exists_real_btwn.1 hx
          obtain ⟨c, hc, hcr⟩ := exists_lt_of_csInf_lt hne (EReal.coe_lt_coe_iff.1 hr1)
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hcr
          exact ((hle c hc q hq1).trans (EReal.coe_le_coe_iff.2 hq2.le)).trans hr2.le
        · split_ifs with hq
          · exact EReal.coe_le_coe_iff.2 (csInf_le hb hq)
          · exact le_top
      rw [this, EReal.toReal_coe]
    · have : g m = ⊥ := by
        refine EReal.eq_bot_iff_forall_lt _ |>.2 fun y => ?_
        obtain ⟨c, hc, hcy⟩ := not_bddBelow_iff.1 hb (y - 1)
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show c < y by linarith)
        exact (hle c hc q hq1).trans_lt (EReal.coe_lt_coe_iff.2 hq2)
      rw [Real.sInf_of_not_bddBelow hb, this, EReal.toReal_bot]
  simp only [key]
  exact hgm.ereal_toReal

theorem measurable_chart : Measurable medRe ∧ Measurable medIm :=
  ⟨measurable_med Complex.measurable_re, measurable_med Complex.measurable_im⟩

end MoT.Pf.S24_N10
