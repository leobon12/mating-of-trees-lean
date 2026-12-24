import MoT.S26BD
import MoT.S26TRAB
import MoT.S09B2BA

/-!
# 26.Tr15, part A: the timed disk of an interval under scaling and similarity (deterministic)

`bigger γ c q`: the timed disk `q` with all lengths multiplied by `c`, areas and times by `c²`. If the field `h` with the constant `(2/γ) log c` added and
the curve `η` with the clock multiplied by `c²` are the similarity by `s > 0` of the pair `(h', η')`, then `bigger γ c q` is the timed disk of the interval
`[c² a, c² b]` of `η'` in the field `h'` (`timed_bigger`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S26TR15

open MoT.Sfc MoT.Lev MoT.Sk26 MoT.S26TRA
open MoT.Pf.S24_N10 (IsHalfArea IsBalanced)

/-- The constant which multiplies lengths by `c`. -/
def lift (γ : ℝ) (c : ℝ≥0) : ℝ := 2 / γ * Real.log c

/-- The timed disk `q` with lengths multiplied by `c`, areas and times by `c²`. -/
def bigger (γ : ℝ) (c : ℝ≥0) (q : TDisk) : TDisk := (shift q.1 (lift γ c), q.2.comp ⟨fun u => u / c ^ 2, by fun_prop⟩)

variable {γ : ℝ} {c : ℝ≥0}

theorem bigger_snd (q : TDisk) (u : ℝ≥0) : (bigger γ c q).2 u = q.2 (u / c ^ 2) := rfl

theorem exp_lift (hγ : 0 < γ) (hc : 0 < c) : Real.exp (γ * lift γ c) = (c : ℝ) ^ 2 := S26B.exp_scale hγ (NNReal.coe_pos.2 hc)

theorem leb_eq (A : Set ℝ≥0) (hA : MeasurableSet A) : leb A = volume (Real.toNNReal ⁻¹' A ∩ Ici 0) := by
  rw [leb, Measure.map_apply measurable_real_toNNReal hA, Measure.restrict_apply (measurable_real_toNNReal hA)]

/-- Scaling of `leb`. -/
theorem leb_scale (hc : 0 < c) {A : Set ℝ≥0} (hA : MeasurableSet A) : leb {u : ℝ≥0 | u / c ^ 2 ∈ A} = ENNReal.ofReal ((c : ℝ) ^ 2) * leb A := by
  have h2 : (0 : ℝ) < (c : ℝ) ^ 2 := by positivity
  have hm : Measurable fun u : ℝ≥0 => u / c ^ 2 := by fun_prop
  rw [leb_eq {u : ℝ≥0 | u / c ^ 2 ∈ A} (hm hA), leb_eq _ hA]
  have e : Real.toNNReal ⁻¹' {u : ℝ≥0 | u / c ^ 2 ∈ A} ∩ Ici 0 = (fun t : ℝ => ((c : ℝ) ^ 2)⁻¹ * t) ⁻¹' (Real.toNNReal ⁻¹' A ∩ Ici 0) := by
    ext t
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_Ici, mul_nonneg_iff_of_pos_left (inv_pos.2 h2)]
    refine and_congr_left fun _ => ?_
    rw [Real.toNNReal_mul (inv_pos.2 h2).le, Real.toNNReal_inv, ← NNReal.coe_pow, Real.toNNReal_coe, div_eq_inv_mul]
  rw [e, Real.volume_preimage_mul_left (inv_ne_zero h2.ne'), inv_inv, abs_of_pos h2]

/-- An area measure of 24.N10 is the area of a field which has one, so a constant multiplies it. -/
theorem area_bigger {g : HField} (H : IsHalfArea (qArea γ g)) (b : ℝ) : qArea γ (shift g b) = ENNReal.ofReal (Real.exp (γ * b)) • qArea γ g := by
  refine (S09B2B.area_shift_any ?_ b).2
  by_cases hex : ∃ μ, QuantumZipper.IsVagueLimitOn (points hWin) (areaSeq γ g) μ
  · exact qArea_eq hex.choose_spec
  · refine absurd (show qArea γ g = 0 by unfold qArea; rw [dite_eq_right hex]) fun h0 => ?_
    exact Pf.S24_N10.univ_ne_zero H (by rw [h0]; rfl)

/-- A multiple of an area measure. -/
theorem half_smul {m : Measure ℂ} (hm : IsHalfArea m) {k : ℝ≥0∞} (h0 : k ≠ 0) (h1 : k ≠ ⊤) : IsHalfArea (k • m) := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := hm
  refine ⟨⟨?_⟩, ?_, fun B hB ho hn => ?_, fun c => ?_, fun c => ?_⟩
  · rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top h1.lt_top (measure_lt_top m _)
  · rw [Measure.smul_apply, a2, smul_zero]
  · rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_pos h0 (a3 B hB ho hn).ne'
  · rw [Measure.smul_apply, a4, smul_zero]
  · rw [Measure.smul_apply, a5, smul_zero]

theorem balanced_smul {m : Measure ℂ} (H : IsBalanced m) (k : ℝ≥0∞) : IsBalanced (k • m) := by
  obtain ⟨h1, h2⟩ := H
  constructor
  · rw [Measure.smul_apply, Measure.smul_apply, h1, smul_eq_mul, smul_eq_mul, mul_div_assoc]
  · rw [Measure.smul_apply, Measure.smul_apply, h2, smul_eq_mul, smul_eq_mul, mul_div_assoc]

/-- **The timed disk under scaling and similarity.** -/
theorem timed_bigger (hγ : 0 < γ) (hc : 0 < c) {h h' : PlaneField} {η η' : Contour} {s : ℝ} (hs : 0 < s)
    (H1 : shift h (lift γ c) = chg γ ⊤ (fun z => (s : ℂ)⁻¹ * z) h') (H2 : ∀ t, η.η (t / (c : ℝ) ^ 2) = s * η'.η t) {a b : ℝ} {q : TDisk}
    (H : IsTimedDisk γ h η a b q) : IsTimedDisk γ h' η' ((c : ℝ) ^ 2 * a) ((c : ℝ) ^ 2 * b) (bigger γ c q) := by
  have h2 : (0 : ℝ) < (c : ℝ) ^ 2 := by positivity
  have hs0 : (s : ℂ) ≠ 0 := ne_of hs
  have hsi : (s : ℂ)⁻¹ ≠ 0 := inv_ne_zero hs0
  have H3 : ∀ u, η'.η ((c : ℝ) ^ 2 * u) = (s : ℂ)⁻¹ * η.η u := fun u => by
    have := H2 ((c : ℝ) ^ 2 * u)
    rw [mul_div_cancel_left₀ _ h2.ne'] at this
    rw [this, inv_mul_cancel_left₀ hs0]
  have hdur : (c : ℝ) ^ 2 * b - (c : ℝ) ^ 2 * a = (c : ℝ) ^ 2 * (b - a) := by ring
  have hle : ∀ u : ℝ≥0, (u : ℝ) ≤ (c : ℝ) ^ 2 * b - (c : ℝ) ^ 2 * a ↔ ((u / c ^ 2 : ℝ≥0) : ℝ) ≤ b - a := fun u => by
    rw [hdur, NNReal.coe_div, NNReal.coe_pow, div_le_iff₀' h2]
  have hge : ∀ u : ℝ≥0, (c : ℝ) ^ 2 * b - (c : ℝ) ^ 2 * a ≤ (u : ℝ) ↔ b - a ≤ ((u / c ^ 2 : ℝ≥0) : ℝ) := fun u => by
    rw [hdur, NNReal.coe_div, NNReal.coe_pow, le_div_iff₀' h2]
  have hend : ((c : ℝ) ^ 2 * b - (c : ℝ) ^ 2 * a).toNNReal / c ^ 2 = (b - a).toNNReal := by
    rw [hdur, Real.toNNReal_mul h2.le, show ((c : ℝ) ^ 2).toNNReal = c ^ 2 by rw [← NNReal.coe_pow, Real.toNNReal_coe],
      mul_div_cancel_left₀ _ (by positivity)]
  have hA : qArea γ (bigger γ c q).1 = ENNReal.ofReal ((c : ℝ) ^ 2) • qArea γ q.1 := by
    rw [← exp_lift hγ hc]; exact area_bigger H.area _
  have hint : (fun z => (s : ℂ)⁻¹ * z) '' η.interval a b = η'.interval ((c : ℝ) ^ 2 * a) ((c : ℝ) ^ 2 * b) := by
    ext z
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨(c : ℝ) ^ 2 * t, ⟨mul_le_mul_of_nonneg_left ht.1 h2.le, mul_le_mul_of_nonneg_left ht.2 h2.le⟩, H3 t⟩
    · rintro ⟨t, ht, rfl⟩
      refine ⟨_, ⟨t / (c : ℝ) ^ 2, ⟨(le_div_iff₀' h2).2 ht.1, (div_le_iff₀' h2).2 ht.2⟩, rfl⟩, ?_⟩
      show (s : ℂ)⁻¹ * _ = _
      rw [H2, inv_mul_cancel_left₀ hs0]
  obtain ⟨G, hG, hf, hv⟩ := H.chart
  have himg : dl (s : ℂ)⁻¹ '' onSphere (win (η.interval a b)) = onSphere (win (η'.interval ((c : ℝ) ^ 2 * a) ((c : ℝ) ^ 2 * b))) := by
    have e : interior (η'.interval ((c : ℝ) ^ 2 * a) ((c : ℝ) ^ 2 * b)) = (fun z => (s : ℂ)⁻¹ * z) '' interior (η.interval a b) := by
      rw [← hint]; exact ((Homeomorph.mulLeft₀ (s : ℂ)⁻¹ hsi).image_interior _).symm
    show dl (s : ℂ)⁻¹ '' (pt '' interior (η.interval a b)) = pt '' interior (η'.interval _ _)
    rw [e, image_image, image_image]; rfl
  refine ⟨mul_lt_mul_of_pos_left H.lt h2, ⟨dl (s : ℂ)⁻¹ ∘ G, himg ▸ extended_dl hsi hG, ?_, fun u hu => ?_⟩, ?_, fun u hu => ?_, ?_, ?_, ?_, ?_,
    fun B hB hBm => ?_, ?_⟩
  · obtain ⟨hF, -⟩ := S34J1.chart_local hG
    have hconf : Conf (localCoord G) hWin ⊤ := ⟨hF.1, hF.2.injOn, fun _ _ => trivial⟩
    show shift q.1 (lift γ c) = _
    rw [hf, ← S08J.chg_shift hconf, H1, coord_dl]
    exact chg_comp γ (conf_mul_plane hsi) hconf h'
  · show dl (s : ℂ)⁻¹ (G (q.2 (u / c ^ 2))) = _
    rw [hv _ ((hle u).1 hu), show (c : ℝ) ^ 2 * a + u = (c : ℝ) ^ 2 * (a + (u / c ^ 2 : ℝ≥0)) by
      rw [NNReal.coe_div, NNReal.coe_pow]; field_simp, H3]
    rfl
  · show q.2 (0 / c ^ 2) = _
    rw [zero_div]; exact H.start
  · rw [bigger_snd, bigger_snd, hend]; exact H.stop _ ((hge u).1 hu)
  · rw [← H.onto]
    ext p
    constructor
    · rintro ⟨u, hu, rfl⟩; exact ⟨u / c ^ 2, (hle u).1 hu, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      have e : c ^ 2 * u / c ^ 2 = u := mul_div_cancel_left₀ _ (by positivity)
      exact ⟨c ^ 2 * u, (hle _).2 (by rw [e]; exact hu), by rw [bigger_snd, e]⟩
  · rw [bigger_snd, hend]; exact H.last
  · rw [hA]; exact half_smul H.area (ENNReal.ofReal_pos.2 h2).ne' ENNReal.ofReal_ne_top
  · rw [hA]; exact balanced_smul H.centred _
  · have hm : MeasurableSet {u : ℝ≥0 | (u : ℝ) ≤ b - a ∧ q.2 u ∈ pt '' B} :=
      (measurableSet_le measurable_subtype_coe measurable_const).inter
        (q.2.continuous.measurable (OnePoint.isOpenEmbedding_coe.measurableEmbedding.measurableSet_image.2 hBm))
    rw [hA, Measure.smul_apply, smul_eq_mul, ← H.occ B hB hBm, ← leb_scale hc hm]
    exact congrArg leb (ext fun u => and_congr_left fun _ => hle u)
  · have hm : MeasurableSet {u : ℝ≥0 | (u : ℝ) ≤ b - a ∧ q.2 u ∉ half} :=
      (measurableSet_le measurable_subtype_coe measurable_const).inter (q.2.continuous.measurable S26B.meas_half.compl)
    have h3 := leb_scale hc hm
    rw [H.bdry, mul_zero] at h3
    rw [← h3]
    exact congrArg leb (ext fun u => and_congr_left fun _ => hle u)

end MoT.S26TR15
