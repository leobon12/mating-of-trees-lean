import MoT.S26TR12CA
import MoT.S26TR12CB
import MoT.S26TR12DA
import MoT.S26TR11L

/-!
# 26.Tr12, part DB: 24.6 for the centred areas

`tag_weak`: under the law of the tagged bead with right bank `y > R`, the tests of the centred area divided by `R²`, with `y/R`, converge in law to the
tests of the centred area of the disk with perimeter larger than one, with its perimeter.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal BoundedContinuousFunction Real Classical

namespace MoT.S26TR12

open MoT.Anc MoT.For MoT.Sk24t MoT.Pf.S24_N10 MoT.S26TR11 MoT.S26TR11.Lim

local instance : SecondCountableTopology Sph := Lib.CurveBorel.sph_secondCountable
local instance : BorelSpace Sph := ⟨rfl⟩

variable {γ : ℝ} {φ : ℕ → C(Sph, ℝ)}

/-- The area of almost every bead has a median chart. -/
theorem ae_bead (hγ : γ ∈ Ioo 0 2) {c : ℝ} (hc : 0 < c) : ∀ᵐ h ∂beadMeasure γ c, S26B.Fine γ h ∧ IsHalfArea (qArea γ h) := by
  have h1 : ∀ᵐ h ∂beadMeasure γ c, qArea γ h univ < ⊤ := by
    have hq : 0 < min 1 (2 / γ ^ 2) := lt_min one_pos (by have := hγ.1; positivity)
    obtain ⟨q, hq0, hq1⟩ := exists_between hq
    exact ((S04C1.size_area hγ c).ae hq0 (S04C1.area_fin hγ hc ⟨hq0, hq1⟩)).1.mono fun h a => a.2
  filter_upwards [h1, S26B.ae_fine hγ (S03S2.bead γ c).1] with h h1 h2
  exact ⟨h2, h2.half ⟨h1⟩⟩

theorem ae_disk (hγ : γ ∈ Ioo 0 2) : ∀ᵐ h ∂diskField γ 2, S26B.Fine γ h ∧ IsHalfArea (qArea γ h) := ae_bead hγ (dDr_pos hγ)

theorem ae_tag (hγ : Zip.Range γ) : ∀ᵐ p ∂Sk24.tagBead γ, S26B.Fine γ p.1 ∧ IsHalfArea (qArea γ p.1) := by
  have h := ae_bead (range_two hγ) (S24N12.cDr_pos hγ)
  exact S24N15B.ae_tagBead (γ := γ) (p := fun h => S26B.Fine γ h ∧ IsHalfArea (qArea γ h)) h

/-! ## The centred tests as a function of the observation -/

theorem toCentred_eq (hφ : DenseRange φ) {o : Obs} {m : Measure ℂ} (hm : IsHalfArea m) (h : o.1 = tests φ m) :
    toCentred φ o = (tests φ (centred m), Lim.sideOf o) := by
  have ho : o ∈ areaObs φ := ⟨m, hm, h⟩
  have h1 := ho.choose_spec
  have := hm.1
  have := h1.1.1
  have e : ho.choose = m := tests_inj hφ (h1.2.symm.trans h)
  unfold toCentred
  rw [dite_eq_left ho, e]

theorem toCentred_cont (hφ : DenseRange φ) : ContinuousOn (toCentred φ) (areaObs φ) := by
  rintro o ⟨m, hm, ho⟩
  refine tendsto_iff_seq_tendsto.2 fun u hu => ?_
  obtain ⟨hu1, hu2⟩ := tendsto_nhdsWithin_iff.1 hu
  have key : ∀ n, ∃ m', IsHalfArea m' ∧ (u n ∈ areaObs φ → (u n).1 = tests φ m') := fun n => by
    by_cases h : u n ∈ areaObs φ
    · obtain ⟨m', h1, h2⟩ := h; exact ⟨m', h1, fun _ => h2⟩
    · exact ⟨m, hm, fun h' => absurd h' h⟩
  choose mn hmn hut using key
  have h1 : Tendsto (fun n => tests φ (mn n)) atTop (𝓝 (tests φ m)) := by
    rw [← ho]
    refine ((continuous_fst.tendsto o).comp hu1).congr' ?_
    filter_upwards [hu2] with n hn using hut n hn
  rw [toCentred_eq hφ hm ho]
  refine ((centred_lim hφ hm hmn h1).prodMk_nhds ((continuous_sideOf.tendsto o).comp hu1)).congr' ?_
  filter_upwards [hu2] with n hn
  exact (toCentred_eq hφ (hmn n) (hut n hn)).symm

/-- The observation of a tagged bead. -/
theorem tag_eq (hγ : γ ∈ Ioo 0 2) (hφ : DenseRange φ) (H : HField → ℝ) {R : ℝ≥0} (hR : 0 < R) {p : HField × ℝ} (hp : 0 < p.2)
    (hb : bankTotal γ (atTag γ 1 p) .right = bankTotal γ p.1 .right) (hf : S26B.Fine γ p.1) (hh : IsHalfArea (qArea γ p.1)) :
    tagObs γ φ H R (atTag γ 1 p) ∈ areaObs φ ∧ toCentred φ (tagObs γ φ H R (atTag γ 1 p)) =
      (tests φ (ENNReal.ofReal ((R : ℝ)⁻¹ ^ 2) • centred (qArea γ p.1)), (R : ℝ)⁻¹ * (bankTotal γ p.1 .right).toReal) := by
  have hR' : (0 : ℝ) < R := hR
  have h2 : 0 < (R : ℝ)⁻¹ ^ 2 := by positivity
  have hs : 0 < p.2 * Real.exp (-1) := mul_pos hp (Real.exp_pos _)
  set k := atTag γ 1 p with hk
  have hA : qArea γ k = (qArea γ p.1).map (chart (p.2 * Real.exp (-1))⁻¹ (-0 / (p.2 * Real.exp (-1)))) := by
    have e : k = chg γ hWin (chart (p.2 * Real.exp (-1)) 0) p.1 := by rw [← S26B.mulChart_eq]; rfl
    rw [e]; exact S26B.area_aff hγ hf.good 0 hs
  have hkh : IsHalfArea (qArea γ k) := by rw [hA]; exact isHalfArea_map hh (inv_pos.2 hs)
  have hkc : centred (qArea γ k) = centred (qArea γ p.1) := by rw [hA]; exact centred_aff hh _ (inv_pos.2 hs)
  set a := Real.exp (H k) with ha
  have ha0 : 0 < a := Real.exp_pos _
  have h0 : ENNReal.ofReal ((R : ℝ)⁻¹ ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 h2).ne'
  have hm1 := S26B.half_smul hkh h0 ENNReal.ofReal_ne_top
  have hm := isHalfArea_map (t := -(a * Real.exp 1)) hm1 ha0
  have hc : centred ((ENNReal.ofReal ((R : ℝ)⁻¹ ^ 2) • qArea γ k).map (chart a (-(a * Real.exp 1)))) =
      ENNReal.ofReal ((R : ℝ)⁻¹ ^ 2) • centred (qArea γ p.1) := by
    rw [centred_aff hm1 _ ha0, centred_smul hkh h0 ENNReal.ofReal_ne_top, hkc]
  have ht : (tagObs γ φ H R k).1 = tests φ ((ENNReal.ofReal ((R : ℝ)⁻¹ ^ 2) • qArea γ k).map (chart a (-(a * Real.exp 1)))) := by
    funext i
    show ((R : ℝ) ^ 2)⁻¹ * ∫ z, φ i (pt (Real.exp (H k) * (z - Real.exp 1))) ∂qArea γ k = ∫ z, φ i (pt z) ∂Measure.map _ _
    rw [integral_map (continuous_chart_map _ _).measurable.aemeasurable (cont_pt (φ i)).aestronglyMeasurable, integral_smul_measure,
      ENNReal.toReal_ofReal h2.le, smul_eq_mul, inv_pow]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show φ i (pt _) = φ i (pt _)
    congr 2
    unfold chart; push_cast; rw [ha]; push_cast; ring
  refine ⟨⟨_, hm, ht⟩, ?_⟩
  rw [toCentred_eq hφ hm ht, hc]
  refine Prod.ext rfl ?_
  show (R : ℝ)⁻¹ * (bankTotal γ k .right).toReal = _
  rw [hb]

/-- **24.6 for the centred areas.** -/
theorem tag_weak (hγ : Zip.Range γ) (hφ : DenseRange φ) (Ψ : (ℕ → ℝ) × ℝ →ᵇ ℝ) :
    Tendsto (fun r : ℝ => ∫ p, Ψ (tests φ (ENNReal.ofReal (r⁻¹ ^ 2) • centred (qArea γ p.1)), r⁻¹ * (bankTotal γ p.1 .right).toReal)
        ∂cond (Sk24.tagBead γ) (Sk24.longBead γ r)) atTop
      (𝓝 (∫ h, Ψ (tests φ (centred (qArea γ h)), perimeter γ h) ∂cond (diskField γ 2) {h | 1 < perimeter γ h})) := by
  have hγ' := range_two hγ
  refine tendsto_of_seq_tendsto fun R₀ hR₀ => ?_
  -- positive radii
  set R : ℕ → ℝ≥0 := fun n => (max 1 (R₀ n)).toNNReal with hRd
  have hRv : ∀ n, (R n : ℝ) = max 1 (R₀ n) := fun n => Real.coe_toNNReal _ (zero_le_one.trans (le_max_left _ _))
  have hR0 : ∀ n, 0 < R n := fun n => by rw [← NNReal.coe_pos, hRv]; exact one_pos.trans_le (le_max_left _ _)
  have hR : Tendsto (fun n => (R n : ℝ)) atTop atTop := tendsto_atTop_mono (fun n => by rw [hRv]; exact le_max_right _ _) hR₀
  obtain ⟨hp, hlong, ⟨H, -, hH⟩, -⟩ := thm24_6 hγ
  obtain ⟨hm, hlim⟩ := hH φ
  obtain ⟨p1, p2, -⟩ := per_cond hγ'
  have i1 : IsProbabilityMeasure (cond (diskField γ 2) {h | 1 < perimeter γ h}) := cond_isProbabilityMeasure_of_finite p1.ne' p2.ne
  have i2 : ∀ n, IsProbabilityMeasure (cond (Sk24.tagBead γ) (Sk24.longBead γ (R n))) := fun n => cond_isProbabilityMeasure (hlong _).ne'
  have a1 : ∀ n, ∀ᵐ p ∂cond (Sk24.tagBead γ) (Sk24.longBead γ (R n)), tagObs γ φ H (R n) (atTag γ 1 p) ∈ areaObs φ ∧
      toCentred φ (tagObs γ φ H (R n) (atTag γ 1 p)) =
        (tests φ (ENNReal.ofReal ((R n : ℝ)⁻¹ ^ 2) • centred (qArea γ p.1)), (R n : ℝ)⁻¹ * (bankTotal γ p.1 .right).toReal) := fun n => by
    refine cond_absolutelyContinuous.ae_le ?_
    filter_upwards [(S24N12.n12 hγ).2.2.2.2, ae_tag hγ] with p b1 b2
    exact tag_eq hγ' hφ H (hR0 n) b1.1 (b1.2 .right) b2.1 b2.2
  have a2 : ∀ᵐ h ∂cond (diskField γ 2) {h | 1 < perimeter γ h}, diskObs γ φ h ∈ areaObs φ ∧
      toCentred φ (diskObs γ φ h) = (tests φ (centred (qArea γ h)), perimeter γ h) := by
    refine cond_absolutelyContinuous.ae_le ?_
    filter_upwards [ae_disk hγ'] with h b
    exact ⟨⟨_, b.2, rfl⟩, toCentred_eq hφ b.2 rfl⟩
  have key := weak_on (toCentred_cont hφ) (fun n => (hm (R n)).mono_ac cond_absolutelyContinuous) (measurable_diskObs hγ' φ).aemeasurable
    (fun n => (a1 n).mono fun _ h => h.1) (a2.mono fun _ h => h.1)
    (fun Φ => (hlim Φ).comp hR) Ψ
  rw [integral_congr_ae (a2.mono fun h b => congrArg Ψ b.2)] at key
  refine key.congr' ?_
  filter_upwards [hR₀.eventually_ge_atTop 1] with n hn
  have e : (R n : ℝ) = R₀ n := (hRv n).trans (max_eq_right hn)
  have := integral_congr_ae ((a1 n).mono fun p b => congrArg Ψ b.2)
  rw [e] at this ⊢
  exact this

end MoT.S26TR12
