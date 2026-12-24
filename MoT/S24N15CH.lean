import MoT.S24N15CE
import MoT.S24N15CA
import MoT.S24N15CD

/-!
# 24.N15c, part H: the coordinates of the observations

`diag_prod`, `diag_pi`, `diag_of`, `diag_pole`: convergence to the diagonal by coordinates. `len_univ`: the perimeter. `tag_area`, `tag_len`, `tag_side`: the
coordinates of `tagObs` as integrals against the area and the length in the coordinate `e^H (ζ - e)`. `aem_level`: the bead as a function of sample and level.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical Uniformity

namespace MoT.S24N15C

open MoT.Anc MoT.For MoT.Sk24t MoT.S06O2

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω}

theorem diag_prod {E F : Type} [UniformSpace E] [UniformSpace F] {X Y : ℕ → Ω → E × F} (h1 : diag Q (fun n ω => (X n ω).1) (fun n ω => (Y n ω).1) ≤ 𝓤 E)
    (h2 : diag Q (fun n ω => (X n ω).2) (fun n ω => (Y n ω).2) ≤ 𝓤 F) : diag Q X Y ≤ 𝓤 (E × F) := by
  rw [uniformity_prod]
  exact le_inf (fun S ⟨U, hU, hs⟩ => (diag Q X Y).sets_of_superset (h1 hU) hs) fun S ⟨U, hU, hs⟩ => (diag Q X Y).sets_of_superset (h2 hU) hs

theorem diag_pi {X Y : ℕ → Ω → ℕ → ℝ} (h : ∀ i, diag Q (fun n ω => X n ω i) (fun n ω => Y n ω i) ≤ 𝓤 ℝ) : diag Q X Y ≤ 𝓤 (ℕ → ℝ) := by
  rw [Pi.uniformity]
  exact le_iInf fun i S ⟨U, hU, hs⟩ => (diag Q X Y).sets_of_superset (h i hU) hs

theorem diag_of {x y u v : ℕ → Ω → ℝ} (hm : ∀ᶠ n in atTop, AEMeasurable (x n) Q ∧ AEMeasurable (y n) Q)
    (he : ∀ᶠ n in atTop, ∀ᵐ ω ∂Q, y n ω = u n ω ∧ x n ω = v n ω)
    (H : (∀ᶠ n in atTop, AEMeasurable (fun ω => u n ω - v n ω) Q) → ∀ ε > 0, Tendsto (fun n => Q {ω | ε ≤ |u n ω - v n ω|}) atTop (𝓝 0)) :
    diag Q x y ≤ 𝓤 ℝ := by
  refine diag_real fun ε hε => (H ?_ ε hε).congr' ?_
  · filter_upwards [hm, he] with n h1 h2
    exact (h1.2.sub h1.1).congr (h2.mono fun ω h => by simp only [Pi.sub_apply, h.1, h.2])
  · filter_upwards [he] with n h2
    refine measure_congr (h2.mono fun ω h => propext ?_)
    show ε ≤ |u n ω - v n ω| ↔ ε ≤ |y n ω - x n ω|
    rw [h.1, h.2]

theorem diag_pole [UniformSpace Sph] (hu : (‹UniformSpace Sph›).toTopologicalSpace = (inferInstance : TopologicalSpace (OnePoint ℂ))) {L : ℕ → Ω → ℝ}
    (hL : ∀ K : ℝ, Tendsto (fun n => Q {ω | L n ω ≤ K}) atTop (𝓝 0)) :
    diag Q (fun _ _ => pole) (fun n ω => realPt (-(Real.exp (L n ω) * Real.exp 1))) ≤ 𝓤 Sph := by
  intro U hU
  have h1 : Tendsto (fun x : ℝ => pt ((-(Real.exp x * Real.exp 1) : ℝ) : ℂ)) atTop (@nhds Sph (inferInstance : TopologicalSpace (OnePoint ℂ)) pole) := by
    refine Lib.N1_1.tendsto_pole_of_norm ?_
    refine (Real.tendsto_exp_atTop.atTop_mul_const (Real.exp_pos 1)).congr fun x => ?_
    rw [Complex.norm_real, norm_neg, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [← hu] at h1
  obtain ⟨K, hK⟩ := eventually_atTop.1 (h1 (UniformSpace.ball_mem_nhds pole hU))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hL K) (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
  by_contra h
  exact hω (hK _ (not_le.1 h).le)

theorem ray_right : Side.ray .right = Ioi (0 : ℝ) := by
  ext x
  show 0 < Side.sign .right * x ↔ 0 < x
  simp [Side.sign]

theorem ray_left : Side.ray .left = Iio (0 : ℝ) := by
  ext x
  show 0 < Side.sign .left * x ↔ x < 0
  simp [Side.sign]

theorem len_univ (γ : ℝ) (h : HField) : bankTotal γ h .left + bankTotal γ h .right = qLen γ h univ := by
  have hd : Disjoint (Iio (0 : ℝ)) (Ioi 0) := Set.disjoint_left.2 fun x h1 h2 => lt_asymm (show x < 0 from h1) (show 0 < x from h2)
  rw [bankTotal_eq, bankTotal_eq, ray_left, ray_right, ← measure_union hd measurableSet_Ioi, Iio_union_Ioi]
  refine le_antisymm (measure_mono (subset_univ _)) ?_
  rw [← union_compl_self ({0}ᶜ : Set ℝ)]
  exact (measure_union_le _ _).trans (by rw [(qLen_props γ h).1, add_zero])

theorem int_push {E : Type} [MeasurableSpace E] {μ : Measure E} {χ : E → E} (hχ : Measurable χ) {f : E → ℝ} (hf : Measurable f) {r : ℝ} (hr : 0 < r) :
    ∫ x, f x ∂(ENNReal.ofReal r⁻¹ • μ.map χ) = r⁻¹ * ∫ x, f (χ x) ∂μ := by
  rw [integral_smul_measure, integral_map hχ.aemeasurable hf.aestronglyMeasurable, ENNReal.toReal_ofReal (inv_pos.2 hr).le, smul_eq_mul]

variable {H : HField → ℝ} {R : ℝ} {k : HField}

theorem tag_area (hR : 0 < R) (φ : ℕ → C(Sph, ℝ)) (i : ℕ) (hf : Measurable fun z : ℂ => φ i (pt z)) :
    (tagObs γ φ H R k).1 i = ∫ z, φ i (pt z) ∂(ENNReal.ofReal (R ^ (2 : ℝ))⁻¹ • (qArea γ k).map (toTag (H k))) := by
  rw [int_push (by unfold toTag affChart; fun_prop) hf (Real.rpow_pos_of_pos hR _), Real.rpow_two]
  simp only [toTag_eq]
  rfl

theorem tag_len (hR : 0 < R) (φ : ℕ → C(Sph, ℝ)) (i : ℕ) (hf : Measurable fun x : ℝ => φ i (realPt x)) :
    (tagObs γ φ H R k).2.1 i = ∫ x, φ i (realPt x) ∂(ENNReal.ofReal (R ^ (1 : ℝ))⁻¹ • (qLen γ k).map (toTagR (H k))) := by
  rw [int_push (cont_toTagR _).measurable hf (Real.rpow_pos_of_pos hR _), Real.rpow_one]
  rfl

/-- The indicator of the image of the bank of the tag. -/
def sideF (L : ℝ) : ℝ → ℝ := (Ioi (-(Real.exp L * Real.exp 1))).indicator 1

theorem measurable_sideF (L : ℝ) : Measurable (sideF L) := measurable_one.indicator measurableSet_Ioi

theorem sideF_le (L x : ℝ) : |sideF L x| ≤ 1 := by
  unfold sideF
  by_cases h : x ∈ Ioi (-(Real.exp L * Real.exp 1))
  · rw [indicator_of_mem h]; simp
  · rw [indicator_of_notMem h]; simp

theorem sideF_ball (L x : ℝ) (hx : x ∈ Metric.ball 0 (Real.exp L)) : sideF L x = 1 := by
  refine indicator_of_mem ?_ _
  have h1 := (abs_lt.1 (mem_ball_zero_iff.1 hx)).1
  have h2 : Real.exp L * 1 ≤ Real.exp L * Real.exp 1 := mul_le_mul_of_nonneg_left (Real.one_le_exp zero_le_one) (Real.exp_pos _).le
  show -(Real.exp L * Real.exp 1) < x
  linarith

theorem tag_side (hR : 0 < R) (φ : ℕ → C(Sph, ℝ)) :
    (tagObs γ φ H R k).2.2.1 = ∫ x, sideF (H k) x ∂(ENNReal.ofReal (R ^ (1 : ℝ))⁻¹ • (qLen γ k).map (toTagR (H k))) := by
  rw [int_push (cont_toTagR _).measurable (measurable_sideF _) (Real.rpow_pos_of_pos hR _), Real.rpow_one]
  have e : (fun x => sideF (H k) (toTagR (H k) x)) = (Ioi (0 : ℝ)).indicator 1 := by
    have h : toTagR (H k) ⁻¹' Ioi (-(Real.exp (H k) * Real.exp 1)) = Ioi 0 := by
      ext x
      show -(Real.exp (H k) * Real.exp 1) < Real.exp (H k) * (x - Real.exp 1) ↔ 0 < x
      rw [mul_sub, neg_lt_sub_iff_lt_add, lt_add_iff_pos_right]
      exact mul_pos_iff_of_pos_left (Real.exp_pos _)
    rw [← h]; rfl
  rw [e, integral_indicator_one measurableSet_Ioi, measureReal_def, ← ray_right, ← bankTotal_eq]
  rfl

theorem aem_level (γ d m : ℝ) (ρ : Measure ℝ) [SFinite ρ] :
    AEMeasurable (fun x : (TwoSided × HField) × ℝ => beadOf γ d 2 (x.1, x.2 + m)) ((fieldSample hWin latH).prod ρ) :=
  SRO3.aemeasurable_radField (X := fun p : (TwoSided × HField) × ℝ => fun x => p.2 + m + hat 2 d p.1.1 x) γ
    (((measurable_fst.snd).add_const m).add ((measurable_hat 2 d).comp (measurable_fst.fst.fst.prodMk measurable_snd))) measurable_fst.snd
    ((Measure.quasiMeasurePreserving_fst.ae (SRO3.ae_good_sample latH)).mono fun p h => S04C1.good_max zero_le_two d (p.2 + m) h)

end MoT.S24N15C
