import MoT.S24N15AA
import MoT.S24N15AB
import MoT.S24N15BB
import MoT.S24N13A
import MoT.S06P9A
import MoT.S09B2BG

/-!
# 24.N15a, part C: one sample

* `Fine`: what almost every sample `G` of the free field satisfies (from 24.N14 (a)).
* `Fine.zoom`, `Fine.arg`, `Fine.lens`, `Fine.area`: the clauses `near`, `time`, `far` of `AtMax` for one sample, if the radial path about the tag is the path
  with the maximum `M`.
* `ae_fin`: area and length of the tagged bead are finite.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S24N15A

open MoT.Anc MoT.For MoT.Sk24t
open MoT.S04L4 (dil)
open MoT.S03S2 (reg_add loc_cont)

variable {γ : ℝ}

/-- The field of 24.N12 with the tag at `e`. -/
abbrev kk (γ : ℝ) (G : HField) (u : ℝ) : HField := tagFld γ (cDr γ) 1 G u

theorem kk_shift (G : HField) (u : ℝ) : kk γ G u = shift (kk γ G 0) u := by
  show shift (G + regular hWin (tagMean γ (cDr γ) 1)) u = shift (shift (G + regular hWin (tagMean γ (cDr γ) 1)) 0) u
  rw [S11T.shift_zero]

/-- The function `ε(z) = -b log|1 + z/e|`. -/
def eps (γ : ℝ) (z : ℂ) : ℝ := -(γ / 2 * Real.log ‖1 + (Real.exp (-1) : ℂ) * z‖)

theorem one_ne {z : ℂ} (hz : ‖z‖ < 1) : 1 + (Real.exp (-1) : ℂ) * z ≠ 0 := fun h => by
  have h1 : ‖(Real.exp (-1) : ℂ) * z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have h2 : Real.exp (-1) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by norm_num)
    nlinarith [norm_nonneg z, Real.exp_pos (-1)]
  rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one] at h1
  exact lt_irrefl _ h1

theorem cont_eps (γ : ℝ) : ContinuousOn (eps γ) (Metric.ball 0 1) := by
  unfold eps
  exact (continuousOn_const.mul (ContinuousOn.log (by fun_prop) fun z hz => norm_ne_zero_iff.2 (one_ne (by simpa using hz)))).neg

theorem eps_zero (γ : ℝ) : eps γ 0 = 0 := by simp [eps]

/-- What 24.N14 (a) gives for almost every sample. -/
structure Fine (γ : ℝ) (D : HField → ℝ) (B : HField → HalfPath) (Y : HField → Fld halfUnit) (G : HField) : Prop where
  inv : ∀ u : ℝ, B (kk γ G u) = B (kk γ G 0)
  near : nearFld γ (kk γ G 0) =
    radField γ (fun r => D (kk γ G 0) + √2 * B (kk γ G 0) (-r).toNNReal + dDr γ * r) (Y (kk γ G 0)) + regular halfUnit (eps γ)
  area : ∀ u : ℝ, qArea γ (kk γ G u) {z | 1 ≤ ‖z - (Real.exp 1 : ℝ)‖} = ENNReal.ofReal (Real.exp (γ * u)) * farPsi γ (restrictField farW G)

variable {D : HField → ℝ} {B : HField → HalfPath} {Y : HField → Fld halfUnit} {G : HField}

/-- `u = b⁻¹ log (W/x₀)`. -/
def uu (γ : ℝ) (x : ℝ≥0∞) (w : ℝ) : ℝ := 2 / γ * Real.log (w / x.toReal)

theorem halfUnit_ball {z : ℂ} (hz : z ∈ points halfUnit) : z ∈ Metric.ball (0 : ℂ) 1 ∧ 0 < z.im := by
  have h := S11ZA.mem_ballWin.1 hz
  exact ⟨by simpa using h.1, h.2⟩

/-- **The field in the chart of the maximum**, for any lateral field `Y₁` on `ℍ` which is that of the sample up to a continuous function `δ`. -/
theorem Fine.zoom (h : Fine γ D B Y G) {p : HalfPath} {M : ℝ} {b : TwoSided} (hp : GoodMax (dDr γ) p M b) (hB : B (kk γ G 0) = unlin (dDr γ) p)
    {Y₁ : HField} {δ : ℂ → ℝ} (hδ : ContinuousOn δ (points halfUnit)) (hY : Y (kk γ G 0) = restrictField halfUnit Y₁ + regular halfUnit δ) (u : ℝ) :
    zoomFld γ (maxTime (dDr γ) b M) (kk γ G u) =
      restrictField (ballWin hWin (Real.exp (maxTime (dDr γ) b M)))
        (beadOf γ (dDr γ) 2 ((b, dil hWin (-maxTime (dDr γ) b M) Y₁), D (kk γ G 0) + u + M)) +
      regular (ballWin hWin (Real.exp (maxTime (dDr γ) b M))) fun z => δ ((Real.exp (-maxTime (dDr γ) b M) : ℂ) * z) +
        eps γ ((Real.exp (-maxTime (dDr γ) b M) : ℂ) * z) := by
  set L := maxTime (dDr γ) b M with hLd
  set X : ℝ → ℝ := fun r => D (kk γ G 0) + √2 * B (kk γ G 0) (-r).toNNReal + dDr γ * r + u with hXd
  have cX0 : Continuous fun r => D (kk γ G 0) + √2 * B (kk γ G 0) (-r).toNNReal + dDr γ * r := by fun_prop
  have cX : Continuous X := cX0.add continuous_const
  have hU : halfUnit ≤ hWin := S11ZG.ballWin_le hWin 1
  have cE : ContinuousOn (fun z => δ z + eps γ z) (points halfUnit) := hδ.add ((cont_eps γ).mono fun z hz => (halfUnit_ball hz).1)
  have ce : ContinuousOn (eps γ) (points halfUnit) := (cont_eps γ).mono fun z hz => (halfUnit_ball hz).1
  have cR : ContinuousOn (fun z : ℂ => D (kk γ G 0) + √2 * B (kk γ G 0) (-Real.log ‖z‖).toNNReal + dDr γ * Real.log ‖z‖ - Q γ * Real.log ‖z‖)
      (points halfUnit) := (cX0.comp_continuousOn (cont_lg hU)).sub (continuousOn_const.mul (cont_lg hU))
  refine zoom_eq (X := X) (X' := fun x => D (kk γ G 0) + u + M + hat 2 (dDr γ) b x) cE cX (continuous_const.add hp.cont) ?_ fun x hx => ?_
  · have h1 : nearFld γ (kk γ G u) = nearFld γ (kk γ G 0) + regular halfUnit fun _ => u := by
      rw [kk_shift]
      unfold nearFld shift
      rw [S03S2.chg_add γ (conf_aff 1 _ one_pos) _ continuousOn_const, S03S2.rest_add hU, S03S2.rest_reg hU (loc_cont continuousOn_const)]
    rw [h1, h.near, hY]
    unfold radField
    have c0 : ContinuousOn (fun _ : ℂ => u) (points halfUnit) := continuousOn_const
    have cG : ContinuousOn (fun z => eps γ z + u) (points halfUnit) := ce.add c0
    have e1 := reg_add (loc_cont ce) (loc_cont c0)
    have e2 := reg_add (loc_cont cR) (loc_cont cG)
    have e3 := reg_add (loc_cont hδ) (loc_cont (cR.add cG))
    rw [add_assoc, add_assoc, add_assoc]
    refine congrArg (restrictField halfUnit Y₁ + ·) ?_
    refine (congrArg (regular halfUnit δ + ·) ((congrArg (_ + ·) e1.symm).trans e2.symm)).trans (e3.symm.trans ?_)
    refine S03S2.reg_congr fun z _ => ?_
    simp only [hXd, Pi.add_apply]; ring
  · have h1 : ((-(x - L)).toNNReal : ℝ) = L - x := by rw [Real.coe_toNNReal _ (by linarith)]; ring
    have h2 := hp.path (-(x - L)).toNNReal
    rw [← lin_unlin (dDr γ) p, ← hB, h1, sub_sub_cancel] at h2
    have h2 : √2 * B (kk γ G 0) (-(x - L)).toNNReal - dDr γ * (-(x - L)).toNNReal = M + hat 2 (dDr γ) b x := h2
    rw [h1] at h2
    show D (kk γ G 0) + √2 * B (kk γ G 0) (-(x - L)).toNNReal + dDr γ * (x - L) + u = D (kk γ G 0) + u + M + hat 2 (dDr γ) b x
    linarith

/-- The time of the maximum, read from the field. -/
def timeH (γ : ℝ) (B : HField → HalfPath) (k : HField) : ℝ := argF (lin (dDr γ) (B k))

theorem measurable_timeH (hB : Measurable B) : Measurable (timeH γ B) := measurable_argF.comp ((measurable_lin _).comp hB)

theorem Fine.arg (h : Fine γ D B Y G) {p : HalfPath} {M : ℝ} {b : TwoSided} (hp : GoodMax (dDr γ) p M b) (hB : B (kk γ G 0) = unlin (dDr γ) p) (u : ℝ) :
    timeH γ B (kk γ G u) = maxTime (dDr γ) b M := by
  unfold timeH
  rw [h.inv u, hB, lin_unlin, hp.arg]

/-- Lengths and the constant. -/
theorem lens (G : HField) (u : ℝ) : qLen γ (kk γ G u) nearTagᶜ = ENNReal.ofReal (Real.exp (γ / 2 * u)) * qLen γ (kk γ G 0) nearTagᶜ := by
  rw [kk_shift]
  unfold qLen
  rw [S11T.qLenOn_shift isOpen_compl_singleton, Measure.smul_apply, smul_eq_mul]

/-! ## The bead is finite -/

theorem ae_fin (hγ : Zip.Range γ) (h12 : AEMeasurable (modFld γ) (tagMod γ) ∧
      HasLawOn (Sk24.tagBead γ) (atTag γ 1) ((normalize (tagMod γ)).map (modFld γ)))
    (hpos : ∀ᵐ q ∂Sk24.tagBead γ, 0 < q.2) : ∀ᵐ p ∂normalize (tagMod γ), qArea γ (modFld γ p) univ < ⊤ := by
  have hγ' := S24N15B.range_mem hγ
  have hc : 0 < cDr γ := S24N13.cDr_pos hγ
  have hm : AEMeasurable (modFld γ) (normalize (tagMod γ)) := h12.1.mono_ac Measure.smul_absolutelyContinuous
  have hS : MeasurableSet {h : HField | qArea γ h univ < ⊤} := measurableSet_lt (S04C1.measurable_area γ) measurable_const
  have h1 : ∀ᵐ h ∂beadMeasure γ (cDr γ), qArea γ h univ < ⊤ ∧ AreaReadings γ h := by
    have hq : 0 < min 1 (2 / γ ^ 2) := lt_min one_pos (by have := hγ'.1; positivity)
    obtain ⟨q, hq0, hq1⟩ := exists_between hq
    have h2 := ((S03S2.fields hγ').2.2.2.2.2.2.1 _ hc).1
    filter_upwards [((S04C1.size_area hγ' (cDr γ)).ae hq0 (S04C1.area_fin hγ' hc ⟨hq0, hq1⟩)).1, S09B2B.ae_readings hγ' h2] with h a b
    exact ⟨a.2, b.2⟩
  have h2 : ∀ᵐ q ∂Sk24.tagBead γ, qArea γ (atTag γ 1 q) univ < ⊤ := by
    filter_upwards [S24N15B.ae_tagBead h1, hpos] with q a b
    have : qArea γ (atTag γ 1 q) univ = qArea γ q.1 univ := S06P9.area_dl a.2 (mul_pos b (Real.exp_pos _))
    rw [this]; exact a.1
  have h3 := (ae_map_iff h12.2.1 hS).2 h2
  rw [h12.2.2] at h3
  exact ae_of_ae_map hm h3

end MoT.S24N15A
