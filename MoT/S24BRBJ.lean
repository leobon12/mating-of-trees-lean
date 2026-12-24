import MoT.S24BRBI

/-!
# 24.N14 (a), the field near the tag

`S24BRB.n14a`. With the averages `ρ` of part F: `D k` is the average of the field about the tag, plus `γ/2`; `nrm k` is the field about the tag, pinned on the unit
semicircle; `B` is its radial path inside, `𝒴` its lateral part. The outer data are a function of `nrm k` on `{|z| > 1}` (part G), so of the radial path
outside and of the lateral field (part I); the stationary field `𝒴'` is the lateral part of the field drawn again (part H).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical unitInterval

namespace MoT.S24BRB

open MoT.Anc MoT.For MoT.S03F1 MoT.Sk24t MoT.S24N9A

variable {γ : ℝ}

/-- The field at the tag without the mean of the tagged field. -/
def pr (γ : ℝ) (k : HField) : HField := mv γ (k + regular hWin fun z => -tagMean γ (cDr γ) 1 z)

theorem measurable_pr (γ : ℝ) : Measurable (pr γ) := (measurable_mv γ).comp (S11P.meas_addF _)

theorem pr_tag (G : HField) (u : ℝ) : pr γ (tagFld γ (cDr γ) 1 G u) = shift (mv γ G) u := by
  unfold pr
  rw [← mv_shift]
  congr 1
  unfold tagFld
  rw [reg_neg _ (cont_tagMean γ _ 1)]
  unfold shift
  abel

/-- The Brownian motion near the tag. -/
def bOf (γ : ℝ) (ρ : ℕ → HTest) (R : HField → C(ℝ, ℝ)) (k : HField) : HalfPath := hp (R (pn ρ (pr γ k)))

/-- The lateral field near the tag. -/
def yOf (γ : ℝ) (ρ : ℕ → HTest) (R : HField → C(ℝ, ℝ)) (k : HField) : Fld halfUnit := restrictField halfUnit (lat R (pn ρ (pr γ k)))

/-- The average about the tag. -/
def dOf (γ : ℝ) (ρ : ℕ → HTest) (k : HField) : ℝ := av ρ (pr γ k) + γ / 2

theorem mean_near (hγ : γ ≠ 0) {z : ℂ} (hz : z ∈ points halfUnit) :
    tagMean γ (cDr γ) 1 (affChart 1 (Real.exp 1) z) = γ / 2 - γ * Real.log ‖z‖ - γ / 2 * Real.log ‖1 + (Real.exp (-1) : ℂ) * z‖ := by
  obtain ⟨h1, h2⟩ := S11ZA.mem_ballWin.1 hz
  have hE := Real.exp_pos 1
  have hne : (Real.exp 1 : ℂ) ≠ 0 := by exact_mod_cast hE.ne'
  have e1 : affChart 1 (Real.exp 1) z = (Real.exp 1 : ℝ) * (1 + (Real.exp (-1) : ℝ) * z) := by
    have : ((Real.exp 1 : ℝ) : ℂ) * (Real.exp (-1) : ℝ) = 1 := by rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
    unfold affChart
    rw [mul_add, ← mul_assoc, this, Complex.ofReal_one]; ring
  have e2 : affChart 1 (Real.exp 1) z - (Real.exp 1 : ℝ) = z := by simp [affChart]
  have hn : 1 + ((Real.exp (-1) : ℝ) : ℂ) * z ≠ 0 := by
    have := S24N15A.one_ne h1
    exact this
  have e3 : Real.log ‖affChart 1 (Real.exp 1) z‖ = 1 + Real.log ‖1 + ((Real.exp (-1) : ℝ) : ℂ) * z‖ := by
    rw [e1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hE.le, Real.log_mul hE.ne' (norm_ne_zero_iff.2 hn), Real.log_exp]
  have e4 : 0 < Real.log ‖affChart 1 (Real.exp 1) z‖ := by
    refine Real.log_pos ?_
    have h3 := norm_sub_norm_le ((Real.exp 1 : ℝ) : ℂ) (affChart 1 (Real.exp 1) z)
    rw [Complex.norm_real, Real.norm_of_nonneg hE.le, norm_sub_rev, e2] at h3
    linarith [e_big]
  unfold tagMean
  rw [e2, abs_of_pos e4, max_eq_left e4.le, max_eq_left zero_le_one, e3]
  have hQ : Q γ = 2 / γ + γ / 2 := rfl
  have hc : cDr γ = γ - 2 / γ := by unfold cDr wedgeDrift; field_simp; ring
  rw [hQ, hc]
  ring

theorem cont_npath (X : C(ℝ, ℝ)) : ContinuousOn (fun z : ℂ => -(X (Real.log ‖z‖))) (points hWin) := (cont_path X).neg

theorem lat_half (R : HField → C(ℝ, ℝ)) (g : HField) :
    restrictField halfUnit (lat R g) = restrictField halfUnit g + regular halfUnit fun z => -(R g (Real.log ‖z‖)) := by
  unfold lat
  rw [S03S2.rest_add half_le, S03S2.rest_reg half_le (S03S2.loc_cont (cont_npath (R g)))]

/-- **The field near the tag.** -/
theorem near_eq (hγ : γ ≠ 0) {ρ : ℕ → HTest} (R : HField → C(ℝ, ℝ)) (G : HField) : nearFld γ (tagFld γ (cDr γ) 1 G 0) =
    radField γ (fun r => dOf γ ρ (tagFld γ (cDr γ) 1 G 0) + √2 * bOf γ ρ R (tagFld γ (cDr γ) 1 G 0) (-r).toNNReal + dDr γ * r)
      (yOf γ ρ R (tagFld γ (cDr γ) 1 G 0)) + regular halfUnit fun z => -(γ / 2 * Real.log ‖1 + (Real.exp (-1) : ℂ) * z‖) := by
  unfold dOf bOf yOf
  rw [pr_tag, S11T.shift_zero]
  set A := av ρ (mv γ G)
  set g := pn ρ (mv γ G)
  have hg : mv γ G = shift g A := by show _ = shift (shift _ _) _; rw [shift_shift, neg_add_cancel, S11T.shift_zero]
  have cl : ContinuousOn (fun z : ℂ => Real.log ‖z‖) (points halfUnit) := S24N15A.cont_lg half_le
  have cX : ContinuousOn (fun z : ℂ => R g (Real.log ‖z‖)) (points halfUnit) := (cont_path (R g)).mono half_le
  have cA : ContinuousOn (fun _ : ℂ => A) (points halfUnit) := continuousOn_const
  have cm : ContinuousOn (fun z => tagMean γ (cDr γ) 1 (affChart 1 (Real.exp 1) z)) (points halfUnit) :=
    ((cont_tagMean γ _ 1).comp (conf1 _).diff.continuousOn (conf1 _).maps).mono half_le
  have ce : ContinuousOn (fun z : ℂ => -(γ / 2 * Real.log ‖1 + (Real.exp (-1) : ℂ) * z‖)) (points halfUnit) := (S24N15A.cont_eps γ).mono half_ball
  have cB : ContinuousOn (fun z : ℂ => √2 * hp (R g) (-Real.log ‖z‖).toNNReal) (points halfUnit) :=
    ((by fun_prop : Continuous fun x : ℝ => √2 * hp (R g) (-x).toNNReal)).comp_continuousOn cl
  have c1 : ContinuousOn (fun z : ℂ => A + γ / 2 + √2 * hp (R g) (-Real.log ‖z‖).toNNReal + dDr γ * Real.log ‖z‖ - Q γ * Real.log ‖z‖) (points halfUnit) :=
    ((continuousOn_const.add cB).add (cl.const_mul _)).sub (cl.const_mul _)
  have e1 : nearFld γ (tagFld γ (cDr γ) 1 G 0) =
      restrictField halfUnit g + regular halfUnit fun z => A + tagMean γ (cDr γ) 1 (affChart 1 (Real.exp 1) z) := by
    have h1 : chg γ hWin (affChart 1 (Real.exp 1)) (tagFld γ (cDr γ) 1 G 0) =
        shift g A + regular hWin fun z => tagMean γ (cDr γ) 1 (affChart 1 (Real.exp 1) z) := by
      unfold tagFld
      rw [S11T.shift_zero, S03S2.chg_add γ (conf1 _) G (cont_tagMean γ _ 1), ← hg]; rfl
    have l1 : LocallyIntegrableOn (fun z => tagMean γ (cDr γ) 1 (affChart 1 (Real.exp 1) z)) (points hWin) := S03S2.loc_cont ((cont_tagMean γ (cDr γ) 1).comp (conf1 _).diff.continuousOn (conf1 _).maps)
    unfold nearFld
    rw [h1, S03S2.rest_add half_le, rest_shift half_le, S03S2.rest_reg half_le l1]
    refine (add_assoc _ _ _).trans (congrArg _ ?_)
    exact (S03S2.reg_add (S03S2.loc_cont cA) (S03S2.loc_cont cm)).symm
  rw [e1]
  unfold radField
  rw [lat_half, add_assoc, add_assoc]
  refine congrArg _ ?_
  refine Eq.trans ?_ (S03S2.reg_add3 (S03S2.loc_cont ((cont_npath (R g)).mono half_le)) (S03S2.loc_cont c1) (S03S2.loc_cont ce))
  refine S03S2.reg_congr fun z hz => ?_
  have hl : Real.log ‖z‖ ≤ 0 := Real.log_nonpos (norm_nonneg _) (S11ZA.mem_ballWin.1 hz).1.le
  have e3 : √2 * hp (R g) (-Real.log ‖z‖).toNNReal = R g (Real.log ‖z‖) := by
    show √2 * ((√2)⁻¹ * R g (-(((-Real.log ‖z‖).toNNReal : ℝ≥0) : ℝ))) = _
    rw [mul_inv_cancel_left₀ (Real.sqrt_ne_zero'.2 two_pos), Real.coe_toNNReal _ (by linarith), neg_neg]
  have hQ : Q γ = 2 / γ + γ / 2 := rfl
  have hd : dDr γ = 2 / γ - γ / 2 := by unfold dDr wedgeDrift; field_simp
  simp only [e3, mean_near hγ hz]
  rw [hQ, hd]; ring

end MoT.S24BRB
