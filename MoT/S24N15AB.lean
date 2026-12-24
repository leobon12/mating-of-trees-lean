import MoT.Sk24tDef
import MoT.S11PA
import MoT.S11ZA2D
import MoT.S35S4BB
import MoT.S12NB

/-!
# 24.N15a, part B: the field near the tag in the chart of the maximum; the area away from the tag

* `zoom_eq`: a radial path, a lateral field and a continuous function near the tag, read in the coordinate `e^L (ζ - e)`.
* `far_area`: the area off the half-disk is a Borel function of the field there (no area on the semicircle).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S24N15A

open MoT.Anc MoT.For MoT.Sk24t
open MoT.S04L4 (dil)
open MoT.S03S2 (rest_add rest_reg reg_add reg_congr loc_cont rest_chg chg_rest chg_add)

variable {γ : ℝ}

/-- `log|z|` on a window of the half-plane. -/
theorem cont_lg {W : Window} (hW : W ≤ hWin) : ContinuousOn (fun z : ℂ => Real.log ‖z‖) (points W) :=
  continuous_norm.continuousOn.log fun z hz => norm_ne_zero_iff.2 fun h => by
    have h1 : 0 < z.im := hW hz
    rw [h] at h1; exact lt_irrefl _ h1

theorem conf_aff (a b : ℝ) (ha : 0 < a) : Conf (affChart a b) hWin hWin := (S35S4B.confOnto_aff b ha).conf

theorem zoom_near (L : ℝ) (k : HField) :
    zoomFld γ L k = chg γ (ballWin hWin (Real.exp L)) (mulChart (Real.exp (-L))) (nearFld γ k) := by
  have hL := Real.exp_pos (-L)
  have hc : Conf (mulChart (Real.exp (-L))) (ballWin hWin (Real.exp L)) halfUnit :=
    S11ZA.conf_near hL (by rw [← Real.exp_add]; simp)
  have e : affChart 1 (Real.exp 1) ∘ mulChart (Real.exp (-L)) = affChart (Real.exp (-L)) (Real.exp 1) := by
    funext z
    show ((1 : ℝ) : ℂ) * (((Real.exp (-L) : ℝ) : ℂ) * z) + _ = _
    simp [affChart]
  unfold zoomFld nearFld
  rw [chg_rest γ hc (S11ZG.ballWin_le hWin 1), ← e, ← chg_comp γ (conf_aff 1 _ one_pos) (conf_mul_half hL),
    rest_chg γ (conf_mul_half hL) (S11ZG.ballWin_le hWin _)]

/-- **The chart of the maximum.** -/
theorem zoom_eq {k Y : HField} {E : ℂ → ℝ} {X X' : ℝ → ℝ} (hE : ContinuousOn E (points halfUnit)) (hX : Continuous X) (hX' : Continuous X')
    (hk : nearFld γ k = restrictField halfUnit Y + regular halfUnit fun z => X (Real.log ‖z‖) - Q γ * Real.log ‖z‖ + E z) {L : ℝ}
    (hL : ∀ x < L, X (x - L) = X' x) :
    zoomFld γ L k = restrictField (ballWin hWin (Real.exp L)) (radField γ X' (dil hWin (-L) Y)) +
      regular (ballWin hWin (Real.exp L)) fun z => E ((Real.exp (-L) : ℂ) * z) := by
  have h0 := Real.exp_pos (-L)
  have hc : Conf (mulChart (Real.exp (-L))) (ballWin hWin (Real.exp L)) halfUnit :=
    S11ZA.conf_near h0 (by rw [← Real.exp_add]; simp)
  have hB : ballWin hWin (Real.exp L) ≤ hWin := S11ZG.ballWin_le hWin _
  have hU : halfUnit ≤ hWin := S11ZG.ballWin_le hWin 1
  have c1 : ContinuousOn (fun z : ℂ => X (Real.log ‖z‖) - Q γ * Real.log ‖z‖ + E z) (points halfUnit) :=
    ((hX.comp_continuousOn (cont_lg hU)).sub (continuousOn_const.mul (cont_lg hU))).add hE
  have c2 : ContinuousOn (fun z : ℂ => X' (Real.log ‖z‖) - Q γ * Real.log ‖z‖) (points hWin) :=
    (hX'.comp_continuousOn (cont_lg le_rfl)).sub (continuousOn_const.mul (cont_lg le_rfl))
  have c3 : ContinuousOn (fun z : ℂ => E ((Real.exp (-L) : ℂ) * z)) (points (ballWin hWin (Real.exp L))) := by
    refine hE.comp (by fun_prop) fun z hz => ?_
    have := hc.maps hz
    simpa [mulChart] using this
  have hcomp : ContinuousOn (fun z : ℂ => X (Real.log ‖mulChart (Real.exp (-L)) z‖) - Q γ * Real.log ‖mulChart (Real.exp (-L)) z‖ +
      E (mulChart (Real.exp (-L)) z)) (points (ballWin hWin (Real.exp L))) := c1.comp hc.diff.continuousOn hc.maps
  rw [zoom_near, hk, chg_add γ hc _ c1, chg_rest γ hc hU, ← rest_chg γ (conf_mul_half h0) hB, S11ZA2.chg_dil]
  unfold radField shift
  rw [rest_add hB, rest_add hB, rest_reg hB (loc_cont continuousOn_const), rest_reg hB (loc_cont c2), add_assoc, add_assoc,
    ← reg_add (f := fun _ => Q γ * -L) (loc_cont continuousOn_const) (loc_cont hcomp), ← reg_add (loc_cont (c2.mono hB)) (loc_cont c3)]
  congr 1
  refine reg_congr fun z hz => ?_
  have hz' := S11ZA.mem_ballWin.1 hz
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 fun h => by
    have h1 : 0 < z.im := hz'.2
    rw [h] at h1; exact lt_irrefl _ h1
  have el : Real.log ‖mulChart (Real.exp (-L)) z‖ = Real.log ‖z‖ - L := by
    show Real.log ‖((Real.exp (-L) : ℝ) : ℂ) * z‖ = _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0.le, Real.log_mul h0.ne' hz0.ne', Real.log_exp]; ring
  have hlt : Real.log ‖z‖ < L := (Real.log_lt_iff_lt_exp hz0).2 hz'.1
  have em : mulChart (Real.exp (-L)) z = (Real.exp (-L) : ℂ) * z := by simp [mulChart]
  rw [em] at el
  simp only [em, el, hL _ hlt]
  ring

/-! ## Away from the tag -/

/-- The part of `ℍ` off the closed half-disk. -/
abbrev farW : Window := win (points hWin \ Metric.closedBall (Real.exp 1 : ℂ) 1)

theorem mem_far {z : ℂ} : z ∈ points farW ↔ z ∈ points hWin ∧ 1 < ‖z - (Real.exp 1 : ℝ)‖ := by
  have e : points farW = points hWin \ Metric.closedBall (Real.exp 1 : ℂ) 1 := (hWin.isOpen.sdiff Metric.isClosed_closedBall).interior_eq
  rw [e, Set.mem_sdiff, Metric.mem_closedBall, dist_eq_norm, not_le]

theorem far_le : farW ≤ hWin := fun _ hz => (mem_far.1 hz).1

theorem cont_mean (γ a v : ℝ) : ContinuousOn (tagMean γ a v) (points hWin) := by
  have h1 := cont_lg (W := hWin) le_rfl
  have h2 : ContinuousOn (fun z : ℂ => Real.log ‖z - (Real.exp v : ℝ)‖) (points hWin) :=
    ContinuousOn.log (by fun_prop) fun z hz => norm_ne_zero_iff.2 fun h => by
      have h3 : 0 < z.im := hz
      rw [sub_eq_zero.1 h, Complex.ofReal_im] at h3; exact lt_irrefl _ h3
  unfold tagMean
  exact ((((continuousOn_const.mul h1.abs).neg.sub (continuousOn_const.mul h1)).sub (continuousOn_const.mul h2)).add
    (continuousOn_const.mul (h1.sup continuousOn_const))).add continuousOn_const

/-- The area off the half-disk, from the field there. -/
def farPsi (γ : ℝ) (g : Fld farW) : ℝ≥0∞ := qArea γ (g + regular farW (tagMean γ (cDr γ) 1)) univ

theorem tag_class (γ a v : ℝ) : LocGFF hWin (freeH.map fun G => G + regular hWin (tagMean γ a v)) := by
  have hP : IsProbabilityMeasure freeH := by unfold freeH; infer_instance
  refine S03S2.locGFF_add' (P := freeH) (h := fun G : HField => G) (u := fun _ => tagMean γ a v) measurable_id.aemeasurable
    (fun _ => measurable_const) (fun _ => cont_mean γ a v) ?_
  rw [show (fun G : HField => G) = id from rfl, Measure.map_id]
  exact S03S2.loc_pinned .half S03F1.semi_isPin

theorem far_area (hγ : γ ∈ Ioo 0 2) : ∀ᵐ G ∂freeH, ∀ u : ℝ,
    qArea γ (tagFld γ (cDr γ) 1 G u) {z | 1 ≤ ‖z - (Real.exp 1 : ℝ)‖} = ENNReal.ofReal (Real.exp (γ * u)) * farPsi γ (restrictField farW G) := by
  have hm : Measurable fun G : HField => G + regular hWin (tagMean γ (cDr γ) 1) := S11P.meas_addF _
  have h0 : volume (Metric.sphere ((Real.exp 1 : ℝ) : ℂ) 1) = 0 := Measure.addHaar_sphere _ _ _
  filter_upwards [ae_of_ae_map hm.aemeasurable (S03A2.area_class hγ _ _ (tag_class γ (cDr γ) 1)),
    ae_of_ae_map hm.aemeasurable (S12N.area_null hγ (tag_class γ (cDr γ) 1) h0)] with G h1 h2 u
  have H : S03A2.AreaGood γ (G + regular hWin (tagMean γ (cDr γ) 1)) := h1.self
  show qArea γ (shift _ u) _ = _
  unfold shift
  rw [(S03A2.area_weyl H (u := fun _ => u) continuousOn_const).2, withDensity_const, Measure.smul_apply, smul_eq_mul]
  congr 1
  have h3 := (S03A2.area_loc far_le H).2
  rw [rest_add far_le, rest_reg far_le (loc_cont (cont_mean γ _ _))] at h3
  unfold farPsi
  rw [h3, Measure.restrict_apply_univ]
  refine le_antisymm ?_ (measure_mono fun z hz => (mem_far.1 hz).2.le)
  refine (measure_mono (t := points farW ∪ (Metric.sphere ((Real.exp 1 : ℝ) : ℂ) 1 ∪ (points hWin)ᶜ)) fun z hz => ?_).trans
    ((measure_union_le _ _).trans (by rw [measure_union_null h2 H.lim.1, add_zero]))
  by_cases hh : z ∈ points hWin
  · rcases eq_or_lt_of_le (show 1 ≤ ‖z - (Real.exp 1 : ℝ)‖ from hz) with h | h
    · exact Or.inr (Or.inl (by rw [mem_sphere_iff_norm]; exact h.symm))
    · exact Or.inl (mem_far.2 ⟨hh, h⟩)
  · exact Or.inr (Or.inr hh)

end MoT.S24N15A
