import MoT.S24BRBH
import MoT.S09CA

/-!
# 24.N14 (a), part I: independence of the radial path inside

`hp X` is the path `X(-τ)/√2`, `ps X` the path on `x ≥ 0`. For the radial Brownian motion `X` and the lateral field `Y` the path `hp X` is a Brownian motion
independent of `(ps X, Y)` (`hp_law`, `hp_ind`). `near_eq` is the formula for the field near the tag.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical unitInterval

namespace MoT.S24BRB

open MoT.Anc MoT.For MoT.S03F1 MoT.Sk24t MoT.S24N9A

variable {γ : ℝ}

/-! ## Independence -/

section Indep
variable {Ω Ω' A B C : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
  {P : Measure Ω} {M : Measure Ω'}

theorem indep_pull {T : Ω → Ω'} (hT : HasLawOn P T M) {f : Ω' → A} {g : Ω' → B} (hf : Measurable f) (hg : Measurable g) (h : IndepFun f g M) :
    IndepFun (fun ω => f (T ω)) (fun ω => g (T ω)) P := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
  intro s t hs ht
  have h1 := h s t hs ht
  rw [← hT.2, Measure.map_apply_of_aemeasurable hT.1 ((hf hs).inter (hg ht)), Measure.map_apply_of_aemeasurable hT.1 (hf hs),
    Measure.map_apply_of_aemeasurable hT.1 (hg ht)] at h1
  exact h1

theorem indep_three [IsProbabilityMeasure P] {X : Ω → A} {Y : Ω → B} {W : Ω → C} (mX : AEMeasurable X P) (mY : AEMeasurable Y P) (mW : AEMeasurable W P)
    (h1 : IndepFun X Y P) (h2 : IndepFun (fun ω => (X ω, Y ω)) W P) : IndepFun X (fun ω => (Y ω, W ω)) P := by
  have a1 := (indepFun_iff_map_prod_eq_prod_map_map mX mY).1 h1
  have a2 := (indepFun_iff_map_prod_eq_prod_map_map (mX.prodMk mY) mW).1 h2
  have a3 : IndepFun Y W P := h2.comp measurable_snd measurable_id
  have a4 := (indepFun_iff_map_prod_eq_prod_map_map mY mW).1 a3
  have := (Measure.isProbabilityMeasure_map_iff mX).2 (inferInstance : IsProbabilityMeasure P)
  have := (Measure.isProbabilityMeasure_map_iff mY).2 (inferInstance : IsProbabilityMeasure P)
  have := (Measure.isProbabilityMeasure_map_iff mW).2 (inferInstance : IsProbabilityMeasure P)
  refine (indepFun_iff_map_prod_eq_prod_map_map mX (mY.prodMk mW)).2 ?_
  rw [a4, ← Measure.prodAssoc_prod, ← a1, ← a2,
    AEMeasurable.map_map_of_aemeasurable MeasurableEquiv.prodAssoc.measurable.aemeasurable ((mX.prodMk mY).prodMk mW)]
  rfl

end Indep

/-! ## The two halves of the radial path -/

/-- The radial path inside, as a Brownian motion of rate one. -/
def hp (X : C(ℝ, ℝ)) : HalfPath := ⟨fun τ => (√2)⁻¹ * X (-(τ : ℝ)), by fun_prop⟩

/-- The radial path outside. -/
def ps (X : C(ℝ, ℝ)) : C(ℝ, ℝ) := ⟨fun x => X (max x 0), by fun_prop⟩

theorem measurable_hp : Measurable hp := ContinuousMap.measurable_iff_eval.2 fun τ => (ContinuousMap.measurable_eval (-(τ : ℝ))).const_mul _

theorem measurable_ps : Measurable ps := ContinuousMap.measurable_iff_eval.2 fun x => ContinuousMap.measurable_eval (max x 0)

/-- `w - w(0)`. -/
def dz (w : HalfPath) : HalfPath := ⟨fun τ => w τ - w 0, by fun_prop⟩

def up (w : HalfPath) : C(ℝ, ℝ) := ⟨fun x => √2 * (w x.toNNReal - w 0), by fun_prop⟩

theorem measurable_dz : Measurable dz := ContinuousMap.measurable_iff_eval.2 fun τ => (ContinuousMap.measurable_eval τ).sub (ContinuousMap.measurable_eval 0)

theorem measurable_up : Measurable up := ContinuousMap.measurable_iff_eval.2 fun x =>
  ((ContinuousMap.measurable_eval x.toNNReal).sub (ContinuousMap.measurable_eval 0)).const_mul _

theorem hp_rad (b : TwoSided) : hp (S03F3.radPath 2 b) = dz (b.2.1 0) := by
  ext τ
  show (√2)⁻¹ * (√2 * ((b.1 (-(τ : ℝ)).toNNReal - b.1 0) + (b.2.1 0 (-(-(τ : ℝ))).toNNReal - b.2.1 0 0))) = b.2.1 0 τ - b.2.1 0 0
  rw [Real.toNNReal_of_nonpos (by simp), neg_neg, Real.toNNReal_coe, inv_mul_cancel_left₀ (Real.sqrt_ne_zero'.2 two_pos)]
  ring

theorem ps_rad (b : TwoSided) : ps (S03F3.radPath 2 b) = up b.1 := by
  ext x
  show √2 * ((b.1 (max x 0).toNNReal - b.1 0) + (b.2.1 0 (-(max x 0)).toNNReal - b.2.1 0 0)) = √2 * (b.1 x.toNNReal - b.1 0)
  rw [Real.toNNReal_of_nonpos (show -(max x 0) ≤ 0 by simp), sub_self, add_zero]
  congr 3
  simp [Real.toNNReal]

theorem hp_law : (S03F3.radLaw 2).map hp = wiener := by
  have e : hp ∘ S03F3.radPath 2 = fun b => dz (b.2.1 0) := funext hp_rad
  unfold S03F3.radLaw
  rw [Measure.map_map measurable_hp (S03F3.measurable_radPath 2), e]
  have h1 : MeasurePreserving (fun b : TwoSided => b.2.1 0) twoSided wiener := measurePreserving_snd.comp S03F3.twoSided_pair
  rw [show (fun b : TwoSided => dz (b.2.1 0)) = dz ∘ fun b => b.2.1 0 from rfl, ← Measure.map_map measurable_dz h1.measurable, h1.map_eq]
  refine Eq.trans (Measure.map_congr ?_) Measure.map_id
  filter_upwards [S09C.ae_zero_wiener] with w hw
  ext τ
  show w τ - w 0 = w τ
  rw [hw, sub_zero]

theorem hp_ps : IndepFun ps hp (S03F3.radLaw 2) := by
  have mr := S03F3.measurable_radPath 2
  have h1 : IndepFun (fun b : TwoSided => b.1) (fun b => b.2.1 0) twoSided := by
    have p1 : MeasurePreserving (fun b : TwoSided => b.1) twoSided wiener :=
      (measurePreserving_fst (μ := wiener) (ν := wiener)).comp S03F3.twoSided_pair
    have p2 : MeasurePreserving (fun b : TwoSided => b.2.1 0) twoSided wiener := measurePreserving_snd.comp S03F3.twoSided_pair
    refine (indepFun_iff_map_prod_eq_prod_map_map p1.measurable.aemeasurable p2.measurable.aemeasurable).2 ?_
    rw [p1.map_eq, p2.map_eq]; exact S03F3.twoSided_pair.map_eq
  have h2 : IndepFun (fun b => ps (S03F3.radPath 2 b)) (fun b => hp (S03F3.radPath 2 b)) twoSided :=
    (h1.comp measurable_up measurable_dz).congr (Eventually.of_forall fun b => (ps_rad b).symm) (Eventually.of_forall fun b => (hp_rad b).symm)
  have := (S03F3.radLaw_spec zero_le_two).1
  refine (indepFun_iff_map_prod_eq_prod_map_map measurable_ps.aemeasurable measurable_hp.aemeasurable).2 ?_
  have h3 := (indepFun_iff_map_prod_eq_prod_map_map (measurable_ps.comp mr).aemeasurable (measurable_hp.comp mr).aemeasurable).1 h2
  unfold S03F3.radLaw
  rw [Measure.map_map (measurable_ps.prodMk measurable_hp) mr, Measure.map_map measurable_ps mr, Measure.map_map measurable_hp mr]
  exact h3

/-- **The path inside is independent of the path outside and of the lateral field.** -/
theorem hp_ind : IndepFun (fun q : C(ℝ, ℝ) × HField => hp q.1) (fun q => (ps q.1, q.2)) ((S03F3.radLaw 2).prod (gaussField hWin latH)) := by
  have p0 := (S03F3.radLaw_spec zero_le_two).1
  have p1 : IsProbabilityMeasure ((S03F3.radLaw 2).map hp) := (Measure.isProbabilityMeasure_map_iff measurable_hp.aemeasurable).2 inferInstance
  have p2 : IsProbabilityMeasure ((S03F3.radLaw 2).map ps) := (Measure.isProbabilityMeasure_map_iff measurable_ps.aemeasurable).2 inferInstance
  have h1 := (indepFun_iff_map_prod_eq_prod_map_map measurable_ps.aemeasurable measurable_hp.aemeasurable).1 hp_ps
  have h2 := S24N15A.add_aux (N := gaussField hWin latH) (MeasurePreserving.id _) measurable_ps measurable_hp h1
  have m1 : Measurable fun q : C(ℝ, ℝ) × HField => (ps q.1, id q.2) := (measurable_ps.comp measurable_fst).prodMk measurable_snd
  have m2 : Measurable fun q : C(ℝ, ℝ) × HField => hp q.1 := measurable_hp.comp measurable_fst
  refine IndepFun.symm ((indepFun_iff_map_prod_eq_prod_map_map m1.aemeasurable m2.aemeasurable).2 (h2.trans ?_))
  congr 1
  · exact (((MeasurePreserving.mk measurable_ps rfl).prod (MeasurePreserving.id (gaussField hWin latH))).map_eq).symm
  · rw [show (fun q : C(ℝ, ℝ) × HField => hp q.1) = hp ∘ Prod.fst from rfl, ← Measure.map_map measurable_hp measurable_fst, Measure.map_fst_prod,
      measure_univ, one_smul]

/-! ## The lateral field -/

/-- The field without its radial part. -/
def lat (R : HField → C(ℝ, ℝ)) (g : HField) : HField := g + regular hWin fun z => -(R g (Real.log ‖z‖))

theorem cont_path (X : C(ℝ, ℝ)) : ContinuousOn (fun z : ℂ => X (Real.log ‖z‖)) (points hWin) := (S03S2.log_cont X).mono fun _ hz => half_nz hz

theorem reg_neg (f : ℂ → ℝ) (hf : ContinuousOn f (points hWin)) : (regular hWin fun z => -f z) = -regular hWin f := by
  refine S03S2.fext fun φ => ?_
  have h1 : ContinuousOn (fun z => -f z) (points hWin) := hf.neg
  rw [S03S2.reg_apply (S03S2.loc_cont h1)]
  show _ = -(regular hWin f φ)
  rw [S03S2.reg_apply (S03S2.loc_cont hf), ← integral_neg]
  exact integral_congr_ae (Eventually.of_forall fun z => by simp only; ring)

theorem lat_eq (R : HField → C(ℝ, ℝ)) (g : HField) : lat R g = g - S03F3.radFld hWin (R g) := by
  unfold lat S03F3.radFld
  rw [reg_neg _ (cont_path _), sub_eq_add_neg]

theorem measurable_lat {R : HField → C(ℝ, ℝ)} (mR : Measurable R) : Measurable (lat R) :=
  S03S2.meas_add measurable_id (S03S2.meas_reg_cont (fun _ => (S03S2.meas_path mR _).neg) fun g => (cont_path (R g)).neg)

/-- The radial path and the lateral field of a free field. -/
theorem lat_law {R : HField → C(ℝ, ℝ)} (hR : IsR R) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} (H : IsGauss hWin kerS P h) :
    HasLawOn P (fun ω => (R (h ω), lat R (h ω))) ((S03F3.radLaw 2).prod (gaussField hWin latH)) := by
  simp only [lat_eq]; exact (hR.2 H).1

/-- Off the unit disk the field is a function of the path outside and of the lateral field. -/
theorem out_eq (R : HField → C(ℝ, ℝ)) (g : HField) :
    restrictField outW g = restrictField outW (lat R g + regular hWin fun z => ps (R g) (Real.log ‖z‖)) := by
  have e : g = lat R g + regular hWin fun z => R g (Real.log ‖z‖) := by
    unfold lat; rw [reg_neg _ (cont_path _), neg_add_cancel_right]
  have h1 : restrictField outW (regular hWin fun z => R g (Real.log ‖z‖)) = restrictField outW (regular hWin fun z => ps (R g) (Real.log ‖z‖)) := by
    rw [S03S2.rest_reg out_le (S03S2.loc_cont (cont_path _)), S03S2.rest_reg out_le (S03S2.loc_cont (cont_path _))]
    refine S03S2.reg_congr fun z hz => ?_
    show _ = R g (max (Real.log ‖z‖) 0)
    rw [max_eq_left (Real.log_nonneg (mem_out.1 hz).2.le)]
  rw [S03S2.rest_add out_le, ← h1, ← S03S2.rest_add out_le, ← e]

end MoT.S24BRB
