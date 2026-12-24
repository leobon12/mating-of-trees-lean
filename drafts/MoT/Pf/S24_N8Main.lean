import MoT.Pf.S24_N8Aux
import MoT.Pf.S24_N8Rad
import MoT.Anc_3_text
import MoT.SrfOpen

/-! # 24.N8, the marked bead and the field with the inserted singularity -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S24_N8

open MoT.Pf.S24_N7

/-- The lateral field. -/
abbrev muY : Measure HField := gaussField hWin latH

/-- The smooth part of the lateral kernel, over the edge kernel. -/
def g1 (z w : ℂ) : ℝ := 2 * Real.log (max ‖z‖ ‖w‖)

theorem edge_g1 : edgeKer g1 = latH := by
  funext z w
  unfold edgeKer g1 latH S03F1.kerH
  ring

theorem gauss_latH : IsGaussField hWin (edgeKer g1) muY := by
  rw [edge_g1]
  exact gaussField_spec exists_latH

theorem cont2_g1 : Cont2 g1 (points hWin ∪ onLine {0}ᶜ) := by
  refine continuousOn_const.mul (ContinuousOn.log ?_ fun p hp => ?_)
  · exact (continuous_fst.norm.max continuous_snd.norm).continuousOn
  · exact (lt_of_lt_of_le (norm_pos_iff.2 (onLine_ne hp.1)) (le_max_left _ _)).ne'

theorem g1_symm (z w : ℂ) : g1 z w = g1 w z := by
  unfold g1
  rw [max_comm]

/-! ## The dilations keep the lateral law -/

theorem meas_cmp {t : ℝ} (ht : 0 < t) : Measurable (cmp t) := by
  refine LQGMetric.measurable_distOn_iff.2 fun φ => ?_
  have e : (fun h : HField => cmp t h φ) = fun h => h (dil t φ) := funext fun h => cmp_apply ht h φ
  rw [e]
  exact LQGMetric.measurable_distOn_apply _

theorem lint_cmp (γ : ℝ) (hγ : γ ∈ Ioo 0 2) {t : ℝ} (ht : 0 < t) {Φ : HField → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ Y, Φ (cmp t Y) ∂muY = ∫⁻ Y, Φ Y ∂muY := by
  have := hγ
  have h : muY.map (cmp t) = muY := ((anc_3_text_symm).1 t ht).2
  conv_rhs => rw [← h]
  rw [lintegral_map hΦ (meas_cmp ht)]

theorem meas_add_const (c : HField) : Measurable fun h : HField => h + c := by
  refine LQGMetric.measurable_distOn_iff.2 fun φ => ?_
  exact (LQGMetric.measurable_distOn_apply φ).add_const (c φ)

/-! ## The length integrals -/

/-- The integral of the field seen from the boundary points against the length on the positive ray. -/
def lenF (γ : ℝ) (F : HField → ℝ≥0∞) (h : HField) : ℝ≥0∞ := ∫⁻ t in Ioi (0 : ℝ), F (seen γ t h) ∂qLen γ h

/-- The same on the window `[1, e)`. -/
def winF (γ : ℝ) (F : HField → ℝ≥0∞) (h : HField) : ℝ≥0∞ :=
  ∫⁻ t in Ico (1 : ℝ) (Real.exp 1), F (seen γ t h) ∂qLen γ h

/-- `F` of the field seen from `t`, made Borel in `(h, t)`. -/
def Fm (γ : ℝ) (F : HField → ℝ≥0∞) (p : HField × ℝ) : ℝ≥0∞ := F (seen γ (Real.exp (Real.log p.2)) p.1)

theorem meas_seenLog (γ : ℝ) : Measurable fun p : HField × ℝ => seen γ (Real.exp (Real.log p.2)) p.1 := by
  have m0 : Measurable fun p : HField × ℝ => (Real.log p.2, p.1) :=
    (Real.measurable_log.comp measurable_snd).prodMk measurable_fst
  exact (measurable_seen_exp γ).comp (f := fun p : HField × ℝ => (Real.log p.2, p.1)) m0

theorem meas_Fm (γ : ℝ) {F : HField → ℝ≥0∞} (hF : Measurable F) : Measurable (Fm γ F) :=
  Measurable.comp (g := F) (f := fun p : HField × ℝ => seen γ (Real.exp (Real.log p.2)) p.1) hF (meas_seenLog γ)

theorem Fm_eq (γ : ℝ) (F : HField → ℝ≥0∞) (h : HField) {t : ℝ} (ht : 0 < t) : Fm γ F (h, t) = F (seen γ t h) := by
  unfold Fm
  rw [Real.exp_log ht]

theorem win_sub : Ico (1 : ℝ) (Real.exp 1) ⊆ Ioi 0 := fun _ ht => lt_of_lt_of_le one_pos ht.1

theorem lenF_eq (γ : ℝ) (F : HField → ℝ≥0∞) (h : HField) : lenF γ F h = ∫⁻ t in Ioi (0 : ℝ), Fm γ F (h, t) ∂qLen γ h :=
  setLIntegral_congr_fun measurableSet_Ioi fun _ ht => (Fm_eq γ F h ht).symm

theorem winF_eq (γ : ℝ) (F : HField → ℝ≥0∞) (h : HField) :
    winF γ F h = ∫⁻ t in Ico (1 : ℝ) (Real.exp 1), Fm γ F (h, t) ∂qLen γ h :=
  setLIntegral_congr_fun measurableSet_Ico fun _ ht => (Fm_eq γ F h (win_sub ht)).symm

theorem meas_lenF {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {F : HField → ℝ≥0∞} (hF : Measurable F) : Measurable (lenF γ F) := by
  have : lenF γ F = fun h => ∫⁻ t in Ioi (0 : ℝ), Fm γ F (h, t) ∂qLen γ h := funext (lenF_eq γ F)
  rw [this]
  exact measurable_lenInt hγ (meas_Fm γ hF)

theorem meas_winF {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {F : HField → ℝ≥0∞} (hF : Measurable F) : Measurable (winF γ F) := by
  have : winF γ F = fun h => ∫⁻ t in Ioi (0 : ℝ),
      (Ico (1 : ℝ) (Real.exp 1)).indicator (fun t => Fm γ F (h, t)) t ∂qLen γ h := by
    funext h
    rw [winF_eq, lintegral_indicator measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico,
      inter_eq_self_of_subset_left win_sub]
  rw [this]
  refine measurable_lenInt hγ (G := fun p => (Ico (1 : ℝ) (Real.exp 1)).indicator (fun t => Fm γ F (p.1, t)) p.2) ?_
  exact Measurable.indicator (f := Fm γ F) (s := Prod.snd ⁻¹' Ico (1 : ℝ) (Real.exp 1)) (meas_Fm γ hF)
    (measurable_snd measurableSet_Ico)

/-- The average over the scales of the window integral is the integral on the ray. -/
theorem average {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {F : HField → ℝ≥0∞} (hF : Measurable F) {h : HField}
    (hq : ∀ t : ℝ, 0 < t → qLen γ (seen γ t h) = (qLen γ h).map fun x => x / t) :
    ∫⁻ r, winF γ F (seen γ (Real.exp r) h) = lenF γ F h := by
  have hsf : SFinite (qLen γ h) := by
    change SFinite (lenKer hγ h)
    infer_instance
  have mF : Measurable fun t => Fm γ F (h, t) := (meas_Fm γ hF).comp measurable_prodMk_left
  set D : ℝ × ℝ → ℝ≥0∞ := fun p =>
    (Ioc (Real.log p.2 - 1) (Real.log p.2)).indicator (fun _ => Fm γ F (h, p.2)) p.1 with hD
  have mD : Measurable D := by
    have : D = {p : ℝ × ℝ | Real.log p.2 - 1 < p.1 ∧ p.1 ≤ Real.log p.2}.indicator fun p => Fm γ F (h, p.2) := by
      funext p
      simp only [hD, indicator_apply, mem_Ioc, mem_ofPred_eq]
    rw [this]
    refine (mF.comp measurable_snd).indicator (MeasurableSet.inter ?_ ?_)
    · exact measurableSet_lt ((Real.measurable_log.comp measurable_snd).sub_const 1) measurable_fst
    · exact measurableSet_le measurable_fst (Real.measurable_log.comp measurable_snd)
  have step : ∀ r : ℝ, winF γ F (seen γ (Real.exp r) h) = ∫⁻ x in Ioi (0 : ℝ), D (r, x) ∂qLen γ h := by
    intro r
    have hr := Real.exp_pos r
    have mG : Measurable fun t => Fm γ F (seen γ (Real.exp r) h, t) := (meas_Fm γ hF).comp measurable_prodMk_left
    have hpre : (fun x => x / Real.exp r) ⁻¹' Ico (1 : ℝ) (Real.exp 1) = Ico (Real.exp r) (Real.exp (r + 1)) := by
      ext x
      simp only [mem_preimage, mem_Ico]
      rw [le_div_iff₀ hr, div_lt_iff₀ hr, one_mul, ← Real.exp_add, add_comm 1 r]
    have hsub : Ico (Real.exp r) (Real.exp (r + 1)) ⊆ Ioi 0 := fun x hx => lt_of_lt_of_le hr hx.1
    rw [winF_eq, hq _ hr, setLIntegral_map measurableSet_Ico mG (show Measurable fun x : ℝ => x / Real.exp r from measurable_id'.div_const _), hpre]
    have e1 : ∫⁻ x in Ico (Real.exp r) (Real.exp (r + 1)), Fm γ F (seen γ (Real.exp r) h, x / Real.exp r) ∂qLen γ h
        = ∫⁻ x in Ico (Real.exp r) (Real.exp (r + 1)), Fm γ F (h, x) ∂qLen γ h := by
      refine setLIntegral_congr_fun measurableSet_Ico fun x hx => ?_
      have hx0 : 0 < x := hsub hx
      have hq0 : 0 < x / Real.exp r := div_pos hx0 hr
      rw [Fm_eq γ F _ hq0, Fm_eq γ F _ hx0, seen_seen γ hq0 hr, div_mul_cancel₀ x hr.ne']
    rw [e1]
    have e2 : ∫⁻ x in Ioi (0 : ℝ), D (r, x) ∂qLen γ h =
        ∫⁻ x in Ioi (0 : ℝ), (Ico (Real.exp r) (Real.exp (r + 1))).indicator (fun x => Fm γ F (h, x)) x ∂qLen γ h := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      have hx0 : 0 < x := hx
      have : r ∈ Ioc (Real.log x - 1) (Real.log x) ↔ x ∈ Ico (Real.exp r) (Real.exp (r + 1)) := by
        rw [mem_Ioc, mem_Ico, ← Real.le_log_iff_exp_le hx0, ← Real.log_lt_iff_lt_exp hx0, sub_lt_iff_lt_add, and_comm]
      simp only [hD, indicator_apply, this]
    rw [e2, lintegral_indicator measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico,
      inter_eq_self_of_subset_left hsub]
  rw [lintegral_congr step, lintegral_lintegral_swap (f := fun r x => D (r, x)) mD.aemeasurable, lenF_eq]
  refine lintegral_congr fun x => ?_
  change ∫⁻ r, (Ioc (Real.log x - 1) (Real.log x)).indicator (fun _ => Fm γ F (h, x)) r = _
  rw [lintegral_indicator_const measurableSet_Ioc, Real.volume_Ioc, sub_sub_cancel, ENNReal.ofReal_one, mul_one]

/-! ## The radial part and the lateral part -/

theorem cont_radial (γ : ℝ) (X : C(ℝ, ℝ)) :
    ContinuousOn (fun z : ℂ => X (Real.log ‖z‖) - MoT.Q γ * Real.log ‖z‖) (points hWin ∪ onLine {0}ᶜ) := by
  have hl : ContinuousOn (fun z : ℂ => Real.log ‖z‖) (points hWin ∪ onLine {0}ᶜ) :=
    continuous_norm.continuousOn.log fun z hz => (norm_pos_iff.2 (onLine_ne hz)).ne'
  exact (X.continuous.comp_continuousOn hl).fun_sub (continuousOn_const.fun_mul hl)

theorem lateral_rule {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : ∀ᵐ Y ∂muY, EdgeRule γ hWin {0}ᶜ Y :=
  (anc_3_1 hγ).2.1 hWin {0}ᶜ muY (flat_half isOpen_compl_singleton)
    ((anc_3_text_fields hγ).2.2.2.1.2)

/-- The mean of the window integral over the lateral part. -/
def HW (γ : ℝ) (F : HField → ℝ≥0∞) (X : C(ℝ, ℝ)) : ℝ≥0∞ := ∫⁻ Y, winF γ F (radField γ X Y) ∂muY

theorem meas_HW {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {F : HField → ℝ≥0∞} (hF : Measurable F) : Measurable (HW γ F) := by
  have : Measurable fun p : C(ℝ, ℝ) × HField => winF γ F (radField γ p.1 p.2) :=
    (meas_winF hγ hF).comp (measurable_radField γ)
  exact this.lintegral_prod_right'

theorem meas_shiftC2 : Measurable fun p : C(ℝ, ℝ) × ℝ => shiftC p.2 p.1 := by
  rw [ContinuousMap.measurable_iff_eval]
  intro x
  exact continuous_eval.measurable.comp (measurable_fst.prodMk (measurable_const.add measurable_snd))

/-- The mean over the lateral part of the integral on the ray is the integral of `HW` over the shifts. -/
theorem ray_shift {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {F : HField → ℝ≥0∞} (hF : Measurable F) (X : C(ℝ, ℝ)) :
    ∫⁻ Y, lenF γ F (radField γ X Y) ∂muY = ∫⁻ r, HW γ F (shiftC r X) := by
  have step1 : ∀ᵐ Y ∂muY, lenF γ F (radField γ X Y) =
      ∫⁻ r, winF γ F (radField γ (shiftC r X) (cmp (Real.exp r) Y)) := by
    filter_upwards [lateral_rule hγ] with Y hY
    have hq : ∀ t : ℝ, 0 < t → qLen γ (seen γ t (radField γ X Y)) = (qLen γ (radField γ X Y)).map fun x => x / t :=
      fun t ht => qLen_seen hY (cont_radial γ X) ht
    rw [← average hγ hF hq]
    refine lintegral_congr fun r => ?_
    rw [seen_radField γ r X.continuous]
    rfl
  have mj : Measurable fun p : HField × ℝ =>
      winF γ F (radField γ (shiftC p.2 X) (cmp (Real.exp p.2) p.1)) := by
    have e : (fun p : HField × ℝ => winF γ F (radField γ (shiftC p.2 X) (cmp (Real.exp p.2) p.1))) =
        fun p => winF γ F (seen γ (Real.exp p.2) (radField γ X p.1)) := by
      funext p
      rw [seen_radField γ p.2 X.continuous]
      rfl
    rw [e]
    have m1 : Measurable fun p : HField × ℝ => radField γ X p.1 :=
      (measurable_radField γ).comp ((measurable_const (a := X)).prodMk measurable_fst)
    have m2 : Measurable fun p : HField × ℝ => seen γ (Real.exp p.2) (radField γ X p.1) :=
      (measurable_seen_exp γ).comp (f := fun p : HField × ℝ => (p.2, radField γ X p.1)) (measurable_snd.prodMk m1)
    exact Measurable.comp (g := winF γ F) (f := fun p : HField × ℝ => seen γ (Real.exp p.2) (radField γ X p.1))
      (meas_winF hγ hF) m2
  rw [lintegral_congr_ae step1, lintegral_lintegral_swap mj.aemeasurable]
  refine lintegral_congr fun r => ?_
  have m2 : Measurable fun Y : HField => winF γ F (radField γ (shiftC r X) Y) :=
    (meas_winF hγ hF).comp ((measurable_radField γ).comp measurable_prodMk_left)
  exact lint_cmp γ hγ (Real.exp_pos r) m2

/-! ## The radial part of a bead -/

/-- All lateral motions start at zero. -/
def Zer (b : TwoSided) : Prop := (∀ i, b.2.1 i 0 = 0) ∧ ∀ i, b.2.2 i 0 = 0

theorem meas_Zer : MeasurableSet {q : TwoSided × ℝ | Zer q.1} := by
  have m : ∀ f : TwoSided → HalfPath, Measurable f → MeasurableSet {q : TwoSided × ℝ | f q.1 0 = 0} := fun f hf =>
    measurableSet_eq_fun ((meas_eval 0).comp (hf.comp measurable_fst)) measurable_const
  have e : {q : TwoSided × ℝ | Zer q.1} =
      (⋂ i, {q | q.1.2.1 i 0 = 0}) ∩ ⋂ i, {q | q.1.2.2 i 0 = 0} := by
    ext q
    simp [Zer]
  rw [e]
  exact (MeasurableSet.iInter fun i => m _ ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))).inter
    (MeasurableSet.iInter fun i => m _ ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)))

theorem zer_ae : ∀ᵐ b ∂twoSided, Zer b := by
  have h3 : ∀ᵐ b ∂(Measure.pi fun _ : Fin 3 => wiener), ∀ i, b i 0 = 0 :=
    ae_all_iff.2 fun i => (measurePreserving_eval (fun _ : Fin 3 => wiener) i).quasiMeasurePreserving.ae zero_ae
  unfold twoSided Zer
  refine Measure.quasiMeasurePreserving_snd.ae (p := fun c : (Fin 3 → HalfPath) × (Fin 3 → HalfPath) =>
    (∀ i, c.1 i 0 = 0) ∧ ∀ i, c.2 i 0 = 0) ?_
  have a : ∀ᵐ c ∂((Measure.pi fun _ : Fin 3 => wiener).prod (Measure.pi fun _ : Fin 3 => wiener)), ∀ i, c.1 i 0 = 0 :=
    Measure.quasiMeasurePreserving_fst.ae h3
  have b : ∀ᵐ c ∂((Measure.pi fun _ : Fin 3 => wiener).prod (Measure.pi fun _ : Fin 3 => wiener)), ∀ i, c.2 i 0 = 0 :=
    Measure.quasiMeasurePreserving_snd.ae h3
  filter_upwards [a, b] with c x y using ⟨x, y⟩

theorem cont_hat (a : ℝ) {b : TwoSided} (hb : Zer b) : Continuous (hat 2 a b) := by
  have h0 : ∀ c : Fin 3 → HalfPath, (∀ i, c i 0 = 0) → condPos 2 a c 0 = 0 := by
    intro c hc
    simp [condPos, hc]
  unfold hat
  refine Continuous.if_le ((continuous_condPos 2 a b.2.2).comp continuous_real_toNNReal).neg
    ((continuous_condPos 2 a b.2.1).comp (continuous_real_toNNReal.comp continuous_neg)).neg
    continuous_const continuous_id ?_
  intro x hx
  subst hx
  simp [h0 _ hb.1, h0 _ hb.2]

/-- The radial path of a bead. -/
def radB (a : ℝ) (q : TwoSided × ℝ) : C(ℝ, ℝ) := toR fun x => q.2 + hat 2 a q.1 x

/-- The law of the radial paths of the beads. -/
def radBead (a : ℝ) : Measure C(ℝ, ℝ) := (twoSided.prod (maxInt 2 a)).map (radB a)

theorem radB_apply (a : ℝ) {q : TwoSided × ℝ} (hq : Zer q.1) (x : ℝ) : radB a q x = q.2 + hat 2 a q.1 x := by
  have hc : Continuous fun x => q.2 + hat 2 a q.1 x := continuous_const.add (cont_hat a hq)
  unfold radB toR
  rw [dif_pos hc]
  rfl

/-- A Borel version of `radB`. -/
def radB' (a : ℝ) (q : TwoSided × ℝ) : C(ℝ, ℝ) := if Zer q.1 then radB a q else 0

theorem meas_radB' (a : ℝ) : Measurable (radB' a) := by
  rw [ContinuousMap.measurable_iff_eval]
  intro x
  have : (fun q => radB' a q x) = fun q => if Zer q.1 then q.2 + hat 2 a q.1 x else 0 := by
    funext q
    unfold radB'
    split_ifs with h
    · exact radB_apply a h x
    · rfl
  rw [this]
  refine Measurable.ite meas_Zer (measurable_snd.add ?_) measurable_const
  have mc : ∀ (f : TwoSided × ℝ → Fin 3 → HalfPath) (t : ℝ≥0), Measurable f →
      Measurable fun q => condPos 2 a (f q) t := by
    intro f t hf
    have m : ∀ i, Measurable fun q => f q i t := fun i => (meas_eval t).comp ((measurable_pi_apply i).comp hf)
    unfold condPos
    exact ((((((m 0).const_mul _).add_const _).pow_const 2).add (((m 1).pow_const 2).const_mul _)).add
      (((m 2).pow_const 2).const_mul _)).sqrt
  unfold hat
  split_ifs
  · exact (mc (fun q => q.1.2.2) _ (measurable_snd.comp (measurable_snd.comp measurable_fst))).neg
  · exact (mc (fun q => q.1.2.1) _ (measurable_fst.comp (measurable_snd.comp measurable_fst))).neg

theorem radB_ae (a : ℝ) : radB a =ᵐ[twoSided.prod (maxInt 2 a)] radB' a := by
  have : ∀ᵐ q ∂(twoSided.prod (maxInt 2 a)), Zer q.1 := Measure.quasiMeasurePreserving_fst.ae zer_ae
  filter_upwards [this] with q hq
  unfold radB'
  rw [if_pos hq]

/-- The integral on the ray under the bead measure. -/
theorem bead_int {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (a : ℝ) {F : HField → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ h, lenF γ F h ∂beadMeasure γ a = ∫⁻ X, ∫⁻ Y, lenF γ F (radField γ X Y) ∂muY ∂radBead a := by
  set B : (TwoSided × HField) × ℝ → HField := fun p => radField γ (radB' a (p.1.1, p.2)) p.1.2 with hB
  have mB : Measurable B := (measurable_radField γ).comp
    (((meas_radB' a).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
      (measurable_snd.comp measurable_fst))
  have mL : Measurable (lenF γ F) := meas_lenF hγ hF
  have e : beadOf γ a (U := hWin) 2 =ᵐ[(fieldSample hWin latH).prod (maxInt 2 a)] B := by
    have z : ∀ᵐ p ∂((fieldSample hWin latH).prod (maxInt 2 a)), Zer p.1.1 := by
      have z1 : ∀ᵐ q ∂(fieldSample hWin latH), Zer q.1 := by
        unfold fieldSample
        exact Measure.quasiMeasurePreserving_fst.ae zer_ae
      exact Measure.quasiMeasurePreserving_fst.ae z1
    filter_upwards [z] with p hp
    unfold beadOf
    simp only [hB, radB', if_pos hp]
    congr 1
    funext x
    exact (radB_apply a (q := (p.1.1, p.2)) hp x).symm
  have m2 : Measurable fun X : C(ℝ, ℝ) => ∫⁻ Y, lenF γ F (radField γ X Y) ∂muY :=
    (mL.comp (measurable_radField γ)).lintegral_prod_right'
  have hbead : radBead a = (twoSided.prod (maxInt 2 a)).map (radB' a) := Measure.map_congr (radB_ae a)
  unfold beadMeasure
  rw [Measure.map_congr e, lintegral_map mL mB, hbead, lintegral_map m2 (meas_radB' a),
    lintegral_prod (fun p => lenF γ F (B p)) (mL.comp mB).aemeasurable]
  have m3 : Measurable fun q : TwoSided × ℝ => ∫⁻ Y, lenF γ F (radField γ (radB' a q) Y) ∂muY :=
    m2.comp (meas_radB' a)
  rw [lintegral_prod _ m3.aemeasurable]
  unfold fieldSample
  have m4 : Measurable fun p : TwoSided × HField => ∫⁻ x, lenF γ F (B (p, x)) ∂maxInt 2 a :=
    (mL.comp mB).lintegral_prod_right'
  rw [lintegral_prod _ m4.aemeasurable]
  refine lintegral_congr fun b => ?_
  have m5 : Measurable fun p : HField × ℝ => lenF γ F (radField γ (radB' a (b, p.2)) p.1) :=
    mL.comp ((measurable_radField γ).comp
      (((meas_radB' a).comp (measurable_const.prodMk measurable_snd)).prodMk measurable_fst))
  exact lintegral_lintegral_swap (f := fun Y x => lenF γ F (radField γ (radB' a (b, x)) Y)) m5.aemeasurable

/-! ## Campbell's formula on the window -/

/-- The mean over the lateral part with the singularity at `1`. -/
def KF (γ : ℝ) (F : HField → ℝ≥0∞) (R : C(ℝ, ℝ)) : ℝ≥0∞ :=
  ∫⁻ Y, F (radField γ R Y + regular hWin fun z => -(γ * Real.log ‖z - 1‖)) ∂muY

theorem meas_KF {γ : ℝ} {F : HField → ℝ≥0∞} (hF : Measurable F) : Measurable (KF γ F) := by
  have : Measurable fun p : C(ℝ, ℝ) × HField =>
      F (radField γ p.1 p.2 + regular hWin fun z => -(γ * Real.log ‖z - 1‖)) :=
    hF.comp ((meas_add_const _).comp (measurable_radField γ))
  exact this.lintegral_prod_right'

/-- The radial part after the chart at the boundary point `e^s`. -/
def Rs (γ s : ℝ) (X : C(ℝ, ℝ)) : C(ℝ, ℝ) := ⟨fun x => X (x + s) + γ * max x 0, by fun_prop⟩

theorem sub_one_ne {z : ℂ} (hz : z ∈ points hWin) : ‖z - 1‖ ≠ 0 := by
  have h : 0 < z.im := hz
  refine norm_ne_zero_iff.2 (sub_ne_zero.2 fun e => ?_)
  rw [e] at h
  simp at h

theorem cont_sing (γ : ℝ) : ContinuousOn (fun z : ℂ => -(γ * Real.log ‖z - 1‖)) (points hWin) :=
  (continuousOn_const.fun_mul ((continuous_id.sub continuous_const).norm.continuousOn.log
    fun _ hz => sub_one_ne hz)).fun_neg

/-- The chart at `e^s` of the lateral part plus a function, when the sum has the form of a radial part and the
singularity at `1`. -/
theorem seen_lateral (γ s : ℝ) {v : ℂ → ℝ} (hv : ContinuousOn v (points hWin)) (R : C(ℝ, ℝ))
    (e : ∀ z ∈ points hWin, MoT.Q γ * s + v ((Real.exp s : ℝ) * z) =
      (R (Real.log ‖z‖) - MoT.Q γ * Real.log ‖z‖) + -(γ * Real.log ‖z - 1‖)) (Y : HField) :
    seen γ (Real.exp s) (Y + regular hWin v) =
      radField γ R (cmp (Real.exp s) Y) + regular hWin fun z => -(γ * Real.log ‖z - 1‖) := by
  have ht := Real.exp_pos s
  have hv2 : ContinuousOn (fun z : ℂ => v ((Real.exp s : ℝ) * z)) (points hWin) :=
    hv.comp (continuous_const_mul _).continuousOn (conf_dil ht).maps
  have hr : ContinuousOn (fun z : ℂ => R (Real.log ‖z‖) - MoT.Q γ * Real.log ‖z‖) (points hWin) :=
    (cont_radial γ R).mono subset_union_left
  rw [seen_add_reg γ ht Y hv, seen_eq_cmp γ ht, Real.log_exp]
  unfold radField
  rw [add_assoc, add_assoc, ← regular_add continuousOn_const hv2, ← regular_add hr (cont_sing γ)]
  congr 1
  exact regular_congr e

/-- **Campbell on the window.** -/
theorem campbell_win {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {F : HField → ℝ≥0∞} (hF : Measurable F) (X : C(ℝ, ℝ)) :
    HW γ F X = ∫⁻ s in Ico (0 : ℝ) 1, ENNReal.ofReal (Real.exp (γ / 2 * X s)) * KF γ F (Rs γ s X) := by
  set m : ℂ → ℝ := fun z => X (Real.log ‖z‖) - MoT.Q γ * Real.log ‖z‖ with hm
  set G : HField × ℝ → ℝ≥0∞ := fun p => (Ico (1 : ℝ) (Real.exp 1)).indicator (fun x => Fm γ F (p.1, x)) p.2 with hG
  have mG : Measurable G := Measurable.indicator (f := Fm γ F) (s := Prod.snd ⁻¹' Ico (1 : ℝ) (Real.exp 1))
    (meas_Fm γ hF) (measurable_snd measurableSet_Ico)
  have key := (anc_3_text_campbell hγ).2 hWin {0}ᶜ g1 m muY (flat_half isOpen_compl_singleton) cont2_g1
    (fun z _ w _ => g1_symm z w) (cont_radial γ X) gauss_latH ((anc_3_text_fields hγ).2.2.2.1.2) G mG
  have hsub0 : Ico (1 : ℝ) (Real.exp 1) ⊆ {0}ᶜ := fun x hx h0 => by
    have h1 := hx.1
    rw [h0] at h1
    linarith
  have L : HW γ F X = ∫⁻ h, ∫⁻ x, G (h + regular hWin m, x) ∂edgeLen γ {0}ᶜ (h + regular hWin m) ∂muY := by
    refine lintegral_congr fun Y => ?_
    rw [winF_eq, ← qLen_eq_edgeLen]
    exact (lintegral_indicator measurableSet_Ico _).symm
  set Φ : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (γ / 2 * m x + (γ / 2) ^ 2 * g1 x x / 2)) *
    ∫⁻ h, Fm γ F (h + regular hWin fun w => m w + γ / 2 * edgeKer g1 w x, x) ∂muY with hΦ
  have R1 : (∫⁻ x in ({0}ᶜ : Set ℝ), ENNReal.ofReal (Real.exp (γ / 2 * m x + (γ / 2) ^ 2 * g1 x x / 2)) *
      ∫⁻ h, G (h + regular hWin fun w => m w + γ / 2 * edgeKer g1 w x, x) ∂muY) =
      ∫⁻ x in Ico (1 : ℝ) (Real.exp 1), Φ x := by
    have : ∀ x : ℝ, ENNReal.ofReal (Real.exp (γ / 2 * m x + (γ / 2) ^ 2 * g1 x x / 2)) *
        ∫⁻ h, G (h + regular hWin fun w => m w + γ / 2 * edgeKer g1 w x, x) ∂muY =
        (Ico (1 : ℝ) (Real.exp 1)).indicator Φ x := by
      intro x
      by_cases hx : x ∈ Ico (1 : ℝ) (Real.exp 1)
      · rw [indicator_of_mem hx, hΦ]
        simp only [hG, indicator_of_mem hx]
      · rw [indicator_of_notMem hx]
        simp only [hG, indicator_of_notMem hx, lintegral_zero, mul_zero]
    rw [lintegral_congr this, lintegral_indicator measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico,
      inter_eq_self_of_subset_left hsub0]
  have himg : Real.exp '' Ico (0 : ℝ) 1 = Ico (1 : ℝ) (Real.exp 1) := by
    ext x
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨Real.one_le_exp hs.1, Real.exp_lt_exp.2 hs.2⟩
    · intro hx
      have hx0 : 0 < x := win_sub hx
      refine ⟨Real.log x, ⟨Real.log_nonneg hx.1, ?_⟩, Real.exp_log hx0⟩
      rw [Real.log_lt_iff_lt_exp hx0]
      exact hx.2
  rw [L, key, R1, ← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ico
    (fun s _ => (Real.hasDerivAt_exp s).hasDerivWithinAt) Real.exp_injective.injOn]
  refine setLIntegral_congr_fun measurableSet_Ico fun s _ => ?_
  have ht := Real.exp_pos s
  have hlog : Real.log ‖((Real.exp s : ℝ) : ℂ)‖ = s := by
    rw [Complex.norm_real, Real.norm_of_nonneg ht.le, Real.log_exp]
  -- the field after the chart
  set v : ℂ → ℝ := fun w => m w + γ / 2 * edgeKer g1 w (Real.exp s : ℝ) with hv
  have hvc : ContinuousOn v (points hWin) := by
    have hne : ∀ w ∈ points hWin, ‖w - (Real.exp s : ℝ)‖ ≠ 0 := by
      intro w hw
      have h : 0 < w.im := hw
      refine norm_ne_zero_iff.2 (sub_ne_zero.2 fun e => ?_)
      rw [e, Complex.ofReal_im] at h
      exact lt_irrefl _ h
    have c1 : ContinuousOn (fun w : ℂ => Real.log ‖w - (Real.exp s : ℝ)‖) (points hWin) :=
      (continuous_id.sub continuous_const).norm.continuousOn.log hne
    have c2 : ContinuousOn (fun w : ℂ => Real.log (max ‖w‖ ‖((Real.exp s : ℝ) : ℂ)‖)) (points hWin) :=
      (continuous_norm.max continuous_const).continuousOn.log fun w _ =>
        (lt_of_lt_of_le (norm_pos_iff.2 (Complex.ofReal_ne_zero.2 ht.ne')) (le_max_right _ _)).ne'
    have e : v = fun w => m w + γ / 2 * (-Real.log ‖w - (Real.exp s : ℝ)‖ - Real.log ‖w - (Real.exp s : ℝ)‖ +
        2 * Real.log (max ‖w‖ ‖((Real.exp s : ℝ) : ℂ)‖)) := by
      funext w
      simp only [hv, edgeKer, S03F1.kerH, g1, Complex.star_def, Complex.conj_ofReal]
    rw [e]
    exact ((cont_radial γ X).mono subset_union_left).fun_add
      (continuousOn_const.fun_mul ((c1.fun_neg.fun_sub c1).fun_add (continuousOn_const.fun_mul c2)))
  have he : ∀ z ∈ points hWin, MoT.Q γ * s + v ((Real.exp s : ℝ) * z) =
      (Rs γ s X (Real.log ‖z‖) - MoT.Q γ * Real.log ‖z‖) + -(γ * Real.log ‖z - 1‖) := by
    intro z hz
    have hz0 : 0 < ‖z‖ := norm_pos_iff.2 (ne_zero_of_mem hz)
    have h1 : 0 < ‖z - 1‖ := lt_of_le_of_ne (norm_nonneg _) (sub_one_ne hz).symm
    have n1 : ‖((Real.exp s : ℝ) : ℂ) * z‖ = Real.exp s * ‖z‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
    have n2 : ‖((Real.exp s : ℝ) : ℂ) * z - (Real.exp s : ℝ)‖ = Real.exp s * ‖z - 1‖ := by
      have : ((Real.exp s : ℝ) : ℂ) * z - (Real.exp s : ℝ) = (Real.exp s : ℝ) * (z - 1) := by ring
      rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
    have n3 : ‖((Real.exp s : ℝ) : ℂ)‖ = Real.exp s := by rw [Complex.norm_real, Real.norm_of_nonneg ht.le]
    have l1 : Real.log (Real.exp s * ‖z‖) = Real.log ‖z‖ + s := by
      rw [Real.log_mul ht.ne' hz0.ne', Real.log_exp, add_comm]
    have l2 : Real.log (Real.exp s * ‖z - 1‖) = s + Real.log ‖z - 1‖ := by
      rw [Real.log_mul ht.ne' h1.ne', Real.log_exp]
    have l3 : Real.log (max (Real.exp s * ‖z‖) (Real.exp s)) = s + max (Real.log ‖z‖) 0 := by
      have : max (Real.exp s * ‖z‖) (Real.exp s) = Real.exp s * max ‖z‖ 1 := by
        rw [mul_max_of_nonneg _ _ ht.le, mul_one]
      rw [this, Real.log_mul ht.ne' (lt_of_lt_of_le one_pos (le_max_right _ _)).ne', Real.log_exp]
      congr 1
      rcases le_total ‖z‖ 1 with h | h
      · rw [max_eq_right h, Real.log_one, max_eq_right (Real.log_nonpos hz0.le h)]
      · rw [max_eq_left h, max_eq_left (Real.log_nonneg h)]
    have ev : v ((Real.exp s : ℝ) * z) = (X (Real.log ‖z‖ + s) - MoT.Q γ * (Real.log ‖z‖ + s)) +
        γ / 2 * (-(s + Real.log ‖z - 1‖) - (s + Real.log ‖z - 1‖) + 2 * (s + max (Real.log ‖z‖) 0)) := by
      simp only [hv, hm, edgeKer, S03F1.kerH, g1, Complex.star_def, Complex.conj_ofReal]
      rw [n1, n2, n3, l1, l2, l3]
    rw [ev]
    change _ = (X (Real.log ‖z‖ + s) + γ * max (Real.log ‖z‖) 0 - MoT.Q γ * Real.log ‖z‖) + _
    ring
  have inner : ∫⁻ h, Fm γ F (h + regular hWin v, Real.exp s) ∂muY = KF γ F (Rs γ s X) := by
    have m1 : Measurable fun Y : HField =>
        F (radField γ (Rs γ s X) Y + regular hWin fun z => -(γ * Real.log ‖z - 1‖)) :=
      hF.comp ((meas_add_const _).comp ((measurable_radField γ).comp measurable_prodMk_left))
    unfold KF
    rw [← lint_cmp γ hγ ht m1]
    refine lintegral_congr fun Y => ?_
    rw [Fm_eq γ F _ ht, seen_lateral γ s hvc (Rs γ s X) he Y]
  have wt : Real.exp s * Real.exp (γ / 2 * m (Real.exp s : ℝ) +
      (γ / 2) ^ 2 * g1 (Real.exp s : ℝ) (Real.exp s : ℝ) / 2) = Real.exp (γ / 2 * X s) := by
    have hm' : m (Real.exp s : ℝ) = X s - MoT.Q γ * s := by simp only [hm, hlog]
    have hg : g1 (Real.exp s : ℝ) (Real.exp s : ℝ) = 2 * s := by simp only [g1, max_self, hlog]
    have hQ : γ / 2 * MoT.Q γ = (γ / 2) ^ 2 + 1 := by
      have : γ ≠ 0 := hγ.1.ne'
      unfold MoT.Q QuantumZipper.Qc
      field_simp
      ring
    rw [hm', hg, ← Real.exp_add]
    congr 1
    linear_combination (-s) * hQ
  change ENNReal.ofReal |Real.exp s| * Φ (Real.exp s) = _
  rw [hΦ, abs_of_pos ht]
  simp only
  rw [← hv, inner, ← mul_assoc, ← ENNReal.ofReal_mul ht.le, wt]

/-! ## The lifted measure -/

theorem lift_HW {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (a : ℝ) (ha : 0 < a) {F : HField → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ X, HW γ F X ∂liftLaw a = ENNReal.ofReal a⁻¹ * ∫⁻ p, KF γ F (radR γ a 0 p) ∂radBase γ a := by
  set b : ℝ := γ / 2 with hb
  set θ : ℝ := b * √2 with hθ
  have hr : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  have hθ2 : θ ^ 2 = 2 * b ^ 2 := by rw [hθ, mul_pow, sq (√2), hr]; ring
  have mK : Measurable (KF γ F) := meas_KF hF
  set W : ℝ × (ℝ × C(ℝ, ℝ)) → ℝ≥0∞ := fun q =>
    ENNReal.ofReal (Real.exp (b * chi (tri a) q.2 q.1)) * KF γ F (Rs γ q.1 (chi (tri a) q.2)) with hW
  have mchi : Measurable fun q : ℝ × (ℝ × C(ℝ, ℝ)) => chi (tri a) q.2 := (meas_chi _).comp measurable_snd
  have mRs : Measurable fun q : ℝ × (ℝ × C(ℝ, ℝ)) => Rs γ q.1 (chi (tri a) q.2) := by
    rw [ContinuousMap.measurable_iff_eval]
    intro x
    exact (continuous_eval.measurable.comp (mchi.prodMk (measurable_const.add measurable_fst))).add_const _
  have mW : Measurable W :=
    (((continuous_eval.measurable.comp (mchi.prodMk measurable_fst)).const_mul _).exp.ennreal_ofReal).mul
      (mK.comp mRs)
  have inner : ∀ s ∈ Ico (0 : ℝ) 1, ∫⁻ p, W (s, p) ∂((expLift a).prod muW) =
      ENNReal.ofReal a⁻¹ * ∫⁻ p, KF γ F (radR γ a 0 p) ∂radBase γ a := by
    intro s hs
    have hs0 : 0 ≤ s := hs.1
    have mWs : Measurable fun p : ℝ × C(ℝ, ℝ) => W (s, p) := mW.comp measurable_prodMk_left
    have mR : Measurable fun p : ℝ × C(ℝ, ℝ) => KF γ F (radR γ a s p) := mK.comp (meas_radR γ a s)
    set k : ℝ≥0∞ := ENNReal.ofReal (a⁻¹ * Real.exp (b * (b - a) * s)) with hk
    have perU : ∀ u : ℝ, ENNReal.ofReal (a⁻¹ * Real.exp (-(a * u))) * ∫⁻ w, W (s, (u, w)) ∂muW =
        k * (ENNReal.ofReal (Real.exp ((b - a) * u)) * ∫⁻ w, KF γ F (radR γ a s (u, w)) ∂muW) := by
      intro u
      have md : Measurable fun w : C(ℝ, ℝ) => ENNReal.ofReal (Real.exp (θ * w s - θ ^ 2 * s / 2)) :=
        (((continuous_eval_const s).measurable.const_mul θ).sub_const _).exp.ennreal_ofReal
      have mKR : Measurable fun w : C(ℝ, ℝ) => KF γ F (Rs γ s (chi (tri a) (u, w))) :=
        mK.comp (mRs.comp (measurable_const.prodMk measurable_prodMk_left))
      have mWu : Measurable fun w : C(ℝ, ℝ) => W (s, (u, w)) := mWs.comp measurable_prodMk_left
      have split : ∀ w : C(ℝ, ℝ), ENNReal.ofReal (a⁻¹ * Real.exp (-(a * u))) * W (s, (u, w)) =
          k * ENNReal.ofReal (Real.exp ((b - a) * u)) *
            (ENNReal.ofReal (Real.exp (θ * w s - θ ^ 2 * s / 2)) * KF γ F (Rs γ s (chi (tri a) (u, w)))) := by
        intro w
        have hv : chi (tri a) (u, w) s = u + √2 * w s + -(a * |s|) := rfl
        have he : -(a * u) + b * chi (tri a) (u, w) s =
            b * (b - a) * s + (b - a) * u + (θ * w s - θ ^ 2 * s / 2) := by
          rw [hv, abs_of_nonneg hs0, hθ2, hθ]
          ring
        have hsplit : a⁻¹ * Real.exp (-(a * u)) * Real.exp (b * chi (tri a) (u, w) s) =
            a⁻¹ * Real.exp (b * (b - a) * s) * Real.exp ((b - a) * u) * Real.exp (θ * w s - θ ^ 2 * s / 2) := by
          rw [mul_assoc, ← Real.exp_add, he, Real.exp_add, Real.exp_add]
          ring
        simp only [hW]
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hsplit, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity), mul_assoc]
      rw [← lintegral_const_mul _ mWu, lintegral_congr split, lintegral_const_mul _ (md.fun_mul mKR), mul_assoc]
      congr 2
      have key : ∫⁻ w, ENNReal.ofReal (Real.exp (θ * w s - θ ^ 2 * s / 2)) * KF γ F (Rs γ s (chi (tri a) (u, w))) ∂muW
          = ∫⁻ w, KF γ F (Rs γ s (chi (tri a) (u, driftPos θ s w))) ∂muW := by
        rw [← lintegral_map mKR (meas_driftPos θ s), ← muW_driftPos θ s hs0,
          lintegral_withDensity_eq_lintegral_mul _ md mKR]
        rfl
      rw [key]
      refine lintegral_congr fun w => congrArg (KF γ F) ?_
      ext x
      change u + √2 * (w (x + s) + θ * min (max (x + s) 0) s) + -(a * |x + s|) + γ * max x 0 =
        u + √2 * w (x + s) - a * |x + s| + γ * max (x + s) 0
      have h2 : √2 * θ = γ := by rw [hθ, hb]; linear_combination (γ / 2) * hr
      have h3 : min (max (x + s) 0) s + max x 0 = max (x + s) 0 := by
        rcases le_or_gt 0 x with h | h
        · rw [max_eq_left (by linarith : 0 ≤ x + s), min_eq_right (by linarith), max_eq_left h, add_comm]
        · rw [max_eq_right h.le, add_zero, min_eq_left (max_le (by linarith) hs0)]
      linear_combination (min (max (x + s) 0) s) * h2 + γ * h3
    have md1 : Measurable fun u : ℝ => ENNReal.ofReal (a⁻¹ * Real.exp (-(a * u))) :=
      ((measurable_id.const_mul a).neg.exp.const_mul _).ennreal_ofReal
    have md2 : Measurable fun u : ℝ => ENNReal.ofReal (Real.exp ((b - a) * u)) :=
      (measurable_id.const_mul _).exp.ennreal_ofReal
    have mI : Measurable fun u : ℝ => ∫⁻ w, KF γ F (radR γ a s (u, w)) ∂muW := mR.lintegral_prod_right'
    have total : ∫⁻ p, W (s, p) ∂((expLift a).prod muW) = k * ∫⁻ p, KF γ F (radR γ a s p) ∂radBase γ a := by
      rw [lintegral_prod _ mWs.aemeasurable]
      unfold expLift radBase
      rw [lintegral_withDensity_eq_lintegral_mul _ md1 mWs.lintegral_prod_right', lintegral_prod _ mR.aemeasurable,
        lintegral_withDensity_eq_lintegral_mul _ md2 mI, ← lintegral_const_mul _ (md2.mul mI)]
      exact lintegral_congr fun u => perU u
    rw [total, rad_identity γ a s ha hs0 mK, ← mul_assoc, hk, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    rw [mul_assoc, ← Real.exp_add, ← hb, add_neg_cancel, Real.exp_zero, mul_one]
  have e1 : ∫⁻ X, HW γ F X ∂liftLaw a = ∫⁻ p, (∫⁻ s in Ico (0 : ℝ) 1, W (s, p)) ∂((expLift a).prod muW) := by
    rw [liftLaw_eq, lintegral_map (meas_HW hγ hF) (meas_chi _)]
    exact lintegral_congr fun p => campbell_win hγ hF _
  rw [e1, lintegral_lintegral_swap (f := fun p s => W (s, p)) (mW.comp measurable_swap).aemeasurable,
    setLIntegral_congr_fun measurableSet_Ico inner, setLIntegral_const, Real.volume_Ico, sub_zero,
    ENNReal.ofReal_one, mul_one]

/-! ## The rooted field -/

theorem rooted_int {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (a v u : ℝ) {F : HField → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F (seen γ (Real.exp v) (rooted γ a v u p)) ∂fieldSample hWin latH =
      ∫⁻ w, KF γ F (radR γ a v (u, w)) ∂muW := by
  have mK : Measurable fun w : C(ℝ, ℝ) => KF γ F (radR γ a v (u, w)) :=
    (meas_KF hF).comp ((meas_radR γ a v).comp measurable_prodMk_left)
  have mgp : Measurable (gc ∘ prj) := meas_gc.comp mp_prj.measurable
  -- a Borel form of the integrand
  set Φ : TwoSided × HField → ℝ≥0∞ := fun p =>
    F (radField γ (radR γ a v (u, gc (prj p.1))) (cmp (Real.exp v) p.2) +
      regular hWin fun z => -(γ * Real.log ‖z - 1‖)) with hΦ
  have mΦ : Measurable Φ := hF.comp ((meas_add_const _).comp ((measurable_radField γ).comp
    (((meas_radR γ a v).comp (measurable_const.prodMk (mgp.comp measurable_fst))).prodMk
      ((meas_cmp (Real.exp_pos v)).comp measurable_snd))))
  have z : ∀ᵐ b ∂twoSided, (prj b).1 0 = (prj b).2 0 := mp_prj.quasiMeasurePreserving.ae W2_eq
  have e : ∀ᵐ p ∂fieldSample hWin latH, F (seen γ (Real.exp v) (rooted γ a v u p)) = Φ p := by
    have z1 : ∀ᵐ p ∂fieldSample hWin latH, (prj p.1).1 0 = (prj p.1).2 0 := by
      unfold fieldSample
      exact Measure.quasiMeasurePreserving_fst.ae z
    filter_upwards [z1] with p hp
    obtain ⟨b, Y⟩ := p
    set w : C(ℝ, ℝ) := gc (prj b) with hw
    set X : C(ℝ, ℝ) := ⟨fun x => u + √2 * w x - a * |x|, by fun_prop⟩ with hX
    have hbm : ∀ x : ℝ, twoBM 2 b x = √2 * w x := by
      intro x
      rw [hw, gc_apply hp]
      rfl
    have hXc : (fun x : ℝ => twoBM 2 b x - a * |x| + u) = fun x => X x := by
      funext x
      rw [hbm]
      change √2 * w x - a * |x| + u = u + √2 * w x - a * |x|
      ring
    have hins : ContinuousOn (insert γ v) (points hWin) := by
      have c1 : ContinuousOn (fun z : ℂ => Real.log ‖z - (Real.exp v : ℝ)‖) (points hWin) := by
        refine (continuous_id.sub continuous_const).norm.continuousOn.log fun z hz => ?_
        have h : 0 < z.im := hz
        refine norm_ne_zero_iff.2 (sub_ne_zero.2 fun e => ?_)
        change z = ((Real.exp v : ℝ) : ℂ) at e
        rw [e, Complex.ofReal_im] at h
        exact lt_irrefl _ h
      have c2 : ContinuousOn (fun z : ℂ => Real.log (max ‖z‖ 1)) (points hWin) :=
        (continuous_norm.max continuous_const).continuousOn.log fun _ _ =>
          (lt_of_lt_of_le one_pos (le_max_right _ _)).ne'
      exact continuousOn_const.fun_mul (((continuousOn_const.fun_mul c1).fun_neg.fun_add
        (continuousOn_const.fun_mul c2)).fun_add continuousOn_const)
    have hXr : ContinuousOn (fun z : ℂ => X (Real.log ‖z‖) - MoT.Q γ * Real.log ‖z‖) (points hWin) :=
      (cont_radial γ X).mono subset_union_left
    have hroot : rooted γ a v u (b, Y) = Y + regular hWin fun z =>
        (X (Real.log ‖z‖) - MoT.Q γ * Real.log ‖z‖) + insert γ v z := by
      unfold rooted radField
      rw [regular_add hXr hins, ← add_assoc]
      congr 2
      congr 1
      funext z
      exact congrArg (· - MoT.Q γ * Real.log ‖z‖) (congrFun hXc _)
    change F (seen γ (Real.exp v) (rooted γ a v u (b, Y))) = F (radField γ (radR γ a v (u, w)) (cmp (Real.exp v) Y) +
      regular hWin fun z => -(γ * Real.log ‖z - 1‖))
    rw [hroot, seen_lateral γ v (hXr.fun_add hins) (radR γ a v (u, w)) ?_ Y]
    intro z hz
    have ht := Real.exp_pos v
    have hz0 : 0 < ‖z‖ := norm_pos_iff.2 (ne_zero_of_mem hz)
    have h1 : 0 < ‖z - 1‖ := lt_of_le_of_ne (norm_nonneg _) (sub_one_ne hz).symm
    have n1 : ‖((Real.exp v : ℝ) : ℂ) * z‖ = Real.exp v * ‖z‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
    have n2 : ‖((Real.exp v : ℝ) : ℂ) * z - (Real.exp v : ℝ)‖ = Real.exp v * ‖z - 1‖ := by
      have : ((Real.exp v : ℝ) : ℂ) * z - (Real.exp v : ℝ) = (Real.exp v : ℝ) * (z - 1) := by ring
      rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
    have l1 : Real.log (Real.exp v * ‖z‖) = Real.log ‖z‖ + v := by
      rw [Real.log_mul ht.ne' hz0.ne', Real.log_exp, add_comm]
    have l2 : Real.log (Real.exp v * ‖z - 1‖) = v + Real.log ‖z - 1‖ := by
      rw [Real.log_mul ht.ne' h1.ne', Real.log_exp]
    have l3 : Real.log (max (Real.exp v * ‖z‖) 1) = max (Real.log ‖z‖ + v) 0 := by
      have hp : 0 < Real.exp v * ‖z‖ := mul_pos ht hz0
      rw [← l1]
      rcases le_total (Real.exp v * ‖z‖) 1 with h | h
      · rw [max_eq_right h, Real.log_one, max_eq_right (Real.log_nonpos hp.le h)]
      · rw [max_eq_left h, max_eq_left (Real.log_nonneg h)]
    have ei : insert γ v ((Real.exp v : ℝ) * z) =
        γ / 2 * (-(2 * (v + Real.log ‖z - 1‖)) + 2 * max (Real.log ‖z‖ + v) 0 + 2 * v) := by
      unfold insert
      rw [n2, n1, l2, l3]
    rw [ei, n1, l1]
    change _ = (u + √2 * w (Real.log ‖z‖ + v) - a * |Real.log ‖z‖ + v| + γ * max (Real.log ‖z‖ + v) 0
      - MoT.Q γ * Real.log ‖z‖) + _
    change MoT.Q γ * v + (u + √2 * w (Real.log ‖z‖ + v) - a * |Real.log ‖z‖ + v| - MoT.Q γ * (Real.log ‖z‖ + v) + _) = _
    ring
  have eK : ∀ b : TwoSided, ∫⁻ Y, Φ (b, Y) ∂muY = KF γ F (radR γ a v (u, gc (prj b))) := by
    intro b
    have m1 : Measurable fun Y : HField => F (radField γ (radR γ a v (u, gc (prj b))) Y +
        regular hWin fun z => -(γ * Real.log ‖z - 1‖)) :=
      hF.comp ((meas_add_const _).comp ((measurable_radField γ).comp measurable_prodMk_left))
    exact lint_cmp γ hγ (Real.exp_pos v) m1
  rw [lintegral_congr_ae e]
  unfold fieldSample
  rw [lintegral_prod _ mΦ.aemeasurable, lintegral_congr eK, muW_eq, lintegral_map mK mgp]
  rfl

/-- **24.N8**, from the gluing of the radial paths of the beads at their maxima. -/
theorem n8_rooted_of (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (a : ℝ) (ha : 0 < a)
    (hglue : liftLaw a = ((radBead a).prod volume).map fun p => toR fun x => p.1 (x + p.2)) :
    ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ⊤ ∧ ∀ v : ℝ, 0 ≤ v → ∀ F : HField → ℝ≥0∞, Measurable F →
      ∫⁻ h, ∫⁻ t in Ioi (0 : ℝ), F (seen γ t h) ∂qLen γ h ∂beadMeasure γ a =
        C * ENNReal.ofReal (Real.exp (γ / 2 * (γ / 2 - a) * v)) *
          ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp ((γ / 2 - a) * u)) *
            ∫⁻ p, F (seen γ (Real.exp v) (rooted γ a v u p)) ∂fieldSample hWin latH := by
  refine ⟨ENNReal.ofReal a⁻¹, (ENNReal.ofReal_pos.2 (inv_pos.2 ha)).ne', ENNReal.ofReal_ne_top, fun v hv F hF => ?_⟩
  set M : ℝ≥0∞ := ∫⁻ p, KF γ F (radR γ a 0 p) ∂radBase γ a with hM
  have hbsf : SFinite (radBead a) := by unfold radBead; infer_instance
  have mH : Measurable (HW γ F) := meas_HW hγ hF
  have mj : Measurable fun p : C(ℝ, ℝ) × ℝ => HW γ F (shiftC p.2 p.1) := mH.comp meas_shiftC2
  have LHS : ∫⁻ h, lenF γ F h ∂beadMeasure γ a = ENNReal.ofReal a⁻¹ * M := by
    rw [hM, ← lift_HW hγ a ha hF, bead_int hγ a hF]
    have e : (fun p : C(ℝ, ℝ) × ℝ => toR fun x => p.1 (x + p.2)) = fun p => shiftC p.2 p.1 :=
      funext fun p => toR_coe (shiftC p.2 p.1)
    rw [hglue, e, lintegral_map mH meas_shiftC2, lintegral_prod _ mj.aemeasurable]
    exact lintegral_congr fun X => ray_shift hγ hF X
  have RHS : ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp ((γ / 2 - a) * u)) *
      ∫⁻ p, F (seen γ (Real.exp v) (rooted γ a v u p)) ∂fieldSample hWin latH =
      ENNReal.ofReal (Real.exp (-(γ / 2 * (γ / 2 - a) * v))) * M := by
    have mR : Measurable fun p : ℝ × C(ℝ, ℝ) => KF γ F (radR γ a v p) := (meas_KF hF).comp (meas_radR γ a v)
    have md : Measurable fun u : ℝ => ENNReal.ofReal (Real.exp ((γ / 2 - a) * u)) :=
      (measurable_id.const_mul _).exp.ennreal_ofReal
    have mI : Measurable fun u : ℝ => ∫⁻ w, KF γ F (radR γ a v (u, w)) ∂muW := mR.lintegral_prod_right'
    rw [hM, ← rad_identity γ a v ha hv (meas_KF hF)]
    unfold radBase
    rw [lintegral_prod _ mR.aemeasurable, lintegral_withDensity_eq_lintegral_mul _ md mI]
    refine lintegral_congr fun u => ?_
    rw [rooted_int hγ a v u hF]
    rfl
  change ∫⁻ h, lenF γ F h ∂beadMeasure γ a = _
  rw [LHS, RHS, mul_assoc, ← mul_assoc (ENNReal.ofReal (Real.exp _)), ← ENNReal.ofReal_mul (Real.exp_nonneg _),
    ← Real.exp_add, add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]

end MoT.Pf.S24_N8
