import MoT.Pf.S24_N8Aux
import MoT.Pf.S24_N7
import MoT.Sk03JoinD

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
  have h : muY.map (cmp t) = muY := ((MoT.Sk03.text_symm).1 t ht).2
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
  (MoT.Sk03.lem3_1 hγ).2.1 hWin {0}ᶜ muY (flat_half isOpen_compl_singleton)
    ((MoT.Sk03.text_fields hγ).2.2.2.1.2)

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

end MoT.Pf.S24_N8
