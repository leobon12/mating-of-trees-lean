import MoT.Pf.S24_N7c

/-!
# 24.N7: the integral over a window, its limit, and the identification of the bead measure

`n7_bead_of` is (c) of the statement, with `N7Split` as hypothesis.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S24_N7

variable {a : ℝ} {b b1 b2 : Fin 3 → HalfPath}

/-! ## The integral over one window -/

/-- `∫ e^{-av} F(bead at height v) dv`. -/
def Hb (a : ℝ) (F : C(ℝ, ℝ) → ℝ≥0∞) (b : (Fin 3 → HalfPath) × (Fin 3 → HalfPath)) : ℝ≥0∞ :=
  ∫⁻ v, ENNReal.ofReal (Real.exp (-(a * v))) * F (bead a v b.1 b.2)

/-- The `da`-measure of the levels whose last visit lies in `[T, T + N)`. -/
def Kb (a : ℝ) (T : ℝ≥0) (N : ℕ) (b : Fin 3 → HalfPath) : ℝ≥0∞ :=
  ∫⁻ m, (Ico (futInf a b T) (futInf a b (T + N))).indicator (fun m => ENNReal.ofReal (1 - Real.exp (-a * m))) m

theorem meas_Hb (a : ℝ) {F : C(ℝ, ℝ) → ℝ≥0∞} (hF : Measurable F) : Measurable (Hb a F) := by
  refine Measurable.lintegral_prod_right'
    (f := fun p : ((Fin 3 → HalfPath) × (Fin 3 → HalfPath)) × ℝ =>
      ENNReal.ofReal (Real.exp (-(a * p.2))) * F (bead a p.2 p.1.1 p.1.2)) ?_
  refine Measurable.mul (by fun_prop) (hF.comp ?_)
  exact (meas_bead a).comp (measurable_snd.prodMk measurable_fst)

theorem meas_window (a : ℝ) (T : ℝ≥0) (N : ℕ) {α : Type*} [MeasurableSpace α] {f : α → Fin 3 → HalfPath}
    {g : α → ℝ} (hf : Measurable f) (hg : Measurable g) : Measurable fun x =>
      (Ico (futInf a (f x) T) (futInf a (f x) (T + N))).indicator (fun m => ENNReal.ofReal (1 - Real.exp (-a * m))) (g x) := by
  have e : (fun x => (Ico (futInf a (f x) T) (futInf a (f x) (T + N))).indicator
        (fun m => ENNReal.ofReal (1 - Real.exp (-a * m))) (g x)) =
      {x | futInf a (f x) T ≤ g x ∧ g x < futInf a (f x) (T + N)}.indicator
        fun x => ENNReal.ofReal (1 - Real.exp (-a * g x)) := rfl
  rw [e]
  refine Measurable.indicator (by fun_prop) ?_
  exact (measurableSet_le ((meas_futInf a T).comp hf) hg).inter (measurableSet_lt hg ((meas_futInf a _).comp hf))

theorem meas_Kb (a : ℝ) (T : ℝ≥0) (N : ℕ) : Measurable (Kb a T N) :=
  Measurable.lintegral_prod_right' (meas_window a T N measurable_fst measurable_snd)

theorem splitLaw_below (ha : 0 < a) {m : ℝ} (hm : 0 ≤ m) :
    splitLaw a {q' | q'.2 < m} = ENNReal.ofReal (1 - Real.exp (-a * m)) := by
  have e : {q' : ((Fin 3 → HalfPath) × (Fin 3 → HalfPath)) × ℝ | q'.2 < m} = univ ×ˢ Iio m := by
    ext q; simp
  have e2 : Iio m ∩ Ici 0 = Ico (0 : ℝ) m := by
    ext x; simp [and_comm]
  have hw : (fun x : ℝ => ENNReal.ofReal (2 * a / 2 * Real.exp (-(2 * a / 2) * x))) =
      fun x => ENNReal.ofReal (a * Real.exp (-a * x)) := by
    funext x
    rw [show 2 * a / 2 = a by ring]
  unfold splitLaw
  rw [e, Measure.prod_prod, measure_univ, one_mul, Measure.restrict_apply measurableSet_Iio, e2, maxInt,
    withDensity_apply _ measurableSet_Ico, hw, exp_Ico ha hm]

theorem window_integral (ha : 0 < a) (h : N7Split a) (F : C(ℝ, ℝ) → ℝ≥0∞) (hF : Measurable F) (T : ℝ≥0) (hT : 1 ≤ T)
    (hloc : ∀ g g' : C(ℝ, ℝ), (∀ x ∈ Icc (-(T : ℝ)) T, g x = g' x) → F g = F g') (N : ℕ) :
    ∫⁻ X, (argm ⁻¹' Ico (T : ℝ) (T + N)).indicator (fun X => F (shiftC (argm X) X)) X ∂liftLaw a =
      ∫⁻ b, Kb a T N b.1 * Hb a F b ∂pi3.prod pi3 := by
  have : SFinite (splitLaw a) := by unfold splitLaw; infer_instance
  have hm : Measurable fun X => (argm ⁻¹' Ico (T : ℝ) (T + N)).indicator (fun X => F (shiftC (argm X) X)) X :=
    (hF.comp meas_atMax).indicator (meas_argm measurableSet_Ico)
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  set G : ℝ → ((Fin 3 → HalfPath) × (Fin 3 → HalfPath)) × ℝ → ℝ≥0∞ := fun u q =>
    (Ico (futInf a q.1.1 T) (futInf a q.1.1 (T + N))).indicator
      (fun m => ENNReal.ofReal (1 - Real.exp (-a * m))) q.2 * F (bead a (u + q.2) q.1.1 q.1.2) with hG
  have s1 : ∫⁻ X, (argm ⁻¹' Ico (T : ℝ) (T + N)).indicator (fun X => F (shiftC (argm X) X)) X ∂liftLaw a =
      ∫⁻ u, ∫⁻ q, G u q ∂splitLaw a ∂expLift a := by
    rw [lintegral_lift h _ hm]
    refine lintegral_congr fun u => lintegral_congr_ae ?_
    filter_upwards [ae_split h] with q hq
    set L := lastAt 2 a q.1.1 q.2 with hL
    have hwin : (L : ℝ) ∈ Ico (T : ℝ) (T + N) ↔ q.2 ∈ Ico (futInf a q.1.1 T) (futInf a q.1.1 (T + N)) := by
      have e1 : (T : ℝ) ≤ L ↔ futInf a q.1.1 T ≤ q.2 := by
        rw [NNReal.coe_le_coe]; exact le_lastAt_iff ha hq.1.1 hq.2 T
      have e2 : (T : ℝ) + N ≤ L ↔ futInf a q.1.1 (T + N) ≤ q.2 := by
        rw [show (T : ℝ) + N = ((T + N : ℝ≥0) : ℝ) by push_cast; rfl, NNReal.coe_le_coe]
        exact le_lastAt_iff ha hq.1.1 hq.2 _
      rw [mem_Ico, mem_Ico, ← not_le, e1, e2, not_le]
    have key : ∀ᵐ q' ∂splitLaw a,
        (argm ⁻¹' Ico (T : ℝ) (T + N)).indicator (fun X => F (shiftC (argm X) X))
            (lift u (splitPath a q) (splitPath a q')) =
          {q' : ((Fin 3 → HalfPath) × (Fin 3 → HalfPath)) × ℝ | q'.2 < q.2}.indicator
            (fun _ => if (L : ℝ) ∈ Ico (T : ℝ) (T + N) then F (bead a (u + q.2) q.1.1 q.1.2) else 0) q' := by
      filter_upwards [ae_split h] with q' hq'
      rcases lt_or_ge q'.2 q.2 with hlt | hge
      · rw [indicator_of_mem (show q' ∈ {q' : ((Fin 3 → HalfPath) × (Fin 3 → HalfPath)) × ℝ | q'.2 < q.2} from hlt)]
        have ea := argm_glue_lt ha hq hq' u hlt
        rw [← hL] at ea
        split_ifs with hw
        · rw [indicator_of_mem (show lift u (splitPath a q) (splitPath a q') ∈ argm ⁻¹' Ico (T : ℝ) (T + N) by
            rw [mem_preimage, ea]; exact hw), ea]
          refine hloc _ _ fun x hx => ?_
          exact glue_window ha hq hq' u T (hL ▸ hw.1) hx
        · exact indicator_of_notMem (by rw [mem_preimage, ea]; exact hw) _
      · rw [indicator_of_notMem (show q' ∉ {q' : ((Fin 3 → HalfPath) × (Fin 3 → HalfPath)) × ℝ | q'.2 < q.2} from
          not_lt.2 hge)]
        refine indicator_of_notMem (fun hc => ?_) _
        have := argm_glue_ge ha hq hq' u hge
        have h1 := (mem_Ico.1 (mem_preimage.1 hc)).1
        linarith
    have ms : MeasurableSet {q' : ((Fin 3 → HalfPath) × (Fin 3 → HalfPath)) × ℝ | q'.2 < q.2} :=
      measurableSet_lt measurable_snd measurable_const
    rw [lintegral_congr_ae key, lintegral_indicator_const ms, splitLaw_below ha hq.2]
    simp only [hG]
    by_cases hw : (L : ℝ) ∈ Ico (T : ℝ) (T + N)
    · rw [if_pos hw, indicator_of_mem (hwin.1 hw), mul_comm]
    · rw [if_neg hw, indicator_of_notMem (mt hwin.2 hw), zero_mul, zero_mul]
  have mW : Measurable fun p : (ℝ × ((Fin 3 → HalfPath) × (Fin 3 → HalfPath))) × ℝ =>
      (Ico (futInf a p.1.2.1 T) (futInf a p.1.2.1 (T + N))).indicator
        (fun m => ENNReal.ofReal (1 - Real.exp (-a * m))) p.2 :=
    meas_window a T N (measurable_fst.comp (measurable_snd.comp measurable_fst)) measurable_snd
  have mB : Measurable fun p : (ℝ × ((Fin 3 → HalfPath) × (Fin 3 → HalfPath))) × ℝ =>
      F (bead a (p.1.1 + p.2) p.1.2.1 p.1.2.2) :=
    hF.comp ((meas_bead a).comp (((measurable_fst.comp measurable_fst).add measurable_snd).prodMk
      (measurable_snd.comp measurable_fst)))
  have mG (u : ℝ) : Measurable (G u) := by
    refine (meas_window a T N (measurable_fst.comp measurable_fst) measurable_snd).mul (hF.comp ?_)
    exact (meas_bead a).comp ((measurable_const.add measurable_snd).prodMk measurable_fst)
  have hw : (fun x : ℝ => ENNReal.ofReal (2 * a / 2 * Real.exp (-(2 * a / 2) * x))) =
      fun x => ENNReal.ofReal (a * Real.exp (-a * x)) := by
    funext x
    rw [show 2 * a / 2 = a by ring]
  have mw : Measurable fun x : ℝ => ENNReal.ofReal (a * Real.exp (-a * x)) := by fun_prop
  -- the density of `m` over the half line may be taken over the whole line
  have s2 (u : ℝ) : ∫⁻ q, G u q ∂splitLaw a =
      ∫⁻ b, ∫⁻ m, ENNReal.ofReal (a * Real.exp (-a * m)) * G u (b, m) ∂volume ∂pi3.prod pi3 := by
    unfold splitLaw
    rw [lintegral_prod _ (mG u).aemeasurable]
    refine lintegral_congr fun b => ?_
    have mGb : Measurable fun m => G u (b, m) := (mG u).comp (measurable_const.prodMk measurable_id)
    rw [maxInt, restrict_withDensity measurableSet_Ici, hw, lintegral_withDensity_eq_lintegral_mul _ mw mGb,
      ← lintegral_indicator measurableSet_Ici]
    refine lintegral_congr fun m => ?_
    by_cases hm0 : m ∈ Ici (0 : ℝ)
    · rw [indicator_of_mem hm0]; rfl
    · rw [indicator_of_notMem hm0]
      have : m ∉ Ico (futInf a b.1 T) (futInf a b.1 (T + N)) := fun hc =>
        hm0 ((futInf_nonneg a b.1 T).trans hc.1)
      simp only [hG, indicator_of_notMem this, zero_mul, mul_zero]
  have mI : Measurable fun p : (ℝ × ((Fin 3 → HalfPath) × (Fin 3 → HalfPath))) × ℝ =>
      ENNReal.ofReal (a * Real.exp (-a * p.2)) * G p.1.1 (p.1.2, p.2) :=
    (mw.comp measurable_snd).mul (mW.mul mB)
  have mJ : Measurable fun p : ℝ × ((Fin 3 → HalfPath) × (Fin 3 → HalfPath)) =>
      ∫⁻ m, ENNReal.ofReal (a * Real.exp (-a * m)) * G p.1 (p.2, m) :=
    Measurable.lintegral_prod_right' mI
  have mE : Measurable fun u : ℝ => ENNReal.ofReal (a⁻¹ * Real.exp (-(a * u))) := by fun_prop
  rw [s1, lintegral_congr s2]
  have : SFinite (expLift a) := by unfold expLift; infer_instance
  rw [lintegral_lintegral_swap (by exact mJ.aemeasurable)]
  refine lintegral_congr fun b => ?_
  have mIb : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (a * Real.exp (-a * p.2)) * G p.1 (b, p.2) :=
    mI.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  rw [lintegral_lintegral_swap (by exact mIb.aemeasurable)]
  have inner (m : ℝ) : ∫⁻ u, ENNReal.ofReal (a * Real.exp (-a * m)) * G u (b, m) ∂expLift a =
      (Ico (futInf a b.1 T) (futInf a b.1 (T + N))).indicator (fun m => ENNReal.ofReal (1 - Real.exp (-a * m))) m *
        Hb a F b := by
    set w := (Ico (futInf a b.1 T) (futInf a b.1 (T + N))).indicator
      (fun m => ENNReal.ofReal (1 - Real.exp (-a * m))) m with hwd
    have mF : Measurable fun u => F (bead a (u + m) b.1 b.2) :=
      hF.comp ((meas_bead a).comp ((measurable_id.add_const m).prodMk measurable_const))
    have mf : Measurable fun u => ENNReal.ofReal (a * Real.exp (-a * m)) * (w * F (bead a (u + m) b.1 b.2)) :=
      (mF.const_mul w).const_mul _
    have mv : Measurable fun v => ENNReal.ofReal (Real.exp (-(a * v))) * F (bead a v b.1 b.2) :=
      Measurable.mul (by fun_prop) (hF.comp ((meas_bead a).comp (measurable_id.prodMk measurable_const)))
    have e (u : ℝ) : ENNReal.ofReal (a⁻¹ * Real.exp (-(a * u))) *
          (ENNReal.ofReal (a * Real.exp (-a * m)) * (w * F (bead a (u + m) b.1 b.2))) =
        w * (ENNReal.ofReal (Real.exp (-(a * (u + m)))) * F (bead a (u + m) b.1 b.2)) := by
      have c : ENNReal.ofReal (a⁻¹ * Real.exp (-(a * u))) * ENNReal.ofReal (a * Real.exp (-a * m)) =
          ENNReal.ofReal (Real.exp (-(a * (u + m)))) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [show -(a * (u + m)) = -(a * u) + -a * m by ring, Real.exp_add]
        field_simp
      rw [← c]
      ring
    calc ∫⁻ u, ENNReal.ofReal (a * Real.exp (-a * m)) * G u (b, m) ∂expLift a
        = ∫⁻ u, ENNReal.ofReal (a⁻¹ * Real.exp (-(a * u))) *
            (ENNReal.ofReal (a * Real.exp (-a * m)) * (w * F (bead a (u + m) b.1 b.2))) := by
          rw [expLift, lintegral_withDensity_eq_lintegral_mul _ mE (by exact mf)]
          rfl
      _ = ∫⁻ u, w * (ENNReal.ofReal (Real.exp (-(a * (u + m)))) * F (bead a (u + m) b.1 b.2)) := lintegral_congr e
      _ = w * ∫⁻ u, ENNReal.ofReal (Real.exp (-(a * (u + m)))) * F (bead a (u + m) b.1 b.2) :=
          lintegral_const_mul w (mv.comp (measurable_id.add_const m))
      _ = w * Hb a F b := by
          rw [lintegral_add_right_eq_self (fun v => ENNReal.ofReal (Real.exp (-(a * v))) * F (bead a v b.1 b.2)) m]
          rfl
  rw [lintegral_congr inner, lintegral_mul_const]
  · rfl
  · exact meas_window a T N measurable_const measurable_id

/-! ## The limit -/

theorem Kb_le (ha : 0 < a) (T : ℝ≥0) (N : ℕ) (b : Fin 3 → HalfPath) :
    Kb a T N b ≤ ENNReal.ofReal (condPos 2 a b (T + N)) := by
  unfold Kb
  rw [lintegral_indicator measurableSet_Ico]
  have h1 : ∫⁻ m in Ico (futInf a b T) (futInf a b (T + N)), ENNReal.ofReal (1 - Real.exp (-a * m)) ≤
      ∫⁻ _ in Ico (futInf a b T) (futInf a b (T + N)), (1 : ℝ≥0∞) := by
    refine lintegral_mono fun m => ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.exp_pos (-a * m)])
  refine h1.trans ?_
  rw [setLIntegral_const, one_mul, Real.volume_Ico]
  refine ENNReal.ofReal_le_ofReal ?_
  linarith [futInf_nonneg a b T, futInf_le a b (le_refl (T + (N : ℝ≥0)))]

theorem le_Kb (ha : 0 < a) (T : ℝ≥0) (N : ℕ) (b : Fin 3 → HalfPath) :
    ENNReal.ofReal (futInf a b (T + N) - futInf a b T) ≤ Kb a T N b + ENNReal.ofReal a⁻¹ := by
  unfold Kb
  rw [lintegral_indicator measurableSet_Ico]
  set I := Ico (futInf a b T) (futInf a b (T + N)) with hI
  have h1 : ENNReal.ofReal (futInf a b (T + N) - futInf a b T) = ∫⁻ _ in I, (1 : ℝ≥0∞) := by
    rw [setLIntegral_const, one_mul, Real.volume_Ico]
  have h2 : ∫⁻ _ in I, (1 : ℝ≥0∞) ≤
      ∫⁻ m in I, (ENNReal.ofReal (1 - Real.exp (-a * m)) + ENNReal.ofReal (Real.exp (-a * m))) := by
    refine lintegral_mono fun m => ?_
    rw [← ENNReal.ofReal_one]
    refine le_trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) ENNReal.ofReal_add_le
    ring
  have h3 : ∫⁻ m in I, ENNReal.ofReal (Real.exp (-a * m)) ≤ ENNReal.ofReal a⁻¹ := by
    have hsub : I ⊆ Ici 0 := fun m hm => (futInf_nonneg a b T).trans hm.1
    refine (lintegral_mono_set hsub).trans ?_
    have e (m : ℝ) : ENNReal.ofReal (Real.exp (-a * m)) =
        ENNReal.ofReal a⁻¹ * ENNReal.ofReal (a * Real.exp (-a * m)) := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.2 ha.le), inv_mul_cancel_left₀ ha.ne']
    have mw : Measurable fun x : ℝ => ENNReal.ofReal (a * Real.exp (-a * x)) := by fun_prop
    rw [lintegral_congr e, lintegral_const_mul _ mw, exp_Ici ha, mul_one]
  rw [h1]
  refine h2.trans ?_
  have mm : Measurable fun m : ℝ => ENNReal.ofReal (1 - Real.exp (-a * m)) := by fun_prop
  rw [lintegral_add_left mm]
  exact add_le_add le_rfl h3

theorem abs_w (s : ℝ≥0) (hs : 0 < s) : ∫⁻ w : HalfPath, ENNReal.ofReal |w s| ∂wiener ≤ ENNReal.ofReal (√s) := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hr : 0 < √(s : ℝ) := Real.sqrt_pos.2 hs'
  have hl : HasLaw (fun w : HalfPath => w s) (gaussianReal 0 s) wiener := pre_wiener.hasLaw_eval s
  have hmem : MemLp (fun w : HalfPath => w s) 2 wiener := by
    have h2 : MemLp id 2 (wiener.map fun w : HalfPath => w s) := by
      rw [hl.map_eq]; exact memLp_id_gaussianReal' 2 (by simp)
    exact h2.comp_of_map (meas_eval s).aemeasurable
  have h0 : ∫ w : HalfPath, w s ∂wiener = 0 := pre_wiener.integral_eval s
  have h2 : ∫ w : HalfPath, (w s) ^ 2 ∂wiener = s := by
    have h3 := cov_half s s
    rw [min_self, covariance_self (meas_eval s).aemeasurable,
      variance_of_integral_eq_zero (meas_eval s).aemeasurable h0] at h3
    exact h3
  have hi : Integrable (fun w : HalfPath => (w s) ^ 2 / (2 * √(s : ℝ)) + √(s : ℝ) / 2) wiener :=
    (hmem.integrable_sq.div_const _).add (integrable_const _)
  have hle (w : HalfPath) : |w s| ≤ (w s) ^ 2 / (2 * √(s : ℝ)) + √(s : ℝ) / 2 := by
    have key : 2 * √(s : ℝ) * |w s| ≤ (w s) ^ 2 + √(s : ℝ) ^ 2 := by
      nlinarith [sq_nonneg (|w s| - √(s : ℝ)), sq_abs (w s)]
    rw [show (w s) ^ 2 / (2 * √(s : ℝ)) + √(s : ℝ) / 2 = ((w s) ^ 2 + √(s : ℝ) ^ 2) / (2 * √(s : ℝ)) by
      field_simp, le_div_iff₀ (by positivity)]
    linarith
  refine (lintegral_mono fun w => ENNReal.ofReal_le_ofReal (hle w)).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun w => by positivity),
    integral_add (hmem.integrable_sq.div_const _) (integrable_const _), integral_div, h2, integral_const,
    probReal_univ, one_smul]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have e : (s : ℝ) = √(s : ℝ) ^ 2 := (Real.sq_sqrt hs'.le).symm
  conv_lhs => arg 1; arg 1; rw [e]
  field_simp
  ring

theorem abs_rho (i : Fin 3) (s : ℝ≥0) (hs : 0 < s) :
    ∫⁻ b, ENNReal.ofReal |b.1 i s| ∂pi3.prod pi3 ≤ ENNReal.ofReal (√s) := by
  have mp : MeasurePreserving (fun b : (Fin 3 → HalfPath) × (Fin 3 → HalfPath) => b.1 i) (pi3.prod pi3) wiener :=
    (measurePreserving_eval (fun _ : Fin 3 => wiener) i).comp (measurePreserving_fst (ν := pi3))
  have m : Measurable fun w : HalfPath => ENNReal.ofReal |w s| := (meas_eval s).abs.ennreal_ofReal
  rw [mp.lintegral_comp m]
  exact abs_w s hs

/-- The identity of the two integrals, for a test which is local and not larger than the weight. -/
theorem main_test (ha : 0 < a) (h : N7Split a) (F : C(ℝ, ℝ) → ℝ≥0∞) (hF : Measurable F) (T : ℝ≥0) (hT : 1 ≤ T)
    (hloc : ∀ g g' : C(ℝ, ℝ), (∀ x ∈ Icc (-(T : ℝ)) T, g x = g' x) → F g = F g')
    (hw : ∀ g : C(ℝ, ℝ), F g ≤ ENNReal.ofReal (Real.exp (a * g 0 - |g 0|))) :
    ∫⁻ g, F g ∂argLaw (liftLaw a) = ENNReal.ofReal a * ∫⁻ b, Hb a F b ∂pi3.prod pi3 := by
  set ρ := pi3.prod pi3 with hρ
  set c := ∫⁻ g, F g ∂argLaw (liftLaw a) with hc
  have hinv (s : ℝ) : (liftLaw a).map (shiftC s) = liftLaw a := by
    have e : (fun X : C(ℝ, ℝ) => toR fun t => X (t + s)) = shiftC s := funext fun X => toR_coe (shiftC s X)
    rw [← e]; exact n7_shift a ha s
  have hwin (N : ℕ) : (N : ℝ≥0∞) * c = ∫⁻ b, Kb a T N b.1 * Hb a F b ∂ρ := by
    rw [hc, argLaw_window hinv (ae_goodR ha h) F hF T N]
    exact window_integral ha h F hF T hT hloc N
  -- the weight bounds `Hb`
  have hH : ∀ᵐ b ∂ρ, Hb a F b ≤ 2 := by
    filter_upwards [ae_rho h] with b hb
    rw [← exp_abs]
    refine lintegral_mono fun v => ?_
    have h1 := hw (bead a v b.1 b.2)
    rw [bead_zero hb.1 hb.2] at h1
    refine (mul_le_mul_right h1 _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
  set y : ℕ → (Fin 3 → HalfPath) × (Fin 3 → HalfPath) → ℝ := fun N b => (Kb a T N b.1).toReal / N with hy
  set d : ℕ → (Fin 3 → HalfPath) × (Fin 3 → HalfPath) → ℝ≥0∞ := fun N b => ENNReal.ofReal (a - y N b) with hd
  set g : ℕ → (Fin 3 → HalfPath) × (Fin 3 → HalfPath) → ℝ≥0∞ :=
    fun N b => ENNReal.ofReal |condPos 2 a b.1 (T + N) / N - a| with hg
  have my (N : ℕ) : Measurable (y N) := (((meas_Kb a T N).comp measurable_fst).ennreal_toReal).div_const _
  have md (N : ℕ) : Measurable (d N) := ((my N).const_sub a).ennreal_ofReal
  have mg (N : ℕ) : Measurable (g N) :=
    ((((meas_cp_t a _).comp measurable_fst).div_const _).sub_const a).abs.ennreal_ofReal
  have mH : Measurable (Hb a F) := meas_Hb a hF
  have hKt (N : ℕ) (b : Fin 3 → HalfPath) : Kb a T N b ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (Kb_le ha T N b)
  have hy0 (N : ℕ) (b) : 0 ≤ y N b := div_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg N)
  -- `c` is the integral of `y N` against `Hb`
  have hcy (N : ℕ) (hN : 1 ≤ N) : c = ∫⁻ b, ENNReal.ofReal (y N b) * Hb a F b ∂ρ := by
    have hN0 : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hNt : (N : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top N
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    have e (b) : Kb a T N b.1 * Hb a F b = (N : ℝ≥0∞) * (ENNReal.ofReal (y N b) * Hb a F b) := by
      rw [← mul_assoc, ← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul (Nat.cast_nonneg N), hy,
        mul_div_cancel₀ _ hNr.ne', ENNReal.ofReal_toReal (hKt _ _)]
    have := hwin N
    rw [lintegral_congr e, lintegral_const_mul] at this
    · exact (ENNReal.mul_right_inj hN0 hNt).1 this
    · exact (my N).ennreal_ofReal.mul mH
  have herr (N : ℕ) (hN : 1 ≤ N) (b) : ENNReal.ofReal (y N b) ≤ ENNReal.ofReal a + (d N b + g N b) ∧
      ENNReal.ofReal a ≤ ENNReal.ofReal (y N b) + (d N b + g N b) := by
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    constructor
    · have h1 : y N b ≤ condPos 2 a b.1 (T + N) / N := by
        refine div_le_div_of_nonneg_right ?_ hNr.le
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (Kb_le ha T N b.1)
        rwa [ENNReal.toReal_ofReal (condPos_nonneg _ _ _ _)] at this
      have h2 : y N b ≤ a + |condPos 2 a b.1 (T + N) / N - a| := by
        linarith [le_abs_self (condPos 2 a b.1 (T + N) / N - a)]
      refine (ENNReal.ofReal_le_ofReal h2).trans (ENNReal.ofReal_add_le.trans ?_)
      exact add_le_add le_rfl le_add_self
    · have h1 : a ≤ y N b + (a - y N b) := by linarith
      refine (ENNReal.ofReal_le_ofReal h1).trans (ENNReal.ofReal_add_le.trans ?_)
      exact add_le_add le_rfl le_self_add
  -- the error tends to zero
  have lim_d : Tendsto (fun N => ∫⁻ b, d N b ∂ρ) atTop (𝓝 0) := by
    have h0 : ∫⁻ _ : (Fin 3 → HalfPath) × (Fin 3 → HalfPath), (0 : ℝ≥0∞) ∂ρ = 0 := lintegral_zero
    rw [← h0]
    refine tendsto_lintegral_of_dominated_convergence (fun _ => ENNReal.ofReal a) md (fun N => ae_of_all _ fun b => ?_)
      (by simp [ENNReal.mul_eq_top, measure_ne_top]) ?_
    · exact ENNReal.ofReal_le_ofReal (by linarith [hy0 N b])
    filter_upwards [ae_rho h] with b hb
    have hsN : Tendsto (fun N : ℕ => (T : ℝ≥0) + N) atTop atTop :=
      tendsto_atTop_mono (fun N => le_add_self) tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun N : ℕ => futInf a b.1 (T + N) / ((T : ℝ) + N)) atTop (𝓝 a) := by
      refine ((futInf_ratio ha hb.1).comp hsN).congr fun N => ?_
      simp only [Function.comp_apply, NNReal.coe_add, NNReal.coe_natCast]
    have h2 : Tendsto (fun N : ℕ => ((T : ℝ) + N) / N) atTop (𝓝 1) := by
      have h3 : Tendsto (fun N : ℕ => (T : ℝ) / N + 1) atTop (𝓝 (0 + 1)) :=
        (tendsto_const_div_atTop_nhds_zero_nat (T : ℝ)).add_const 1
      rw [zero_add] at h3
      refine h3.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
      field_simp
    have h4 : Tendsto (fun N : ℕ => futInf a b.1 (T + N) / ((T : ℝ) + N) * (((T : ℝ) + N) / N) -
        (futInf a b.1 T + a⁻¹) / N) atTop (𝓝 (a * 1 - 0)) :=
      (h1.mul h2).sub (tendsto_const_div_atTop_nhds_zero_nat _)
    rw [mul_one, sub_zero] at h4
    have h5 : Tendsto (fun N : ℕ => a - (futInf a b.1 (T + N) / ((T : ℝ) + N) * (((T : ℝ) + N) / N) -
        (futInf a b.1 T + a⁻¹) / N)) atTop (𝓝 0) := by
      simpa using h4.const_sub a
    have h6 := ENNReal.tendsto_ofReal h5
    rw [ENNReal.ofReal_zero] at h6
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h6 (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    refine ENNReal.ofReal_le_ofReal (sub_le_sub_left ?_ a)
    have hTN : (T : ℝ) + N ≠ 0 := by have := T.coe_nonneg; linarith
    have e : futInf a b.1 (T + N) / ((T : ℝ) + N) * (((T : ℝ) + N) / N) - (futInf a b.1 T + a⁻¹) / N =
        (futInf a b.1 (T + N) - futInf a b.1 T - a⁻¹) / N := by
      field_simp
      ring
    rw [e]
    refine div_le_div_of_nonneg_right ?_ hNr.le
    have h7 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hKt N b.1, ENNReal.ofReal_ne_top⟩) (le_Kb ha T N b.1)
    rw [ENNReal.toReal_add (hKt N b.1) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (inv_nonneg.2 ha.le),
      ENNReal.toReal_ofReal'] at h7
    have := le_max_left (futInf a b.1 (T + N) - futInf a b.1 T) 0
    linarith
  have lim_g : Tendsto (fun N => ∫⁻ b, g N b ∂ρ) atTop (𝓝 0) := by
    set B : ℕ → ℝ := fun N => (√2 * (3 * √((T : ℝ) + N)) + a * T) / N with hB
    have hBlim : Tendsto B atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ => √((T : ℝ) + N) / N) atTop (𝓝 0) := by
        have h2 : Tendsto (fun N : ℕ => √(((T : ℝ) + 1) / N)) atTop (𝓝 0) := by
          have := (tendsto_const_div_atTop_nhds_zero_nat ((T : ℝ) + 1)).sqrt
          rwa [Real.sqrt_zero] at this
        refine squeeze_zero' (Eventually.of_forall fun N => by positivity) ?_ h2
        filter_upwards [eventually_ge_atTop 1] with N hN
        have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
        have hN0 : (0 : ℝ) < N := by linarith
        rw [div_le_iff₀ hN0, Real.sqrt_le_left (by positivity), mul_pow,
          Real.sq_sqrt (div_nonneg (by positivity) hN0.le)]
        have e : ((T : ℝ) + 1) / N * (N : ℝ) ^ 2 = ((T : ℝ) + 1) * N := by field_simp
        rw [e]
        nlinarith [T.coe_nonneg, mul_le_mul_of_nonneg_left hNr T.coe_nonneg]
      have h3 := ((h1.const_mul 3).const_mul (√2)).add (tendsto_const_div_atTop_nhds_zero_nat (a * T))
      rw [mul_zero, mul_zero, add_zero] at h3
      refine h3.congr fun N => ?_
      simp only [hB]
      ring
    have h4 := ENNReal.tendsto_ofReal hBlim
    rw [ENNReal.ofReal_zero] at h4
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h4 (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    have hs : (0 : ℝ≥0) < T + N := lt_of_lt_of_le zero_lt_one (hT.trans le_self_add)
    set C1 := ENNReal.ofReal (√2 / N) with hC1
    set C2 := ENNReal.ofReal (a * T / N) with hC2
    have hpt (b : (Fin 3 → HalfPath) × (Fin 3 → HalfPath)) : g N b ≤
        C1 * (ENNReal.ofReal |b.1 0 (T + N)| + ENNReal.ofReal |b.1 1 (T + N)| + ENNReal.ofReal |b.1 2 (T + N)|) +
          C2 := by
      have h5 := cp_close ha b.1 (T + N)
      rw [NNReal.coe_add, NNReal.coe_natCast] at h5
      have h6 : |condPos 2 a b.1 (T + N) / N - a| ≤
          √2 / N * (|b.1 0 (T + N)| + |b.1 1 (T + N)| + |b.1 2 (T + N)|) + a * T / N := by
        have e : condPos 2 a b.1 (T + N) / N - a =
            (condPos 2 a b.1 (T + N) - a * ((T : ℝ) + N)) / N + a * T / N := by
          field_simp
          ring
        rw [e]
        refine (abs_add_le _ _).trans (add_le_add ?_ (le_of_eq (abs_of_nonneg (by positivity))))
        rw [abs_div, abs_of_pos hNr, div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right h5 hNr.le
      refine (ENNReal.ofReal_le_ofReal h6).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
    have mb (i : Fin 3) : Measurable fun b : (Fin 3 → HalfPath) × (Fin 3 → HalfPath) =>
        ENNReal.ofReal |b.1 i (T + N)| :=
      ((meas_eval _).comp ((measurable_pi_apply i).comp measurable_fst)).abs.ennreal_ofReal
    have msum : Measurable fun b : (Fin 3 → HalfPath) × (Fin 3 → HalfPath) =>
        ENNReal.ofReal |b.1 0 (T + N)| + ENNReal.ofReal |b.1 1 (T + N)| + ENNReal.ofReal |b.1 2 (T + N)| :=
      ((mb 0).add (mb 1)).add (mb 2)
    have hsum : ∫⁻ b, (ENNReal.ofReal |b.1 0 (T + N)| + ENNReal.ofReal |b.1 1 (T + N)| +
        ENNReal.ofReal |b.1 2 (T + N)|) ∂ρ ≤ ENNReal.ofReal (3 * √((T : ℝ) + N)) := by
      rw [lintegral_add_left (by exact (mb 0).add (mb 1)), lintegral_add_left (mb 0)]
      have h7 (i : Fin 3) := abs_rho i (T + N) hs
      refine (add_le_add (add_le_add (h7 0) (h7 1)) (h7 2)).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      push_cast
      ring
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_add_left (msum.const_mul C1), lintegral_const_mul C1 msum, lintegral_const]
    have huniv : ρ univ = 1 := measure_univ
    rw [huniv, mul_one]
    refine (add_le_add (mul_le_mul_right hsum C1) le_rfl).trans (le_of_eq ?_)
    rw [hC1, hC2, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    simp only [hB]
    ring
  have lim : Tendsto (fun N => 2 * (∫⁻ b, d N b ∂ρ + ∫⁻ b, g N b ∂ρ)) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (lim_d.add lim_g) (a := 2) (Or.inr ENNReal.ofNat_ne_top)
    rwa [add_zero, mul_zero] at this
  -- the two inequalities
  set A := ∫⁻ b, Hb a F b ∂ρ with hA
  have herrH (N : ℕ) : ∫⁻ b, (d N b + g N b) * Hb a F b ∂ρ ≤ 2 * (∫⁻ b, d N b ∂ρ + ∫⁻ b, g N b ∂ρ) := by
    have msum : Measurable fun b => d N b + g N b := (md N).add (mg N)
    rw [← lintegral_add_left (md N), ← lintegral_const_mul 2 msum]
    refine lintegral_mono_ae ?_
    filter_upwards [hH] with b hb
    exact (mul_le_mul_right hb _).trans_eq (mul_comm _ _)
  have h1 (N : ℕ) (hN : 1 ≤ N) : c ≤ ENNReal.ofReal a * A + 2 * (∫⁻ b, d N b ∂ρ + ∫⁻ b, g N b ∂ρ) := by
    calc c = ∫⁻ b, ENNReal.ofReal (y N b) * Hb a F b ∂ρ := hcy N hN
      _ ≤ ∫⁻ b, (ENNReal.ofReal a * Hb a F b + (d N b + g N b) * Hb a F b) ∂ρ :=
          lintegral_mono fun b => (mul_le_mul_left (herr N hN b).1 _).trans_eq (add_mul _ _ _)
      _ = ENNReal.ofReal a * A + ∫⁻ b, (d N b + g N b) * Hb a F b ∂ρ := by
          rw [lintegral_add_left (mH.const_mul _), lintegral_const_mul _ mH]
      _ ≤ _ := add_le_add le_rfl (herrH N)
  have h2 (N : ℕ) (hN : 1 ≤ N) : ENNReal.ofReal a * A ≤ c + 2 * (∫⁻ b, d N b ∂ρ + ∫⁻ b, g N b ∂ρ) := by
    have my' : Measurable fun b => ENNReal.ofReal (y N b) * Hb a F b := (my N).ennreal_ofReal.mul mH
    calc ENNReal.ofReal a * A = ∫⁻ b, ENNReal.ofReal a * Hb a F b ∂ρ := (lintegral_const_mul _ mH).symm
      _ ≤ ∫⁻ b, (ENNReal.ofReal (y N b) * Hb a F b + (d N b + g N b) * Hb a F b) ∂ρ :=
          lintegral_mono fun b => (mul_le_mul_left (herr N hN b).2 _).trans_eq (add_mul _ _ _)
      _ = c + ∫⁻ b, (d N b + g N b) * Hb a F b ∂ρ := by
          rw [lintegral_add_left my', ← hcy N hN]
      _ ≤ _ := add_le_add le_rfl (herrH N)
  have l1 := lim.const_add (ENNReal.ofReal a * A)
  have l2 := lim.const_add c
  rw [add_zero] at l1 l2
  refine le_antisymm (ge_of_tendsto l1 ?_) (ge_of_tendsto l2 ?_)
  · filter_upwards [eventually_ge_atTop 1] with N hN using h1 N hN
  · filter_upwards [eventually_ge_atTop 1] with N hN using h2 N hN

/-! ## The bead measure -/

theorem beadRad_eq (h : N7Split a) :
    beadRad a = (twoSided.prod (maxInt 2 a)).map fun q => bead a q.2 q.1.2.1 q.1.2.2 := by
  unfold beadRad
  refine Measure.map_congr ?_
  have h2 : ∀ᵐ b ∂twoSided, Gd a b.2.1 ∧ Gd a b.2.2 :=
    (measurePreserving_snd (μ := wiener) (ν := pi3.prod pi3)).quasiMeasurePreserving.ae (ae_rho h)
  have h3 : ∀ᵐ q ∂twoSided.prod (maxInt 2 a), Gd a q.1.2.1 ∧ Gd a q.1.2.2 :=
    Measure.quasiMeasurePreserving_fst.ae h2
  filter_upwards [h3] with q hq
  have e : (fun x => q.2 + hat 2 a q.1 x) = fun x => bead a q.2 q.1.2.1 q.1.2.2 x := by
    funext x
    unfold hat
    split_ifs with hx
    · rw [bead_right hq.1 hq.2 _ hx, ← sub_eq_add_neg]
    · rw [bead_left hq.1 hq.2 _ (le_of_not_ge hx), ← sub_eq_add_neg]
  rw [e]
  exact toR_coe _

theorem lintegral_beadRad (ha : 0 < a) (h : N7Split a) (F : C(ℝ, ℝ) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ g, F g ∂beadRad a = ENNReal.ofReal a * ∫⁻ b, Hb a F b ∂pi3.prod pi3 := by
  have mB : Measurable fun q : TwoSided × ℝ => bead a q.2 q.1.2.1 q.1.2.2 :=
    (meas_bead a).comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have mF : Measurable fun p : ((Fin 3 → HalfPath) × (Fin 3 → HalfPath)) × ℝ => F (bead a p.2 p.1.1 p.1.2) :=
    hF.comp ((meas_bead a).comp (measurable_snd.prodMk measurable_fst))
  have mJ : Measurable fun b : (Fin 3 → HalfPath) × (Fin 3 → HalfPath) => ∫⁻ m, F (bead a m b.1 b.2) ∂maxInt 2 a :=
    Measurable.lintegral_prod_right' mF
  have mp : MeasurePreserving (fun q : TwoSided => q.2) twoSided (pi3.prod pi3) :=
    measurePreserving_snd (μ := wiener) (ν := pi3.prod pi3)
  rw [beadRad_eq h, lintegral_map hF mB, lintegral_prod _ (by exact (hF.comp mB).aemeasurable),
    mp.lintegral_comp (f := fun b => ∫⁻ m, F (bead a m b.1 b.2) ∂maxInt 2 a) mJ,
    ← lintegral_const_mul _ (meas_Hb a hF)]
  refine lintegral_congr fun b => ?_
  have mw : Measurable fun m : ℝ => ENNReal.ofReal (2 * a / 2 * Real.exp (-(2 * a / 2) * m)) := by fun_prop
  have mFb : Measurable fun m => F (bead a m b.1 b.2) := mF.comp (measurable_const.prodMk measurable_id)
  have mv : Measurable fun v => ENNReal.ofReal (Real.exp (-(a * v))) * F (bead a v b.1 b.2) :=
    Measurable.mul (by fun_prop) mFb
  rw [maxInt, lintegral_withDensity_eq_lintegral_mul _ mw mFb, Hb, ← lintegral_const_mul _ mv]
  refine lintegral_congr fun m => ?_
  rw [Pi.mul_apply, show 2 * a / 2 = a by ring, ← mul_assoc, ← ENNReal.ofReal_mul ha.le, neg_mul]

/-- The weight used to compare the two measures. -/
def wt (a : ℝ) (g : C(ℝ, ℝ)) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (a * g 0 - |g 0|))

theorem meas_wt (a : ℝ) : Measurable (wt a) := by
  have m : Measurable fun g : C(ℝ, ℝ) => g 0 := (continuous_eval_const 0).measurable
  exact ((m.const_mul a).sub m.abs).exp.ennreal_ofReal

theorem argLaw_eq_bead (ha : 0 < a) (h : N7Split a) : argLaw (liftLaw a) = beadRad a := by
  set Q := argLaw (liftLaw a) with hQ
  set B := beadRad a with hB
  have test (F : C(ℝ, ℝ) → ℝ≥0∞) (hF : Measurable F) (T : ℝ≥0) (hT : 1 ≤ T)
      (hloc : ∀ g g' : C(ℝ, ℝ), (∀ x ∈ Icc (-(T : ℝ)) T, g x = g' x) → F g = F g')
      (hw : ∀ g : C(ℝ, ℝ), F g ≤ wt a g) : ∫⁻ g, F g ∂Q = ∫⁻ g, F g ∂B := by
    rw [hQ, hB, main_test ha h F hF T hT hloc hw, lintegral_beadRad ha h F hF]
  -- the weighted measures agree on all finite sets of times
  have hfin : IsFiniteMeasure (B.withDensity (wt a)) := by
    refine isFiniteMeasure_withDensity ?_
    have e : ∫⁻ g, wt a g ∂B = ENNReal.ofReal a * ∫⁻ b, Hb a (wt a) b ∂pi3.prod pi3 :=
      lintegral_beadRad ha h _ (meas_wt a)
    have e2 : ∀ᵐ b ∂pi3.prod pi3, Hb a (wt a) b = 2 := by
      filter_upwards [ae_rho h] with b hb
      rw [← exp_abs]
      refine lintegral_congr fun v => ?_
      unfold wt
      rw [bead_zero hb.1 hb.2, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
      ring
    rw [e, lintegral_congr_ae e2, lintegral_const, measure_univ, mul_one]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofNat_ne_top
  have marg (J : Finset ℝ) : (Q.withDensity (wt a)).map (fun g : C(ℝ, ℝ) => J.restrict (⇑g)) =
      (B.withDensity (wt a)).map (fun g : C(ℝ, ℝ) => J.restrict (⇑g)) := by
    have mr : Measurable fun g : C(ℝ, ℝ) => J.restrict (⇑g) :=
      measurable_pi_iff.2 fun j => (continuous_eval_const (j : ℝ)).measurable
    refine Measure.ext fun S hS => ?_
    set E := (fun g : C(ℝ, ℝ) => J.restrict (⇑g)) ⁻¹' S with hE
    have mE : MeasurableSet E := mr hS
    rw [Measure.map_apply mr hS, Measure.map_apply mr hS, ← hE, withDensity_apply _ mE, withDensity_apply _ mE,
      ← lintegral_indicator mE, ← lintegral_indicator mE]
    set T : ℝ≥0 := 1 + ∑ j ∈ J, ‖j‖₊ with hT
    refine test _ ((meas_wt a).indicator mE) T le_self_add (fun g g' hgg => ?_) (indicator_le_self E (wt a))
    have hT0 : (0 : ℝ) ∈ Icc (-(T : ℝ)) T := ⟨neg_nonpos.2 T.coe_nonneg, T.coe_nonneg⟩
    have hJ (j : ℝ) (hj : j ∈ J) : j ∈ Icc (-(T : ℝ)) T := by
      have h1 : ‖j‖₊ ≤ T := (Finset.single_le_sum (f := fun j : ℝ => ‖j‖₊) (fun _ _ => zero_le) hj).trans le_add_self
      have h2 : |j| ≤ (T : ℝ) := by
        rw [← Real.norm_eq_abs, ← coe_nnnorm]; exact_mod_cast h1
      exact abs_le.1 h2
    have e1 : J.restrict (⇑g) = J.restrict (⇑g') := funext fun j => hgg _ (hJ _ j.2)
    have e2 : wt a g = wt a g' := by unfold wt; rw [hgg 0 hT0]
    have e3 : g ∈ E ↔ g' ∈ E := by rw [hE, mem_preimage, mem_preimage, e1]
    by_cases hg : g ∈ E
    · rw [indicator_of_mem hg, indicator_of_mem (e3.1 hg), e2]
    · rw [indicator_of_notMem hg, indicator_of_notMem (mt e3.2 hg)]
  have hw : Q.withDensity (wt a) = B.withDensity (wt a) := by
    have mc : Measurable fun (g : C(ℝ, ℝ)) (t : ℝ) => g t :=
      measurable_pi_iff.2 fun t => (continuous_eval_const t).measurable
    refine ext_coe ?_
    have p1 : IsProjectiveLimit ((Q.withDensity (wt a)).map fun (g : C(ℝ, ℝ)) (t : ℝ) => g t)
        (fun J : Finset ℝ => (B.withDensity (wt a)).map fun g : C(ℝ, ℝ) => J.restrict (⇑g)) := fun J => by
      rw [Measure.map_map (Finset.measurable_restrict J) mc]
      exact marg J
    have p2 : IsProjectiveLimit ((B.withDensity (wt a)).map fun (g : C(ℝ, ℝ)) (t : ℝ) => g t)
        (fun J : Finset ℝ => (B.withDensity (wt a)).map fun g : C(ℝ, ℝ) => J.restrict (⇑g)) := fun J => by
      rw [Measure.map_map (Finset.measurable_restrict J) mc]
      rfl
    exact p1.unique p2
  have inv (μ : Measure C(ℝ, ℝ)) : (μ.withDensity (wt a)).withDensity (fun g => (wt a g)⁻¹) = μ :=
    withDensity_inv_same (meas_wt a) (ae_of_all _ fun g => (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne')
      (ae_of_all _ fun _ => ENNReal.ofReal_ne_top)
  rw [← inv Q, hw, inv B]

/-- 24.N7, (c), from the splitting of the Brownian motion with drift at its maximum. -/
theorem n7_bead_of (a : ℝ) (ha : 0 < a) (h : N7Split a) :
    liftLaw a = ((beadRad a).prod volume).map fun p => toR fun x => p.1 (x + p.2) := by
  have hinv (s : ℝ) : (liftLaw a).map (shiftC s) = liftLaw a := by
    have e : (fun X : C(ℝ, ℝ) => toR fun t => X (t + s)) = shiftC s := funext fun X => toR_coe (shiftC s X)
    rw [← e]; exact n7_shift a ha s
  have e : (fun p : C(ℝ, ℝ) × ℝ => toR fun x => p.1 (x + p.2)) = fun p => shiftC p.2 p.1 :=
    funext fun p => toR_coe (shiftC p.2 p.1)
  rw [e, ← argLaw_eq_bead ha h]
  exact (split_argmax hinv (ae_goodR ha h)).symm

end MoT.Pf.S24_N7
