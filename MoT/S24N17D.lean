import MoT.S24N17B
import MoT.S24N17C
import MoT.Pf.S02_Entr

/-!
# 24.N17, terminal control, part D: the bound for one end point

`good_bound`: for an end point `z` at a distance `< a` from the side, the reversed integrals of 24.N3, summed over time cells of length `≤ τ`,
are at most `W(z) M e^{l²τ} (a/sinh(la)) (sinh(l d)/d) U(z)`, `d = side θ z`, for every `l > 0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE
open scoped NNReal ENNReal Real

namespace MoT.S24N17

open MoT.Lev MoT.Pf.S02_C1 MoT.Pf.S02_C0
open MoT.S02CE (WW toCx toCx_apply measurable_toCx)

/-! ## Geometry -/

lemma side_whiten {σ ρ : ℝ} (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (z : ℝ × ℝ) : side (angle ρ) (whiten σ ρ z) = z.1 / σ := by
  have hs := (sin_angle_pos hρ).ne'
  rw [side, whiten_re, whiten_im]
  field_simp
  ring

lemma ext_side {θ : ℝ} (hs : Real.sin θ ≠ 0) {y z : ℂ} (h1 : side θ y = side θ z) (h2 : y.im = z.im) : y = z := by
  refine Complex.ext ?_ h2
  unfold side at h1
  rw [h2] at h1
  exact mul_left_cancel₀ hs (by linarith)

lemma whiten_inv {σ ρ : ℝ} (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (y : ℂ) : whiten σ ρ (σ * side (angle ρ) y, σ * y.im) = y := by
  refine ext_side (sin_angle_pos hρ).ne' ?_ ?_
  · rw [side_whiten hσ hρ, mul_div_cancel_left₀ _ hσ.ne']
  · rw [whiten_im, mul_div_cancel_left₀ _ hσ.ne']

/-- The end point `A(0,Y)` of the point `z = A(X,Y)`. -/
def foot (σ ρ : ℝ) (z : ℂ) : ℂ := whiten σ ρ (0, σ * z.im)

lemma continuous_foot (σ ρ : ℝ) : Continuous (foot σ ρ) := (continuous_whiten σ ρ).comp (by fun_prop)

lemma norm_le_side (θ : ℝ) (y : ℂ) : ‖y‖ ≤ |side θ y| + |along θ y| := by
  have h : ‖y‖ ^ 2 = side θ y ^ 2 + along θ y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; unfold side along
    linear_combination (-(y.re ^ 2 + y.im ^ 2)) * Real.sin_sq_add_cos_sq θ
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [h, ← sq_abs (side θ y), ← sq_abs (along θ y)]
  nlinarith [mul_nonneg (abs_nonneg (side θ y)) (abs_nonneg (along θ y))]

lemma box_foot {σ ρ a : ℝ} (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) {z y : ℂ} (hz : 0 < side (angle ρ) z ∧ side (angle ρ) z < a)
    (hy : y ∈ box (angle ρ) z a) : ‖y - foot σ ρ z‖ ≤ 3 * a / Real.sin (angle ρ) := by
  have hs := sin_angle_pos hρ
  have hs1 := Real.sin_le_one (angle ρ)
  have ha : 0 < a := hz.1.trans hz.2
  have f1 : side (angle ρ) (foot σ ρ z) = 0 := by rw [foot, side_whiten hσ hρ, zero_div]
  have f2 : (foot σ ρ z).im = z.im := by rw [foot, whiten_im, mul_div_cancel_left₀ _ hσ.ne']
  have e1 := im_eq (angle ρ) (foot σ ρ z)
  have e2 := im_eq (angle ρ) z
  rw [f1, f2] at e1
  have e3 : Real.sin (angle ρ) * (along (angle ρ) z - along (angle ρ) (foot σ ρ z)) = Real.cos (angle ρ) * side (angle ρ) z := by linarith
  have e4 : |along (angle ρ) z - along (angle ρ) (foot σ ρ z)| ≤ a / Real.sin (angle ρ) := by
    rw [le_div_iff₀ hs]
    calc |along (angle ρ) z - along (angle ρ) (foot σ ρ z)| * Real.sin (angle ρ)
        = |Real.cos (angle ρ)| * side (angle ρ) z := by
          rw [← abs_of_pos hz.1, ← abs_mul, ← e3, abs_mul, abs_of_pos hs, mul_comm]
      _ ≤ 1 * a := mul_le_mul (Real.abs_cos_le_one _) hz.2.le hz.1.le zero_le_one
      _ = a := one_mul a
  have e5 : a ≤ a / Real.sin (angle ρ) := by rw [le_div_iff₀ hs]; nlinarith
  have g1 : side (angle ρ) (y - foot σ ρ z) = side (angle ρ) y := by
    have : side (angle ρ) (y - foot σ ρ z) = side (angle ρ) y - side (angle ρ) (foot σ ρ z) := by
      simp only [side, Complex.sub_re, Complex.sub_im]; ring
    rw [this, f1, sub_zero]
  have g2 : along (angle ρ) (y - foot σ ρ z) =
      (along (angle ρ) y - along (angle ρ) z) + (along (angle ρ) z - along (angle ρ) (foot σ ρ z)) := by
    simp only [along, Complex.sub_re, Complex.sub_im]; ring
  refine (norm_le_side (angle ρ) _).trans ?_
  rw [g1, g2, abs_of_pos hy.1.1]
  have g3 := abs_add_le (along (angle ρ) y - along (angle ρ) z) (along (angle ρ) z - along (angle ρ) (foot σ ρ z))
  have e6 : 3 * a / Real.sin (angle ρ) = 3 * (a / Real.sin (angle ρ)) := by ring
  rw [e6]
  linarith [hy.1.2, hy.2]

/-! ## The potential density near the side -/

/-- The two-sided bound of 24.N4 (a). -/
def Comp (σ ρ c C : ℝ) : Prop := ∀ x y : ℝ, 0 < x → 0 < y →
  c * (min x y * (x + y) ^ (-expo ρ - 1)) ≤ potDens (expo ρ) (whiten σ ρ (x, y)) ∧
    potDens (expo ρ) (whiten σ ρ (x, y)) ≤ C * (min x y * (x + y) ^ (-expo ρ - 1))

lemma pot_le {σ ρ c C : ℝ} (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (hc : 0 < c) (hC : 0 < C) (h : Comp σ ρ c C) {y z : ℂ}
    (hy : 0 < side (angle ρ) y ∧ 0 < y.im) (hz : 0 < side (angle ρ) z ∧ 0 < z.im) (h1 : z.im / 2 ≤ y.im) (h2 : side (angle ρ) z ≤ z.im) :
    potDens (expo ρ) y ≤ C / c * 4 ^ (expo ρ + 1) / side (angle ρ) z * potDens (expo ρ) z * side (angle ρ) y := by
  have hp : 0 < expo ρ := div_pos Real.pi_pos (angle_mem hρ).1
  have b1 := (h _ _ (mul_pos hσ hy.1) (mul_pos hσ hy.2)).2
  have b2 := (h _ _ (mul_pos hσ hz.1) (mul_pos hσ hz.2)).1
  rw [whiten_inv hσ hρ] at b1 b2
  set d := side (angle ρ) z
  set d' := side (angle ρ) y
  set m := z.im
  have hm : 0 < σ * m / 2 := by have := mul_pos hσ hz.2; positivity
  set Q := (σ * m / 2) ^ (-expo ρ - 1) with hQ
  have hQ0 : 0 < Q := Real.rpow_pos_of_pos hm _
  have k1 : potDens (expo ρ) y ≤ C * (σ * d' * Q) := by
    refine b1.trans (mul_le_mul_of_nonneg_left (mul_le_mul (min_le_left _ _) ?_ (Real.rpow_nonneg (by nlinarith [mul_pos hσ hy.1, mul_pos hσ hy.2]) _)
      (mul_pos hσ hy.1).le) hC.le)
    exact Real.rpow_le_rpow_of_nonpos hm (by nlinarith [mul_pos hσ hy.1]) (by linarith)
  have k2 : c * (σ * d * (4 ^ (-expo ρ - 1) * Q)) ≤ potDens (expo ρ) z := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hc.le) b2
    rw [min_eq_left (mul_le_mul_of_nonneg_left h2 hσ.le), hQ, ← Real.mul_rpow (by norm_num) hm.le]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by nlinarith [mul_pos hσ hz.1, mul_pos hσ hz.2]) ?_ (by linarith))
      (mul_pos hσ hz.1).le
    nlinarith [mul_le_mul_of_nonneg_left h2 hσ.le]
  have h4 : (4 : ℝ) ^ (expo ρ + 1) * 4 ^ (-expo ρ - 1) = 1 := by
    rw [← Real.rpow_add (by norm_num)]; simp
  have h40 : (0 : ℝ) < 4 ^ (expo ρ + 1) := Real.rpow_pos_of_pos (by norm_num) _
  have hcf : 0 ≤ C / c * 4 ^ (expo ρ + 1) / d * d' := by have := hy.1; have := hz.1; positivity
  calc potDens (expo ρ) y ≤ C * (σ * d' * Q) := k1
    _ = (C / c * 4 ^ (expo ρ + 1) / d * d') * (c * (σ * d * (4 ^ (-expo ρ - 1) * Q))) := by
        have := hz.1.ne'
        have hc' := hc.ne'
        field_simp
        linear_combination (-d') * h4
    _ ≤ (C / c * 4 ^ (expo ρ + 1) / d * d') * potDens (expo ρ) z := mul_le_mul_of_nonneg_left k2 hcf
    _ = _ := by ring

/-! ## The time integral -/

lemma lint_leb (q : ℝ≥0) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ T, (Ioi q).indicator (fun T : ℝ≥0 => f ((T : ℝ) - q)) T ∂leb ≤ ∫⁻ t in Ioi (0 : ℝ), f t := by
  have hm : Measurable ((Ioi q).indicator (fun T : ℝ≥0 => f ((T : ℝ) - q))) :=
    Measurable.indicator (hf.comp (measurable_coe_nnreal_real.sub_const _)) measurableSet_Ioi
  rw [leb, lintegral_map hm measurable_real_toNNReal, ← lintegral_indicator measurableSet_Ici, ← lintegral_indicator measurableSet_Ioi,
    ← lintegral_sub_right_eq_self (fun t => (Ioi (0 : ℝ)).indicator f t) (q : ℝ)]
  refine lintegral_mono fun x => ?_
  by_cases h0 : x ∈ Ici (0 : ℝ)
  · rw [indicator_of_mem h0]
    by_cases h1 : x.toNNReal ∈ Ioi q
    · have h2 : (q : ℝ) < x := by
        have : (q : ℝ) < (x.toNNReal : ℝ) := NNReal.coe_lt_coe.2 h1
        rwa [Real.coe_toNNReal x h0] at this
      rw [indicator_of_mem h1, indicator_of_mem (show x - q ∈ Ioi (0 : ℝ) from sub_pos.2 h2), Real.coe_toNNReal x h0]
    · rw [indicator_of_notMem h1]; exact zero_le
  · rw [indicator_of_notMem h0]; exact zero_le

lemma entrance_zero {θ : ℝ} (hθ : θ ∈ Ioo 0 π) {y : ℂ} (hy : y ∈ frontier (Lev.sector θ)) (t : ℝ) : entrance (π / θ) t y = 0 := by
  have hp : 0 < π / θ := div_pos Real.pi_pos hθ.1
  have : harm (π / θ) y = 0 := by
    rcases Pf.S02_C2ii.of_frontier_sector hθ hy with h | h | h
    · rw [harm, h, norm_zero, Real.zero_rpow hp.ne', zero_mul]
    · rw [harm, h, mul_zero, Real.sin_zero, mul_zero]
    · rw [harm, h, div_mul_cancel₀ _ hθ.1.ne', Real.sin_pi, mul_zero]
  rw [entrance, this]; ring

lemma measurable_entrance₂ (p : ℝ) : Measurable fun x : ℝ × ℂ => entrance p x.1 x.2 := by
  unfold entrance harm; fun_prop

/-- Sums over disjoint cells are at most the full integral. -/
lemma sum_cells {α : Type*} [MeasurableSpace α] (μ : Measure α) {I : ℕ → Set α} (hI : ∀ k, MeasurableSet (I k)) (hd : Pairwise (Function.onFun Disjoint I))
    {f : ℕ → α → ℝ≥0∞} {g : α → ℝ≥0∞} (h : ∀ k, ∀ x ∈ I k, f k x ≤ g x) : ∑' k, ∫⁻ x in I k, f k x ∂μ ≤ ∫⁻ x, g x ∂μ :=
  (ENNReal.tsum_le_tsum fun k => setLIntegral_mono' (hI k) (h k)).trans
    ((lintegral_iUnion hI hd g).symm.trans_le (setLIntegral_le_lintegral _ _))

/-- **The bound for one end point.** -/
theorem good_bound {σ ρ c C : ℝ} (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (hc : 0 < c) (hC : 0 < C) (hcomp : Comp σ ρ c C) {z : ℂ}
    (hz : z ∈ Lev.sector (angle ρ)) {a δ l : ℝ} (hl : 0 < l) (hza : side (angle ρ) z < a) (h4 : 4 * a ≤ z.im)
    (hδ : 3 * a / Real.sin (angle ρ) ≤ δ) {W : ℂ → ℝ≥0∞} (hW : W z ≠ ⊤) (τ : ℝ≥0)
    {I : ℕ → Set ℝ≥0} (hI : ∀ k, MeasurableSet (I k)) (hd : Pairwise (Function.onFun Disjoint I)) {s : ℕ → ℝ≥0} (hs : ∀ k, 0 < s k)
    (hIs : ∀ k, ∀ T ∈ I k, s k < T ∧ T - s k ≤ τ) :
    ∑' k, ∫⁻ T in I k, ∫⁻ w, bk (angle ρ) (s k) W (foot σ ρ) δ (T - s k, z, w) ∂wienerC ∂leb ≤
      W z * ENNReal.ofReal (C / c * 4 ^ (expo ρ + 1) / side (angle ρ) z * potDens (expo ρ) z *
        (Real.exp (l ^ 2 * τ) * (a / Real.sinh (l * a)) * Real.sinh (l * side (angle ρ) z))) := by
  set θ := angle ρ with hθdef
  have hθ : θ ∈ Ioo 0 π := angle_mem hρ
  have hz' := hz
  rw [sector_eq hθ] at hz'
  have hz1 : 0 < z.im := hz'.1
  have hz2 : 0 < side θ z := hz'.2
  have ha : 0 < a := hz2.trans hza
  set V := box θ z a with hVdef
  have hV : IsOpen V := isOpen_box θ z a
  have hVG : V ⊆ Lev.sector θ := box_subset hθ hz hza.le h4
  have hzV : z ∈ V := ⟨⟨hz2, hza⟩, by simpa using ha⟩
  have hGo := Pf.S02_C1.isOpen_sector hθ
  obtain ⟨𝓕, hB⟩ := exists_planar z
  set B : ℝ≥0 → HP × HP → ℂ := fun t w => frm z t (toCx w) with hBdef
  have hB0 : ∀ w, B 0 w = z := fun w => by simp [hBdef, frm]
  have hBm : ∀ t, Measurable (B t) := fun t => hB.measurable' t
  have mσ : Measurable fun w => exitTime V (B · w) := measurable_exitTime hBm hB.continuous hV
  have mp : Measurable fun w => exitPoint V (B · w) := measurable_exitPoint hBm hB.continuous hV
  set g : ℝ≥0 → HP × HP → ℝ≥0∞ := fun T w => {w | exitTime V (B · w) ≤ τ}.indicator (fun w =>
    (Ioi (exitTime V (B · w)).toNNReal).indicator (fun T : ℝ≥0 => ENNReal.ofReal
      (entrance (π / θ) ((T : ℝ) - (exitTime V (B · w)).toNNReal) (exitPoint V (B · w)))) T) w with hg
  have mg : Measurable (Function.uncurry g) := by
    have m1 : Measurable fun x : ℝ≥0 × (HP × HP) => ENNReal.ofReal
        (entrance (π / θ) ((x.1 : ℝ) - (exitTime V (B · x.2)).toNNReal) (exitPoint V (B · x.2))) := by
      refine ((measurable_entrance₂ (π / θ)).comp (Measurable.prodMk ?_ (mp.comp measurable_snd))).ennreal_ofReal
      exact (measurable_coe_nnreal_real.comp measurable_fst).sub (measurable_coe_nnreal_real.comp (mσ.comp measurable_snd).ennreal_toNNReal)
    have e : Function.uncurry g = ({x : ℝ≥0 × (HP × HP) | exitTime V (B · x.2) ≤ τ} ∩ {x | (exitTime V (B · x.2)).toNNReal < x.1}).indicator
        fun x => ENNReal.ofReal (entrance (π / θ) ((x.1 : ℝ) - (exitTime V (B · x.2)).toNNReal) (exitPoint V (B · x.2))) := by
      funext ⟨T, w⟩
      simp only [Function.uncurry, hg, indicator, mem_ofPred_eq, mem_Ioi, mem_inter_iff]
      split_ifs <;> tauto
    rw [e]
    exact m1.indicator ((measurableSet_le (mσ.comp measurable_snd) measurable_const).inter
      (measurableSet_lt (mσ.comp measurable_snd).ennreal_toNNReal measurable_fst))
  -- one time
  have step1 : ∀ k, ∀ T ∈ I k, ∫⁻ w, bk θ (s k) W (foot σ ρ) δ (T - s k, z, w) ∂wienerC ≤ W z * ∫⁻ w, g T w ∂WW := by
    intro k T hT
    obtain ⟨h1, h2⟩ := hIs k T hT
    set t := T - s k with ht
    have hle : ∀ w : HP × HP, bk θ (s k) W (foot σ ρ) δ (t, z, toCx w) ≤
        {w | (t : ℝ≥0∞) < exitTime (Lev.sector θ) (B · w) ∧ exitTime V (B · w) ≤ t}.indicator
          (fun w => W z * ENNReal.ofReal (entrance (π / θ) (s k) (B t w))) w := by
      intro w
      unfold bk
      by_cases h : (t, z, toCx w) ∈ stay θ ∩ leave (foot σ ρ) δ
      · rw [indicator_of_mem h]
        obtain ⟨k1, u, hu, k2⟩ := h
        have k3 : (t : ℝ≥0∞) < exitTime (Lev.sector θ) (B · w) := by
          by_contra hn
          obtain ⟨u, hu, hu'⟩ := (exitTime_le_coe_iff hGo (hB.continuous w) t).1 (not_lt.1 hn)
          exact hu' (k1 u hu)
        have k4 : exitTime V (B · w) ≤ t := (exitTime_le_of_not_mem (t := u) fun hmem =>
          absurd ((box_foot hσ hρ ⟨hz2, hza⟩ hmem).trans hδ) (not_le.2 k2)).trans (ENNReal.coe_le_coe.2 hu)
        rw [indicator_of_mem (show w ∈ {w | (t : ℝ≥0∞) < exitTime (Lev.sector θ) (B · w) ∧ exitTime V (B · w) ≤ t} from ⟨k3, k4⟩)]
      · rw [indicator_of_notMem h]; exact zero_le
    have mE : MeasurableSet {w | exitTime V (B · w) ≤ t} := measurableSet_le mσ measurable_const
    have mbk : Measurable fun w : Cx => bk θ (s k) (fun _ => W z) (foot σ ρ) δ (t, z, w) :=
      (measurable_bk hθ (s k) measurable_const (continuous_foot σ ρ) δ).comp (by fun_prop)
    have ebk : ∀ w : Cx, bk θ (s k) W (foot σ ρ) δ (t, z, w) = bk θ (s k) (fun _ => W z) (foot σ ρ) δ (t, z, w) := fun w => rfl
    simp only [ebk]
    rw [lint_wienerC mbk]
    refine (lintegral_mono hle).trans ?_
    have mAE : MeasurableSet {w | (t : ℝ≥0∞) < exitTime (Lev.sector θ) (B · w) ∧ exitTime V (B · w) ≤ t} :=
      (measurableSet_lt measurable_const (measurable_exitTime hBm hB.continuous hGo)).inter mE
    rw [lintegral_indicator mAE,
      lintegral_const_mul' _ _ hW, exit_entrance hθ (NNReal.coe_pos.2 (hs k)) hB hB0 hV hVG hzV t, ← lintegral_indicator mE]
    refine mul_le_mul_right (lintegral_mono fun w => ?_) _
    by_cases h : exitTime V (B · w) ≤ t
    · have h5 : (exitTime V (B · w)).toNNReal ≤ t := (ENNReal.toNNReal_mono ENNReal.coe_ne_top h).trans_eq (ENNReal.toNNReal_coe _)
      have h6 : t < T := tsub_lt_self ((zero_le).trans_lt h1) (hs k)
      rw [indicator_of_mem (show w ∈ {w | exitTime V (B · w) ≤ t} from h)]
      simp only [hg]
      rw [indicator_of_mem (show w ∈ {w | exitTime V (B · w) ≤ τ} from h.trans (ENNReal.coe_le_coe.2 h2)),
        indicator_of_mem (show T ∈ Ioi (exitTime V (B · w)).toNNReal from h5.trans_lt h6)]
      have e : (s k : ℝ) + ((t : ℝ) - (exitTime V (B · w)).toNNReal) = (T : ℝ) - (exitTime V (B · w)).toNNReal := by
        rw [ht, NNReal.coe_sub h1.le]; ring
      rw [e]
    · rw [indicator_of_notMem (show w ∉ {w | exitTime V (B · w) ≤ t} from h)]; exact zero_le
  refine (sum_cells leb hI hd step1).trans ?_
  rw [lintegral_const_mul' _ _ hW, lintegral_lintegral_swap mg.aemeasurable]
  refine mul_le_mul_right ?_ _
  set K : ℝ := C / c * 4 ^ (expo ρ + 1) / side θ z * potDens (expo ρ) z with hK
  have hUz : 0 ≤ potDens (expo ρ) z := by
    have := (Pf.S02_C3.harm_pos hθ hz).le
    change 0 ≤ 2 / π * harm (π / θ) z / ‖z‖ ^ (2 * (π / θ))
    positivity
  have hK0 : 0 ≤ K := by positivity
  -- one path
  have step2 : ∀ w, ∫⁻ T, g T w ∂leb ≤
      {w | exitTime V (B · w) ≤ τ}.indicator (fun w => ENNReal.ofReal K * ENNReal.ofReal (side θ (exitPoint V (B · w)))) w := by
    intro w
    by_cases h : exitTime V (B · w) ≤ τ
    · have h' : w ∈ {w | exitTime V (B · w) ≤ τ} := h
      simp only [hg, indicator_of_mem h']
      set y := exitPoint V (B · w) with hy
      have hyc : y ∈ closure V := exitPoint_mem_closure hV (hB.continuous w) (by simpa only [hB0 w] using hzV)
        (ne_top_of_le_ne_top ENNReal.coe_ne_top h)
      refine (lint_leb _ (f := fun t => ENNReal.ofReal (entrance (π / θ) t y))
        ((measurable_entrance₂ (π / θ)).comp (measurable_id.prodMk measurable_const)).ennreal_ofReal).trans ?_
      by_cases hyG : y ∈ Lev.sector θ
      · have hyG' := hyG
        rw [sector_eq hθ] at hyG'
        have h7 := Pf.S02_Entr.lintegral_entrance hρ hyG
        refine (le_of_eq h7).trans ?_
        rw [← ENNReal.ofReal_mul hK0]
        refine ENNReal.ofReal_le_ofReal (pot_le hσ hρ hc hC hcomp ⟨hyG'.2, hyG'.1⟩ ⟨hz2, hz1⟩ ?_ (by linarith))
        exact im_ge ⟨hz2.le, hza.le⟩ (closure_box hyc) h4
      · have hyf : y ∈ frontier (Lev.sector θ) := ⟨closure_mono hVG hyc, by rw [hGo.interior_eq]; exact hyG⟩
        simp only [entrance_zero hθ hyf, ENNReal.ofReal_zero, lintegral_zero]
        exact zero_le
    · have h' : w ∉ {w | exitTime V (B · w) ≤ τ} := h
      simp only [hg, indicator_of_notMem h', lintegral_zero, le_refl]
  refine (lintegral_mono step2).trans ?_
  rw [lintegral_indicator (measurableSet_le mσ measurable_const), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hK0]
  exact mul_le_mul_right (exit_box hl ha hB hB0 hz2 hza τ) _

end MoT.S24N17
