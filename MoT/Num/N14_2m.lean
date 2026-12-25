import MoT.Num.N14Def
import MoT.S15A1D
import MoT.S15A22F

/-!
# The boundary one point bound: the maximal inequality

`g'_t(u)^q (Y - U)^(ξ/κ) (Y - V)^(ρξ/(2κ))` is the density which adds the force `ξ` at `u`. Stopped when the gap of `u`
is at most `δ`, its mean is `u ^ (-q)`; hence the maximal inequality.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.N14

open MoT MoT.Anc MoT.Sk15 MoT.S15A22
open InteractingSLE InteractingSLE.Sec2 InteractingSLE.Girsanov InteractingSLE.MartChar InteractingSLE.MartChar.RealFlow
open IGBlueprint.Lib IGBlueprint.Lib.StageLaw IGBlueprint.Lib.N61_1 IGBlueprint.Lib.N6_1
open IGBlueprint.Lib.N7_2Algebra IGBlueprint.Lib.N7_2Pocket IGBlueprint.Lib.N7_2LoewnerLim

variable {k r u ρ δ b : ℝ}

/-! ## The word with the force `ρ` at `u` -/

/-- The wall with the force `ρ` at `u`. -/
def wc (r u ρ : ℝ) : Side → Wall := fun _ => ⟨r, [(u, ρ)]⟩

theorem word_wc (r u ρ : ℝ) : wallWord (pr r) (wc r u ρ) = dw [(u, ρ)] r := by
  unfold wallWord
  rw [ite_eq_right (pr_left r), ite_eq_left (pr_right r)]
  simp [pr, oneWall, wc, dw, Wall.marks, Side.sign]

theorem val_wc (r u ρ k : ℝ) (g : ℝ → ℝ) (t : ℝ) : martVal (pr r) k (wc r u ρ) g t =
    dflow g u t ^ hExponent k ρ * |g t - rightImg g u t| ^ (ρ / k) *
      |rightImg g u t - rightImg g 0 t| ^ (ρ * r / (2 * k)) := by
  unfold martVal
  rw [ite_eq_right (pr_left r), ite_eq_left (pr_right r), ite_eq_right fun h => pr_left r h.1]
  have ho : openWeight (pr r) (wc r u ρ) .left = 0 := by
    unfold openWeight; rw [ite_eq_right (pr_left r)]; rfl
  unfold shoreMart
  rw [ho]
  have e1 : ∀ F : (wc r u ρ .right).Idx → ℝ, ∏ i, F i = F ⟨0, Nat.one_pos⟩ := fun F => Fin.prod_univ_one F
  have e2 : (wc r u ρ .right).pos ⟨0, Nat.one_pos⟩ = u := rfl
  have e3 : (wc r u ρ .right).diff ⟨0, Nat.one_pos⟩ = ρ := rfl
  have e5 : (wc r u ρ .right).bottom = r := rfl
  simp only [e1, e2, e3, e5, lt_irrefl, ite_false, Side.sign, one_mul, mul_one, mul_zero, zero_div, Real.rpow_zero,
    sImg, sDflow]
  ring

theorem theta_wc (k r u ρ : ℝ) (g : ℝ → ℝ) (s : ℝ) :
    thetaRaw k (dw [] r) (dw [(u, ρ)] r) g s = -ρ / √k * (g s - rightImg g u s)⁻¹ := by
  unfold thetaRaw wdrift
  rw [show (dw [] r).left = [(0, 0)] from rfl, show (dw [] r).right = [(0, r)] from rfl,
    show (dw [(u, ρ)] r).left = [(0, 0)] from rfl, show (dw [(u, ρ)] r).right = [(0, r), (u, ρ)] from rfl,
    msum_one, msum_one, msum_two]
  unfold gapInv; ring

/-! ## The cut drift -/

/-- The cut drift of the change of measure. -/
def thc {Ω : Type} (k u ρ δ : ℝ) (D : Ω → Dr) (T : Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if t < T ω then -ρ / √k * recipCut δ (D ω t - im u (D ω) t) else 0

section Drift

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ} {D : Ω → Dr} {T : Ω → ℝ≥0}

theorem abs_thc_le (hδ : 0 < δ) (t : ℝ≥0) (ω : Ω) : |thc k u ρ δ D T t ω| ≤ |-ρ / √k| * δ⁻¹ := by
  unfold thc
  split_ifs
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_recipCut_le hδ _) (abs_nonneg _)
  · rw [abs_zero]; positivity

theorem continuous_thc (D : Ω → Dr) (hδ : 0 < δ) (ω : Ω) :
    Continuous fun t : ℝ≥0 => -ρ / √k * recipCut δ (D ω t - im u (D ω) t) :=
  continuous_const.mul ((continuous_recipCut hδ).comp ((D ω).continuous.sub (im u (D ω)).continuous))

theorem prog_thc (hδ : 0 < δ) (hD : ∀ t, Measurable[𝓕 t] fun ω => D ω t) (hT : ∀ t, MeasurableSet[𝓕 t] {ω | T ω ≤ t}) :
    IsStronglyProgressive 𝓕 (thc k u ρ δ D T) := by
  refine isStronglyProgressive_of_rightContinuous (fun t => ?_) fun ω t => ?_
  · have h1 : MeasurableSet[𝓕 t] {ω | t < T ω} := by
      have : {ω | t < T ω} = {ω | T ω ≤ t}ᶜ := by ext ω; simp
      rw [this]; exact (hT t).compl
    have h2 : Measurable[𝓕 t] fun ω => im u (D ω) t :=
      measurable_rightImg_realPath (𝓕 := 𝓕) (W := fun t ω => D ω t) hD (fun ω => (D ω).continuous) u t
    exact (Measurable.ite h1 (((continuous_recipCut hδ).measurable.comp ((hD t).sub h2)).const_mul _)
      measurable_const).stronglyMeasurable
  · by_cases ht : t < T ω
    · refine ((continuous_thc (k := k) (u := u) (ρ := ρ) D hδ ω).continuousAt.congr_of_eventuallyEq
        ?_).continuousWithinAt
      filter_upwards [Iio_mem_nhds ht] with s hs
      exact ite_eq_left (show s < T ω from hs)
    · refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_ (ite_eq_right ht)
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact ite_eq_right (not_lt.2 ((not_lt.1 ht).trans hs))

theorem reg_thc (hδ : 0 < δ) (P : Measure Ω) : IsRiemannRegular P (thc k u ρ δ D T) := Eventually.of_forall fun ω => by
  filter_upwards [ae_ne_real (T ω : ℝ)] with v hne
  rcases le_or_gt (T ω) v.toNNReal with h | h
  · rcases eq_or_lt_of_le h with h1 | h1
    · rcases le_or_gt v 0 with hv | hv
      · have h2 : T ω = 0 := by rw [h1, Real.toNNReal_of_nonpos hv]
        refine (continuousWithinAt_const (b := (0 : ℝ))).congr (fun s _ => ?_) ?_
        · exact ite_eq_right (not_lt.2 (h2.le.trans bot_le))
        · exact ite_eq_right (not_lt.2 h)
      · exact absurd (by rw [h1, Real.coe_toNNReal _ hv.le]) hne
    · refine ((continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq ?_).continuousWithinAt
      filter_upwards [Ioi_mem_nhds h1] with s hs
      exact ite_eq_right (not_lt.2 (le_of_lt hs))
  · refine ((continuous_thc (k := k) (u := u) (ρ := ρ) D hδ ω).continuousAt.congr_of_eventuallyEq ?_).continuousWithinAt
    filter_upwards [Iio_mem_nhds h] with s hs
    exact ite_eq_left (show s < T ω from hs)

end Drift

/-! ## The stopped martingale -/

/-- The martingale, with its two gaps and its derivative cut at `δ`: continuous for every driver. -/
def mcut (γ w u δ : ℝ) (d : Dr) (t : ℝ≥0) : ℝ :=
  Real.exp (-∫ r in (0 : ℝ)..t, 2 / max (gp u d r.toNNReal + gap0 d r.toNNReal) δ ^ 2) ^ qExp γ w *
    max (gp u d t + gap0 d t) δ ^ ((γ ^ 2 - 8 - 2 * (w - 2)) / γ ^ 2) *
    max (gp u d t) δ ^ ((w - 2) * (γ ^ 2 - 8 - 2 * (w - 2)) / (2 * γ ^ 2))

variable {γ w : ℝ}

theorem continuous_cutInt (hδ : 0 < δ) (d : Dr) :
    Continuous fun r : ℝ => 2 / max (gp u d r.toNNReal + gap0 d r.toNNReal) δ ^ 2 :=
  continuous_const.div ((((gp u d).continuous.add (gap0 d).continuous).comp continuous_real_toNNReal |>.max
    continuous_const).pow 2) fun _ => pow_ne_zero _ (hδ.trans_le (le_max_right _ _)).ne'

theorem continuous_mcut (hδ : 0 < δ) (d : Dr) : Continuous (mcut γ w u δ d) := by
  have h1 : Continuous fun t : ℝ≥0 => ∫ r in (0 : ℝ)..t, 2 / max (gp u d r.toNNReal + gap0 d r.toNNReal) δ ^ 2 :=
    (intervalIntegral.continuous_primitive (fun a b => (continuous_cutInt hδ d).intervalIntegrable a b) 0).comp
      NNReal.continuous_coe
  refine ((h1.neg.rexp.rpow_const fun _ => Or.inl (Real.exp_pos _).ne').mul ?_).mul ?_
  · exact (((gp u d).continuous.add (gap0 d).continuous).max continuous_const).rpow_const fun _ =>
      Or.inl (hδ.trans_le (le_max_right _ _)).ne'
  · exact ((gp u d).continuous.max continuous_const).rpow_const fun _ => Or.inl (hδ.trans_le (le_max_right _ _)).ne'

theorem mcut_congr {d d' : Dr} {t : ℝ≥0} (h : ∀ v ≤ t, d v = d' v) : mcut γ w u δ d t = mcut γ w u δ d' t := by
  have hg : ∀ s ≤ t, gp u d s = gp u d' s ∧ gap0 d s = gap0 d' s := fun s hs => by
    refine ⟨gp_congr fun v hv => h v (hv.trans hs), ?_⟩
    show im 0 d s - d s = im 0 d' s - d' s
    rw [im_congr fun v hv => h v (hv.trans hs), h s hs]
  have e : ∫ r in (0 : ℝ)..t, 2 / max (gp u d r.toNNReal + gap0 d r.toNNReal) δ ^ 2 =
      ∫ r in (0 : ℝ)..t, 2 / max (gp u d' r.toNNReal + gap0 d' r.toNNReal) δ ^ 2 := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le t.coe_nonneg] at hr
    have h1 := hg r.toNNReal (Real.toNNReal_le_iff_le_coe.2 hr.2)
    simp only [h1.1, h1.2]
  unfold mcut
  rw [e, (hg t le_rfl).1, (hg t le_rfl).2]

theorem measurable_mcut (t : ℝ≥0) : Measurable fun d : Dr => mcut γ w u δ d t := by
  have h0 : Measurable fun p : Dr × ℝ => gp u p.1 p.2.toNNReal + gap0 p.1 p.2.toNNReal := by
    have h1 : Measurable fun p : Dr × ℝ => gp u p.1 p.2.toNNReal :=
      measurable_gp measurable_const measurable_fst (measurable_real_toNNReal.comp measurable_snd)
    have h2 : Measurable fun p : Dr × ℝ => im 0 p.1 p.2.toNNReal :=
      measurable_im measurable_const measurable_fst (measurable_real_toNNReal.comp measurable_snd)
    have h3 : Measurable fun p : Dr × ℝ => p.1 p.2.toNNReal :=
      (continuous_eval.comp (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd))).measurable
    exact h1.add (h2.sub h3)
  have h4 : Measurable fun d : Dr => ∫ r in (0 : ℝ)..t, 2 / max (gp u d r.toNNReal + gap0 d r.toNNReal) δ ^ 2 := by
    simp only [intervalIntegral.integral_of_le t.coe_nonneg]
    exact (StronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc (0 : ℝ) t))
      (measurable_const.div ((h0.max measurable_const).pow_const 2)).stronglyMeasurable).measurable
  have h5 : Measurable fun d : Dr => gp u d t := (continuous_eval_const t).measurable.comp (measurable_gpD u)
  have h6 : Measurable fun d : Dr => gap0 d t :=
    (measurable_im_fix 0 t).sub (continuous_eval_const t).measurable
  exact (((h4.neg.exp.pow_const _).mul (((h5.add h6).max measurable_const).pow_const _)).mul
    ((h5.max measurable_const).pow_const _))

/-- Vanishes at the first time at which `t ≥ n`, the gap of `u` is at most `δ` or the martingale reaches `b`. -/
def stopF (γ w u δ b : ℝ) (hδ : 0 < δ) (n : ℕ) (d : Dr) : Dr :=
  ⟨fun t => min (min (max ((n : ℝ) - t) 0) (max (gp u d t - δ) 0)) (max (b - mcut γ w u δ d t) 0),
    ((((continuous_const.sub NNReal.continuous_coe).max continuous_const).min
      (((gp u d).continuous.sub continuous_const).max continuous_const)).min
      ((continuous_const.sub (continuous_mcut hδ d)).max continuous_const))⟩

/-- The stopping rule. -/
def stopS (γ w u δ b : ℝ) (hδ : 0 < δ) (n : ℕ) (d : Dr) : ℝ≥0 := S08F.hit (stopF γ w u δ b hδ n d)

variable {hδ : 0 < δ} {n : ℕ} {d : Dr} {s t : ℝ≥0}

theorem stopF_ne : stopF γ w u δ b hδ n d t ≠ 0 ↔ t < n ∧ δ < gp u d t ∧ mcut γ w u δ d t < b := by
  have h : ∀ x y z : ℝ, min (min (max x 0) (max y 0)) (max z 0) ≠ 0 ↔ 0 < x ∧ 0 < y ∧ 0 < z := fun x y z => by
    rw [← (le_min (le_min (le_max_right x 0) (le_max_right y 0)) (le_max_right z 0)).lt_iff_ne', lt_min_iff,
      lt_min_iff, lt_max_iff, lt_max_iff, lt_max_iff]
    simp [and_assoc]
  refine (h _ _ _).trans ?_
  rw [sub_pos, sub_pos, sub_pos, ← NNReal.coe_natCast, NNReal.coe_lt_coe]

theorem stopF_at : stopF γ w u δ b hδ n d n = 0 := by
  by_contra h
  exact lt_irrefl _ (stopF_ne.1 h).1

theorem stopS_spec : stopF γ w u δ b hδ n d (stopS γ w u δ b hδ n d) = 0 :=
  (isClosed_eq (stopF γ w u δ b hδ n d).continuous continuous_const).csInf_mem ⟨(n : ℝ≥0), stopF_at⟩
    (OrderBot.bddBelow _)

theorem stopS_le (h : stopF γ w u δ b hδ n d t = 0) : stopS γ w u δ b hδ n d ≤ t := csInf_le (OrderBot.bddBelow _) h

theorem stopS_before (h : s < stopS γ w u δ b hδ n d) : s < n ∧ δ < gp u d s ∧ mcut γ w u δ d s < b :=
  stopF_ne.1 fun e => not_le.2 h (stopS_le e)

theorem loc_stopS : Loc (stopS γ w u δ b hδ n) := fun d d' h => by
  have key : ∀ t ≤ stopS γ w u δ b hδ n d, stopF γ w u δ b hδ n d t = stopF γ w u δ b hδ n d' t := fun t ht => by
    have h' : ∀ v ≤ t, d v = d' v := fun v hv => h v (hv.trans ht)
    show min (min _ (max (gp u d t - δ) 0)) (max (b - mcut γ w u δ d t) 0) =
      min (min _ (max (gp u d' t - δ) 0)) (max (b - mcut γ w u δ d' t) 0)
    rw [gp_congr h', mcut_congr h']
  refine S08F.hit_eq ((key _ le_rfl).symm.trans stopS_spec) fun s hs e => ?_
  exact stopF_ne.2 (stopS_before hs) ((key s hs.le).trans e)

theorem measurable_stopS : Measurable (stopS γ w u δ b hδ n) := by
  refine S08F.measurable_hit.comp (ContinuousMap.measurable_iff_eval.2 fun t => ?_)
  have h5 : Measurable fun d : Dr => gp u d t := (continuous_eval_const t).measurable.comp (measurable_gpD u)
  exact (measurable_const.min ((h5.sub measurable_const).max measurable_const)).min
    ((measurable_const.sub (measurable_mcut t)).max measurable_const)

/-- Up to the stop the gap of `u` is at least `δ`. -/
theorem gp_le_stop (h0 : d 0 = 0) (hδu : δ < u) (ht : t ≤ stopS γ w u δ b hδ n d) : δ ≤ gp u d t := by
  have hu : 0 ≤ u := (hδ.trans hδu).le
  rcases eq_or_lt_of_le (show 0 ≤ t from bot_le) with h | h
  · rw [← h, gp_zero h0 hu]; exact hδu.le
  · have hne : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h⟩
    refine ge_of_tendsto ((gp u d).continuous.continuousWithinAt (s := Iio t) (x := t)) ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (stopS_before (lt_of_lt_of_le hs ht)).2.1.le

theorem gap0_nonneg (d : Dr) (t : ℝ≥0) : 0 ≤ gap0 d t := sub_nonneg.2 (le_im 0 d t)

/-- Where the gap of `u` stays above `δ`, the cut martingale is the martingale. -/
theorem mcut_eq (h : ∀ s ≤ t, δ ≤ gp u d s) :
    mcut γ w u δ d t =
      Real.exp (-∫ r in (0 : ℝ)..t, 2 / (gp u d r.toNNReal + gap0 d r.toNNReal) ^ 2) ^ qExp γ w *
        (gp u d t + gap0 d t) ^ ((γ ^ 2 - 8 - 2 * (w - 2)) / γ ^ 2) *
        gp u d t ^ ((w - 2) * (γ ^ 2 - 8 - 2 * (w - 2)) / (2 * γ ^ 2)) := by
  have hm : ∀ s ≤ t, max (gp u d s + gap0 d s) δ = gp u d s + gap0 d s := fun s hs =>
    max_eq_left ((h s hs).trans (le_add_of_nonneg_right (gap0_nonneg d s)))
  have e : ∫ r in (0 : ℝ)..t, 2 / max (gp u d r.toNNReal + gap0 d r.toNNReal) δ ^ 2 =
      ∫ r in (0 : ℝ)..t, 2 / (gp u d r.toNNReal + gap0 d r.toNNReal) ^ 2 := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le t.coe_nonneg] at hr
    simp only [hm r.toNNReal (Real.toNNReal_le_iff_le_coe.2 hr.2)]
  unfold mcut
  rw [e, hm t le_rfl, max_eq_left (h t le_rfl)]

/-! ## The mean -/

theorem hExp_xi (hγ : 0 < γ) : hExponent (γ ^ 2) (γ ^ 2 - 8 - 2 * (w - 2)) = qExp γ w := by
  have := hγ.ne'
  simp only [hExponent, qExp, dExp, cExp]
  field_simp
  ring

theorem exp_sum (hγ : 0 < γ) :
    (γ ^ 2 - 8 - 2 * (w - 2)) / γ ^ 2 + (w - 2) * (γ ^ 2 - 8 - 2 * (w - 2)) / (2 * γ ^ 2) = -qExp γ w := by
  have := hγ.ne'
  simp only [qExp, dExp, cExp]
  field_simp
  ring

/-- Before the swallowing the cut martingale, divided by its value at `0`, is the ratio of the library. -/
theorem ratio_mcut (hγ : 0 < γ) (hu : 0 < u) (hδ : 0 < δ) (h0 : d 0 = 0) (h : ∀ s ≤ t, δ ≤ gp u d s) :
    martRatio (pr (w - 2)) (γ ^ 2) (wa (w - 2)) (wc (w - 2) u (γ ^ 2 - 8 - 2 * (w - 2))) (rl d) t =
      mcut γ w u δ d t / u ^ (-qExp γ w) := by
  set ξ := γ ^ 2 - 8 - 2 * (w - 2) with hξ
  have hal : ∀ s ≤ t, Alive (rl d) u s := fun s hs => alive_of_gp hu (hδ.trans_le (h s hs)).ne'
  have e1 : dflow (rl d) u (t : ℝ) =
      Real.exp (-∫ r in (0 : ℝ)..t, 2 / (gp u d r.toNNReal + gap0 d r.toNNReal) ^ 2) := by
    rw [dflow]
    congr 2
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le t.coe_nonneg] at hr
    have h1 : Alive (rl d) u (r.toNNReal : ℝ) := hal _ (Real.toNNReal_le_iff_le_coe.2 hr.2)
    have h2 : im u d r.toNNReal = d r.toNNReal + cflow (rl d) u (r.toNNReal : ℝ) := by
      rw [im_apply, rightImg_eq_gImg (continuous_rl d) (NNReal.coe_nonneg _) h1, gImg, rl_coe]
    rw [Real.coe_toNNReal r hr.1] at h2
    have h3 : gp u d r.toNNReal + gap0 d r.toNNReal = cflow (rl d) u r := by
      show im u d r.toNNReal - im 0 d r.toNNReal + (im 0 d r.toNNReal - d r.toNNReal) = _
      rw [h2]; ring
    simp only [h3]
  have v : ∀ s : ℝ≥0, martVal (pr (w - 2)) (γ ^ 2) (wc (w - 2) u ξ) (rl d) s =
      dflow (rl d) u (s : ℝ) ^ qExp γ w * (gp u d s + gap0 d s) ^ (ξ / γ ^ 2) *
        gp u d s ^ ((w - 2) * ξ / (2 * γ ^ 2)) := by
    intro s
    have a1 : |rl d (s : ℝ) - rightImg (rl d) u (s : ℝ)| = gp u d s + gap0 d s := by
      rw [rl_coe, abs_sub_comm, abs_of_nonneg (show 0 ≤ rightImg (rl d) u (s : ℝ) - d s from
        sub_nonneg.2 (le_im u d s))]
      show _ = im u d s - im 0 d s + (im 0 d s - d s)
      rw [im_apply]; ring
    have a2 : |rightImg (rl d) u (s : ℝ) - rightImg (rl d) 0 (s : ℝ)| = gp u d s :=
      abs_of_nonneg (gp_nonneg hu.le d s)
    rw [val_wc, a1, a2, hExp_xi hγ, mul_comm ξ (w - 2)]
  have v0 : martVal (pr (w - 2)) (γ ^ 2) (wc (w - 2) u ξ) (rl d) (0 : ℝ) = u ^ (-qExp γ w) := by
    have h1 := v 0
    rw [NNReal.coe_zero, dflow_zero, Real.one_rpow, one_mul, gp_zero h0 hu.le,
      show gap0 d 0 = 0 by show im 0 d 0 - d 0 = 0; rw [im_zero h0 le_rfl, h0, sub_zero], add_zero,
      ← Real.rpow_add hu, hξ, exp_sum hγ, ← hξ] at h1
    exact h1
  unfold martRatio
  rw [val_wa, val_wa, div_one, div_one, v0, v, mcut_eq h, e1]

/-- **The mean of the stopped martingale**, on a sample space of the forward law. -/
theorem lintegral_mcut (hγ : 0 < γ) (hu : 0 < u) (hδ : 0 < δ) (hδu : δ < u) {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] {B : ℝ≥0 → Ω → ℝ}
    (hBF : IsFilteredBrownianReal 𝓕 B P) (hBc : ∀ ω, Continuous (B · ω)) (hr : -2 < w - 2)
    {D : Ω → Dr} (hD : ∀ t, Measurable[𝓕 t] fun ω => D ω t) (hD0 : ∀ ω, D ω 0 = 0)
    (hS : ∀ᵐ ω ∂P, Smp (γ ^ 2) (w - 2) (D ω) (B · ω)) (b : ℝ) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (mcut γ w u δ (D ω) (stopS γ w u δ b hδ n (D ω))) ∂P = ENNReal.ofReal (u ^ (-qExp γ w)) := by
  have hk : 0 < γ ^ 2 := sq_pos_of_pos hγ
  set ξ := γ ^ 2 - 8 - 2 * (w - 2) with hξ
  set T : Ω → ℝ≥0 := fun ω => stopS γ w u δ b hδ n (D ω) with hTdef
  set N : ℝ≥0 := (n : ℝ≥0) with hN
  have hTN : ∀ ω, T ω ≤ N := fun ω => stopS_le stopF_at
  have hT : ∀ t, MeasurableSet[𝓕 t] {ω | T ω ≤ t} := fun t => by
    have e : {ω | T ω ≤ t} = (fun ω => stopD (D ω) t) ⁻¹' (stopS γ w u δ b hδ n ⁻¹' Iic t) := by
      ext ω; exact loc_stopS.le_iff (D ω) t
    have hm : Measurable[𝓕 t] fun ω => stopD (D ω) t := meas_dr (𝓕 t) fun v =>
      (hD (min t v)).mono (𝓕.mono (min_le_left _ _)) le_rfl
    rw [e]; exact hm (measurable_stopS measurableSet_Iic)
  have hg : ∀ ω, ∀ t ≤ T ω, δ ≤ gp u (D ω) t := fun ω t ht => gp_le_stop (hD0 ω) hδu ht
  have hBpre : IsFilteredPreBrownian B 𝓕 P := isFilteredPreBrownian_of_isFilteredBrownianReal hBF
  set θ := thc (γ ^ 2) u ξ δ D T with hθ
  have hprog : IsStronglyProgressive 𝓕 θ := prog_thc hδ hD hT
  have hreg : IsRiemannRegular P θ := reg_thc hδ P
  set Z := doleansDensity P 𝓕 B θ N with hZ
  have hdens : ∀ᵐ ω ∂P, mcut γ w u δ (D ω) (T ω) / u ^ (-qExp γ w) = Z ω := by
    have key := Lib.N7_2ItoLog.martRatio_eq_doleansDensity_ae hBpre (ae_of_all _ hBc) hk hδ (p := pr (w - 2))
      (u₁ := wa (w - 2)) (u₂ := wc (w - 2) u ξ)
    rw [word_wa, word_wc] at key
    have hval : ∀ s, (pr (w - 2)).required s → s = .right := fun s hs => by
      cases s
      · exact absurd hs (pr_left _)
      · rfl
    have hpos : ∀ i : (wc (w - 2) u ξ .right).Idx, Side.right.sign * (wc (w - 2) u ξ .right).pos i = u := fun i => by
      have hi : i = (⟨0, Nat.one_pos⟩ : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      rw [hi]; show (1 : ℝ) * u = u; rw [one_mul]
    have hlt : ∀ i j : (wc (w - 2) u ξ .right).Idx, ¬ i < j := fun i j h => absurd h (by
      rw [show i = j from Subsingleton.elim (α := Fin 1) _ _]; exact lt_irrefl _)
    have hgaps : ∀ ω, ∀ t : ℝ≥0, t ≤ T ω → Alive (rl (D ω)) u t ∧ δ ≤ |rl (D ω) t - rightImg (rl (D ω)) u t| ∧
        δ ≤ |rightImg (rl (D ω)) u t - rightImg (rl (D ω)) 0 t| ∧
        δ ≤ |rightImg (rl (D ω)) u t - limg (rl (D ω)) 0 t| := fun ω t ht => by
      have h1 := hg ω t ht
      have h2 := gp_le u (D ω) t
      have h3 : rl (D ω) t ≤ rightImg (rl (D ω)) 0 t := le_rightImg (continuous_rl _) 0 t.coe_nonneg
      have h4 : -rl (D ω) t ≤ rightImg (fun s => -rl (D ω) s) (-0) t :=
        le_rightImg (w := fun s => -rl (D ω) s) (continuous_rl _).neg (-0) t.coe_nonneg
      have h5 : limg (rl (D ω)) 0 t = -rightImg (fun s => -rl (D ω) s) (-0) t := rfl
      rw [gp_apply, im_apply, im_apply] at h1 h2
      rw [← rl_coe] at h2
      refine ⟨alive_of_gp hu (hδ.trans_le (hg ω t ht)).ne', ?_, ?_, ?_⟩
      · rw [abs_sub_comm]; exact (h1.trans h2).trans (le_abs_self _)
      · exact h1.trans (le_abs_self _)
      · refine le_trans ?_ (le_abs_self _); linarith
    have h := key (fun s hs => ?_) (fun s hs => ?_) (fun s hs => rfl) (X := fun ω => hatD (D ω)) (fun t A hA => ?_)
      (fun ω => (D ω).continuous) hTN hT (ae_of_all _ fun ω => ENNReal.coe_lt_top) (hS.mono fun ω h => ?_)
      (ae_of_all _ fun ω t ht => ⟨fun s hs i => ?_, fun s hs i => ?_,
        fun s hs i => ?_, fun s hs i j hij => ?_, fun hs => absurd hs (pr_left _)⟩) hprog (abs_thc_le hδ) hreg
      (ae_of_all _ fun ω t ht => ?_) (ae_of_all _ fun ω t ht => ite_eq_right (not_lt.2 ht.le))
    · filter_upwards [h] with ω hω
      rw [hZ, ← hω]
      exact (ratio_mcut hγ hu hδ (hD0 ω) (hg ω)).symm
    · exact ⟨fun i => (show Fin 0 from i).elim0, fun i => (show Fin 0 from i).elim0⟩
    · refine ⟨fun i j h => absurd h (by rw [show i = j from Subsingleton.elim (α := Fin 1) _ _]; exact lt_irrefl _),
        fun i => ?_⟩
      rw [show i = (⟨0, Nat.one_pos⟩ : Fin 1) from Subsingleton.elim (α := Fin 1) _ _]; exact hu
    · have : {ω | (t : ℝ≥0∞) < ⊤ ∧ (D ω) t ∈ A} = (fun ω => D ω t) ⁻¹' A := by ext ω; simp
      show MeasurableSet[𝓕 t] {ω | (t : ℝ≥0∞) < ⊤ ∧ (D ω) t ∈ A}
      rw [this]; exact hD t hA
    · rw [hatD_left, hatD_right]
      exact ⟨h.zero, path_of_top (path_dw hk hr (a := ⟨hatD (D ω), fun _ => 0⟩) (D ω).continuous h.zero h.path
        (fun t _ => h.sR t) fun t _ => h.sL t), fun t _ => h.sR t, fun t _ => h.sL t⟩
    · exact (show Fin 0 from i).elim0
    · obtain rfl := hval s hs
      obtain ⟨g1, g2, g3, g4⟩ := hgaps ω t ht
      rw [hpos i]
      exact ⟨g1, g2, g3, g4⟩
    · exact (show Fin 0 from i).elim0
    · obtain rfl := hval s hs
      exact absurd hij (hlt i j)
    · rw [theta_wc]
      refine (ite_eq_left ht).trans ?_
      obtain ⟨-, g2, -, -⟩ := hgaps ω t ht.le
      rw [recipCut_of_le hδ (by rw [← rl_coe]; exact g2), ← rl_coe]
      rfl
  have hQB : IsFilteredBrownianReal 𝓕 (girsanovProcess B θ) (girsanovMeasure P 𝓕 B θ N) :=
    isFilteredBrownianReal_girsanov hBF hprog (abs_thc_le hδ) hreg fun t ω h =>
      ite_eq_right (not_lt.2 ((hTN ω).trans h))
  have hQp : IsProbabilityMeasure (girsanovMeasure P 𝓕 B θ N) :=
    hQB.1.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  have h1 : ∫⁻ ω, ENNReal.ofReal (Z ω) ∂P = 1 := by
    have h2 : girsanovMeasure P 𝓕 B θ N Set.univ = 1 := measure_univ
    rw [girsanovMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h2
    exact h2
  have hc : 0 < u ^ (-qExp γ w) := Real.rpow_pos_of_pos hu _
  have hZm : Measurable Z :=
    ((stronglyMeasurable_doleansDensity (B := B) hprog (abs_thc_le hδ) hreg N).mono (𝓕.le _)).measurable
  calc ∫⁻ ω, ENNReal.ofReal (mcut γ w u δ (D ω) (T ω)) ∂P
      = ∫⁻ ω, ENNReal.ofReal (u ^ (-qExp γ w)) * ENNReal.ofReal (Z ω) ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [hdens] with ω h
        rw [← ENNReal.ofReal_mul hc.le, ← h, mul_div_cancel₀ _ hc.ne']
    _ = ENNReal.ofReal (u ^ (-qExp γ w)) := by
        rw [lintegral_const_mul _ hZm.ennreal_ofReal, h1, mul_one]

/-! ## The maximal inequality -/

attribute [local irreducible] mcut stopS in
/-- **Maximal inequality.** The local martingale of `eq:contactM` reaches the level `b` before the swallowing of `u`
with probability at most `u ^ (-q) / b`. -/
theorem contactM_maximal_proof {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) {u b : ℝ} (hu : 0 < u) (hb : 0 < b) :
    fwdLaw γ w {a | ∃ t : ℝ≥0, (∀ r ≤ t, 0 < gp u (drv a) r) ∧
      b ≤ Real.exp (-∫ r in (0 : ℝ)..t, 2 / (gp u (drv a) r.toNNReal + gap0 (drv a) r.toNNReal) ^ 2) ^ qExp γ w *
        (gp u (drv a) t + gap0 (drv a) t) ^ ((γ ^ 2 - 8 - 2 * (w - 2)) / γ ^ 2) *
        gp u (drv a) t ^ ((w - 2) * (γ ^ 2 - 8 - 2 * (w - 2)) / (2 * γ ^ 2))} ≤
      ENNReal.ofReal (u ^ (-qExp γ w) / b) := by
  have hγ0 : 0 < γ := hγ.1
  have hr : -2 < w - 2 := by linarith
  obtain ⟨Ω, mΩ, P, hP, 𝓕, hrc, B, Y, D, hBF, hBc, hYm, hYl, hD, hD0, hae⟩ := run (sq_pos_of_pos hγ0) hr
  set δ : ℕ → ℝ := fun n => u / ((n : ℝ) + 2) with hδdef
  have hδ : ∀ n, 0 < δ n := fun n => by positivity
  have hδu : ∀ n, δ n < u := fun n => by
    rw [hδdef]; exact div_lt_self hu (by have := n.cast_nonneg (α := ℝ); linarith)
  have hδm : ∀ n m, n ≤ m → δ m ≤ δ n := fun n m h => by
    refine div_le_div_of_nonneg_left hu.le (by positivity) ?_
    have : (n : ℝ) ≤ m := Nat.cast_le.2 h
    linarith
  set T : ℕ → Dr → ℝ≥0 := fun n d => stopS γ w u (δ n) b (hδ n) n d with hTdef
  set M : ℕ → Dr → ℝ := fun n d => mcut γ w u (δ n) d (T n d) with hMdef
  set G : ℕ → Set Stage := fun n => {a | drv a 0 = 0 ∧ b ≤ M n (drv a)} with hGdef
  have hMm : ∀ n, Measurable (M n) := fun n => by
    have h0 : StronglyMeasurable (Function.uncurry fun (t : ℝ≥0) (d : Dr) => mcut γ w u (δ n) d t) :=
      stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable (fun d => continuous_mcut (hδ n) d)
        fun t => (measurable_mcut t).stronglyMeasurable
    have h1 : Measurable fun p : Dr × ℝ≥0 => mcut γ w u (δ n) p.1 p.2 := h0.measurable.comp measurable_swap
    exact h1.comp (measurable_id.prodMk measurable_stopS)
  have hGm : ∀ n, MeasurableSet (G n) := fun n => by
    refine MeasurableSet.inter ?_ ?_
    · exact ((continuous_eval_const (0 : ℝ≥0)).measurable.comp measurable_drv) (measurableSet_singleton 0)
    · exact measurableSet_le measurable_const ((hMm n).comp measurable_drv)
  have hmono : Monotone G := by
    intro n m hnm a ha
    obtain ⟨h0, hbM⟩ := ha
    refine ⟨h0, ?_⟩
    set d := drv a
    have hg : ∀ s ≤ T n d, δ n ≤ gp u d s := fun s hs => gp_le_stop h0 (hδu n) hs
    have hsame : ∀ s ≤ T n d, mcut γ w u (δ m) d s = mcut γ w u (δ n) d s := fun s hs => by
      rw [mcut_eq fun v hv => (hδm n m hnm).trans (hg v (hv.trans hs)),
        mcut_eq fun v hv => hg v (hv.trans hs)]
    have e : T m d = T n d := by
      show stopS γ w u (δ m) b (hδ m) m d = T n d
      unfold stopS
      refine S08F.hit_eq ?_ fun s hs => ?_
      · by_contra h
        have h2 := (stopF_ne.1 h).2.2
        rw [hsame _ le_rfl] at h2
        exact not_lt.2 hbM h2
      · obtain ⟨h1, h2, h3⟩ := stopS_before hs
        refine stopF_ne.2 ⟨h1.trans_le (Nat.cast_le.2 hnm), (hδm n m hnm).trans_lt h2, ?_⟩
        rwa [hsame s hs.le]
    show b ≤ mcut γ w u (δ m) d (T m d)
    rw [e, hsame _ le_rfl]
    exact hbM
  have hG : ∀ n, fwdLaw γ w (G n) ≤ ENNReal.ofReal (u ^ (-qExp γ w) / b) := by
    intro n
    have e : fwdLaw γ w (G n) = P (Y ⁻¹' G n) := by
      rw [show fwdLaw γ w = P.map Y from hYl.symm, Measure.map_apply hYm (hGm n)]
    have h1 := lintegral_mcut (w := w) (δ := δ n) hγ0 hu (hδ n) (hδu n) hBF hBc hr hD hD0
      (hae.mono fun ω h => h.2.2.2.2.2) b n
    have h2 : P (Y ⁻¹' G n) ≤ P {ω | ENNReal.ofReal b ≤ ENNReal.ofReal (M n (D ω))} := by
      refine measure_mono_ae ?_
      filter_upwards [hae] with ω h hω
      show ENNReal.ofReal b ≤ ENNReal.ofReal (M n (D ω))
      rw [h.2.2.2.2.1]
      exact ENNReal.ofReal_le_ofReal hω.2
    have hm : Measurable fun ω => ENNReal.ofReal (M n (D ω)) :=
      ((hMm n).comp (meas_dr mΩ fun v => (hD v).mono (𝓕.le _) le_rfl)).ennreal_ofReal
    rw [e, ENNReal.ofReal_div_of_pos hb, ← h1]
    exact h2.trans (meas_ge_le_lintegral_div hm.aemeasurable (by simpa using hb) ENNReal.ofReal_ne_top)
  have h0 : ∀ᵐ a ∂fwdLaw γ w, drv a 0 = 0 := by
    rw [show fwdLaw γ w = P.map Y from hYl.symm]
    refine (ae_map_iff hYm.aemeasurable
      (((continuous_eval_const (0 : ℝ≥0)).measurable.comp measurable_drv) (measurableSet_singleton 0))).2 ?_
    filter_upwards [hae] with ω h
    show drv (Y ω) 0 = 0
    rw [← h.2.2.2.2.1, hD0]
  refine le_trans (measure_mono_ae (t := ⋃ n, G n) ?_) ?_
  swap
  · rw [hmono.measure_iUnion]; exact iSup_le hG
  filter_upwards [h0] with a ha
  rintro ⟨t, hpos, hbt⟩
  set d := drv a
  obtain ⟨v, hv, hmin⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_isMinOn ⟨0, le_rfl, bot_le⟩
    (gp u d).continuous.continuousOn
  have h1 : ∀ᶠ n : ℕ in atTop, δ n < gp u d v := by
    refine Tendsto.eventually_lt_const (hpos v hv.2) ?_
    exact tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  have h2 : ∀ᶠ n : ℕ in atTop, t < (n : ℝ≥0) := tendsto_natCast_atTop_atTop.eventually_gt_atTop t
  obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
  have hg : ∀ s ≤ t, δ n < gp u d s := fun s hs => hn1.trans_le (hmin ⟨bot_le, hs⟩)
  have hTt : T n d ≤ t := by
    refine stopS_le ?_
    by_contra h
    have h3 := (stopF_ne.1 h).2.2
    rw [mcut_eq fun s hs => (hg s hs).le] at h3
    exact not_lt.2 hbt h3
  refine mem_iUnion.2 ⟨n, ha, ?_⟩
  by_contra h
  exact stopF_ne.2 ⟨hTt.trans_lt hn2, hg _ hTt, not_le.1 h⟩ (stopS_spec (hδ := hδ n))

end MoT.N14
