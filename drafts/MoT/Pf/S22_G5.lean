import MoT.Pf.S22_G5a

/-!
# 22.G5: tilt of the radial motion at its last passage

`R^{v,d}` is `condPosLaw v d`, `T_y = lastVisit x y`. Lemma 4.1, first part, is a premise, `Lemma41Last`. It gives the law of
`T_y` as that of the first zero of `y + √v w_t - d t`; the tilt of that law by `e^{-q T}` changes the drift from `-d` to
`-√(d² + 2 v q)` (Cameron–Martin up to a fixed time, the strong Markov property at the first zero, monotone convergence).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open MoT.Lev
open scoped NNReal ENNReal

namespace MoT.Pf.S22_G5

open MoT.Pf.S22_G5a

/-- Lemma 4.1, first part, for all parameters. -/
def Lemma41Last : Prop := ∀ v d b : ℝ, 0 < v → 0 ≤ d → 0 < b →
  (∀ᵐ x ∂condPosLaw v d, {t | x t = b}.Nonempty ∧ BddAbove {t | x t = b}) ∧
    (condPosLaw v d).map (fun x : C(ℝ≥0, ℝ) => ((lastVisit x b, toC fun u => x (lastVisit x b - u)), toC fun u => x (lastVisit x b + u) - b)) =
      (stoppedLaw v d b).prod (condPosLaw v d)

variable {v d d' q y : ℝ}

theorem measurable_eval₂ : Measurable fun p : HalfPath × ℝ≥0 => p.1 p.2 :=
  continuous_eval.measurable

theorem measurable_toC {α : Type*} [MeasurableSpace α] {f : α → ℝ≥0 → ℝ} (hc : ∀ a, Continuous (f a))
    (hm : ∀ t, Measurable fun a => f a t) : Measurable fun a => toC (f a) := by
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  simp only [toC, dif_pos (hc _), ContinuousMap.coe_mk]
  exact hm t

theorem toC_apply {f : ℝ≥0 → ℝ} (hc : Continuous f) (t : ℝ≥0) : toC f t = f t := by
  simp only [toC, dif_pos hc, ContinuousMap.coe_mk]

/-! ## The stopped path -/

/-- `y + √v w_t - d t`. -/
def X (v d y : ℝ) (w : HalfPath) : HalfPath := ⟨fun t => y + √v * w t + (-d) * t, by fun_prop⟩

theorem X_apply (v d y : ℝ) (w : HalfPath) (t : ℝ≥0) : X v d y w t = y + √v * w t + (-d) * t := rfl

theorem measurable_X (v d y : ℝ) : Measurable (X v d y) :=
  ContinuousMap.measurable_iff_eval.2 fun t =>
    (((ContinuousMap.measurable_eval t).const_mul _).const_add _).add_const _

def stop (x : HalfPath) : HalfPath := ⟨fun u => x (min u (hitZero x)), x.continuous.comp (by fun_prop)⟩

theorem measurable_stop : Measurable stop :=
  ContinuousMap.measurable_iff_eval.2 fun _ =>
    measurable_eval₂.comp (measurable_id.prodMk (measurable_const.min measurable_hitZero))

/-- (lifetime, stopped path). -/
def F (x : HalfPath) : ℝ≥0 × HalfPath := (hitZero x, stop x)

theorem measurable_F : Measurable F := measurable_hitZero.prodMk measurable_stop

theorem stoppedLaw_eq (v d y : ℝ) : stoppedLaw v d y = wiener.map fun w => F (X v d y w) := by
  have e : driftLaw v (-d) y = wiener.map (X v d y) := by
    unfold driftLaw
    congr 1
    funext w
    ext t
    rw [toC_apply (by fun_prop), X_apply]
  have e2 : (fun x : C(ℝ≥0, ℝ) => (hitZero x, toC fun u => x (min u (hitZero x)))) = F := by
    funext x
    refine Prod.ext rfl ?_
    ext u
    exact toC_apply (stop x).continuous u
  unfold stoppedLaw
  rw [e, e2, Measure.map_map measurable_F (measurable_X v d y)]
  rfl

instance (v d y : ℝ) : IsProbabilityMeasure (stoppedLaw v d y) := by
  rw [stoppedLaw_eq]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_F.comp (measurable_X v d y)).aemeasurable).2 inferInstance

instance (v d : ℝ) : IsProbabilityMeasure (condPosLaw v d) := by
  unfold condPosLaw
  refine (Measure.isProbabilityMeasure_map_iff (Measurable.aemeasurable ?_)).2 inferInstance
  refine measurable_toC (fun w => by fun_prop) fun t => ?_
  have h1 : Measurable fun w : HalfPath × HalfPath × HalfPath => w.1 t :=
    (ContinuousMap.measurable_eval t).comp measurable_fst
  have h2 : Measurable fun w : HalfPath × HalfPath × HalfPath => w.2.1 t :=
    (ContinuousMap.measurable_eval t).comp (measurable_fst.comp measurable_snd)
  have h3 : Measurable fun w : HalfPath × HalfPath × HalfPath => w.2.2 t :=
    (ContinuousMap.measurable_eval t).comp (measurable_snd.comp measurable_snd)
  exact ((((h1.const_mul _).add_const _).pow_const 2).add ((h2.pow_const 2).const_mul _)
    |>.add ((h3.pow_const 2).const_mul _)).sqrt

theorem agree {x x' : HalfPath} {n : ℝ≥0} (h : ∀ t ≤ n, x t = x' t) (hx : ∃ t ≤ n, x t = 0) :
    (∃ t ≤ n, x' t = 0) ∧ F x = F x' := by
  obtain ⟨t, htn, ht⟩ := hx
  have h1 : Hits x := ⟨t, ht⟩
  have hn : hitZero x ≤ n := (hitZero_le ht).trans htn
  have h2 : x' (hitZero x) = 0 := by rw [← h _ hn]; exact zero_at_hitZero h1
  have h3 : hitZero x' ≤ hitZero x := hitZero_le h2
  have h4 : x (hitZero x') = 0 := by
    rw [h _ (h3.trans hn)]; exact zero_at_hitZero ⟨_, h2⟩
  have e : hitZero x = hitZero x' := le_antisymm (hitZero_le h4) h3
  refine ⟨⟨_, hn, h2⟩, Prod.ext e ?_⟩
  ext u
  show x (min u (hitZero x)) = x' (min u (hitZero x'))
  rw [← e]
  exact h _ ((min_le_right _ _).trans hn)

/-! ## Change of drift at the first zero -/

/-- The zero is reached by time `n`. -/
def En (v d y : ℝ) (n : ℝ≥0) : Set HalfPath := {w | ∃ t ≤ n, X v d y w t = 0}

def Hd (v d y : ℝ) : Set HalfPath := {w | Hits (X v d y w)}

theorem measurableSet_En (v d y : ℝ) (n : ℝ≥0) : MeasurableSet (En v d y n) :=
  measurable_X v d y (measurableSet_zero_le n)

theorem measurableSet_Hd (v d y : ℝ) : MeasurableSet (Hd v d y) :=
  measurable_X v d y measurableSet_hits

/-- Cameron–Martin up to time `n`, on the event that the zero is reached by then. -/
theorem change_drift (hv : 0 < v) (d d' y : ℝ) (n : ℝ≥0) {Φ : ℝ≥0 × HalfPath → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ w in En v d' y n, Φ (F (X v d' y w)) ∂wiener =
      ∫⁻ w in En v d y n, Φ (F (X v d y w)) *
        ENNReal.ofReal (Real.exp ((d - d') / √v * w n - ((d - d') / √v) ^ 2 * n / 2)) ∂wiener := by
  set α := (d - d') / √v with hα
  have hsv : √v ≠ 0 := (Real.sqrt_pos.2 hv).ne'
  have hsα : √v * α = d - d' := mul_div_cancel₀ _ hsv
  set G : HalfPath → ℝ≥0∞ := (En v d y n).indicator fun w => Φ (F (X v d y w)) with hG
  have hGm : Measurable G :=
    (hΦ.comp (measurable_F.comp (measurable_X v d y))).indicator (measurableSet_En v d y n)
  have hag (w : HalfPath) : ∀ t ≤ n, X v d y (shift α n w) t = X v d' y w t := by
    intro t ht
    show y + √v * (w t + α * (min t n : ℝ≥0)) + (-d) * t = y + √v * w t + (-d') * t
    rw [min_eq_left ht]
    linear_combination (t : ℝ) * hsα
  have key (w : HalfPath) : G (shift α n w) =
      (En v d' y n).indicator (fun w => Φ (F (X v d' y w))) w := by
    by_cases h : shift α n w ∈ En v d y n
    · obtain ⟨h1, h2⟩ := agree (hag w) h
      have h1' : w ∈ En v d' y n := h1
      rw [hG, indicator_of_mem h, indicator_of_mem h1', h2]
    · have h' : w ∉ En v d' y n := fun hw =>
        h (agree (fun t ht => (hag w t ht).symm) hw).1
      rw [hG, indicator_of_notMem h, indicator_of_notMem h']
  have hD : Measurable fun w : HalfPath => ENNReal.ofReal (Real.exp (α * w n - α ^ 2 * n / 2)) := by
    have h : Measurable fun w : HalfPath => w n := ContinuousMap.measurable_eval n
    exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ((h.const_mul α).sub_const _))
  rw [← lintegral_indicator (measurableSet_En v d' y n), ← lintegral_congr key,
    ← lintegral_map hGm (measurable_shift α n), ← cm α n,
    lintegral_withDensity_eq_lintegral_mul _ hD hGm,
    ← lintegral_indicator (measurableSet_En v d y n)]
  refine lintegral_congr fun w => ?_
  by_cases h : w ∈ En v d y n
  · rw [Pi.mul_apply, hG, indicator_of_mem h, indicator_of_mem h, mul_comm]
  · rw [Pi.mul_apply, hG, indicator_of_notMem h, indicator_of_notMem h, mul_zero]

/-- The density at time `n` may be replaced by its value at the first zero. -/
theorem stop_density (hv : 0 < v) (d y α : ℝ) (n : ℝ≥0) {Φ : ℝ≥0 × HalfPath → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ w in En v d y n, Φ (F (X v d y w)) * ENNReal.ofReal (Real.exp (α * w n - α ^ 2 * n / 2)) ∂wiener =
      ∫⁻ w in En v d y n, Φ (F (X v d y w)) *
        ENNReal.ofReal (Real.exp (α * ((d * hitZero (X v d y w) - y) / √v) -
          α ^ 2 * hitZero (X v d y w) / 2)) ∂wiener := by
  have hsv : √v ≠ 0 := (Real.sqrt_pos.2 hv).ne'
  set μ : ℝ := -d / √v with hμ
  set a : ℝ := -y / √v with ha
  set T : HalfPath → ℝ≥0 := fun w => hitZero (X v d y w) with hT
  have hTm : Measurable T := measurable_hitZero.comp (measurable_X v d y)
  have hzero (w : HalfPath) (t : ℝ≥0) : X v d y w t = 0 ↔ w t + μ * t = a := by
    have e : X v d y w t = √v * (w t + μ * t - a) := by
      rw [X_apply, hμ, ha]; field_simp; ring
    rw [e, mul_eq_zero, sub_eq_zero]
    simp [hsv]
  set S : HalfPath → HalfPath := fun w =>
    ⟨fun t => stop (X v d y w) t / √v + a, by fun_prop⟩ with hS
  set Q : HalfPath → HalfPath := fun w =>
    ⟨fun u => w (T w + u) - w (T w), (w.continuous.comp (by fun_prop)).sub continuous_const⟩ with hQ
  have hSm : Measurable S := by
    refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
    exact ((((ContinuousMap.measurable_eval t).comp
      (measurable_stop.comp (measurable_X v d y))).div_const _).add_const _)
  have hQm : Measurable Q := by
    refine ContinuousMap.measurable_iff_eval.2 fun u => ?_
    exact (measurable_eval₂.comp (measurable_id.prodMk (hTm.add_const u))).sub
      (measurable_eval₂.comp (measurable_id.prodMk hTm))
  have sm := strong_markov μ a (measurableSet_Hd v d y) T S Q hSm hQm
    (ae_of_all _ fun w => exists_congr fun t => hzero w t)
    (ae_of_all _ fun w => congrArg sInf (Set.ext fun t => hzero w t))
    (ae_of_all _ fun w t => by
      show (y + √v * w (min t (T w)) + (-d) * (min t (T w) : ℝ≥0)) / √v + a = _
      rw [hμ, ha]; field_simp; ring)
    (ae_of_all _ fun w u => rfl)
  -- the stopped path and its lifetime are read from `S`
  set R : HalfPath → HalfPath := fun s => ⟨fun t => √v * (s t - a), by fun_prop⟩ with hR
  have hRm : Measurable R :=
    ContinuousMap.measurable_iff_eval.2 fun t =>
      ((ContinuousMap.measurable_eval t).sub_const _).const_mul _
  have hRS (w : HalfPath) : R (S w) = stop (X v d y w) := by
    ext t
    show √v * (stop (X v d y w) t / √v + a - a) = _
    rw [add_sub_cancel_right, mul_div_cancel₀ _ hsv]
  have hstopT (w : HalfPath) (h : Hits (X v d y w)) : hitZero (stop (X v d y w)) = T w := by
    have h1 : stop (X v d y w) (T w) = 0 := by
      show X v d y w (min (T w) (T w)) = 0
      rw [min_self]; exact zero_at_hitZero h
    refine le_antisymm (hitZero_le h1) ?_
    have h2 : X v d y w (min (hitZero (stop (X v d y w))) (T w)) = 0 :=
      zero_at_hitZero (x := stop (X v d y w)) ⟨_, h1⟩
    exact (hitZero_le h2).trans (min_le_left _ _)
  set e : ℝ≥0 → ℝ≥0∞ := fun τ =>
    ENNReal.ofReal (Real.exp (α * ((d * τ - y) / √v) - α ^ 2 * τ / 2)) with he
  have hem : Measurable e := by rw [he]; fun_prop
  set τ : HalfPath → ℝ≥0 := fun s => hitZero (R s) with hτ
  have hτm : Measurable τ := measurable_hitZero.comp hRm
  set W : HalfPath → ℝ≥0∞ :=
    {s | τ s ≤ n}.indicator fun s => Φ (τ s, R s) * e (τ s) with hW
  have hWm : Measurable W :=
    ((hΦ.comp (hτm.prodMk hRm)).mul (hem.comp hτm)).indicator (measurableSet_le hτm measurable_const)
  set M : HalfPath × HalfPath → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (Real.exp (α * p.2 (n - τ p.1) - α ^ 2 * (n - τ p.1 : ℝ≥0) / 2)) with hM
  have hMm : Measurable M := by
    have h1 : Measurable fun p : HalfPath × HalfPath => n - τ p.1 :=
      measurable_const.sub (hτm.comp measurable_fst)
    have h2 : Measurable fun p : HalfPath × HalfPath => p.2 (n - τ p.1) :=
      measurable_eval₂.comp (measurable_snd.prodMk h1)
    rw [hM]; fun_prop
  -- on the event, both integrands are functions of `(S, Q)`
  have hEn (w : HalfPath) : w ∈ En v d y n ↔ w ∈ Hd v d y ∧ T w ≤ n := by
    constructor
    · rintro ⟨t, htn, ht⟩
      exact ⟨⟨t, ht⟩, (hitZero_le ht).trans htn⟩
    · rintro ⟨h, hn⟩
      exact ⟨_, hn, zero_at_hitZero h⟩
  have hτS (w : HalfPath) (h : Hits (X v d y w)) : τ (S w) = T w := by
    show hitZero (R (S w)) = T w
    rw [hRS, hstopT w h]
  have hWS (w : HalfPath) (h : w ∈ Hd v d y) :
      W (S w) = {w | T w ≤ n}.indicator (fun w => Φ (F (X v d y w)) * e (T w)) w := by
    by_cases hn : T w ≤ n
    · have h1 : S w ∈ {s | τ s ≤ n} := by show τ (S w) ≤ n; rw [hτS w h]; exact hn
      have h2 : w ∈ {w | T w ≤ n} := hn
      rw [hW, indicator_of_mem h1, indicator_of_mem h2, hτS w h, hRS]
      rfl
    · have h1 : S w ∉ {s | τ s ≤ n} := by show ¬τ (S w) ≤ n; rw [hτS w h]; exact hn
      have h2 : w ∉ {w | T w ≤ n} := hn
      rw [hW, indicator_of_notMem h1, indicator_of_notMem h2]
  have hR1 : ∫⁻ w in En v d y n, Φ (F (X v d y w)) * e (T w) ∂wiener =
      ∫⁻ w in Hd v d y, W (S w) ∂wiener := by
    rw [← lintegral_indicator (measurableSet_En v d y n), ← lintegral_indicator (measurableSet_Hd v d y)]
    refine lintegral_congr fun w => ?_
    by_cases h : w ∈ Hd v d y
    · rw [indicator_of_mem h, hWS w h]
      by_cases hn : T w ≤ n
      · have h1 : w ∈ En v d y n := (hEn w).2 ⟨h, hn⟩
        have h2 : w ∈ {w | T w ≤ n} := hn
        rw [indicator_of_mem h1, indicator_of_mem h2]
      · have h1 : w ∉ En v d y n := fun h' => hn ((hEn w).1 h').2
        have h2 : w ∉ {w | T w ≤ n} := hn
        rw [indicator_of_notMem h1, indicator_of_notMem h2]
    · have h1 : w ∉ En v d y n := fun h' => h ((hEn w).1 h').1
      rw [indicator_of_notMem h, indicator_of_notMem h1]
  have hL : ∫⁻ w in En v d y n, Φ (F (X v d y w)) *
        ENNReal.ofReal (Real.exp (α * w n - α ^ 2 * n / 2)) ∂wiener =
      ∫⁻ w in Hd v d y, W (S w) * M (S w, Q w) ∂wiener := by
    rw [← lintegral_indicator (measurableSet_En v d y n), ← lintegral_indicator (measurableSet_Hd v d y)]
    refine lintegral_congr fun w => ?_
    by_cases h : w ∈ Hd v d y
    · rw [indicator_of_mem h, hWS w h]
      by_cases hn : T w ≤ n
      · have h1 : w ∈ En v d y n := (hEn w).2 ⟨h, hn⟩
        have h2 : w ∈ {w | T w ≤ n} := hn
        rw [indicator_of_mem h1, indicator_of_mem h2, mul_assoc]
        congr 1
        have hzT : w (T w) + μ * (T w : ℝ≥0) = a := (hzero w _).1 (zero_at_hitZero h)
        have hwT : w (T w) = (d * T w - y) / √v := by
          have : w (T w) = a - μ * (T w : ℝ≥0) := by linear_combination hzT
          rw [this, hμ, ha]; field_simp; ring
        have hQn : Q w (n - T w) = w n - w (T w) := by
          show w (T w + (n - T w)) - w (T w) = _
          rw [add_tsub_cancel_of_le hn]
        simp only [hM, he, hτS w h]
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, hQn, ← hwT, NNReal.coe_sub hn]
        congr 2
        ring
      · have h1 : w ∉ En v d y n := fun h' => hn ((hEn w).1 h').2
        have h2 : w ∉ {w | T w ≤ n} := hn
        rw [indicator_of_notMem h1, indicator_of_notMem h2, zero_mul]
    · have h1 : w ∉ En v d y n := fun h' => h ((hEn w).1 h').1
      rw [indicator_of_notMem h, indicator_of_notMem h1]
  have hKm : Measurable fun p : HalfPath × HalfPath => W p.1 * M p := (hWm.comp measurable_fst).mul hMm
  have h1 : ∫⁻ w in Hd v d y, W (S w) * M (S w, Q w) ∂wiener = ∫⁻ w in Hd v d y, W (S w) ∂wiener := by
    rw [← lintegral_map (f := fun p : HalfPath × HalfPath => W p.1 * M p)
      (g := fun w => (S w, Q w)) hKm (hSm.prodMk hQm), sm, lintegral_prod _ hKm.aemeasurable,
      ← lintegral_map hWm hSm]
    refine lintegral_congr fun s => ?_
    have hmg : ∫⁻ g, M (s, g) ∂wiener = 1 := lintegral_mgf α (n - τ s)
    rw [lintegral_const_mul (W s) (f := fun g => M (s, g)) (hMm.comp measurable_prodMk_left), hmg,
      mul_one]
  rw [hL, h1, ← hR1]

/-- The change of drift from `-d` to `-d'` at the first zero, for `d'² = d² + 2 v q`. -/
theorem hit_tilt (hv : 0 < v) (hq : d' ^ 2 = d ^ 2 + 2 * v * q) (y : ℝ) {Φ : ℝ≥0 × HalfPath → ℝ≥0∞}
    (hΦ : Measurable Φ) :
    ∫⁻ w in Hd v d' y, Φ (F (X v d' y w)) ∂wiener =
      ENNReal.ofReal (Real.exp ((d' - d) * y / v)) *
        ∫⁻ w in Hd v d y, Φ (F (X v d y w)) * ENNReal.ofReal (Real.exp (-q * hitZero (X v d y w))) ∂wiener := by
  have hsv : √v ≠ 0 := (Real.sqrt_pos.2 hv).ne'
  have hvv : √v ^ 2 = v := Real.sq_sqrt hv.le
  have hU (d : ℝ) : Hd v d y = ⋃ n : ℕ, En v d y n := by
    ext w
    constructor
    · rintro ⟨t, ht⟩
      obtain ⟨n, hn⟩ := exists_nat_ge t
      exact mem_iUnion.2 ⟨n, t, hn, ht⟩
    · intro h
      obtain ⟨n, t, _, ht⟩ := mem_iUnion.1 h
      exact ⟨t, ht⟩
  have hmono (d : ℝ) : Monotone fun n : ℕ => En v d y n := fun m n h w ⟨t, ht, h0⟩ =>
    ⟨t, ht.trans (Nat.cast_le.2 h), h0⟩
  rw [hU d', hU d, setLIntegral_iUnion_of_directed _ (hmono d').directed_le,
    setLIntegral_iUnion_of_directed _ (hmono d).directed_le, ENNReal.mul_iSup]
  refine iSup_congr fun n => ?_
  rw [change_drift hv d d' y n hΦ, stop_density hv d y _ n hΦ,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun w => ?_
  rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  congr 3
  have hv' : v ≠ 0 := hv.ne'
  have e1 : (d - d') / √v * ((d * hitZero (X v d y w) - y) / √v) =
      (d - d') * (d * hitZero (X v d y w) - y) / v := by
    rw [div_mul_div_comm, ← sq, hvv]
  have e2 : ((d - d') / √v) ^ 2 = (d - d') ^ 2 / v := by rw [div_pow, hvv]
  rw [e1, e2]
  field_simp
  linear_combination -(hitZero (X v d y w) : ℝ) * hq

theorem ae_hits_pos (hd : 0 < d) (hy : 0 < y) : ∀ᵐ w ∂wiener, w ∈ Hd v d y := by
  filter_upwards [ae_zero, ae_lln] with w h0 hl
  have h1 : Tendsto (fun t : ℝ≥0 => (t : ℝ)⁻¹ * y + √v * ((t : ℝ)⁻¹ * w t) - d) atTop (𝓝 (-d)) := by
    have hi : Tendsto (fun t : ℝ≥0 => (t : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (NNReal.tendsto_coe_atTop.2 tendsto_id)
    have := ((hi.mul_const y).add (hl.const_mul √v)).sub_const d
    simpa using this
  obtain ⟨t, ht, htpos⟩ :=
    ((h1.eventually_lt_const (neg_lt_zero.2 hd)).and (eventually_gt_atTop (0 : ℝ≥0))).exists
  have htR : (0 : ℝ) < t := NNReal.coe_pos.2 htpos
  have hxt : X v d y w t < 0 := by
    have e : X v d y w t = (t : ℝ) * ((t : ℝ)⁻¹ * y + √v * ((t : ℝ)⁻¹ * w t) - d) := by
      rw [X_apply]; field_simp; ring
    rw [e]
    exact mul_neg_of_pos_of_neg htR ht
  have hx0 : 0 < X v d y w 0 := by
    rw [X_apply, h0]; simpa using hy
  obtain ⟨s, _, hs⟩ := intermediate_value_Icc' (zero_le : (0 : ℝ≥0) ≤ t)
    (X v d y w).continuous.continuousOn (show (0 : ℝ) ∈ Icc (X v d y w t) (X v d y w 0) from
      ⟨hxt.le, hx0.le⟩)
  exact ⟨s, hs⟩

/-- The zero is reached also for `d = 0`: let `q → 0` in the Laplace transform. -/
theorem ae_hits (hv : 0 < v) (hd : 0 ≤ d) (hy : 0 < y) : ∀ᵐ w ∂wiener, w ∈ Hd v d y := by
  have hle (q : ℝ) (hq : 0 < q) :
      ENNReal.ofReal (Real.exp (-((√(d ^ 2 + 2 * v * q) - d) * y / v))) ≤ wiener (Hd v d y) := by
    set d' := √(d ^ 2 + 2 * v * q) with hd'
    have hpos : 0 < d ^ 2 + 2 * v * q := by positivity
    have hd'0 : 0 < d' := Real.sqrt_pos.2 hpos
    have h := hit_tilt (d := d) (d' := d') (q := q) hv (Real.sq_sqrt hpos.le) y
      (Φ := fun _ => 1) measurable_const
    have h1 : wiener (Hd v d' y) = 1 :=
      (mem_ae_iff_prob_eq_one (measurableSet_Hd v d' y)).1 (ae_hits_pos hd'0 hy)
    rw [setLIntegral_one, h1] at h
    have h2 : ∫⁻ w in Hd v d y, 1 * ENNReal.ofReal (Real.exp (-q * hitZero (X v d y w))) ∂wiener
        ≤ wiener (Hd v d y) := by
      refine (lintegral_mono fun w => ?_).trans_eq (setLIntegral_one _)
      rw [one_mul, ENNReal.ofReal_le_one, Real.exp_le_one_iff, neg_mul, neg_nonpos]
      exact mul_nonneg hq.le (NNReal.coe_nonneg _)
    have h3 := h.trans_le (mul_le_mul_right h2 _)
    have h4 := mul_le_mul_right h3 (ENNReal.ofReal (Real.exp (-((d' - d) * y / v))))
    rwa [mul_one, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
      neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul] at h4
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal
      (Real.exp (-((√(d ^ 2 + 2 * v * (1 / (n + 1))) - d) * y / v)))) atTop (𝓝 1) := by
    have hc : Continuous fun q : ℝ => ENNReal.ofReal
        (Real.exp (-((√(d ^ 2 + 2 * v * q) - d) * y / v))) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    have h := (hc.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have e : ENNReal.ofReal (Real.exp (-((√(d ^ 2 + 2 * v * 0) - d) * y / v))) = 1 := by
      rw [mul_zero, add_zero, Real.sqrt_sq hd]
      simp
    rwa [e] at h
  have h1 : (1 : ℝ≥0∞) ≤ wiener (Hd v d y) :=
    le_of_tendsto' hlim fun n => hle _ (by positivity)
  exact (mem_ae_iff_prob_eq_one (measurableSet_Hd v d y)).2 (le_antisymm prob_le_one h1)

/-- The law of (lifetime, path) tilted by `e^{-q T}`. -/
theorem stopped_tilt (hv : 0 < v) (hd : 0 ≤ d) (hq : 0 < q) (hy : 0 < y) {Φ : ℝ≥0 × HalfPath → ℝ≥0∞}
    (hΦ : Measurable Φ) :
    ∫⁻ p, Φ p ∂stoppedLaw v (√(d ^ 2 + 2 * v * q)) y =
      ENNReal.ofReal (Real.exp ((√(d ^ 2 + 2 * v * q) - d) * y / v)) *
        ∫⁻ p, Φ p * ENNReal.ofReal (Real.exp (-q * p.1)) ∂stoppedLaw v d y := by
  set d' := √(d ^ 2 + 2 * v * q) with hd'
  have hpos : 0 < d ^ 2 + 2 * v * q := by positivity
  have hd'0 : 0 < d' := Real.sqrt_pos.2 hpos
  have hΨ : Measurable fun p : ℝ≥0 × HalfPath => Φ p * ENNReal.ofReal (Real.exp (-q * p.1)) := by
    fun_prop
  have hm (d : ℝ) : Measurable fun w => F (X v d y w) := measurable_F.comp (measurable_X v d y)
  rw [stoppedLaw_eq, stoppedLaw_eq, lintegral_map hΦ (hm d'), lintegral_map hΨ (hm d)]
  have h := hit_tilt (d := d) (d' := d') (q := q) hv (Real.sq_sqrt hpos.le) y hΦ
  rwa [Measure.restrict_eq_self_of_ae_mem (ae_hits_pos hd'0 hy),
    Measure.restrict_eq_self_of_ae_mem (ae_hits hv hd hy)] at h

theorem stopped_withDensity (hv : 0 < v) (hd : 0 ≤ d) (hq : 0 < q) (hy : 0 < y) :
    (stoppedLaw v d y).withDensity (fun p => ENNReal.ofReal
        (Real.exp (-q * p.1) / Real.exp (-(√(d ^ 2 + 2 * v * q) - d) * y / v))) =
      stoppedLaw v (√(d ^ 2 + 2 * v * q)) y := by
  refine Measure.ext fun s hs => ?_
  have h := stopped_tilt hv hd hq hy (Φ := s.indicator 1) (measurable_one.indicator hs)
  rw [lintegral_indicator_one hs] at h
  rw [withDensity_apply _ hs, h, ← lintegral_indicator hs,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun p => ?_
  by_cases hp : p ∈ s
  · rw [indicator_of_mem hp, indicator_of_mem hp, Pi.one_apply, one_mul,
      ← ENNReal.ofReal_mul (Real.exp_nonneg _), neg_mul (√(d ^ 2 + 2 * v * q) - d), neg_div,
      Real.exp_neg (_ / v), div_inv_eq_mul, mul_comm]
  · rw [indicator_of_notMem hp, indicator_of_notMem hp, zero_mul, mul_zero]

/-! ## The theorems -/

theorem measurableSet_visit_after (y : ℝ) (s : ℝ≥0) : MeasurableSet {x : HalfPath | ∃ t, s < t ∧ x t = y} := by
  have h (a m : ℝ≥0) : MeasurableSet {x : HalfPath | ∃ t, a ≤ t ∧ t ≤ a + m ∧ x t = y} := by
    set g : HalfPath → HalfPath := fun x =>
      ⟨fun t => x (a + t) - y, (x.continuous.comp (by fun_prop)).sub continuous_const⟩ with hg
    have hgm : Measurable g :=
      ContinuousMap.measurable_iff_eval.2 fun t => (ContinuousMap.measurable_eval (a + t)).sub_const y
    have e : {x : HalfPath | ∃ t, a ≤ t ∧ t ≤ a + m ∧ x t = y} = g ⁻¹' {x | ∃ t ≤ m, x t = 0} := by
      ext x
      constructor
      · rintro ⟨t, ha, hm, hx⟩
        refine ⟨t - a, tsub_le_iff_left.2 hm, ?_⟩
        show x (a + (t - a)) - y = 0
        rw [add_tsub_cancel_of_le ha, hx, sub_self]
      · rintro ⟨t, hm, hx⟩
        exact ⟨a + t, le_self_add, add_le_add le_rfl hm, sub_eq_zero.1 hx⟩
    rw [e]
    exact hgm (measurableSet_zero_le m)
  have e : {x : HalfPath | ∃ t, s < t ∧ x t = y} =
      ⋃ n : ℕ, ⋃ m : ℕ, {x | ∃ t, s + 1 / (n + 1) ≤ t ∧ t ≤ s + 1 / (n + 1) + m ∧ x t = y} := by
    ext x
    simp only [mem_iUnion, mem_setOf_eq]
    constructor
    · rintro ⟨t, ht, hx⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (K := ℝ≥0) (tsub_pos_of_lt ht)
      obtain ⟨m, hm⟩ := exists_nat_ge t
      refine ⟨n, m, t, ?_, hm.trans le_add_self, hx⟩
      exact (add_le_add le_rfl hn.le).trans_eq (add_tsub_cancel_of_le ht.le)
    · rintro ⟨n, m, t, ht, _, hx⟩
      exact ⟨t, lt_of_lt_of_le (lt_add_of_pos_right s (by positivity)) ht, hx⟩
  rw [e]
  exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun m => h _ _

theorem measurable_lastVisit (y : ℝ) : Measurable fun x : HalfPath => lastVisit x y := by
  have hB : MeasurableSet {x : HalfPath | BddAbove {t | x t = y}} := by
    have e : {x : HalfPath | BddAbove {t | x t = y}} =
        ⋃ k : ℕ, {x | ∃ t, (k : ℝ≥0) < t ∧ x t = y}ᶜ := by
      ext x
      simp only [mem_iUnion, mem_compl_iff, mem_setOf_eq, not_exists, not_and]
      constructor
      · rintro ⟨b, hb⟩
        obtain ⟨k, hk⟩ := exists_nat_ge b
        exact ⟨k, fun t ht hx => (((hb hx).trans hk).trans_lt ht).false⟩
      · rintro ⟨k, hk⟩
        exact ⟨k, fun t hx => not_lt.1 fun ht => hk t ht hx⟩
    rw [e]
    exact MeasurableSet.iUnion fun k => (measurableSet_visit_after y k).compl
  refine measurable_of_Iic fun s => ?_
  have e : (fun x : HalfPath => lastVisit x y) ⁻¹' Iic s =
      {x | BddAbove {t | x t = y}}ᶜ ∪ {x | ∃ t, s < t ∧ x t = y}ᶜ := by
    ext x
    simp only [mem_preimage, mem_Iic, mem_union, mem_compl_iff, mem_setOf_eq, lastVisit]
    by_cases hb : BddAbove {t | x t = y}
    · simp only [hb, not_true_eq_false, false_or, not_exists, not_and]
      constructor
      · intro h t ht hx
        exact (((le_csSup hb hx).trans h).trans_lt ht).false
      · intro h
        exact csSup_le' fun t hx => not_lt.1 fun ht => h t ht hx
    · simp only [hb, not_false_eq_true, true_or, iff_true]
      rw [csSup_of_not_bddAbove hb, csSup_empty]
      exact bot_le
  rw [e]
  exact hB.compl.union (measurableSet_visit_after y s).compl

/-- The function of Lemma 4.1. -/
def M (y : ℝ) (x : HalfPath) : (ℝ≥0 × HalfPath) × HalfPath :=
  ((lastVisit x y, toC fun u => x (lastVisit x y - u)), toC fun u => x (lastVisit x y + u) - y)

theorem map_M (h41 : Lemma41Last) (hv : 0 < v) (hd : 0 ≤ d) (hy : 0 < y) :
    (condPosLaw v d).map (M y) = (stoppedLaw v d y).prod (condPosLaw v d) :=
  (h41 v d y hv hd hy).2

theorem measurable_M (y : ℝ) : Measurable (M y) := by
  have hl := measurable_lastVisit y
  have he (f : HalfPath → ℝ≥0) (hf : Measurable f) : Measurable fun x : HalfPath => x (f x) :=
    measurable_eval₂.comp (measurable_id.prodMk hf)
  refine (hl.prodMk ?_).prodMk ?_
  · exact measurable_toC (fun x => x.continuous.comp (by fun_prop)) fun u => he _ (hl.sub_const u)
  · exact measurable_toC (fun x => (x.continuous.comp (by fun_prop)).sub continuous_const)
      fun u => (he _ (hl.add_const u)).sub_const y

theorem map_M_fst (h41 : Lemma41Last) (hv : 0 < v) (hd : 0 ≤ d) (hy : 0 < y) :
    (condPosLaw v d).map (fun x => (M y x).1) = stoppedLaw v d y := by
  have h : (fun x => (M y x).1) = Prod.fst ∘ M y := rfl
  rw [h, ← AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
    (measurable_M y).aemeasurable, map_M h41 hv hd hy, Measure.map_fst_prod, measure_univ, one_smul]

/-- The Laplace transform of the last passage time. -/
theorem laplace_lastVisit (h41 : Lemma41Last) {v d q y : ℝ} (hv : 0 < v) (hd : 0 ≤ d) (hq : 0 < q) (hy : 0 < y) :
    ∫ x, Real.exp (-q * (lastVisit x y : ℝ)) ∂condPosLaw v d = Real.exp (-(Real.sqrt (d ^ 2 + 2 * v * q) - d) * y / v) := by
  have hm : AEMeasurable (fun x => (M y x).1) (condPosLaw v d) := (measurable_M y).fst.aemeasurable
  have hf : Measurable fun p : ℝ≥0 × HalfPath => Real.exp (-q * p.1) := by fun_prop
  have h1 : ∫ x, Real.exp (-q * (lastVisit x y : ℝ)) ∂condPosLaw v d =
      ∫ p, Real.exp (-q * p.1) ∂stoppedLaw v d y := by
    rw [← map_M_fst h41 hv hd hy, integral_map hm hf.aestronglyMeasurable]
    rfl
  have h2 := stopped_tilt hv hd hq hy (Φ := fun _ => 1) measurable_const
  simp only [lintegral_one, measure_univ, one_mul] at h2
  have h3 := congrArg ENNReal.toReal h2
  rw [ENNReal.toReal_one, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)] at h3
  rw [h1, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => Real.exp_nonneg _)
    hf.aestronglyMeasurable, neg_mul, neg_div, Real.exp_neg]
  exact eq_inv_of_mul_eq_one_right h3.symm

/-- Under the density `e^{-q T_y} / E e^{-q T_y}`: up to `T_y` the path is `R^{v,d'}` up to its last visit to `y`, and the
path after `T_y`, less `y`, is an independent `R^{v,d}`. -/
theorem tilt_lastVisit (h41 : Lemma41Last) {v d q y : ℝ} (hv : 0 < v) (hd : 0 ≤ d) (hq : 0 < q) (hy : 0 < y) :
    ((condPosLaw v d).withDensity fun x => ENNReal.ofReal
          (Real.exp (-q * (lastVisit x y : ℝ)) / Real.exp (-(Real.sqrt (d ^ 2 + 2 * v * q) - d) * y / v))).map
        (fun x : C(ℝ≥0, ℝ) => ((lastVisit x y, toC fun u => x (min u (lastVisit x y))), toC fun u => x (lastVisit x y + u) - y)) =
      ((condPosLaw v (Real.sqrt (d ^ 2 + 2 * v * q))).map
          (fun x : C(ℝ≥0, ℝ) => (lastVisit x y, toC fun u => x (min u (lastVisit x y))))).prod (condPosLaw v d) := by
  set d' := √(d ^ 2 + 2 * v * q) with hd'
  have hd'0 : 0 ≤ d' := Real.sqrt_nonneg _
  set g : ℝ≥0 × HalfPath → ℝ≥0∞ := fun p => ENNReal.ofReal
    (Real.exp (-q * p.1) / Real.exp (-(d' - d) * y / v)) with hg
  have hgm : Measurable g := by rw [hg]; fun_prop
  -- the part before `T`, read forwards, from (lifetime, reversed path)
  set Ψ : ℝ≥0 × HalfPath → ℝ≥0 × HalfPath := fun p =>
    (p.1, ⟨fun u => p.2 (p.1 - u), p.2.continuous.comp (by fun_prop)⟩) with hΨ
  have hΨm : Measurable Ψ := by
    refine measurable_fst.prodMk (ContinuousMap.measurable_iff_eval.2 fun u => ?_)
    exact measurable_eval₂.comp (measurable_snd.prodMk (measurable_fst.sub_const u))
  have hpre (x : HalfPath) : (lastVisit x y, toC fun u => x (min u (lastVisit x y))) = Ψ (M y x).1 := by
    have h1 : Continuous fun u => x (lastVisit x y - u) := x.continuous.comp (by fun_prop)
    have h2 : Continuous fun u => x (min u (lastVisit x y)) := x.continuous.comp (by fun_prop)
    refine Prod.ext rfl ?_
    ext u
    show toC (fun u => x (min u (lastVisit x y))) u =
      toC (fun u => x (lastVisit x y - u)) (lastVisit x y - u)
    rw [toC_apply h1, toC_apply h2, tsub_tsub_eq_min, min_comm]
  have hfun : (fun x : C(ℝ≥0, ℝ) => ((lastVisit x y, toC fun u => x (min u (lastVisit x y))),
      toC fun u => x (lastVisit x y + u) - y)) = Prod.map Ψ id ∘ M y :=
    funext fun x => Prod.ext (hpre x) rfl
  have hMm : AEMeasurable (M y) (condPosLaw v d) := (measurable_M y).aemeasurable
  have hdens : (fun x : C(ℝ≥0, ℝ) => ENNReal.ofReal
      (Real.exp (-q * (lastVisit x y : ℝ)) / Real.exp (-(d' - d) * y / v))) =
      fun x => g (M y x).1 := rfl
  have hwd : ((condPosLaw v d).withDensity fun x => g (M y x).1).map (M y) =
      ((condPosLaw v d).map (M y)).withDensity fun p => g p.1 := by
    have hMm' : AEMeasurable (M y) ((condPosLaw v d).withDensity fun x => g (M y x).1) :=
      hMm.mono_ac (withDensity_absolutelyContinuous _ _)
    refine Measure.ext fun s hs => ?_
    have hgs : Measurable (s.indicator fun p : (ℝ≥0 × HalfPath) × HalfPath => g p.1) :=
      (hgm.comp measurable_fst).indicator hs
    rw [Measure.map_apply_of_aemeasurable hMm' hs, withDensity_apply _ hs, ← lintegral_indicator hs,
      lintegral_map' hgs.aemeasurable hMm,
      withDensity_apply₀ _ (hMm.nullMeasurableSet_preimage hs),
      ← lintegral_indicator₀ (hMm.nullMeasurableSet_preimage hs)]
    rfl
  have hR : (condPosLaw v d').map (fun x : C(ℝ≥0, ℝ) => (lastVisit x y, toC fun u => x (min u (lastVisit x y)))) =
      (stoppedLaw v d' y).map Ψ := by
    have h : (fun x : C(ℝ≥0, ℝ) => (lastVisit x y, toC fun u => x (min u (lastVisit x y)))) =
        Ψ ∘ fun x => (M y x).1 := funext hpre
    rw [h, ← AEMeasurable.map_map_of_aemeasurable hΨm.aemeasurable
      (measurable_M y).fst.aemeasurable, map_M_fst h41 hv hd'0 hy]
  have hMw : AEMeasurable (M y) ((condPosLaw v d).withDensity fun x => g (M y x).1) :=
    hMm.mono_ac (withDensity_absolutelyContinuous _ _)
  rw [hfun, hdens, ← AEMeasurable.map_map_of_aemeasurable (hΨm.prodMap measurable_id).aemeasurable hMw,
    hwd, map_M h41 hv hd hy, ← prod_withDensity_left hgm, stopped_withDensity hv hd hq hy, hR,
    ← Measure.map_prod_map _ _ hΨm measurable_id, Measure.map_id]

end MoT.Pf.S22_G5
