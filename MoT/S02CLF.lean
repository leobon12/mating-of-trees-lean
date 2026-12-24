import MoT.S02CLD

/-!
# 2.coneLim, part F: the transformed motion stays near the vertex for a short time

`doob`: for the motion from `y` transformed by `h`, a bound for the probability to pass the distance `ε` before the age `a ≤ 1`. It is Doob's maximal
inequality for the martingale `V_{a-u}(x_u)`, `V_b = h - T_b`, where `T_b = P_b (h e^{-|·|²/2})` is explicit (2.C2).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev InteractingSLE
open scoped NNReal ENNReal Real

namespace MoT.S02CL

open MoT.S24N5A MoT.S02C10B MoT.Sec2C8b MoT.Pf.S02_C2i MoT.Pf.S02_C2ii MoT.Pf.S02_C2iii

variable {θ : ℝ}

/-- `h` with values in `[0,∞]`. -/
abbrev hh (θ : ℝ) (y : ℂ) : ℝ≥0∞ := ENNReal.ofReal (harm (π / θ) y)

lemma measurable_hh (θ : ℝ) : Measurable (hh θ) := (measurable_harm _).ennreal_ofReal

/-- `T_b = P_b (h e^{-|·|²/2})`. -/
def Tf (θ b : ℝ) (y : ℂ) : ℝ := (1 + b) ^ (-1 - π / θ) * harm (π / θ) y * Real.exp (-‖y‖ ^ 2 / (2 * (1 + b)))

lemma Tf_eq (θ b : ℝ) (y : ℂ) : Tf θ b y = testFn (π / θ) 1 b y := by
  rw [Tf, testFn, harm, one_mul]
  have : -1 * ‖y‖ ^ 2 = -‖y‖ ^ 2 := by ring
  rw [this]; ring

lemma Tf_pos (hθ : θ ∈ Ioo 0 π) {b : ℝ} (hb : 0 ≤ b) {y : ℂ} (hy : y ∈ Lev.sector θ) : 0 < Tf θ b y := by
  have := Pf.S02_C3.harm_pos hθ hy
  unfold Tf
  positivity

lemma Tf_le (hθ : θ ∈ Ioo 0 π) {b : ℝ} (hb : 0 ≤ b) {y : ℂ} (hy : y ∈ Lev.sector θ) :
    Tf θ b y ≤ harm (π / θ) y * Real.exp (-‖y‖ ^ 2 / (2 * (1 + b))) := by
  have h0 := (Pf.S02_C3.harm_pos hθ hy).le
  have hp := Pf.S02_C1.expo_pos hθ
  have h1 : (1 + b) ^ (-1 - π / θ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left h0 h1) (Real.exp_pos _).le

lemma Tf_le_harm (hθ : θ ∈ Ioo 0 π) {b : ℝ} (hb : 0 ≤ b) {y : ℂ} (hy : y ∈ Lev.sector θ) : Tf θ b y ≤ harm (π / θ) y := by
  refine (Tf_le hθ hb hy).trans (mul_le_of_le_one_right (Pf.S02_C3.harm_pos hθ hy).le (Real.exp_le_one_iff.2 ?_))
  exact div_nonpos_of_nonpos_of_nonneg (by linarith [sq_nonneg ‖y‖]) (by linarith)

lemma ker_Tf (hθ : θ ∈ Ioo 0 π) {t b : ℝ} (ht : 0 < t) (hb : 0 ≤ b) {y : ℂ} (hy : y ∈ Lev.sector θ) :
    ∫⁻ z in Lev.sector θ, ENNReal.ofReal (coneKernel θ t y z) * ENNReal.ofReal (Tf θ b z) = ENNReal.ofReal (Tf θ (b + t) y) := by
  have h1b : 0 < 1 + b := by linarith
  have h := integral_coneKernel_testFn (d := 1 / (1 + 1 * b)) hθ ht (by rw [one_mul]; positivity) 1 le_rfl hy
  simp only [Nat.cast_one, one_mul] at h
  have e : ∀ z, coneKernel θ t y z * Tf θ b z = (1 + b) ^ (-1 - π / θ) * (coneKernel θ t y z * testFn (π / θ) (1 / (1 + b)) 0 z) := fun z => by
    rw [Tf_eq, testFn_shift _ one_pos hb, one_mul]; ring
  have h2 : ∫ z in Lev.sector θ, coneKernel θ t y z * Tf θ b z = Tf θ (b + t) y := by
    simp only [e]
    rw [integral_const_mul, h, testFn, Tf]
    have e1 : (1 + b) ^ (-1 - π / θ) * (1 + 1 / (1 + b) * t) ^ (-1 - π / θ) = (1 + (b + t)) ^ (-1 - π / θ) := by
      rw [← Real.mul_rpow h1b.le (by positivity)]
      congr 1
      field_simp; ring
    have e2 : -(1 / (1 + b)) * ‖y‖ ^ 2 / (2 * (1 + 1 / (1 + b) * t)) = -‖y‖ ^ 2 / (2 * (1 + (b + t))) := by
      field_simp
      ring_nf
    rw [e2, ← e1, harm]; ring
  have hi : IntegrableOn (fun z => coneKernel θ t y z * Tf θ b z) (Lev.sector θ) :=
    Integrable.of_integral_ne_zero (by rw [h2]; exact (Tf_pos hθ (add_nonneg hb ht.le) hy).ne')
  have hS := (isOpen_sec hθ).measurableSet
  rw [← h2, ofReal_integral_eq_lintegral_ofReal hi]
  · exact setLIntegral_congr_fun hS fun z hz => (ENNReal.ofReal_mul (coneKernel_nonneg hθ ht hy hz)).symm
  · filter_upwards [ae_restrict_mem hS] with z hz
    exact mul_nonneg (coneKernel_nonneg hθ ht hy hz) (Tf_pos hθ hb hz).le

/-- `V_b = h - T_b`. -/
def Vf (θ b : ℝ) (y : ℂ) : ℝ≥0∞ := ENNReal.ofReal (harm (π / θ) y - Tf θ b y)

lemma measurable_Tf (θ b : ℝ) : Measurable (Tf θ b) := by
  have := measurable_harm (π / θ)
  unfold Tf
  fun_prop

lemma measurable_Vf (θ b : ℝ) : Measurable (Vf θ b) := ((measurable_harm _).sub (measurable_Tf θ b)).ennreal_ofReal

lemma Vf_add (hθ : θ ∈ Ioo 0 π) {b : ℝ} (hb : 0 ≤ b) {y : ℂ} (hy : y ∈ Lev.sector θ) :
    Vf θ b y + ENNReal.ofReal (Tf θ b y) = hh θ y := by
  rw [Vf, ← ENNReal.ofReal_add (sub_nonneg.2 (Tf_le_harm hθ hb hy)) (Tf_pos hθ hb hy).le, sub_add_cancel]

/-- **The martingale property** of `V`. -/
theorem ker_Vf (hθ : θ ∈ Ioo 0 π) {t : ℝ≥0} {b : ℝ} (ht : 0 < t) (hb : 0 ≤ b) {y : ℂ} (hy : y ∈ Lev.sector θ) :
    ∫⁻ z in Lev.sector θ, ENNReal.ofReal (coneKernel θ t y z) * Vf θ b z = Vf θ (b + t) y := by
  have ht' : (0 : ℝ) < t := ht
  have mK : Measurable fun z => ENNReal.ofReal (coneKernel θ t y z) :=
    ((Pf.S02_C8b2.measurable_coneKernel₂ hθ).comp measurable_prodMk_left).ennreal_ofReal
  have h1 : (∫⁻ z in Lev.sector θ, ENNReal.ofReal (coneKernel θ t y z) * Vf θ b z) + ENNReal.ofReal (Tf θ (b + t) y) = hh θ y := by
    rw [← ker_Tf hθ ht' hb hy]
    refine (lintegral_add_right _ (mK.mul (measurable_Tf θ b).ennreal_ofReal)).symm.trans ?_
    refine Eq.trans ?_ (Pf.S02_C8bf.kernel_harm hθ hy ht)
    refine setLIntegral_congr_fun (isOpen_sec hθ).measurableSet fun z hz => ?_
    change _ * _ + _ * _ = _ * hh θ z
    rw [← mul_add, Vf_add hθ hb hz]
  rw [← Vf_add hθ (add_nonneg hb ht'.le) hy] at h1
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 h1

/-- The constant of the maximal inequality. -/
def cc (ε : ℝ) : ℝ≥0∞ := ENNReal.ofReal (1 - Real.exp (-ε ^ 2 / 4))

lemma cc_pos {ε : ℝ} (hε : 0 < ε) : 0 < cc ε := by
  refine ENNReal.ofReal_pos.2 (sub_pos.2 (Real.exp_lt_one_iff.2 ?_))
  have := pow_pos hε 2
  linarith

/-- Far from the vertex `V` is comparable to `h`. -/
lemma far_le (hθ : θ ∈ Ioo 0 π) {ε b : ℝ} (hε : 0 < ε) (hb : 0 ≤ b) (hb1 : b ≤ 1) {y : ℂ} (hy : y ∈ Lev.sector θ) (hf : ε < ‖y‖) :
    cc ε * hh θ y ≤ Vf θ b y := by
  have h0 := (Pf.S02_C3.harm_pos hθ hy).le
  have h1 : Real.exp (-‖y‖ ^ 2 / (2 * (1 + b))) ≤ Real.exp (-ε ^ 2 / 4) := by
    refine Real.exp_le_exp.2 ?_
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    have := pow_le_pow_left₀ hε.le hf.le 2
    nlinarith [sq_nonneg ε, sq_nonneg ‖y‖]
  rw [cc, hh, ← ENNReal.ofReal_mul' h0]
  refine ENNReal.ofReal_le_ofReal ?_
  have := (Tf_le hθ hb hy).trans (mul_le_mul_of_nonneg_left h1 h0)
  linarith

/-! ## The maximal inequality on a mesh -/

/-- The path is far from the vertex at one of the times `0, b, …, i b`. -/
def farAt (ε : ℝ) (b : ℝ≥0) (i : ℕ) : Set PathC := {x | ∃ j ≤ i, ε < ‖x (j * b)‖}

lemma measurableSet_farAt (ε : ℝ) (b : ℝ≥0) (i : ℕ) : MeasurableSet (farAt ε b i) := by
  have e : farAt ε b i = ⋃ j ∈ Finset.range (i + 1), {x : PathC | ε < ‖x (j * b)‖} := by
    ext x
    simp [farAt]
  rw [e]
  exact Finset.measurableSet_biUnion _ fun j _ => measurableSet_lt measurable_const (measurable_evalC _).norm

lemma farAt_stop (ε : ℝ) (b : ℝ≥0) (i : ℕ) (x : PathC) : stopC (i * b) x ∈ farAt ε b i ↔ x ∈ farAt ε b i := by
  refine exists_congr fun j => and_congr_right fun hj => ?_
  change ε < ‖x (min (j * b) (i * b))‖ ↔ _
  rw [min_eq_left (mul_le_mul_left (Nat.cast_le.2 hj) b)]

/-- One step of the killed motion, with an event of the past. -/
lemma step_past (hθ : θ ∈ Ioo 0 π) (y : ℂ) (a : ℝ≥0) {b : ℝ≥0} (hb : 0 < b) {A : Set PathC} (hA : MeasurableSet A)
    (hstop : ∀ x, stopC a x ∈ A ↔ x ∈ A) {g g' : ℂ → ℝ≥0∞} (hg : Measurable g)
    (h : ∀ z ∈ Lev.sector θ, ∫⁻ z' in Lev.sector θ, ENNReal.ofReal (coneKernel θ b z z') * g z' = g' z) :
    killedInt θ (a + b) y (fun x => A.indicator 1 x * g (x (a + b))) = killedInt θ a y fun x => A.indicator 1 x * g' (x a) := by
  have hG : Measurable fun q : PathC × ℂ => A.indicator (1 : PathC → ℝ≥0∞) q.1 * g q.2 :=
    ((measurable_one.indicator hA).comp measurable_fst).mul (hg.comp measurable_snd)
  have h1 := killedInt_markov hθ y a hb hG
  have e : ∀ x, A.indicator (1 : PathC → ℝ≥0∞) (stopC a x) = A.indicator 1 x := fun x => by
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx, indicator_of_mem ((hstop x).2 hx)]; rfl
    · rw [indicator_of_notMem hx, indicator_of_notMem fun hc => hx ((hstop x).1 hc)]
  simp only [e] at h1
  rw [h1]
  refine S02CE.killedInt_congr a y fun x hx => ?_
  have m : Measurable fun z => ENNReal.ofReal (coneKernel θ b (x a) z) * g z :=
    ((Pf.S02_C8b2.measurable_coneKernel₂ hθ).comp measurable_prodMk_left).ennreal_ofReal.mul hg
  rw [← h _ hx, ← lintegral_const_mul _ m]
  exact lintegral_congr fun z => by ring

lemma killedInt_add (hθ : θ ∈ Ioo 0 π) (t : ℝ≥0) (y : ℂ) {Φ Ψ : PathC → ℝ≥0∞} (hΦ : Measurable Φ) :
    killedInt θ t y (fun x => Φ x + Ψ x) = killedInt θ t y Φ + killedInt θ t y Ψ := by
  simp only [killedInt_eq]
  refine Eq.trans ?_ (lintegral_add_left ((hΦ.indicator (measurableSet_alive hθ t)).comp
    ((measurable_stp t).comp (measurable_const.prodMk measurable_id))) _)
  refine lintegral_congr fun w => ?_
  by_cases h : stp t (y, w) ∈ alive θ t
  · simp only [indicator_of_mem h, Function.comp_apply, id]
  · simp only [indicator_of_notMem h, Function.comp_apply, id, add_zero]

lemma killedInt_mono_on (t : ℝ≥0) (y : ℂ) {Φ Ψ : PathC → ℝ≥0∞} (h : ∀ x : PathC, x t ∈ Lev.sector θ → Φ x ≤ Ψ x) :
    killedInt θ t y Φ ≤ killedInt θ t y Ψ := by
  simp only [killedInt_eq]
  refine lintegral_mono fun w => ?_
  by_cases hx : stp t (y, w) ∈ alive θ t
  · simp only [indicator_of_mem hx]
    exact h _ (hx ⟨zero_le, le_rfl⟩)
  · simp only [indicator_of_notMem hx, le_refl]

lemma cc_ne_top (ε : ℝ) : cc ε ≠ ⊤ := ENNReal.ofReal_ne_top

/-- The mass with weight `g` of the paths which were far on the mesh. -/
def farPart (θ ε : ℝ) (b : ℝ≥0) (i : ℕ) (y : ℂ) (g : ℂ → ℝ≥0∞) : ℝ≥0∞ :=
  killedInt θ (i * b) y fun x => (farAt ε b i).indicator 1 x * g (x (i * b))

/-- The paths which are far at the mesh point `i + 1` for the first time. -/
def newAt (ε : ℝ) (b : ℝ≥0) (i : ℕ) : Set PathC := {x | x ∉ farAt ε b i ∧ ε < ‖x ((i + 1 : ℕ) * b)‖}

lemma measurableSet_newAt (ε : ℝ) (b : ℝ≥0) (i : ℕ) : MeasurableSet (newAt ε b i) :=
  (measurableSet_farAt ε b i).compl.inter (measurableSet_lt measurable_const (measurable_evalC _).norm)

lemma farAt_succ (ε : ℝ) (b : ℝ≥0) (i : ℕ) (x : PathC) :
    (farAt ε b (i + 1)).indicator (1 : PathC → ℝ≥0∞) x = (farAt ε b i).indicator 1 x + (newAt ε b i).indicator 1 x := by
  by_cases h : x ∈ farAt ε b i
  · have h1 : x ∈ farAt ε b (i + 1) := by
      obtain ⟨j, hj, h2⟩ := h
      exact ⟨j, hj.trans i.le_succ, h2⟩
    rw [indicator_of_mem h, indicator_of_mem h1, indicator_of_notMem fun hc : x ∈ newAt ε b i => hc.1 h, add_zero]
  · by_cases h2 : ε < ‖x ((i + 1 : ℕ) * b)‖
    · rw [indicator_of_notMem h, indicator_of_mem (show x ∈ farAt ε b (i + 1) from ⟨i + 1, le_rfl, h2⟩),
        indicator_of_mem (show x ∈ newAt ε b i from ⟨h, h2⟩), zero_add]
    · rw [indicator_of_notMem h, indicator_of_notMem fun hc : x ∈ newAt ε b i => h2 hc.2, indicator_of_notMem, zero_add]
      rintro ⟨j, hj, h3⟩
      rcases Nat.le_succ_iff.1 hj with h4 | h4
      · exact h ⟨j, h4, h3⟩
      · subst h4; exact h2 h3

lemma farPart_succ (hθ : θ ∈ Ioo 0 π) (ε : ℝ) {b : ℝ≥0} (hb : 0 < b) (i : ℕ) (y : ℂ) {g g' : ℂ → ℝ≥0∞} (hg : Measurable g)
    (h : ∀ z ∈ Lev.sector θ, ∫⁻ z' in Lev.sector θ, ENNReal.ofReal (coneKernel θ b z z') * g z' = g' z) :
    farPart θ ε b (i + 1) y g = farPart θ ε b i y g' +
      killedInt θ ((i + 1 : ℕ) * b) y fun x => (newAt ε b i).indicator 1 x * g (x ((i + 1 : ℕ) * b)) := by
  have e : ((i + 1 : ℕ) : ℝ≥0) * b = i * b + b := by push_cast; ring
  have m : Measurable fun x : PathC => (farAt ε b i).indicator (1 : PathC → ℝ≥0∞) x * g (x ((i + 1 : ℕ) * b)) :=
    (measurable_one.indicator (measurableSet_farAt ε b i)).mul (hg.comp (measurable_evalC _))
  have h1 := step_past hθ y (i * b) hb (measurableSet_farAt ε b i) (farAt_stop ε b i) hg h
  rw [← e] at h1
  rw [farPart, farPart, ← h1, ← killedInt_add hθ _ y m]
  simp only [farAt_succ, add_mul]

/-- The discrete maximal inequality: the mass `h` of the far paths is at most `V`, step by step. -/
lemma far_step (hθ : θ ∈ Ioo 0 π) {ε : ℝ} (hε : 0 < ε) {b : ℝ≥0} (hb : 0 < b) (n : ℕ) (hn : (n : ℝ) * b ≤ 1) (y : ℂ) :
    ∀ i ≤ n, farPart θ ε b i y (hh θ) * cc ε ≤ farPart θ ε b i y (Vf θ ((n - i : ℕ) * b)) := by
  have hb' : (0 : ℝ) < b := hb
  have hle : ∀ i, ((n - i : ℕ) : ℝ) * b ≤ 1 := fun i =>
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (n.sub_le i)) hb'.le).trans hn
  intro i
  induction i with
  | zero =>
    intro _
    unfold farPart
    rw [← killedInt_mul_const _ _ _ (cc_ne_top ε)]
    refine killedInt_mono_on _ y fun x hx => ?_
    by_cases hf : x ∈ farAt ε b 0
    · obtain ⟨j, hj, h2⟩ := hf
      obtain rfl : j = 0 := Nat.le_zero.1 hj
      rw [indicator_of_mem (show x ∈ farAt ε b 0 from ⟨0, le_rfl, h2⟩), Pi.one_apply, one_mul, one_mul, mul_comm]
      exact far_le hθ hε (by positivity) (hle 0) hx h2
    · rw [indicator_of_notMem hf, zero_mul, zero_mul]; exact zero_le
  | succ i ih =>
    intro hi
    have e : ((n - i : ℕ) : ℝ) * b = (n - (i + 1) : ℕ) * b + b := by
      have : n - i = n - (i + 1) + 1 := by omega
      rw [this]; push_cast; ring
    rw [farPart_succ hθ ε hb i y (measurable_hh θ) fun z hz => Pf.S02_C8bf.kernel_harm hθ hz hb,
      farPart_succ hθ ε hb i y (measurable_Vf θ _) fun z hz => ker_Vf hθ hb (by positivity) hz, ← e, add_mul]
    refine add_le_add (ih (by omega)) ?_
    rw [← killedInt_mul_const _ _ _ (cc_ne_top ε)]
    refine killedInt_mono_on _ y fun x hx => ?_
    by_cases hf : x ∈ newAt ε b i
    · rw [indicator_of_mem hf, Pi.one_apply, one_mul, one_mul, mul_comm]
      exact far_le hθ hε (by positivity) (hle _) hx hf.2
    · rw [indicator_of_notMem hf, zero_mul, zero_mul]; exact zero_le

/-- **The maximal inequality on a mesh.** -/
theorem doob_mesh (hθ : θ ∈ Ioo 0 π) {ε : ℝ} (hε : 0 < ε) {b : ℝ≥0} (hb : 0 < b) {n : ℕ} (hn0 : n ≠ 0) (hn : (n : ℝ) * b ≤ 1) {y : ℂ}
    (hy : y ∈ Lev.sector θ) : farPart θ ε b n y (hh θ) * cc ε ≤ Vf θ (n * b) y := by
  refine (far_step hθ hε hb n hn y n le_rfl).trans ?_
  have hnb : 0 < (n : ℝ≥0) * b := mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn0)) hb
  have h := ker_Vf hθ hnb le_rfl hy
  rw [zero_add] at h
  have e : ((n - n : ℕ) : ℝ) * b = 0 := by simp
  rw [e]
  refine (killedInt_mono _ y (Ψ := fun x => Vf θ 0 (x (n * b))) fun x => ?_).trans ?_
  · by_cases hf : x ∈ farAt ε b n
    · rw [indicator_of_mem hf, Pi.one_apply, one_mul]
    · rw [indicator_of_notMem hf, zero_mul]; exact zero_le
  · rw [killedInt_one hθ hy hnb (measurable_Vf θ 0), h]
    exact le_of_eq (by push_cast; rfl)

end MoT.S02CL
