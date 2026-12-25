import MoT.Num.N23_RootDef
import MoT.Num.N23_5
import MoT.S03A5I
import MoT.S03F1
import MoT.S03F1I
import MoT.S03A2D
import QuantumZipper.Proofs.LQG.AreaExistenceVague

/-! # 23.5, b: the chaos of the free field over an independent random measure of finite energy

The chaos of `23.5` is the area chaos of parameter `γ/2`, integrated against a fixed measure `ν` with finite `p`-energy, `p > γ²/4`.
The second moment of the average over the scales `2^j < s < 2^{j+1}` is computed from the covariance of the field. It differs from
its limit by a summable amount, so the averages converge almost surely (`conv`). Independence turns this into the statement for the
random measure; a countable dense family of test functions gives the vague limit, and `Vg.weyl` gives all added functions at once. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.N23.Chaos

open MoT.S03A1A MoT.S03A1B MoT.S03F1 MoT.S03A5 QuantumZipper.CameronMartin

/-! ## The field -/

/-- The part of the covariance of the pinned field beside `-log|z-w|`. -/
def gg (z w : ℂ) : ℝ := Real.posLog ‖z‖ + Real.posLog ‖w‖

theorem cont_pl : Continuous fun z : ℂ => Real.posLog ‖z‖ := by
  have e : (fun z : ℂ => Real.posLog ‖z‖) = fun z => Real.log (max 1 ‖z‖) := by
    funext z; exact Real.posLog_eq_log_max_one (norm_nonneg z)
  rw [e]
  exact (continuous_const.max continuous_norm).log fun z => (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'

theorem ker_eq : MoT.Anc.bulkKer gg = pinKer kerC circ := by
  funext z w; rw [circ_pin.2]; rfl

theorem gfield : IsGaussField ⊤ (MoT.Anc.bulkKer gg) MoT.N23.planeGFF := by
  rw [ker_eq]
  exact isGaussField_pin .plane circ_pin.1

instance : IsProbabilityMeasure MoT.N23.planeGFF := gfield.1

theorem cont2_gg : MoT.Anc.Cont2 gg (points ⊤) :=
  ((cont_pl.comp continuous_fst).add (cont_pl.comp continuous_snd)).continuousOn

theorem ker_g : Ker ⊤ (MoT.Anc.bulkKer gg) := by
  have hc : Cts ⊤ gg := ((cont_pl.comp continuous_fst).add (cont_pl.comp continuous_snd)).continuousOn
  have h := ker_lk hc 0
  have e : lk 0 (sy ⊤ gg) = MoT.Anc.bulkKer gg := by
    funext z w
    unfold lk sy MoT.Anc.bulkKer
    rw [if_pos (show z ∈ points ⊤ ∧ w ∈ points ⊤ from ⟨trivial, trivial⟩)]
    unfold gg; ring
  rwa [e] at h

/-- The exponential moment of a pairing. -/
theorem exp_moment (χ : Test ⊤) (a : ℝ) :
    ∫ h, Real.exp (a * h χ) ∂MoT.N23.planeGFF = Real.exp (pair (MoT.Anc.bulkKer gg) χ χ * a ^ 2 / 2) := by
  set V := pair (MoT.Anc.bulkKer gg) χ χ with hV
  have hm : Measurable fun h : Fld ⊤ => h χ := measurable_eval χ
  have key : ∀ t : ℝ, charFun (MoT.N23.planeGFF.map fun h => h χ) t = Complex.exp (-((V : ℂ) * (t : ℂ) ^ 2) / 2) := by
    intro t
    have h1 := gfield.2 (t • χ)
    have e1 : (∫ z, ∫ w, MoT.Anc.bulkKer gg z w * (t • χ) z * (t • χ) w) = t ^ 2 * V := by
      rw [hV]
      unfold pair
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      show MoT.Anc.bulkKer gg z w * (t * χ z) * (t * χ w) = t ^ 2 * (MoT.Anc.bulkKer gg z w * χ z * χ w)
      ring
    rw [e1] at h1
    rw [charFun_apply_real, integral_map hm.aemeasurable (by fun_prop)]
    have e2 : ∀ h : Fld ⊤, cis (h (t • χ)) = Complex.exp ((t : ℂ) * (h χ : ℂ) * Complex.I) := by
      intro h
      rw [map_smul, smul_eq_mul]
      unfold cis
      push_cast; ring_nf
    simp only [e2] at h1
    rw [h1]
    unfold charGaussian
    congr 1
    push_cast; ring
  have hV0 : 0 ≤ V := by
    have := (Measure.isProbabilityMeasure_map_iff (μ := MoT.N23.planeGFF) hm.aemeasurable).2 inferInstance
    have h1 := norm_charFun_le_one (μ := MoT.N23.planeGFF.map fun h => h χ) (1 : ℝ)
    rw [key 1] at h1
    have e : -((V : ℂ) * ((1 : ℝ) : ℂ) ^ 2) / 2 = ((-V / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.norm_exp_ofReal, Real.exp_le_one_iff] at h1
    linarith
  have hmap : MoT.N23.planeGFF.map (fun h => h χ) = gaussianReal 0 V.toNNReal := by
    have := (Measure.isProbabilityMeasure_map_iff (μ := MoT.N23.planeGFF) hm.aemeasurable).2 inferInstance
    refine Measure.ext_of_charFun (funext fun t => ?_)
    rw [key t, charFun_gaussianReal, Real.coe_toNNReal V hV0]
    congr 1
    push_cast; ring
  have h2 : ∫ x, Real.exp (a * x) ∂(MoT.N23.planeGFF.map fun h => h χ) = Real.exp (V * a ^ 2 / 2) := by
    rw [hmap]
    have h3 := congrFun (mgf_id_gaussianReal (μ := 0) (v := V.toNNReal)) a
    rw [Real.coe_toNNReal V hV0, zero_mul, zero_add] at h3
    exact h3
  rwa [integral_map hm.aemeasurable (by fun_prop)] at h2

theorem int_exp (χ : Test ⊤) (a : ℝ) : Integrable (fun h : Fld ⊤ => Real.exp (a * h χ)) MoT.N23.planeGFF :=
  Integrable.of_integral_ne_zero (by rw [exp_moment]; exact (Real.exp_pos _).ne')

/-! ## The tests and their covariance -/

/-- The test of radius `e^{-s}` around `z`. -/
def T (s : ℝ) (z : ℂ) : Test ⊤ := MoT.S03A1A.mt ⊤ bulkBump s z

theorem T_coe (s : ℝ) (z : ℂ) (w : ℂ) : T s z w = atScale bulkBump z s w :=
  mt_coe MoT.S03A1A.isMoll_bulkBump (show Metric.closedBall z (Real.exp (-s)) ⊆ points ⊤ from fun _ _ => trivial) w

/-- The mean of `log⁺|·|` against the test. -/
def Q (s : ℝ) (z : ℂ) : ℝ := ∫ u, bulkBump u * Real.posLog ‖z + Real.exp (-s) • u‖

/-- The logarithmic potential of the test of radius `e^{-s}` around `w`. -/
def G (s : ℝ) (w x : ℂ) : ℝ := -s + lp bulkBump (Real.exp s • (x - w))

/-- The logarithmic energy of two tests. -/
def E (s : ℝ) (z : ℂ) (s' : ℝ) (w : ℂ) : ℝ := ∫ u, bulkBump u * G s' w (z + Real.exp (-s) • u)

theorem G_eq (s : ℝ) (w x : ℂ) : (∫ v, bulkBump v * Real.log ‖x - (w + Real.exp (-s) • v)‖) = G s w x := by
  have h := lp_scale dns_bulk x w 0 s
  simp only [smul_zero, add_zero] at h
  exact h

theorem int_log_shift (s : ℝ) (w x : ℂ) : Integrable fun v => bulkBump v * Real.log ‖x - (w + Real.exp (-s) • v)‖ := by
  have h := int_scale dns_bulk x w 0 s
  simp only [smul_zero, add_zero] at h
  exact h

theorem int_cont_bump {F : ℂ → ℝ} (hF : Continuous F) : Integrable fun u => bulkBump u * F u :=
  (dns_bulk.cont.mul hF).integrable_of_hasCompactSupport dns_bulk.comp.mul_right

theorem int_Q (s : ℝ) (z : ℂ) : Integrable fun u => bulkBump u * Real.posLog ‖z + Real.exp (-s) • u‖ :=
  int_cont_bump (cont_pl.comp (continuous_const.add (continuous_const_smul _)))

theorem int_G (s s' : ℝ) (z w : ℂ) : Integrable fun u => bulkBump u * G s' w (z + Real.exp (-s) • u) := by
  obtain ⟨M, -, hb⟩ := dns_bulk.log_aux
  have hc : Integrable fun u => bulkBump u * (|s'| + (‖Real.exp s' • (z + Real.exp (-s) • u - w)‖ + M)) :=
    int_cont_bump (by fun_prop)
  have hmeas : Measurable fun u => G s' w (z + Real.exp (-s) • u) :=
    measurable_const.add ((measurable_lp dns_bulk.cont).comp (by fun_prop))
  refine hc.mono' (dns_bulk.cont.measurable.mul hmeas).aestronglyMeasurable (ae_of_all _ fun u => ?_)
  rw [norm_mul, Real.norm_of_nonneg (dns_bulk.nonneg u)]
  refine mul_le_mul_of_nonneg_left ?_ (dns_bulk.nonneg u)
  unfold G
  refine (norm_add_le _ _).trans (add_le_add (by rw [norm_neg, Real.norm_eq_abs]) ?_)
  set x := Real.exp s' • (z + Real.exp (-s) • u - w)
  have h1 : ‖lp bulkBump x‖ ≤ ∫ v, |Real.log ‖x - v‖| * bulkBump v := by
    refine norm_integral_le_of_norm_le (hb x).1 (ae_of_all _ fun v => le_of_eq ?_)
    rw [norm_mul, Real.norm_of_nonneg (dns_bulk.nonneg v), Real.norm_eq_abs]
  exact h1.trans (hb x).2

/-- The covariance of two tests of the pinned field. -/
theorem pair_T (s : ℝ) (z : ℂ) (s' : ℝ) (w : ℂ) :
    pair (MoT.Anc.bulkKer gg) (T s z) (T s' w) = -E s z s' w + Q s z + Q s' w := by
  have mass : ∫ v, bulkBump v = 1 := dns_bulk.mass
  have inner : ∀ x, (∫ y, MoT.Anc.bulkKer gg x y * (T s z) x * (T s' w) y) =
      (-G s' w x + Real.posLog ‖x‖ + Q s' w) * atScale bulkBump z s x := by
    intro x
    have e : (fun y => MoT.Anc.bulkKer gg x y * (T s z) x * (T s' w) y) = fun y =>
        ((-Real.log ‖x - y‖ + Real.posLog ‖x‖ + Real.posLog ‖y‖) * atScale bulkBump z s x) * atScale bulkBump w s' y := by
      funext y; rw [T_coe, T_coe]; unfold MoT.Anc.bulkKer gg; ring
    rw [e, S03A1B.integral_atScale]
    have e2 : (fun v => bulkBump v * ((-Real.log ‖x - (w + Real.exp (-s') • v)‖ + Real.posLog ‖x‖ +
          Real.posLog ‖w + Real.exp (-s') • v‖) * atScale bulkBump z s x)) = fun v =>
        atScale bulkBump z s x * (-(bulkBump v * Real.log ‖x - (w + Real.exp (-s') • v)‖) + bulkBump v * Real.posLog ‖x‖ +
          bulkBump v * Real.posLog ‖w + Real.exp (-s') • v‖) := by
      funext v; ring
    have i1 : Integrable fun v => -(bulkBump v * Real.log ‖x - (w + Real.exp (-s') • v)‖) := (int_log_shift s' w x).neg
    have i2 : Integrable fun v => bulkBump v * Real.posLog ‖x‖ := dns_bulk.int.mul_const _
    have i12 : Integrable fun v => -(bulkBump v * Real.log ‖x - (w + Real.exp (-s') • v)‖) + bulkBump v * Real.posLog ‖x‖ := i1.add i2
    rw [e2, integral_const_mul, integral_add i12 (int_Q s' w), integral_add i1 i2, integral_neg, G_eq, integral_mul_const,
      mass, one_mul, mul_comm]
    rfl
  unfold pair
  simp only [inner]
  rw [S03A1B.integral_atScale]
  have e3 : (fun u => bulkBump u * (-G s' w (z + Real.exp (-s) • u) + Real.posLog ‖z + Real.exp (-s) • u‖ + Q s' w)) = fun u =>
      -(bulkBump u * G s' w (z + Real.exp (-s) • u)) + bulkBump u * Real.posLog ‖z + Real.exp (-s) • u‖ + bulkBump u * Q s' w := by
    funext u; ring
  have i1 : Integrable fun u => -(bulkBump u * G s' w (z + Real.exp (-s) • u)) := (int_G s s' z w).neg
  have i3 : Integrable fun u => bulkBump u * Q s' w := dns_bulk.int.mul_const _
  have i12 : Integrable fun u => -(bulkBump u * G s' w (z + Real.exp (-s) • u)) +
      bulkBump u * Real.posLog ‖z + Real.exp (-s) • u‖ := i1.add (int_Q s z)
  rw [e3, integral_add i12 i3, integral_add i1 (int_Q s z), integral_neg, integral_mul_const, mass, one_mul]
  rfl

theorem E_self (s : ℝ) (z : ℂ) : E s z s z = -s - logEnergy bulkBump := by
  have e : ∀ u, G s z (z + Real.exp (-s) • u) = -s + lp bulkBump u := by
    intro u
    unfold G
    rw [add_sub_cancel_left, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  have i := dns_bulk.int_lam dns_bulk 0
  simp only [zero_add] at i
  unfold E
  simp only [e, mul_add]
  rw [integral_add (dns_bulk.int.mul_const _) i, integral_mul_const, dns_bulk.mass, one_mul, logEnergy_eq]
  unfold Lam
  simp only [zero_add]
  ring

/-! ## First and second moments -/

/-- The density of the chaos, without the condition on the disk. -/
def D (γ s : ℝ) (z : ℂ) (h : Fld ⊤) : ℝ :=
  Real.exp (-(γ ^ 2 / 8) * (s + logEnergy bulkBump)) * Real.exp (γ / 2 * h (T s z))

theorem D_area (γ s : ℝ) (z : ℂ) (h : Fld ⊤) : areaDens (γ / 2) h s z = D γ s z h := by
  unfold areaDens D
  rw [if_pos (show Metric.closedBall z (Real.exp (-s)) ⊆ points ⊤ from fun _ _ => trivial)]
  congr 2
  ring

/-- The second moment of the density. -/
def B (γ s : ℝ) (z : ℂ) (s' : ℝ) (w : ℂ) : ℝ := Real.exp (γ ^ 2 / 2 * (Q s z + Q s' w) - γ ^ 2 / 4 * E s z s' w)

theorem second (γ s : ℝ) (z : ℂ) (s' : ℝ) (w : ℂ) :
    ∫⁻ h, ENNReal.ofReal (D γ s z h) * ENNReal.ofReal (D γ s' w h) ∂MoT.N23.planeGFF = ENNReal.ofReal (B γ s z s' w) := by
  have e : ∀ h : Fld ⊤, D γ s z h * D γ s' w h =
      (Real.exp (-(γ ^ 2 / 8) * (s + logEnergy bulkBump)) * Real.exp (-(γ ^ 2 / 8) * (s' + logEnergy bulkBump))) *
        Real.exp (γ / 2 * h (T s z + T s' w)) := by
    intro h
    unfold D
    rw [map_add, mul_add (γ / 2), Real.exp_add]; ring
  have i : Integrable (fun h : Fld ⊤ => D γ s z h * D γ s' w h) MoT.N23.planeGFF := by
    simp only [e]; exact (int_exp _ _).const_mul _
  have hD : ∀ s z (h : Fld ⊤), 0 ≤ D γ s z h := fun s z h => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  simp only [← ENNReal.ofReal_mul (hD s z _)]
  rw [← ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ fun h => mul_nonneg (hD _ _ _) (hD _ _ _))]
  congr 1
  simp only [e]
  have hadd : pair (MoT.Anc.bulkKer gg) (T s z + T s' w : Test ⊤) (T s z + T s' w : Test ⊤) =
      pair (MoT.Anc.bulkKer gg) (T s z) (T s z) + 2 * pair (MoT.Anc.bulkKer gg) (T s z) (T s' w) +
        pair (MoT.Anc.bulkKer gg) (T s' w) (T s' w) := pair_add_add ker_g _ _
  rw [integral_const_mul, exp_moment, hadd, pair_T, pair_T, pair_T, E_self, E_self]
  unfold B
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-! ## The limit of the second moment -/

/-- The limit of the second moment. -/
def F (γ : ℝ) (z w : ℂ) : ℝ :=
  Real.exp (γ ^ 2 / 2 * (Real.posLog ‖z‖ + Real.posLog ‖w‖) - γ ^ 2 / 4 * Real.log ‖z - w‖)

theorem posLog_lip {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : |Real.posLog a - Real.posLog b| ≤ |a - b| := by
  rw [Real.posLog_eq_log_max_one ha, Real.posLog_eq_log_max_one hb]
  have key : ∀ x y : ℝ, 1 ≤ x → 1 ≤ y → Real.log x - Real.log y ≤ |x - y| := by
    intro x y hx hy
    have hy0 : 0 < y := lt_of_lt_of_le one_pos hy
    have hx0 : 0 < x := lt_of_lt_of_le one_pos hx
    rw [← Real.log_div hx0.ne' hy0.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hx0 hy0)).trans ?_
    rw [div_sub_one hy0.ne', div_le_iff₀ hy0]
    exact (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hy)
  have h1 : (1 : ℝ) ≤ max 1 a := le_max_left _ _
  have h2 : (1 : ℝ) ≤ max 1 b := le_max_left _ _
  have h3 : |max 1 a - max 1 b| ≤ |a - b| := by
    rw [max_comm 1 a, max_comm 1 b]; exact abs_max_sub_max_le_abs _ _ _
  refine (abs_le.2 ⟨?_, (key _ _ h1 h2).trans h3⟩)
  have := key _ _ h2 h1
  rw [abs_sub_comm] at this
  linarith [this.trans h3]

theorem Q_near (s : ℝ) (z : ℂ) : |Q s z - Real.posLog ‖z‖| ≤ 10 * Real.exp (-s) := by
  refine dns_bulk.avg (int_Q s z) fun u hu => (posLog_lip (norm_nonneg _) (norm_nonneg _)).trans ?_
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
  exact mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le

theorem log_near {a d δ : ℝ} (hd : 0 < d) (hδ : δ ≤ d / 2) (h : |a - d| ≤ δ) : |Real.log a - Real.log d| ≤ 2 * δ / d := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have ha : d / 2 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans h
  refine abs_le.2 ⟨?_, ?_⟩
  · have h3 := Real.log_le_sub_one_of_pos (div_pos hd ha0)
    rw [Real.log_div hd.ne' ha0.ne', div_sub_one ha0.ne'] at h3
    have h4 : (d - a) / a ≤ 2 * δ / d := by
      rw [div_le_div_iff₀ ha0 hd]
      nlinarith [mul_le_mul_of_nonneg_left ha (mul_nonneg zero_le_two hδ0),
        mul_le_mul_of_nonneg_right (show d - a ≤ δ by linarith) hd.le]
    linarith
  · have h3 := Real.log_le_sub_one_of_pos (div_pos ha0 hd)
    rw [Real.log_div ha0.ne' hd.ne', div_sub_one hd.ne'] at h3
    exact h3.trans ((div_le_div_iff_of_pos_right hd).2 (by linarith))

theorem E_near (s : ℝ) (z : ℂ) (s' : ℝ) (w : ℂ) (hd : 0 < ‖z - w‖)
    (hδ : 10 * Real.exp (-s) + 10 * Real.exp (-s') ≤ ‖z - w‖ / 2) :
    |E s z s' w - Real.log ‖z - w‖| ≤ 2 * (10 * Real.exp (-s) + 10 * Real.exp (-s')) / ‖z - w‖ := by
  refine dns_bulk.avg (int_G s s' z w) fun u hu => ?_
  rw [← G_eq]
  refine dns_bulk.avg (int_log_shift s' w _) fun v hv => log_near hd hδ ?_
  refine (abs_norm_sub_norm_le _ _).trans ?_
  have e : z + Real.exp (-s) • u - (w + Real.exp (-s') • v) - (z - w) = Real.exp (-s) • u - Real.exp (-s') • v := by abel
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le,
    mul_comm 10, mul_comm 10]
  exact add_le_add (mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le) (mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le)

/-- Away from the diagonal the second moment is close to its limit. -/
theorem B_far (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (S r s s' : ℝ) (z w : ℂ) (hr : r = Real.exp (-S / 2)) (hr8 : r ≤ 1 / 80)
    (hs : S ≤ s) (hs' : S ≤ s') (hd : r ≤ ‖z - w‖) : |B γ s z s' w - F γ z w| ≤ 160 * r * F γ z w := by
  have hr0 : 0 < r := hr ▸ Real.exp_pos _
  have hd0 : 0 < ‖z - w‖ := lt_of_lt_of_le hr0 hd
  have hrr : Real.exp (-S) = r * r := by rw [hr, ← Real.exp_add]; congr 1; ring
  have he : Real.exp (-s) ≤ r * r := hrr ▸ Real.exp_le_exp.2 (by linarith)
  have he' : Real.exp (-s') ≤ r * r := hrr ▸ Real.exp_le_exp.2 (by linarith)
  have hr2 : r * r ≤ r / 80 := by nlinarith
  have hδ : 10 * Real.exp (-s) + 10 * Real.exp (-s') ≤ ‖z - w‖ / 2 := by linarith
  have h1 := E_near s z s' w hd0 hδ
  have h2 : 2 * (10 * Real.exp (-s) + 10 * Real.exp (-s')) / ‖z - w‖ ≤ 40 * r := by
    rw [div_le_iff₀ hd0]
    nlinarith [mul_le_mul_of_nonneg_left hd (show 0 ≤ 40 * r by positivity)]
  have h3 := (Q_near s z).trans (show 10 * Real.exp (-s) ≤ 10 * r by nlinarith)
  have h4 := (Q_near s' w).trans (show 10 * Real.exp (-s') ≤ 10 * r by nlinarith)
  set x := γ ^ 2 / 2 * ((Q s z - Real.posLog ‖z‖) + (Q s' w - Real.posLog ‖w‖)) -
    γ ^ 2 / 4 * (E s z s' w - Real.log ‖z - w‖) with hx
  have hB : B γ s z s' w = F γ z w * Real.exp x := by
    unfold B F; rw [← Real.exp_add]; congr 1; rw [hx]; ring
  have hg : γ ^ 2 ≤ 4 := by nlinarith [hγ.1, hγ.2]
  have hx80 : |x| ≤ 80 * r := by
    have a1 : |γ ^ 2 / 2 * ((Q s z - Real.posLog ‖z‖) + (Q s' w - Real.posLog ‖w‖))| ≤ 2 * (20 * r) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ γ ^ 2 / 2)]
      exact mul_le_mul (by linarith) ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _) zero_le_two
    have a2 : |γ ^ 2 / 4 * (E s z s' w - Real.log ‖z - w‖)| ≤ 1 * (40 * r) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ γ ^ 2 / 4)]
      exact mul_le_mul (by linarith) (h1.trans h2) (abs_nonneg _) zero_le_one
    rw [hx]
    exact (abs_sub _ _).trans (by linarith)
  have hF : 0 ≤ F γ z w := (Real.exp_pos _).le
  have hx1 : |x| ≤ 1 := hx80.trans (by linarith)
  rw [hB, show F γ z w * Real.exp x - F γ z w = F γ z w * (Real.exp x - 1) by ring, abs_mul, abs_of_nonneg hF,
    mul_comm (160 * r)]
  exact mul_le_mul_of_nonneg_left ((Real.abs_exp_sub_one_le hx1).trans (by linarith)) hF

/-! ## Almost sure convergence over a fixed measure -/

/-- The average of the second moment bound over all pairs of points, `j` large. -/
theorem approx (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (p : ℝ) (hp : γ ^ 2 / 4 < p) (K : Set ℂ) (hK : IsCompact K) (N s₁ : ℝ) (hN : 0 ≤ N)
    (near : ∀ s s', s₁ ≤ s → s₁ ≤ s' → ∀ z ∈ K, ∀ w ∈ K, z ≠ w → B γ s z s' w ≤ N * (1 + ‖z - w‖ ^ (-(γ ^ 2 / 4)))) :
    ∃ c A : ℝ, 0 ≤ c ∧ 0 ≤ A ∧ (∀ z ∈ K, ∀ w ∈ K, z ≠ w → F γ z w ≤ A * ‖z - w‖ ^ (-p)) ∧
      ∀ᶠ j : ℕ in atTop, ∀ s s', (2 : ℝ) ^ j ≤ s → (2 : ℝ) ^ j ≤ s' → ∀ z ∈ K, ∀ w ∈ K, z ≠ w →
        |B γ s z s' w - F γ z w| ≤ c * Real.exp (-(2 : ℝ) ^ j / 2) ^ (min 1 (p - γ ^ 2 / 4)) * ‖z - w‖ ^ (-p) := by
  set b := γ ^ 2 / 4 with hb
  set θ := min 1 (p - b) with hθ
  have hb0 : 0 ≤ b := by positivity
  have hθ0 : 0 < θ := lt_min one_pos (by linarith)
  have hθ1 : θ ≤ 1 := min_le_left _ _
  have hθb : θ ≤ p - b := min_le_right _ _
  obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
  set R : ℝ := 2 * |M| + 1 with hR
  have hR1 : 1 ≤ R := by rw [hR]; linarith [abs_nonneg M]
  set A0 : ℝ := Real.exp (γ ^ 2 * |M|) with hA0
  have hdR : ∀ z ∈ K, ∀ w ∈ K, ‖z - w‖ ≤ R := fun z hz w hw => by
    have := norm_sub_le z w
    rw [hR]; linarith [hM z hz, hM w hw, le_abs_self M]
  have hpl : ∀ z ∈ K, Real.posLog ‖z‖ ≤ |M| := fun z hz => by
    rw [Real.posLog_eq_log_max_one (norm_nonneg z)]
    refine (Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos (le_max_left _ _))).trans ?_
    have : max 1 ‖z‖ ≤ |M| + 1 := max_le (by linarith [abs_nonneg M]) (by linarith [hM z hz, le_abs_self M])
    linarith
  have hFb : ∀ z ∈ K, ∀ w ∈ K, z ≠ w → F γ z w ≤ A0 * ‖z - w‖ ^ (-b) := fun z hz w hw hzw => by
    have hd : 0 < ‖z - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hzw)
    rw [Real.rpow_def_of_pos hd, hA0, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 : γ ^ 2 / 2 * (Real.posLog ‖z‖ + Real.posLog ‖w‖) ≤ γ ^ 2 * |M| := by
      have := mul_le_mul_of_nonneg_left (add_le_add (hpl z hz) (hpl w hw)) (show 0 ≤ γ ^ 2 / 2 by positivity)
      linarith
    have e : Real.log ‖z - w‖ * -b = -(γ ^ 2 / 4 * Real.log ‖z - w‖) := by rw [hb]; ring
    rw [e]; linarith
  have hsplit : ∀ d : ℝ, 0 < d → d ^ (-b) = d ^ (p - b) * d ^ (-p) := fun d hd => by
    rw [← Real.rpow_add hd]; congr 1; ring
  set A : ℝ := A0 * R ^ (p - b) with hA
  have hA00 : 0 ≤ A0 := (Real.exp_pos _).le
  have hRp : 0 ≤ R ^ (p - b) := Real.rpow_nonneg (by linarith) _
  have hFp : ∀ z ∈ K, ∀ w ∈ K, z ≠ w → F γ z w ≤ A * ‖z - w‖ ^ (-p) := fun z hz w hw hzw => by
    have hd : 0 < ‖z - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hzw)
    refine (hFb z hz w hw hzw).trans ?_
    rw [hsplit _ hd, hA, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd.le (hdR z hz w hw) (by linarith)) hA00)
      (Real.rpow_nonneg hd.le _)
  refine ⟨160 * A + (2 * N + A0), A, by positivity, mul_nonneg hA00 hRp, hFp, ?_⟩
  have htend : Tendsto (fun j : ℕ => Real.exp (-(2 : ℝ) ^ j / 2)) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    have h2 : Tendsto (fun j : ℕ => (2 : ℝ) ^ j / 2) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_div_const two_pos
    exact (tendsto_neg_atTop_atBot.comp h2).congr fun j => by simp only [Function.comp]; ring
  filter_upwards [htend.eventually_le_const (show (0 : ℝ) < 1 / 80 by norm_num),
    (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))).eventually_ge_atTop s₁] with j hr hj s s' hs hs' z hz w hw hzw
  set r := Real.exp (-(2 : ℝ) ^ j / 2) with hrdef
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r ≤ 1 := hr.trans (by norm_num)
  have hd : 0 < ‖z - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hzw)
  have hdp : 0 ≤ ‖z - w‖ ^ (-p) := Real.rpow_nonneg hd.le _
  have hrθ : 0 ≤ r ^ θ := Real.rpow_nonneg hr0.le _
  have hA' : 0 ≤ A := mul_nonneg hA00 hRp
  rcases le_or_gt r ‖z - w‖ with hfar | hnear
  · have h1 := B_far γ hγ ((2 : ℝ) ^ j) r s s' z w hrdef hr hs hs' hfar
    have h2 : r ≤ r ^ θ := by
      have := Real.rpow_le_rpow_of_exponent_ge hr0 hr1 hθ1
      rwa [Real.rpow_one] at this
    calc |B γ s z s' w - F γ z w| ≤ 160 * r * F γ z w := h1
      _ ≤ 160 * r ^ θ * (A * ‖z - w‖ ^ (-p)) :=
          mul_le_mul (by linarith) (hFp z hz w hw hzw) (Real.exp_pos _).le (by positivity)
      _ = (160 * A) * r ^ θ * ‖z - w‖ ^ (-p) := by ring
      _ ≤ (160 * A + (2 * N + A0)) * r ^ θ * ‖z - w‖ ^ (-p) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hrθ) hdp
  · have h1 := near s s' (hj.trans hs) (hj.trans hs') z hz w hw hzw
    have h2 := hFb z hz w hw hzw
    have h3 : 1 ≤ ‖z - w‖ ^ (-b) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd (hnear.le.trans hr1) (by linarith)
    have h4 : ‖z - w‖ ^ (-b) ≤ r ^ θ * ‖z - w‖ ^ (-p) := by
      rw [hsplit _ hd]
      refine mul_le_mul_of_nonneg_right ?_ hdp
      exact (Real.rpow_le_rpow hd.le hnear.le (by linarith)).trans (Real.rpow_le_rpow_of_exponent_ge hr0 hr1 hθb)
    have h5 : |B γ s z s' w - F γ z w| ≤ (2 * N + A0) * ‖z - w‖ ^ (-b) := by
      have hB0 : 0 ≤ B γ s z s' w := (Real.exp_pos _).le
      have hF0 : 0 ≤ F γ z w := (Real.exp_pos _).le
      have h6 : B γ s z s' w ≤ 2 * N * ‖z - w‖ ^ (-b) := by
        refine h1.trans ?_
        have := mul_le_mul_of_nonneg_left h3 hN
        linarith
      rw [abs_le]
      constructor <;> nlinarith [mul_nonneg hA00 (le_trans zero_le_one h3), mul_nonneg hN (le_trans zero_le_one h3)]
    calc |B γ s z s' w - F γ z w| ≤ (2 * N + A0) * ‖z - w‖ ^ (-b) := h5
      _ ≤ (2 * N + A0) * (r ^ θ * ‖z - w‖ ^ (-p)) := mul_le_mul_of_nonneg_left h4 (by linarith)
      _ ≤ (160 * A + (2 * N + A0)) * (r ^ θ * ‖z - w‖ ^ (-p)) :=
          mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hrθ hdp)
      _ = _ := by ring

/-- What the area kit gives on a compact set: the density is a measurable function times a normalized exponential. -/
structure Rep (γ : ℝ) (K : Set ℂ) (Y : ℝ × ℂ → Fld ⊤ → ℝ) (m : ℝ × ℂ → ℝ) (s₀ C : ℝ) : Prop where
  lf : LF MoT.N23.planeGFF Y K s₀ (γ ^ 2 / 4) C
  meas : Measurable m
  bd : ∀ i, 0 ≤ m i ∧ m i ≤ C
  eq : ∀ s ≥ s₀, ∀ t ∈ K, ∀ h : Fld ⊤,
    ENNReal.ofReal (D γ s t h) = ENNReal.ofReal (m (s, t)) * wk Y MoT.N23.planeGFF (s, t) h

theorem rep (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (K : Set ℂ) (hK : IsCompact K) : ∃ Y m s₀ C, Rep γ K Y m s₀ C := by
  have hγ2 : γ / 2 ∈ Ioo (0 : ℝ) 2 := ⟨by linarith [hγ.1], by linarith [hγ.2]⟩
  have kit := kit_area hγ2 cont2_gg gfield
  obtain ⟨Y, m, s₀, C, h1, h2, h3, h4, -⟩ := kit.loc K (fun _ _ => trivial) hK
  have e : (γ / 2) ^ 2 = γ ^ 2 / 4 := by ring
  rw [e] at h1
  refine ⟨Y, m, s₀, C, h1, h2, h3, fun s hs t ht h => ?_⟩
  rw [← D_area]
  exact h4 s hs t ht h

theorem near_bound {γ : ℝ} {K : Set ℂ} {Y : ℝ × ℂ → Fld ⊤ → ℝ} {m : ℝ × ℂ → ℝ} {s₀ C : ℝ} (H : Rep γ K Y m s₀ C) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ s s', s₀ ≤ s → s₀ ≤ s' → ∀ z ∈ K, ∀ w ∈ K, z ≠ w →
      B γ s z s' w ≤ N * (1 + ‖z - w‖ ^ (-(γ ^ 2 / 4))) := by
  set b := γ ^ 2 / 4 with hb
  have hb0 : 0 ≤ b := by positivity
  refine ⟨C * C * Real.exp (b * |s₀| + C), mul_nonneg (mul_self_nonneg _) (Real.exp_pos _).le,
    fun s s' hs hs' z hz w hw hzw => ?_⟩
  have hd : 0 < ‖z - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hzw)
  set ρ := max s₀ (-Real.log ‖z - w‖) with hρ
  have hcov : covK Y MoT.N23.planeGFF (s, z) (s', w) ≤ b * ρ + C := by
    refine H.lf.up ρ s s' z hz w hw hs hs' (Or.inr ?_)
    have h1 : Real.exp (-ρ) ≤ ‖z - w‖ := by
      have := Real.exp_le_exp.2 (show -ρ ≤ Real.log ‖z - w‖ by
        have := le_max_right s₀ (-Real.log ‖z - w‖); rw [← hρ] at this; linarith)
      rwa [Real.exp_log hd] at this
    rw [dist_eq_norm]; linarith [Real.exp_pos (-ρ)]
  have e : ENNReal.ofReal (B γ s z s' w) =
      ENNReal.ofReal (m (s, z) * m (s', w) * Real.exp (covK Y MoT.N23.planeGFF (s, z) (s', w))) := by
    rw [← second]
    have h1 : ∀ h : Fld ⊤, ENNReal.ofReal (D γ s z h) * ENNReal.ofReal (D γ s' w h) =
        (ENNReal.ofReal (m (s, z)) * ENNReal.ofReal (m (s', w))) *
          (wk Y MoT.N23.planeGFF (s, z) h * (wk Y MoT.N23.planeGFF (s', w) h * ex (0 * Y (s, z) h))) := by
      intro h
      have h0 : ex (0 * Y (s, z) h) = 1 := by unfold ex; rw [zero_mul, Real.exp_zero, ENNReal.ofReal_one]
      rw [H.eq s hs z hz, H.eq s' hs' w hw, h0, mul_one]; ring
    have hwm : ∀ i, Measurable fun h : Fld ⊤ => wk Y MoT.N23.planeGFF i h := fun i =>
      H.lf.meas_wk.comp (measurable_id.prodMk measurable_const)
    have hex : Measurable fun h : Fld ⊤ => ex (0 * Y (s, z) h) :=
      measurable_ex.comp (measurable_const.mul (H.lf.mt _))
    have hwe : Measurable fun h : Fld ⊤ => wk Y MoT.N23.planeGFF (s', w) h * ex (0 * Y (s, z) h) := (hwm _).mul hex
    have hprod : Measurable fun h : Fld ⊤ =>
        wk Y MoT.N23.planeGFF (s, z) h * (wk Y MoT.N23.planeGFF (s', w) h * ex (0 * Y (s, z) h)) := (hwm _).mul hwe
    simp only [h1]
    rw [lintegral_const_mul _ hprod, lintegral_wk_wk_tilt H.lf.gauss H.lf.cent,
      ENNReal.ofReal_mul (mul_nonneg (H.bd _).1 (H.bd _).1), ENNReal.ofReal_mul (H.bd _).1]
    unfold ex
    congr 3
    ring
  have h2 : 0 ≤ m (s, z) * m (s', w) * Real.exp (covK Y MoT.N23.planeGFF (s, z) (s', w)) :=
    mul_nonneg (mul_nonneg (H.bd _).1 (H.bd _).1) (Real.exp_pos _).le
  have h3 := (ENNReal.ofReal_eq_ofReal_iff (Real.exp_pos _).le h2).1 e
  have hC : 0 ≤ C := (H.bd (s, z)).1.trans (H.bd (s, z)).2
  have h4 : Real.exp (b * ρ) ≤ Real.exp (b * |s₀|) * (1 + ‖z - w‖ ^ (-b)) := by
    have h5 : ρ ≤ |s₀| + max 0 (-Real.log ‖z - w‖) :=
      max_le (by linarith [le_abs_self s₀, le_max_left 0 (-Real.log ‖z - w‖)])
        (by linarith [abs_nonneg s₀, le_max_right 0 (-Real.log ‖z - w‖)])
    refine (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h5 hb0)).trans ?_
    rw [mul_add, Real.exp_add]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have h6 : 0 ≤ ‖z - w‖ ^ (-b) := Real.rpow_nonneg hd.le _
    rcases le_total (-Real.log ‖z - w‖) 0 with h | h
    · rw [max_eq_left h, mul_zero, Real.exp_zero]; linarith
    · rw [max_eq_right h, Real.rpow_def_of_pos hd,
        show b * -Real.log ‖z - w‖ = Real.log ‖z - w‖ * -b by ring]
      linarith
  change Real.exp _ ≤ _
  change Real.exp (γ ^ 2 / 2 * (Q s z + Q s' w) - γ ^ 2 / 4 * E s z s' w) = _ at h3
  rw [h3]
  calc m (s, z) * m (s', w) * Real.exp (covK Y MoT.N23.planeGFF (s, z) (s', w))
      ≤ C * C * Real.exp (b * ρ + C) :=
        mul_le_mul (mul_le_mul (H.bd _).2 (H.bd _).2 (H.bd _).1 hC) (Real.exp_le_exp.2 hcov) (Real.exp_pos _).le
          (mul_self_nonneg _)
    _ = C * C * Real.exp C * Real.exp (b * ρ) := by rw [Real.exp_add]; ring
    _ ≤ C * C * Real.exp C * (Real.exp (b * |s₀|) * (1 + ‖z - w‖ ^ (-b))) :=
        mul_le_mul_of_nonneg_left h4 (mul_nonneg (mul_self_nonneg _) (Real.exp_pos _).le)
    _ = C * C * Real.exp (b * |s₀| + C) * (1 + ‖z - w‖ ^ (-b)) := by rw [Real.exp_add]; ring

/-- The average of the density over the scales `2^j < s < 2^{j+1}`. -/
def al (Y : ℝ × ℂ → Fld ⊤ → ℝ) (m : ℝ × ℂ → ℝ) (j : ℕ) (h : Fld ⊤) (z : ℂ) : ℝ≥0∞ :=
  ∫⁻ s, ENNReal.ofReal (m (s, z)) * wk Y MoT.N23.planeGFF (s, z) h ∂kap j

theorem meas_al {γ : ℝ} {K : Set ℂ} {Y : ℝ × ℂ → Fld ⊤ → ℝ} {m : ℝ × ℂ → ℝ} {s₀ C : ℝ} (H : Rep γ K Y m s₀ C) (j : ℕ) :
    Measurable fun p : Fld ⊤ × ℂ => al Y m j p.1 p.2 := by
  refine Measurable.lintegral_prod_right' (f := fun q : (Fld ⊤ × ℂ) × ℝ =>
    ENNReal.ofReal (m (q.2, q.1.2)) * wk Y MoT.N23.planeGFF (q.2, q.1.2) q.1.1) ?_
  have h1 : Measurable fun q : (Fld ⊤ × ℂ) × ℝ => (q.2, q.1.2) := measurable_snd.prodMk (measurable_snd.comp measurable_fst)
  have h2 : Measurable fun q : (Fld ⊤ × ℂ) × ℝ => (q.1.1, (q.2, q.1.2)) := (measurable_fst.comp measurable_fst).prodMk h1
  exact (ENNReal.measurable_ofReal.comp (H.meas.comp h1)).mul (H.lf.meas_wk.comp h2)

/-- The second moments of the averages over a fixed measure: they differ from one finite number by a small error. -/
theorem moments {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {p : ℝ} (hp : γ ^ 2 / 4 < p) {K : Set ℂ} (hK : IsCompact K)
    {Y : ℝ × ℂ → Fld ⊤ → ℝ} {m : ℝ × ℂ → ℝ} {s₀ C : ℝ} (H : Rep γ K Y m s₀ C)
    (f : ℂ → ℝ≥0∞) (hf : Measurable f) (Mf : ℝ≥0) (hfM : ∀ z, f z ≤ Mf)
    (ν : Measure ℂ) [IsFiniteMeasure ν] (hνK : ∀ᵐ z ∂ν, z ∈ K) (hI : ∫⁻ z, ∫⁻ w, edist z w ^ (-p) ∂ν ∂ν < ⊤) :
    ∃ (J : ℕ) (c : ℝ) (Minf I : ℝ≥0∞), 0 ≤ c ∧ Minf < ⊤ ∧ I < ⊤ ∧ ∀ j k, J ≤ j → j ≤ k →
      (∫⁻ h, (∫⁻ z, f z * al Y m j h z ∂ν) * (∫⁻ z, f z * al Y m k h z ∂ν) ∂MoT.N23.planeGFF) ≤
          Minf + (Mf : ℝ≥0∞) * Mf * ENNReal.ofReal (c * Real.exp (-(2 : ℝ) ^ j / 2) ^ (min 1 (p - γ ^ 2 / 4))) * I ∧
        Minf ≤ (∫⁻ h, (∫⁻ z, f z * al Y m j h z ∂ν) * (∫⁻ z, f z * al Y m k h z ∂ν) ∂MoT.N23.planeGFF) +
          (Mf : ℝ≥0∞) * Mf * ENNReal.ofReal (c * Real.exp (-(2 : ℝ) ^ j / 2) ^ (min 1 (p - γ ^ 2 / 4))) * I := by
  have hp0 : 0 < p := lt_of_le_of_lt (by positivity) hp
  obtain ⟨N, hN, near⟩ := near_bound H
  obtain ⟨c, A, hc, hA, hFA, hev⟩ := approx γ hγ p hp K hK N s₀ hN near
  set θ := min 1 (p - γ ^ 2 / 4) with hθ
  have hθ0 : 0 < θ := lt_min one_pos (by linarith)
  -- the energy
  have hked : Measurable fun q : ℂ × ℂ => edist q.1 q.2 ^ (-p) := measurable_edist.pow_const _
  set I := ∫⁻ q : ℂ × ℂ, edist q.1 q.2 ^ (-p) ∂ν.prod ν with hIdef
  have hIlt : I < ⊤ := by rw [hIdef, lintegral_prod _ hked.aemeasurable]; exact hI
  have hae : ∀ᵐ q ∂ν.prod ν, q.1 ∈ K ∧ q.2 ∈ K ∧ q.1 ≠ q.2 := by
    have h1 : ∀ᵐ q ∂ν.prod ν, q.1 ∈ K := (Measure.quasiMeasurePreserving_fst).ae hνK
    have h2 : ∀ᵐ q ∂ν.prod ν, q.2 ∈ K := (Measure.quasiMeasurePreserving_snd).ae hνK
    have h3 := ae_lt_top hked hIlt.ne
    filter_upwards [h1, h2, h3] with q a b c
    refine ⟨a, b, fun hq => ?_⟩
    rw [hq, edist_self, ENNReal.zero_rpow_of_neg (by linarith)] at c
    exact lt_irrefl _ c
  have hked' : ∀ z w : ℂ, z ≠ w → edist z w ^ (-p) = ENNReal.ofReal (‖z - w‖ ^ (-p)) := fun z w h => by
    rw [edist_dist, dist_eq_norm, ENNReal.ofReal_rpow_of_pos (norm_pos_iff.2 (sub_ne_zero.2 h))]
  -- the variables
  set X : ℕ → Fld ⊤ → ℝ≥0∞ := fun j h => ∫⁻ z, f z * al Y m j h z ∂ν with hX
  have hXm : ∀ j, Measurable (X j) := fun j =>
    Measurable.lintegral_prod_right' (f := fun q : Fld ⊤ × ℂ => f q.2 * al Y m j q.1 q.2)
      ((hf.comp measurable_snd).mul (meas_al H j))
  have hfa : ∀ j, Measurable fun q : Fld ⊤ × ℂ => f q.2 * al Y m j q.1 q.2 := fun j => (hf.comp measurable_snd).mul (meas_al H j)
  set w : ℂ × ℂ → ℝ≥0∞ := fun q => f q.1 * f q.2 with hw
  have hwm : Measurable w := (hf.comp measurable_fst).mul (hf.comp measurable_snd)
  set Minf := ∫⁻ q, w q * ENNReal.ofReal (F γ q.1 q.2) ∂ν.prod ν with hMinf
  have hFm : Measurable fun q : ℂ × ℂ => F γ q.1 q.2 := by
    unfold F
    refine Real.measurable_exp.comp (Measurable.sub ?_ ?_)
    · exact (((cont_pl.comp continuous_fst).add (cont_pl.comp continuous_snd)).measurable).const_mul _
    · exact (Real.measurable_log.comp (measurable_fst.sub measurable_snd).norm).const_mul _
  have hMM : ∀ q : ℂ × ℂ, w q ≤ (Mf : ℝ≥0∞) * Mf := fun q => mul_le_mul' (hfM _) (hfM _)
  have hMinflt : Minf < ⊤ := by
    have h1 : Minf ≤ ∫⁻ q : ℂ × ℂ, ((Mf : ℝ≥0∞) * Mf * ENNReal.ofReal A) * edist q.1 q.2 ^ (-p) ∂ν.prod ν := by
      refine lintegral_mono_ae ?_
      filter_upwards [hae] with q hq
      show w q * ENNReal.ofReal (F γ q.1 q.2) ≤ (Mf : ℝ≥0∞) * Mf * ENNReal.ofReal A * edist q.1 q.2 ^ (-p)
      rw [hked' _ _ hq.2.2, mul_assoc ((Mf : ℝ≥0∞) * Mf), ← ENNReal.ofReal_mul hA]
      exact mul_le_mul' (hMM q) (ENNReal.ofReal_le_ofReal (hFA _ hq.1 _ hq.2.1 hq.2.2))
    refine lt_of_le_of_lt h1 ?_
    rw [lintegral_const_mul _ hked]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.coe_lt_top)
      ENNReal.ofReal_lt_top) hIlt
  set r : ℕ → ℝ := fun j => Real.exp (-(2 : ℝ) ^ j / 2) with hr
  set Err : ℕ → ℝ≥0∞ := fun j => (Mf : ℝ≥0∞) * Mf * ENNReal.ofReal (c * r j ^ θ) * I with hErr
  have hErrlt : ∀ j, Err j < ⊤ := fun j =>
    ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.coe_lt_top)
      ENNReal.ofReal_lt_top) hIlt
  -- the second moments
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (hev.and
    ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))).eventually_ge_atTop s₀))
  have hM : ∀ j k, J ≤ j → j ≤ k →
      (∫⁻ h, X j h * X k h ∂MoT.N23.planeGFF) ≤ Minf + Err j ∧ Minf ≤ (∫⁻ h, X j h * X k h ∂MoT.N23.planeGFF) + Err j := by
    intro j k hj hjk
    obtain ⟨happ, hjs⟩ := hJ j hj
    have hks : s₀ ≤ (2 : ℝ) ^ k := hjs.trans (pow_le_pow_right₀ one_le_two hjk)
    have h2jk : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ one_le_two hjk
    have e1 : ∀ h, X j h * X k h = ∫⁻ q, (f q.1 * al Y m j h q.1) * (f q.2 * al Y m k h q.2) ∂ν.prod ν := fun h =>
      (lintegral_prod_mul (f := fun z => f z * al Y m j h z) (g := fun z => f z * al Y m k h z)
        ((hfa j).comp measurable_prodMk_left).aemeasurable ((hfa k).comp measurable_prodMk_left).aemeasurable).symm
    have m1 : Measurable fun x : Fld ⊤ × (ℂ × ℂ) =>
        (f x.2.1 * al Y m j x.1 x.2.1) * (f x.2.2 * al Y m k x.1 x.2.2) :=
      ((hfa j).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
        ((hfa k).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
    have e2 : (∫⁻ h, X j h * X k h ∂MoT.N23.planeGFF) =
        ∫⁻ q, w q * (∫⁻ h, al Y m j h q.1 * al Y m k h q.2 ∂MoT.N23.planeGFF) ∂ν.prod ν := by
      simp only [e1]
      rw [lintegral_lintegral_swap m1.aemeasurable]
      refine lintegral_congr fun q => ?_
      have m2 : Measurable fun h => al Y m j h q.1 * al Y m k h q.2 :=
        ((meas_al H j).comp (measurable_id.prodMk measurable_const)).mul
          ((meas_al H k).comp (measurable_id.prodMk measurable_const))
      rw [← lintegral_const_mul _ m2]
      refine lintegral_congr fun h => ?_
      simp only [hw]; ring
    -- the inner second moment
    have hin : ∀ᵐ q ∂ν.prod ν,
        (∫⁻ h, al Y m j h q.1 * al Y m k h q.2 ∂MoT.N23.planeGFF) ≤
            ENNReal.ofReal (F γ q.1 q.2) + ENNReal.ofReal (c * r j ^ θ) * edist q.1 q.2 ^ (-p) ∧
        ENNReal.ofReal (F γ q.1 q.2) ≤
            (∫⁻ h, al Y m j h q.1 * al Y m k h q.2 ∂MoT.N23.planeGFF) + ENNReal.ofReal (c * r j ^ θ) * edist q.1 q.2 ^ (-p) := by
      filter_upwards [hae] with q hq
      set e : Fld ⊤ → ℂ → ℝ → ℝ≥0∞ := fun h z s => ENNReal.ofReal (m (s, z)) * wk Y MoT.N23.planeGFF (s, z) h with he
      have me : ∀ z, Measurable fun x : Fld ⊤ × ℝ => e x.1 z x.2 := fun z => by
        have h1 : Measurable fun x : Fld ⊤ × ℝ => (x.2, z) := measurable_snd.prodMk measurable_const
        exact (ENNReal.measurable_ofReal.comp (H.meas.comp h1)).mul (H.lf.meas_wk.comp (measurable_fst.prodMk h1))
      have e3 : ∀ h, al Y m j h q.1 * al Y m k h q.2 = ∫⁻ t, e h q.1 t.1 * e h q.2 t.2 ∂(kap j).prod (kap k) := fun h =>
        (lintegral_prod_mul (f := fun s => e h q.1 s) (g := fun s => e h q.2 s)
          ((me q.1).comp measurable_prodMk_left).aemeasurable ((me q.2).comp measurable_prodMk_left).aemeasurable).symm
      have m3 : Measurable fun x : Fld ⊤ × (ℝ × ℝ) => e x.1 q.1 x.2.1 * e x.1 q.2 x.2.2 :=
        ((me q.1).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
          ((me q.2).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
      have e4 : (∫⁻ h, al Y m j h q.1 * al Y m k h q.2 ∂MoT.N23.planeGFF) =
          ∫⁻ t, ENNReal.ofReal (B γ t.1 q.1 t.2 q.2) ∂(kap j).prod (kap k) := by
        simp only [e3]
        rw [lintegral_lintegral_swap m3.aemeasurable]
        refine lintegral_congr_ae ?_
        have a1 : ∀ᵐ t ∂(kap j).prod (kap k), (2 : ℝ) ^ j ≤ t.1 := (Measure.quasiMeasurePreserving_fst).ae (kap_ae j)
        have a2 : ∀ᵐ t ∂(kap j).prod (kap k), (2 : ℝ) ^ k ≤ t.2 := (Measure.quasiMeasurePreserving_snd).ae (kap_ae k)
        filter_upwards [a1, a2] with t t1 t2
        rw [← second]
        refine lintegral_congr fun h => ?_
        rw [H.eq _ (hjs.trans t1) _ hq.1, H.eq _ (hks.trans t2) _ hq.2.1]
      have hb : ∀ᵐ t ∂(kap j).prod (kap k),
          ENNReal.ofReal (B γ t.1 q.1 t.2 q.2) ≤
              ENNReal.ofReal (F γ q.1 q.2) + ENNReal.ofReal (c * r j ^ θ) * edist q.1 q.2 ^ (-p) ∧
          ENNReal.ofReal (F γ q.1 q.2) ≤
              ENNReal.ofReal (B γ t.1 q.1 t.2 q.2) + ENNReal.ofReal (c * r j ^ θ) * edist q.1 q.2 ^ (-p) := by
        have a1 : ∀ᵐ t ∂(kap j).prod (kap k), (2 : ℝ) ^ j ≤ t.1 := (Measure.quasiMeasurePreserving_fst).ae (kap_ae j)
        have a2 : ∀ᵐ t ∂(kap j).prod (kap k), (2 : ℝ) ^ k ≤ t.2 := (Measure.quasiMeasurePreserving_snd).ae (kap_ae k)
        filter_upwards [a1, a2] with t t1 t2
        have h1 := happ t.1 t.2 t1 (h2jk.trans t2) _ hq.1 _ hq.2.1 hq.2.2
        have h2 : 0 ≤ c * r j ^ θ := mul_nonneg hc (Real.rpow_nonneg (Real.exp_pos _).le _)
        rw [hked' _ _ hq.2.2, ← ENNReal.ofReal_mul h2]
        obtain ⟨h3, h4⟩ := abs_le.1 h1
        constructor
        · refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
          simp only [hr]; linarith
        · refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
          simp only [hr]; linarith
      have mB : Measurable fun t : ℝ × ℝ => ENNReal.ofReal (B γ t.1 q.1 t.2 q.2) := by
        have e5 : (fun t : ℝ × ℝ => ENNReal.ofReal (B γ t.1 q.1 t.2 q.2)) =
            fun t => ∫⁻ h, ENNReal.ofReal (D γ t.1 q.1 h) * ENNReal.ofReal (D γ t.2 q.2 h) ∂MoT.N23.planeGFF := by
          funext t; rw [second]
        have mQ : ∀ z, Measurable fun s => Q s z := fun z => by
          have : StronglyMeasurable (Function.uncurry fun (s : ℝ) (u : ℂ) => bulkBump u * Real.posLog ‖z + Real.exp (-s) • u‖) := by
            refine Continuous.stronglyMeasurable ?_
            exact (dns_bulk.cont.comp continuous_snd).mul (cont_pl.comp (continuous_const.add
              ((Real.continuous_exp.comp continuous_fst.neg).smul continuous_snd)))
          exact this.integral_prod_right.measurable
        have mE : Measurable fun t : ℝ × ℝ => E t.1 q.1 t.2 q.2 := by
          have h1 : Measurable fun x : (ℝ × ℝ) × ℂ => bulkBump x.2 * G x.1.2 q.2 (q.1 + Real.exp (-x.1.1) • x.2) := by
            refine (dns_bulk.cont.measurable.comp measurable_snd).mul ?_
            unfold G
            refine (measurable_snd.comp measurable_fst).neg.add ((measurable_lp dns_bulk.cont).comp ?_)
            exact (by fun_prop : Continuous fun x : (ℝ × ℝ) × ℂ =>
              Real.exp x.1.2 • (q.1 + Real.exp (-x.1.1) • x.2 - q.2)).measurable
          exact (h1.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
        unfold B
        exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
          (((((mQ q.1).comp measurable_fst).add ((mQ q.2).comp measurable_snd)).const_mul _).sub (mE.const_mul _)))
      rw [e4]
      constructor
      · refine (lintegral_mono_ae (hb.mono fun t ht => ht.1)).trans_eq ?_
        rw [lintegral_const, measure_univ, mul_one]
      · have h1 := lintegral_mono_ae (hb.mono fun t ht => ht.2)
        rw [lintegral_const, measure_univ, mul_one, lintegral_add_right _ measurable_const, lintegral_const,
          measure_univ, mul_one] at h1
        exact h1
    have hrest : (∫⁻ q, w q * (ENNReal.ofReal (c * r j ^ θ) * edist q.1 q.2 ^ (-p)) ∂ν.prod ν) ≤ Err j := by
      have h1 : (∫⁻ q, w q * (ENNReal.ofReal (c * r j ^ θ) * edist q.1 q.2 ^ (-p)) ∂ν.prod ν) ≤
          ∫⁻ q : ℂ × ℂ, ((Mf : ℝ≥0∞) * Mf * ENNReal.ofReal (c * r j ^ θ)) * edist q.1 q.2 ^ (-p) ∂ν.prod ν := by
        refine lintegral_mono fun q => ?_
        rw [mul_assoc ((Mf : ℝ≥0∞) * Mf)]
        exact mul_le_mul' (hMM q) le_rfl
      refine h1.trans_eq ?_
      rw [lintegral_const_mul _ hked]
    have mrest : Measurable fun q : ℂ × ℂ => w q * (ENNReal.ofReal (c * r j ^ θ) * edist q.1 q.2 ^ (-p)) :=
      hwm.mul (measurable_const.mul hked)
    rw [e2]
    constructor
    · have h1 : (∫⁻ q, w q * (∫⁻ h, al Y m j h q.1 * al Y m k h q.2 ∂MoT.N23.planeGFF) ∂ν.prod ν) ≤
          ∫⁻ q, (w q * ENNReal.ofReal (F γ q.1 q.2) +
            w q * (ENNReal.ofReal (c * r j ^ θ) * edist q.1 q.2 ^ (-p))) ∂ν.prod ν := by
        refine lintegral_mono_ae (hin.mono fun q hq => ?_)
        rw [← mul_add]; exact mul_le_mul' le_rfl hq.1
      rw [lintegral_add_right _ mrest] at h1
      exact h1.trans (add_le_add le_rfl hrest)
    · have h1 : Minf ≤ ∫⁻ q, (w q * (∫⁻ h, al Y m j h q.1 * al Y m k h q.2 ∂MoT.N23.planeGFF) +
            w q * (ENNReal.ofReal (c * r j ^ θ) * edist q.1 q.2 ^ (-p))) ∂ν.prod ν := by
        refine lintegral_mono_ae (hin.mono fun q hq => ?_)
        rw [← mul_add]; exact mul_le_mul' le_rfl hq.2
      rw [lintegral_add_right _ mrest] at h1
      exact h1.trans (add_le_add le_rfl hrest)
  exact ⟨J, c, Minf, I, hc, hMinflt, hIlt, hM⟩

/-- **The second moments are bounded.** -/
theorem sq_bound {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {p : ℝ} (hp : γ ^ 2 / 4 < p) {K : Set ℂ} (hK : IsCompact K)
    {Y : ℝ × ℂ → Fld ⊤ → ℝ} {m : ℝ × ℂ → ℝ} {s₀ C : ℝ} (H : Rep γ K Y m s₀ C)
    (f : ℂ → ℝ≥0∞) (hf : Measurable f) (Mf : ℝ≥0) (hfM : ∀ z, f z ≤ Mf)
    (ν : Measure ℂ) [IsFiniteMeasure ν] (hνK : ∀ᵐ z ∂ν, z ∈ K) (hI : ∫⁻ z, ∫⁻ w, edist z w ^ (-p) ∂ν ∂ν < ⊤) :
    ∃ J : ℕ, ∃ C' : ℝ≥0∞, C' < ⊤ ∧ ∀ j, J ≤ j →
      (∫⁻ h, (∫⁻ z, f z * al Y m j h z ∂ν) ^ 2 ∂MoT.N23.planeGFF) ≤ C' := by
  obtain ⟨J, c, Minf, I, hc, hMinf, hI', hM⟩ := moments hγ hp hK H f hf Mf hfM ν hνK hI
  refine ⟨J, Minf + (Mf : ℝ≥0∞) * Mf * ENNReal.ofReal c * I, ?_, fun j hj => ?_⟩
  · exact ENNReal.add_lt_top.2 ⟨hMinf, ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top
      ENNReal.coe_lt_top) ENNReal.ofReal_lt_top) hI'⟩
  simp only [pow_two]
  refine (hM j j hj le_rfl).1.trans ?_
  have h1 : c * Real.exp (-(2 : ℝ) ^ j / 2) ^ (min 1 (p - γ ^ 2 / 4)) ≤ c := by
    refine mul_le_of_le_one_right hc (Real.rpow_le_one (Real.exp_pos _).le (Real.exp_le_one_iff.2 ?_)
      (le_min zero_le_one (by linarith)))
    have : (0 : ℝ) ≤ 2 ^ j := by positivity
    linarith
  exact add_le_add le_rfl (mul_le_mul' (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal h1)) le_rfl)

/-- **Convergence over a fixed measure.** -/
theorem conv {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {p : ℝ} (hp : γ ^ 2 / 4 < p) {K : Set ℂ} (hK : IsCompact K)
    {Y : ℝ × ℂ → Fld ⊤ → ℝ} {m : ℝ × ℂ → ℝ} {s₀ C : ℝ} (H : Rep γ K Y m s₀ C)
    (f : ℂ → ℝ≥0∞) (hf : Measurable f) (Mf : ℝ≥0) (hfM : ∀ z, f z ≤ Mf)
    (ν : Measure ℂ) [IsFiniteMeasure ν] (hνK : ∀ᵐ z ∂ν, z ∈ K) (hI : ∫⁻ z, ∫⁻ w, edist z w ^ (-p) ∂ν ∂ν < ⊤) :
    ∀ᵐ h ∂MoT.N23.planeGFF, ∃ l, Tendsto (fun j => (∫⁻ z, f z * al Y m j h z ∂ν).toReal) atTop (𝓝 l) := by
  obtain ⟨J, c, Minf, I, hc, hMinflt, hIlt, hM0⟩ := moments hγ hp hK H f hf Mf hfM ν hνK hI
  set θ := min 1 (p - γ ^ 2 / 4) with hθ
  have hθ0 : 0 < θ := lt_min one_pos (by linarith)
  set X : ℕ → Fld ⊤ → ℝ≥0∞ := fun j h => ∫⁻ z, f z * al Y m j h z ∂ν with hX
  have hXm : ∀ j, Measurable (X j) := fun j =>
    Measurable.lintegral_prod_right' (f := fun q : Fld ⊤ × ℂ => f q.2 * al Y m j q.1 q.2)
      ((hf.comp measurable_snd).mul (meas_al H j))
  set r : ℕ → ℝ := fun j => Real.exp (-(2 : ℝ) ^ j / 2) with hr
  set Err : ℕ → ℝ≥0∞ := fun j => (Mf : ℝ≥0∞) * Mf * ENNReal.ofReal (c * r j ^ θ) * I with hErr
  have hErrlt : ∀ j, Err j < ⊤ := fun j =>
    ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.coe_lt_top)
      ENNReal.ofReal_lt_top) hIlt
  have hM : ∀ j k, J ≤ j → j ≤ k →
      (∫⁻ h, X j h * X k h ∂MoT.N23.planeGFF) ≤ Minf + Err j ∧ Minf ≤ (∫⁻ h, X j h * X k h ∂MoT.N23.planeGFF) + Err j := hM0
  -- from the second moments to convergence
  set x : ℕ → Fld ⊤ → ℝ := fun j h => (X j h).toReal with hx
  have hMlt : ∀ j k, J ≤ j → j ≤ k → (∫⁻ h, X j h * X k h ∂MoT.N23.planeGFF) < ⊤ := fun j k hj hjk =>
    lt_of_le_of_lt (hM j k hj hjk).1 (ENNReal.add_lt_top.2 ⟨hMinflt, hErrlt j⟩)
  have hXfin : ∀ j, J ≤ j → ∀ᵐ h ∂MoT.N23.planeGFF, X j h < ⊤ := fun j hj => by
    have mm : Measurable fun h => X j h * X j h := (hXm j).mul (hXm j)
    filter_upwards [ae_lt_top mm (hMlt j j hj le_rfl).ne] with h hh
    by_contra hc
    rw [not_lt, top_le_iff] at hc
    rw [hc, ENNReal.top_mul_top] at hh
    exact lt_irrefl _ hh
  have hxx : ∀ j k, J ≤ j → j ≤ k → Integrable (fun h => x j h * x k h) MoT.N23.planeGFF ∧
      (∫ h, x j h * x k h ∂MoT.N23.planeGFF) = (∫⁻ h, X j h * X k h ∂MoT.N23.planeGFF).toReal := by
    intro j k hj hjk
    have mm : Measurable fun h => X j h * X k h := (hXm j).mul (hXm k)
    have e : (fun h => x j h * x k h) = fun h => (X j h * X k h).toReal := by
      funext h; rw [ENNReal.toReal_mul]
    rw [e]
    exact ⟨integrable_toReal_of_lintegral_ne_top mm.aemeasurable (hMlt j k hj hjk).ne,
      integral_toReal mm.aemeasurable (ae_lt_top mm (hMlt j k hj hjk).ne)⟩
  set q : ℝ := Real.exp (-θ / 4) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.2 (by linarith)
  set L : ℝ := 2 * Real.sqrt (c * I.toReal * (Mf * Mf)) + 1 with hL
  have hL0 : 0 < L := by positivity
  have hrθ : ∀ j : ℕ, r j ^ θ ≤ q ^ j * q ^ j := by
    intro j
    have h2j : (j : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast (Nat.lt_two_pow_self (n := j)).le
    simp only [hr, hq]
    rw [← Real.exp_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_right h2j hθ0.le
    linarith
  have hErrR : ∀ j, (Err j).toReal = (Mf * Mf) * (c * r j ^ θ) * I.toReal := fun j => by
    simp only [hErr]
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal
      (mul_nonneg hc (Real.rpow_nonneg (Real.exp_pos _).le _))]
    rfl
  have hstep : ∀ j, J ≤ j → (∫⁻ h, ENNReal.ofReal |x (j + 1) h - x j h| ∂MoT.N23.planeGFF) ≤ ENNReal.ofReal (L * q ^ j) := by
    intro j hj
    have hj1 : J ≤ j + 1 := hj.trans (Nat.le_succ j)
    have close : ∀ a b, J ≤ a → a ≤ b → |(∫⁻ h, X a h * X b h ∂MoT.N23.planeGFF).toReal - Minf.toReal| ≤ (Err a).toReal := by
      intro a b ha hab
      obtain ⟨h1, h2⟩ := hM a b ha hab
      have h3 := ENNReal.toReal_mono (ENNReal.add_lt_top.2 ⟨hMinflt, hErrlt a⟩).ne h1
      have h4 := ENNReal.toReal_mono (ENNReal.add_lt_top.2 ⟨hMlt a b ha hab, hErrlt a⟩).ne h2
      rw [ENNReal.toReal_add hMinflt.ne (hErrlt a).ne] at h3
      rw [ENNReal.toReal_add (hMlt a b ha hab).ne (hErrlt a).ne] at h4
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have hmono : (Err (j + 1)).toReal ≤ (Err j).toReal := by
      rw [hErrR, hErrR]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hc) (by positivity))
        ENNReal.toReal_nonneg
      refine Real.rpow_le_rpow (Real.exp_pos _).le (Real.exp_le_exp.2 ?_) hθ0.le
      have : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (j + 1) := pow_le_pow_right₀ one_le_two (Nat.le_succ j)
      linarith
    obtain ⟨i00, e00⟩ := hxx j j hj le_rfl
    obtain ⟨i01, e01⟩ := hxx j (j + 1) hj (Nat.le_succ j)
    obtain ⟨i11, e11⟩ := hxx (j + 1) (j + 1) hj1 le_rfl
    have esq : (fun h => (x (j + 1) h - x j h) ^ 2) =
        fun h => x (j + 1) h * x (j + 1) h - 2 * (x j h * x (j + 1) h) + x j h * x j h := by
      funext h; ring
    have isq : Integrable (fun h => (x (j + 1) h - x j h) ^ 2) MoT.N23.planeGFF := by
      rw [esq]; exact (i11.sub (i01.const_mul 2)).add i00
    have hsq : (∫ h, (x (j + 1) h - x j h) ^ 2 ∂MoT.N23.planeGFF) ≤ 4 * (Err j).toReal := by
      have i2 : Integrable (fun h => x (j + 1) h * x (j + 1) h - 2 * (x j h * x (j + 1) h)) MoT.N23.planeGFF :=
        i11.sub (i01.const_mul 2)
      rw [esq, integral_add i2 i00, integral_sub i11 (i01.const_mul 2), integral_const_mul, e00, e01, e11]
      have a := abs_le.1 (close j j hj le_rfl)
      have b := abs_le.1 (close j (j + 1) hj (Nat.le_succ j))
      have d := abs_le.1 (close (j + 1) (j + 1) hj1 le_rfl)
      linarith [a.2, b.1, d.2]
    set t : ℝ := L * q ^ j with ht
    have ht0 : 0 < t := mul_pos hL0 (pow_pos hq0 _)
    have hbig : 4 * (Err j).toReal ≤ t * t := by
      rw [hErrR]
      have h1 : 4 * ((Mf : ℝ) * Mf * (c * r j ^ θ) * I.toReal) =
          (4 * (c * I.toReal * (Mf * Mf))) * r j ^ θ := by ring
      have h2 : 4 * (c * I.toReal * (Mf * Mf)) ≤ L * L := by
        have h0 : 0 ≤ c * I.toReal * ((Mf : ℝ) * Mf) := by
          have := ENNReal.toReal_nonneg (a := I); positivity
        have h3 := Real.mul_self_sqrt h0
        have h4 := Real.sqrt_nonneg (c * I.toReal * ((Mf : ℝ) * Mf))
        rw [hL]; nlinarith
      rw [h1, ht]
      calc (4 * (c * I.toReal * (Mf * Mf))) * r j ^ θ ≤ (L * L) * (q ^ j * q ^ j) :=
            mul_le_mul h2 (hrθ j) (Real.rpow_nonneg (Real.exp_pos _).le _) (mul_self_nonneg _)
        _ = L * q ^ j * (L * q ^ j) := by ring
    have mx : ∀ a, Measurable (x a) := fun a => (hXm a).ennreal_toReal
    have iabs : Integrable (fun h => |x (j + 1) h - x j h|) MoT.N23.planeGFF := by
      refine ((isq.div_const t).add (integrable_const t)).mono' (((mx _).sub (mx _)).norm).aestronglyMeasurable
        (ae_of_all _ fun h => ?_)
      rw [Real.norm_eq_abs, abs_abs]
      simp only [Pi.add_apply]
      rw [div_add' _ _ _ ht0.ne', le_div_iff₀ ht0]
      nlinarith [sq_abs (x (j + 1) h - x j h), sq_nonneg (|x (j + 1) h - x j h| - t), abs_nonneg (x (j + 1) h - x j h)]
    rw [← ofReal_integral_eq_lintegral_ofReal iabs (ae_of_all _ fun h => abs_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (∫ h, |x (j + 1) h - x j h| ∂MoT.N23.planeGFF) ≤
        ∫ h, ((x (j + 1) h - x j h) ^ 2 / t + t) / 2 ∂MoT.N23.planeGFF := by
      refine integral_mono iabs (((isq.div_const t).add (integrable_const t)).div_const 2) fun h => ?_
      rw [le_div_iff₀ two_pos, div_add' _ _ _ ht0.ne', le_div_iff₀ ht0]
      nlinarith [sq_abs (x (j + 1) h - x j h), sq_nonneg (|x (j + 1) h - x j h| - t)]
    have h2 : (∫ h, ((x (j + 1) h - x j h) ^ 2 / t + t) / 2 ∂MoT.N23.planeGFF) =
        ((∫ h, (x (j + 1) h - x j h) ^ 2 ∂MoT.N23.planeGFF) / t + t) / 2 := by
      rw [integral_div, integral_add (isq.div_const t) (integrable_const t), integral_div, integral_const,
        probReal_univ, one_smul]
    have h3 : (∫ h, (x (j + 1) h - x j h) ^ 2 ∂MoT.N23.planeGFF) / t ≤ t := by
      rw [div_le_iff₀ ht0]; exact hsq.trans hbig
    rw [h2] at h1
    linarith
  have hsum : ∀ᵐ h ∂MoT.N23.planeGFF, Summable fun n => |x (n + J + 1) h - x (n + J) h| := by
    have mx : ∀ a, Measurable (x a) := fun a => (hXm a).ennreal_toReal
    have md : ∀ n, Measurable fun h => ENNReal.ofReal |x (n + J + 1) h - x (n + J) h| := fun n =>
      ENNReal.measurable_ofReal.comp ((mx _).sub (mx _)).norm
    have hg : Summable fun n : ℕ => L * q ^ (n + J) :=
      (((summable_geometric_of_lt_one hq0.le hq1).mul_right (q ^ J)).mul_left L).congr fun n => by rw [pow_add]
    have h1 : (∫⁻ h, ∑' n, ENNReal.ofReal |x (n + J + 1) h - x (n + J) h| ∂MoT.N23.planeGFF) < ⊤ := by
      rw [lintegral_tsum fun n => (md n).aemeasurable]
      refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun n => hstep (n + J) (Nat.le_add_left _ _)) ?_
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg hL0.le (pow_nonneg hq0.le _)) hg]
      exact ENNReal.ofReal_lt_top
    filter_upwards [ae_lt_top (Measurable.ennreal_tsum md) h1.ne] with h hh
    have h2 := ENNReal.summable_toReal hh.ne
    exact h2.congr fun n => ENNReal.toReal_ofReal (abs_nonneg _)
  filter_upwards [hsum] with h hh
  have hc : CauchySeq fun n => x (n + J) h := by
    refine cauchySeq_of_summable_dist (hh.congr fun n => ?_)
    rw [Real.dist_eq, abs_sub_comm]
    congr 3
    omega
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨l, (tendsto_add_atTop_iff_nat J).1 hl⟩

/-! ## The chaos of `23.5` on a compact set -/

theorem chaos_restrict (γ : ℝ) (ρ : Measure ℂ) (K : Set ℂ) (hK : IsCompact K) (hKH : K ⊆ IGBlueprint.H) :
    ∀ᶠ j : ℕ in atTop, (∀ z ∈ K, ∀ s, (2 : ℝ) ^ j ≤ s → Metric.closedBall z (Real.exp (-s)) ⊆ IGBlueprint.H) ∧
      ∀ h : Fld ⊤, (MoT.N23.chaosSeq γ h ρ j).restrict K =
        (ρ.restrict K).withDensity fun z => ENNReal.ofReal ((MoT.S03A2.areaS (γ / 2)).den h (2 ^ j) z) := by
  have hHo : IsOpen IGBlueprint.H := isOpen_lt continuous_const Complex.continuous_im
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open hHo hKH
  have htend : Tendsto (fun j : ℕ => Real.exp (-(2 : ℝ) ^ j)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  filter_upwards [htend.eventually_le_const hδ] with j hj
  have hball : ∀ z ∈ K, ∀ s, (2 : ℝ) ^ j ≤ s → Metric.closedBall z (Real.exp (-s)) ⊆ IGBlueprint.H := fun z hz s hs =>
    ((Metric.closedBall_subset_closedBall ((Real.exp_le_exp.2 (neg_le_neg hs)).trans hj)).trans
      (Metric.closedBall_subset_cthickening hz δ)).trans hsub
  refine ⟨hball, fun h => ?_⟩
  unfold MoT.N23.chaosSeq
  rw [restrict_withDensity hK.measurableSet]
  refine withDensity_congr_ae (ae_restrict_of_forall_mem hK.measurableSet fun z hz => ?_)
  unfold MoT.S03A2.Sch.den
  have hn : (((2 ^ j : ℕ)) : ℝ) = (2 : ℝ) ^ j := by push_cast; rfl
  refine congrArg (fun I => ENNReal.ofReal (((2 ^ j : ℕ) : ℝ)⁻¹ * I)) (intervalIntegral.integral_congr fun s hs => ?_)
  have h2 : (0 : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [uIcc_of_le (by linarith)] at hs
  have hs' : (2 : ℝ) ^ j ≤ s := hn ▸ hs.1
  show MoT.N23.chaosDens γ h s z = (MoT.S03A2.areaS (γ / 2)).D h s z
  rw [MoT.S03A2.areaS_D]
  unfold MoT.N23.chaosDens areaDens
  rw [if_pos (hball z hz s hs'), if_pos (show Metric.closedBall z (Real.exp (-s)) ⊆ points ⊤ from fun _ _ => trivial)]
  congr 2
  ring

theorem chaos_locFin (γ : ℝ) (ρ : Measure ℂ) (h : Fld ⊤) (K : Set ℂ) (hK : IsCompact K) (hKH : K ⊆ IGBlueprint.H)
    (hρ : ρ K < ⊤) : ∀ᶠ j : ℕ in atTop, MoT.N23.chaosSeq γ h ρ j K < ⊤ := by
  have hfit := MoT.S03A2.areaS_fits (γ / 2) ⊤
  have htp : Tendsto (fun j : ℕ => 2 ^ j) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  filter_upwards [chaos_restrict γ ρ K hK hKH,
    htp.eventually ((MoT.S03A2.areaS (γ / 2)).den_bdd h hfit hK (fun _ _ => trivial))] with j hj hb
  obtain ⟨C, hC⟩ := hb
  rw [← Measure.restrict_apply_self (MoT.N23.chaosSeq γ h ρ j) K, hj.2 h, withDensity_apply _ hK.measurableSet,
    Measure.restrict_restrict hK.measurableSet, inter_self]
  refine lt_of_le_of_lt (setLIntegral_mono measurable_const fun z hz => ENNReal.ofReal_le_ofReal (hC z hz)) ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hρ

/-- The integral against the chaos is the variable of `conv`. -/
theorem chaos_integral {γ : ℝ} {K : Set ℂ} {Y : ℝ × ℂ → Fld ⊤ → ℝ} {m : ℝ × ℂ → ℝ} {s₀ C : ℝ} (H : Rep γ K Y m s₀ C)
    (ρ : Measure ℂ) (hK : IsCompact K) (hKH : K ⊆ IGBlueprint.H) (f : ℂ → ℝ) (hf : Measurable f) (hf0 : ∀ z, 0 ≤ f z)
    (hfK : ∀ z, z ∉ K → f z = 0) :
    ∀ᶠ j : ℕ in atTop, ∀ h : Fld ⊤, ∫ z, f z ∂MoT.N23.chaosSeq γ h ρ j =
      (∫⁻ z, ENNReal.ofReal (f z) * al Y m j h z ∂ρ.restrict K).toReal := by
  have hfit := MoT.S03A2.areaS_fits (γ / 2) ⊤
  filter_upwards [chaos_restrict γ ρ K hK hKH,
    (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))).eventually_ge_atTop s₀] with j hj hjs h
  set S := MoT.S03A2.areaS (γ / 2) with hS
  have md : Measurable fun z => ENNReal.ofReal (S.den h (2 ^ j) z) := ENNReal.measurable_ofReal.comp (S.meas_den h _)
  have h1 : ∫ z, f z ∂MoT.N23.chaosSeq γ h ρ j = ∫ z, S.den h (2 ^ j) z * f z ∂ρ.restrict K := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) hfK, hj.2 h,
      integral_withDensity_eq_integral_toReal_smul md (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (S.den_nonneg h _ z)]
  have h2 : ∀ z ∈ K, al Y m j h z = ENNReal.ofReal (S.den h (2 ^ j) z) := by
    intro z hz
    have hn : (((2 ^ j : ℕ)) : ℝ) = (2 : ℝ) ^ j := by push_cast; rfl
    have hle : (2 : ℝ) ^ j ≤ 2 * 2 ^ j := by
      have : (0 : ℝ) < 2 ^ j := by positivity
      linarith
    have hint : IntervalIntegrable (fun s => S.D h s z) volume ((2 : ℝ) ^ j) (2 * 2 ^ j) := by
      refine S.int_D h fun s _ => ?_
      show Metric.closedBall _ _ ⊆ points ⊤
      exact fun _ _ => trivial
    have h3 : al Y m j h z = ∫⁻ s, ENNReal.ofReal (S.D h s z) ∂kap j := by
      refine lintegral_congr_ae ((kap_ae j).mono fun s hs => ?_)
      dsimp only
      rw [hS, MoT.S03A2.areaS_D, D_area]
      exact (H.eq s (hjs.trans hs) z hz h).symm
    rw [h3, kap, lintegral_smul_measure, smul_eq_mul,
      ← ofReal_integral_eq_lintegral_ofReal (hint.1) (ae_of_all _ fun s => S.D_nonneg h s z),
      ← ENNReal.ofReal_mul (by positivity)]
    unfold MoT.S03A2.Sch.den
    rw [hn, intervalIntegral.integral_of_le hle]
  have h4 : (∫⁻ z, ENNReal.ofReal (f z) * al Y m j h z ∂ρ.restrict K) =
      ∫⁻ z, ENNReal.ofReal (S.den h (2 ^ j) z * f z) ∂ρ.restrict K := by
    refine lintegral_congr_ae (ae_restrict_of_forall_mem hK.measurableSet fun z hz => ?_)
    dsimp only
    rw [h2 z hz, ENNReal.ofReal_mul (S.den_nonneg h _ z), mul_comm]
  have mp : Measurable fun z => S.den h (2 ^ j) z * f z := (S.meas_den h _).mul hf
  rw [h1, h4]
  exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => mul_nonneg (S.den_nonneg h _ z) (hf0 z))
    mp.aestronglyMeasurable

/-- **The limit for one nonnegative test function**, over the independent random measure. -/
theorem one (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (μA : Measure Curve) [IsProbabilityMeasure μA] (ρ : Curve → Measure ℂ)
    (hρ : Measurable ρ) (he : ∀ᵐ a ∂μA, ∃ p : ℝ, γ ^ 2 / 4 < p ∧ MoT.N23.HasFiniteEnergy (ρ a) p)
    (f : ℂ → ℝ) (hf : Continuous f) (hf0 : ∀ z, 0 ≤ f z) (hfc : HasCompactSupport f) (K : Set ℂ) (hK : IsCompact K)
    (hKH : K ⊆ IGBlueprint.H) (hfK : ∀ z, z ∉ K → f z = 0) :
    ∀ᵐ q ∂μA.prod MoT.N23.planeGFF, ρ q.1 K < ⊤ →
      ∃ l, Tendsto (fun j => ∫ z, f z ∂MoT.N23.chaosSeq γ q.2 (ρ q.1) j) atTop (𝓝 l) := by
  obtain ⟨Y, m, s₀, C, H⟩ := rep γ hγ K hK
  obtain ⟨Mf, hMf⟩ := hf.bounded_above_of_compact_support hfc
  have hfM : ∀ z, ENNReal.ofReal (f z) ≤ (Mf.toNNReal : ℝ≥0∞) := fun z =>
    ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hMf z))
  have mf : Measurable fun z => ENNReal.ofReal (f z) := ENNReal.measurable_ofReal.comp hf.measurable
  have mm : Measurable fun a => ρ a K := (Measure.measurable_coe hK.measurableSet).comp hρ
  -- the normalized restriction is a finite kernel
  have mk : Measurable fun a => (ρ a K + 1)⁻¹ • (ρ a).restrict K := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hs]
    exact ((mm.add measurable_const).inv).mul ((Measure.measurable_coe (hs.inter hK.measurableSet)).comp hρ)
  let κ : Kernel (Curve × Fld ⊤) ℂ :=
    ⟨fun q => (ρ q.1 K + 1)⁻¹ • (ρ q.1).restrict K, mk.comp measurable_fst⟩
  have : IsFiniteKernel κ := by
    refine ⟨⟨1, ENNReal.one_lt_top, fun q => ?_⟩⟩
    show ((ρ q.1 K + 1)⁻¹ • (ρ q.1).restrict K) univ ≤ 1
    rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul, mul_comm, ← div_eq_mul_inv]
    exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact le_self_add)
  set Φ : ℕ → Curve × Fld ⊤ → ℝ≥0∞ := fun j q =>
    (ρ q.1 K + 1) * ∫⁻ z, ENNReal.ofReal (f z) * al Y m j q.2 z ∂κ q with hΦ
  have mΦ : ∀ j, Measurable (Φ j) := fun j => by
    refine ((mm.comp measurable_fst).add measurable_const).mul ?_
    refine Measurable.lintegral_kernel_prod_right (κ := κ)
      (f := fun (q : Curve × Fld ⊤) z => ENNReal.ofReal (f z) * al Y m j q.2 z) ?_
    exact (mf.comp measurable_snd).mul
      ((meas_al H j).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hΦeq : ∀ j (q : Curve × Fld ⊤), ρ q.1 K < ⊤ →
      Φ j q = ∫⁻ z, ENNReal.ofReal (f z) * al Y m j q.2 z ∂(ρ q.1).restrict K := by
    intro j q hq
    have h0 : ρ q.1 K + 1 ≠ 0 := by simp
    have htop : ρ q.1 K + 1 ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hq.ne, ENNReal.one_ne_top⟩
    show (ρ q.1 K + 1) * ∫⁻ z, ENNReal.ofReal (f z) * al Y m j q.2 z ∂((ρ q.1 K + 1)⁻¹ • (ρ q.1).restrict K) = _
    rw [lintegral_smul_measure, smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel h0 htop, one_mul]
  have mset : MeasurableSet {q : Curve × Fld ⊤ | ∃ l, Tendsto (fun j => (Φ j q).toReal) atTop (𝓝 l)} :=
    measurableSet_exists_tendsto fun j => (mΦ j).ennreal_toReal
  have main : ∀ᵐ q ∂μA.prod MoT.N23.planeGFF, ρ q.1 K < ⊤ → ∃ l, Tendsto (fun j => (Φ j q).toReal) atTop (𝓝 l) := by
    have m2 : MeasurableSet {q : Curve × Fld ⊤ | ρ q.1 K < ⊤ → ∃ l, Tendsto (fun j => (Φ j q).toReal) atTop (𝓝 l)} :=
      ((mm.comp measurable_fst) measurableSet_Iio).himp mset
    refine (Measure.ae_prod_iff_ae_ae m2).2 ?_
    filter_upwards [he] with a ⟨p, hp, hfe⟩
    by_cases ha : ρ a K < ⊤
    swap
    · exact ae_of_all _ fun h h' => absurd h' ha
    have hfin : IsFiniteMeasure ((ρ a).restrict K) := ⟨by rwa [Measure.restrict_apply_univ]⟩
    have hI := hfe K hKH hK
    filter_upwards [conv hγ hp hK H (fun z => ENNReal.ofReal (f z)) mf Mf.toNNReal hfM ((ρ a).restrict K)
      (ae_restrict_mem hK.measurableSet) hI] with h hh _
    exact hh.imp fun l hl => hl.congr fun j => by rw [hΦeq j (a, h) ha]
  filter_upwards [main] with q hq hfin
  obtain ⟨l, hl⟩ := hq hfin
  refine ⟨l, hl.congr' ?_⟩
  filter_upwards [chaos_integral H (ρ q.1) hK hKH f hf.measurable hf0 hfK] with j hj
  rw [hj q.2, hΦeq j q hfin]

/-- A measure of finite energy is finite on compact sets. -/
theorem fin_of_energy (ρ : Measure ℂ) (p : ℝ) (hp : 0 < p) (h : MoT.N23.HasFiniteEnergy ρ p) (K : Set ℂ)
    (hK : IsCompact K) (hKH : K ⊆ IGBlueprint.H) : ρ K < ⊤ := by
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
  have hI := h K hKH hK
  set c : ℝ≥0∞ := ENNReal.ofReal (2 * |M| + 1) ^ (-p) with hc
  have hc0 : c ≠ 0 := by
    rw [hc, Ne, ENNReal.rpow_eq_zero_iff]
    rintro (⟨-, h'⟩ | ⟨h', -⟩)
    · linarith
    · exact ENNReal.ofReal_ne_top h'
  have h1 : ∀ z ∈ K, (⊤ : ℝ≥0∞) ≤ ∫⁻ w in K, edist z w ^ (-p) ∂ρ := by
    intro z hz
    have h2 : (∫⁻ _ in K, c ∂ρ) ≤ ∫⁻ w in K, edist z w ^ (-p) ∂ρ := by
      refine lintegral_mono_ae (ae_restrict_of_forall_mem hK.measurableSet fun w hw => ?_)
      rw [hc, ENNReal.rpow_neg, ENNReal.rpow_neg, ENNReal.inv_le_inv]
      refine ENNReal.rpow_le_rpow ?_ hp.le
      rw [edist_dist, dist_eq_norm]
      refine ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans ?_)
      linarith [hM z hz, hM w hw, le_abs_self M]
    rwa [setLIntegral_const, htop, ENNReal.mul_top hc0] at h2
  have h3 : (∫⁻ _ in K, (⊤ : ℝ≥0∞) ∂ρ) ≤ ∫⁻ z in K, ∫⁻ w in K, edist z w ^ (-p) ∂ρ ∂ρ :=
    lintegral_mono_ae (ae_restrict_of_forall_mem hK.measurableSet h1)
  rw [setLIntegral_const, htop, ENNReal.top_mul_top] at h3
  exact absurd (lt_of_le_of_lt h3 hI) (lt_irrefl _)

end MoT.N23.Chaos

namespace MoT.N23.Piece

open MoT.N23.Chaos

/-- **23.5, b.** ("Chaos on the chord".) The chaos of the free field over an independent random measure of finite `p`-energy,
`p > γ²/4`, converges, and a continuous addition `φ` multiplies the limit by `e^{γφ/2}`, for all `φ` at once. -/
theorem n23_5_chaos (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (g : Ω → PlaneField) (A : Ω → Curve) (ρ : Curve → Measure ℂ) (hρ : Measurable ρ)
    (hg : HasLawOn P g planeGFF) (hA : HasLawOn P A (adjLaw (γ ^ 2) 0 0)) (hi : IndepFun g A P)
    (he : ∀ᵐ a ∂adjLaw (γ ^ 2) 0 0, ∃ p : ℝ, γ ^ 2 / 4 < p ∧ HasFiniteEnergy (ρ a) p) :
    ∀ᵐ x ∂P, ∃ M : Measure ℂ, ∀ φ : ℂ → ℝ, Continuous φ →
      QuantumZipper.IsVagueLimitOn IGBlueprint.H (chaosSeq γ (g x + regular ⊤ φ) (ρ (A x)))
        (M.withDensity fun z => ENNReal.ofReal (Real.exp (γ / 2 * φ z))) := by
  have hμA : IsProbabilityMeasure (adjLaw (γ ^ 2) 0 0) := hA.2 ▸ (Measure.isProbabilityMeasure_map_iff hA.1).2 inferInstance
  have hlaw : P.map (fun x => (A x, g x)) = (adjLaw (γ ^ 2) 0 0).prod planeGFF := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hA.1 hg.1).1 hi.symm, hA.2, hg.2]
  have hpair : AEMeasurable (fun x => (A x, g x)) P := hA.1.prodMk hg.1
  obtain ⟨Fam, hFc, hFd⟩ := QuantumZipper.VagueH.exists_denseTestFamily
  have hHo : IsOpen IGBlueprint.H := isOpen_lt continuous_const Complex.continuous_im
  -- the positive and negative parts of the functions of the family
  have part : ∀ f ∈ Fam, ∀ u : ℂ → ℝ, Continuous u → (∀ z, 0 ≤ u z) → (∀ z, z ∉ tsupport f → u z = 0) →
      ∀ᵐ x ∂P, ρ (A x) (tsupport f) < ⊤ →
        ∃ l, Tendsto (fun j => ∫ z, u z ∂chaosSeq γ (g x) (ρ (A x)) j) atTop (𝓝 l) := by
    intro f hf u hu hu0 huK
    have hfT := hFd.1 f hf
    have hK : IsCompact (tsupport f) := hfT.2.1
    have huc : HasCompactSupport u := HasCompactSupport.intro hK huK
    have h1 := one γ hγ (adjLaw (γ ^ 2) 0 0) ρ hρ he u hu hu0 huc _ hK hfT.2.2 huK
    rw [← hlaw] at h1
    exact ae_of_ae_map hpair h1
  have pos : ∀ᵐ x ∂P, ∀ f ∈ Fam, ρ (A x) (tsupport f) < ⊤ →
      ∃ l, Tendsto (fun j => ∫ z, max (f z) 0 ∂chaosSeq γ (g x) (ρ (A x)) j) atTop (𝓝 l) := by
    refine (ae_ball_iff hFc).2 fun f hf => ?_
    exact part f hf _ ((hFd.1 f hf).1.max continuous_const) (fun _ => le_max_right _ _)
      fun z hz => by rw [image_eq_zero_of_notMem_tsupport hz, max_self]
  have neg : ∀ᵐ x ∂P, ∀ f ∈ Fam, ρ (A x) (tsupport f) < ⊤ →
      ∃ l, Tendsto (fun j => ∫ z, max (-f z) 0 ∂chaosSeq γ (g x) (ρ (A x)) j) atTop (𝓝 l) := by
    refine (ae_ball_iff hFc).2 fun f hf => ?_
    exact part f hf _ ((hFd.1 f hf).1.neg.max continuous_const) (fun _ => le_max_right _ _)
      fun z hz => by rw [image_eq_zero_of_notMem_tsupport hz, neg_zero, max_self]
  have heP : ∀ᵐ x ∂P, ∃ p : ℝ, γ ^ 2 / 4 < p ∧ HasFiniteEnergy (ρ (A x)) p := by
    rw [← hA.2] at he
    exact ae_of_ae_map hA.1 he
  filter_upwards [pos, neg, heP] with x hpos hneg ⟨p, hp, hfe⟩
  set ν := ρ (A x) with hν
  have hp0 : 0 < p := lt_of_le_of_lt (by positivity) hp
  have hνfin : ∀ K, IsCompact K → K ⊆ IGBlueprint.H → ν K < ⊤ := fun K hK hKH => fin_of_energy ν p hp0 hfe K hK hKH
  have hloc : ∀ h : Fld ⊤, ∀ K, IsCompact K → K ⊆ IGBlueprint.H → ∀ᶠ j in atTop, chaosSeq γ h ν j K < ⊤ :=
    fun h K hK hKH => chaos_locFin γ ν h K hK hKH (hνfin K hK hKH)
  have hconv : ∀ f ∈ Fam, ∃ l, Tendsto (fun j => ∫ z, f z ∂chaosSeq γ (g x) ν j) atTop (𝓝 l) := by
    intro f hf
    have hfT := hFd.1 f hf
    have hK : IsCompact (tsupport f) := hfT.2.1
    obtain ⟨l₁, h1⟩ := hpos f hf (hνfin _ hK hfT.2.2)
    obtain ⟨l₂, h2⟩ := hneg f hf (hνfin _ hK hfT.2.2)
    refine ⟨l₁ - l₂, (h1.sub h2).congr' ?_⟩
    filter_upwards [hloc (g x) _ hK hfT.2.2] with j hj
    have hT1 : QuantumZipper.VagueH.IsTestH fun z => max (f z) 0 := by
      have hu : ∀ z, z ∉ tsupport f → (fun z => max (f z) 0) z = 0 := fun z hz => by
        show max (f z) 0 = 0
        rw [image_eq_zero_of_notMem_tsupport hz, max_self]
      have hsub : tsupport (fun z => max (f z) 0) ⊆ tsupport f :=
        closure_minimal (fun z hz => by by_contra h; exact hz (hu z h)) (isClosed_tsupport f)
      exact ⟨hfT.1.max continuous_const, HasCompactSupport.intro hK hu, hsub.trans hfT.2.2⟩
    have hT2 : QuantumZipper.VagueH.IsTestH fun z => max (-f z) 0 := by
      have hu : ∀ z, z ∉ tsupport f → (fun z => max (-f z) 0) z = 0 := fun z hz => by
        show max (-f z) 0 = 0
        rw [image_eq_zero_of_notMem_tsupport hz, neg_zero, max_self]
      have hsub : tsupport (fun z => max (-f z) 0) ⊆ tsupport f :=
        closure_minimal (fun z hz => by by_contra h; exact hz (hu z h)) (isClosed_tsupport f)
      exact ⟨hfT.1.neg.max continuous_const, HasCompactSupport.intro hK hu, hsub.trans hfT.2.2⟩
    have i1 : Integrable (fun z => max (f z) 0) (chaosSeq γ (g x) ν j) := by
      refine hT1.integrable (lt_of_le_of_lt (measure_mono ?_) hj)
      exact closure_minimal (fun z hz => by
        by_contra h; exact hz (by show max (f z) 0 = 0; rw [image_eq_zero_of_notMem_tsupport h, max_self])) (isClosed_tsupport f)
    have i2 : Integrable (fun z => max (-f z) 0) (chaosSeq γ (g x) ν j) := by
      refine hT2.integrable (lt_of_le_of_lt (measure_mono ?_) hj)
      exact closure_minimal (fun z hz => by
        by_contra h; exact hz (by show max (-f z) 0 = 0; rw [image_eq_zero_of_notMem_tsupport h, neg_zero, max_self])) (isClosed_tsupport f)
    rw [← integral_sub i1 i2]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    rcases le_total 0 (f z) with h | h
    · dsimp only; rw [max_eq_left h, max_eq_right (neg_nonpos.2 h), sub_zero]
    · dsimp only; rw [max_eq_right h, max_eq_left (neg_nonneg.2 h), zero_sub, neg_neg]
  obtain ⟨M, hM⟩ := QuantumZipper.VagueH.exists_isVagueLimitOn_of_family (hloc (g x)) hFd hconv
  refine ⟨M, fun φ hφ => ?_⟩
  have hV : MoT.S03A2.Vg IGBlueprint.H (chaosSeq γ (g x) ν) M := hM
  refine MoT.S03A2.Vg.weyl hHo (Real.continuous_exp.comp (hφ.const_smul (γ / 2))).continuousOn
    (fun _ => (Real.exp_pos _).le) hV (hloc (g x)) (ρ := ν) (fun K hK hKH ε hε => ?_)
  have hfit := MoT.S03A2.areaS_fits (γ / 2) ⊤
  have htp : Tendsto (fun j : ℕ => 2 ^ j) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  set S := MoT.S03A2.areaS (γ / 2) with hS
  filter_upwards [chaos_restrict γ ν K hK hKH,
    htp.eventually (S.den_add (g x) hfit hφ.continuousOn hK (fun _ _ => trivial) hε)] with j hj hd
  refine ⟨S.den (g x) (2 ^ j), S.den (g x + regular ⊤ φ) (2 ^ j), S.meas_den _ _, S.meas_den _ _,
    S.den_nonneg _ _, S.den_nonneg _ _, hj.2 _, hj.2 _, ae_of_all _ fun z hz => ?_⟩
  exact hd z hz

end MoT.N23.Piece

#print axioms MoT.N23.Piece.n23_5_chaos
