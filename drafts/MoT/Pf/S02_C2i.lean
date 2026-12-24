import MoT.LevCone

/-!
# Section 2, C2 (i): Bessel `I` by its series, the bounds, the killed kernel of a sector

Analysis only. The modified Bessel function of the first kind is defined by its series. The file gives the value at
order `1/2`, the bound `I_ν(z) ≤ (z/2)^ν e^z / Γ(1+ν)`, the sums `Σ_j j^k a^{jp} / Γ(1+jp)`, the series of the killed
kernel of a sector with its derivative, its Gaussian bound and its integrability, the value of the kernel of the
quadrant, and the Gaussian integral of `I_ν`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

local notation:10000 n " !" => Nat.factorial n
local notation:10000 n " ‼" => Nat.doubleFactorial n

namespace MoT.Pf.S02_C2i

open MoT.Lev

/-- Modified Bessel function by its series, meant for `ν ≥ 0`, `z ≥ 0` (junk outside). -/
def besselI (ν z : ℝ) : ℝ := ∑' m : ℕ, (z / 2) ^ (ν + 2 * m) / (m.factorial * Real.Gamma (m + ν + 1))

/-! ## The terms -/

theorem gamma_ge {ν : ℝ} (hν : 0 ≤ ν) (m : ℕ) : (m ! : ℝ) * Real.Gamma (ν + 1) ≤ Real.Gamma (m + ν + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h0 : 0 < (m : ℝ) + ν + 1 := by positivity
    have e : ((m + 1 : ℕ) : ℝ) + ν + 1 = ((m : ℝ) + ν + 1) + 1 := by push_cast; ring
    rw [e, Real.Gamma_add_one h0.ne', Nat.factorial_succ]
    push_cast
    rw [mul_assoc]
    exact mul_le_mul (by linarith) ih (mul_nonneg (by positivity) (Real.Gamma_pos_of_pos (by linarith)).le) h0.le

theorem term_nonneg {ν z : ℝ} (hν : 0 ≤ ν) (hz : 0 ≤ z) (m : ℕ) :
    0 ≤ (z / 2) ^ (ν + 2 * m) / (m.factorial * Real.Gamma (m + ν + 1)) := by
  have : 0 < Real.Gamma (m + ν + 1) := Real.Gamma_pos_of_pos (by positivity)
  positivity

theorem term_le {ν z : ℝ} (hν : 0 ≤ ν) (hz : 0 ≤ z) (m : ℕ) :
    (z / 2) ^ (ν + 2 * m) / (m.factorial * Real.Gamma (m + ν + 1)) ≤
      (z / 2) ^ ν / Real.Gamma (1 + ν) * (z ^ (2 * m) / ((2 * m)! : ℝ)) := by
  have hw : 0 ≤ z / 2 := by positivity
  have hG : 0 < Real.Gamma (1 + ν) := Real.Gamma_pos_of_pos (by linarith)
  have hsplit : (z / 2) ^ (ν + 2 * m) = (z / 2) ^ ν * (z / 2) ^ (2 * m) := by
    rw [Real.rpow_add_of_nonneg hw hν (by positivity), ← Real.rpow_natCast (z / 2) (2 * m)]
    push_cast; rfl
  have hfac : ((2 * m)! : ℝ) ≤ 4 ^ m * (m ! : ℝ) ^ 2 := by
    have h1 : (2 * m).choose m * m ! * m ! = (2 * m)! := by
      have := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
      rwa [show 2 * m - m = m by omega] at this
    have h2 : (2 * m).choose m ≤ 4 ^ m := by
      refine (Nat.choose_le_two_pow _ _).trans_eq ?_
      rw [pow_mul]; norm_num
    have h3 : (2 * m)! ≤ 4 ^ m * (m ! * m !) := by
      rw [← h1, mul_assoc]; exact Nat.mul_le_mul_right _ h2
    rw [sq]; exact_mod_cast h3
  have hden : (m ! : ℝ) ^ 2 * Real.Gamma (1 + ν) ≤ m.factorial * Real.Gamma (m + ν + 1) := by
    rw [sq, mul_assoc, add_comm 1 ν]
    exact mul_le_mul_of_nonneg_left (gamma_ge hν m) (by positivity)
  calc (z / 2) ^ (ν + 2 * m) / (m.factorial * Real.Gamma (m + ν + 1))
      ≤ (z / 2) ^ (ν + 2 * m) / ((m ! : ℝ) ^ 2 * Real.Gamma (1 + ν)) :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg hw _) (by positivity) hden
    _ = (z / 2) ^ ν / Real.Gamma (1 + ν) * (z ^ (2 * m) / (4 ^ m * (m ! : ℝ) ^ 2)) := by
        rw [hsplit, div_pow, show (2 : ℝ) ^ (2 * m) = 4 ^ m by rw [pow_mul]; norm_num]
        field_simp
    _ ≤ (z / 2) ^ ν / Real.Gamma (1 + ν) * (z ^ (2 * m) / ((2 * m)! : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (Real.rpow_nonneg hw _) hG.le)
        exact div_le_div_of_nonneg_left (pow_nonneg hz _) (by positivity) hfac

/-- Convergence, sign, `I_ν(z) ≤ (z/2)^ν e^z / Γ(1+ν)`. -/
theorem besselI_bounds {ν z : ℝ} (hν : 0 ≤ ν) (hz : 0 ≤ z) :
    Summable (fun m : ℕ => (z / 2) ^ (ν + 2 * m) / (m.factorial * Real.Gamma (m + ν + 1))) ∧
      0 ≤ besselI ν z ∧ besselI ν z ≤ (z / 2) ^ ν * Real.exp z / Real.Gamma (1 + ν) := by
  have hG : 0 < Real.Gamma (1 + ν) := Real.Gamma_pos_of_pos (by linarith)
  have hc := (Real.hasSum_cosh z).mul_left ((z / 2) ^ ν / Real.Gamma (1 + ν))
  have hs : Summable (fun m : ℕ => (z / 2) ^ (ν + 2 * m) / (m.factorial * Real.Gamma (m + ν + 1))) :=
    Summable.of_nonneg_of_le (term_nonneg hν hz) (term_le hν hz) hc.summable
  refine ⟨hs, tsum_nonneg (term_nonneg hν hz), ?_⟩
  have h1 := hs.tsum_le_tsum (term_le hν hz) hc.summable
  rw [hc.tsum_eq] at h1
  have h2 : Real.cosh z ≤ Real.exp z := by
    rw [Real.cosh_eq]
    have := Real.exp_le_exp.2 (show -z ≤ z by linarith)
    linarith
  refine h1.trans ?_
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (by positivity) _)) hG.le

theorem hasSum_besselI {ν z : ℝ} (hν : 0 ≤ ν) (hz : 0 ≤ z) :
    HasSum (fun m : ℕ => (z / 2) ^ (ν + 2 * m) / (m.factorial * Real.Gamma (m + ν + 1))) (besselI ν z) :=
  (besselI_bounds hν hz).1.hasSum

/-- Monotone in the argument: gives locally uniform convergence below by the M-test. -/
theorem besselI_mono {ν : ℝ} (hν : 0 ≤ ν) : MonotoneOn (besselI ν) (Ici 0) := by
  intro a ha b hb hab
  have ha' : (0 : ℝ) ≤ a := ha
  refine (besselI_bounds hν ha').1.tsum_le_tsum (fun m => ?_) (besselI_bounds hν hb).1
  have : 0 < Real.Gamma (m + ν + 1) := Real.Gamma_pos_of_pos (by positivity)
  exact div_le_div_of_nonneg_right (Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)) (by positivity)

/-! ## Order one half -/

theorem factorial_two_mul_add_one (m : ℕ) : (2 * m + 1)! = m ! * 2 ^ m * (2 * m + 1)‼ := by
  rw [Nat.factorial_eq_mul_doubleFactorial, Nat.doubleFactorial_two_mul]
  ring

theorem besselI_half {z : ℝ} (hz : 0 < z) : besselI (1 / 2) z = Real.sqrt (2 / (π * z)) * Real.sinh z := by
  have hπ := Real.pi_pos
  have hterm : ∀ m : ℕ, (z / 2) ^ ((1 / 2 : ℝ) + 2 * m) / (m.factorial * Real.Gamma (m + 1 / 2 + 1)) =
      2 * Real.sqrt (z / 2) / (Real.sqrt π * z) * (z ^ (2 * m + 1) / ((2 * m + 1)! : ℝ)) := by
    intro m
    have hG : Real.Gamma (m + 1 / 2 + 1) = ((2 * m + 1)‼ : ℝ) * Real.sqrt π / 2 ^ (m + 1) := by
      have := Real.Gamma_nat_add_half (m + 1)
      rw [show ((m + 1 : ℕ) : ℝ) + 1 / 2 = m + 1 / 2 + 1 by push_cast; ring] at this
      rw [this, show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
    have hp : (z / 2) ^ ((1 / 2 : ℝ) + 2 * m) = Real.sqrt (z / 2) * (z / 2) ^ (2 * m) := by
      rw [Real.rpow_add (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_natCast (z / 2) (2 * m)]
      push_cast; rfl
    rw [hG, hp, factorial_two_mul_add_one, pow_succ z, div_pow]
    have h1 : (0 : ℝ) < ((2 * m + 1)‼ : ℝ) := by exact_mod_cast Nat.doubleFactorial_pos _
    have h2 : (0 : ℝ) < Real.sqrt π := Real.sqrt_pos.2 hπ
    push_cast
    rw [show (2 : ℝ) ^ (2 * m) = 2 ^ m * 2 ^ m by rw [two_mul, pow_add], pow_succ (2 : ℝ) m]
    field_simp
  have h := (Real.hasSum_sinh z).mul_left (2 * Real.sqrt (z / 2) / (Real.sqrt π * z))
  unfold besselI
  rw [tsum_congr hterm, h.tsum_eq]
  congr 1
  have h1 : 0 < Real.sqrt π := Real.sqrt_pos.2 hπ
  have h2 : 0 < Real.sqrt z := Real.sqrt_pos.2 hz
  have h3 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have e2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ez : Real.sqrt z ^ 2 = z := Real.sq_sqrt hz.le
  rw [Real.sqrt_div hz.le, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul hπ.le]
  field_simp
  rw [ez, e2]

/-! ## The sums `Σ j^k a^{jp} / Γ(1+jp)` -/

theorem hasSum_exp0 (a : ℝ) : HasSum (fun n : ℕ => a ^ n / (n ! : ℝ)) (Real.exp a) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp a

theorem hasSum_exp1 (a : ℝ) : HasSum (fun n : ℕ => (n : ℝ) * a ^ n / (n ! : ℝ)) (a * Real.exp a) := by
  refine (hasSum_nat_add_iff' 1).1 ?_
  have h := (hasSum_exp0 a).mul_left a
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, zero_div, sub_zero]
  refine h.congr_fun fun n => ?_
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  field_simp

theorem hasSum_exp2 (a : ℝ) : HasSum (fun n : ℕ => (n : ℝ) ^ 2 * a ^ n / (n ! : ℝ)) (a * (a * Real.exp a + Real.exp a)) := by
  refine (hasSum_nat_add_iff' 1).1 ?_
  have h := ((hasSum_exp1 a).add (hasSum_exp0 a)).mul_left a
  simp only [Finset.sum_range_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_mul, zero_div, sub_zero]
  refine h.congr_fun fun n => ?_
  rw [Nat.factorial_succ, pow_succ a]
  push_cast
  field_simp

theorem factorial_le_Gamma {x : ℝ} {n : ℕ} (hn : 1 ≤ n) (h : (n : ℝ) ≤ x) : (n ! : ℝ) ≤ Real.Gamma (1 + x) := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [← Real.Gamma_nat_eq_factorial, add_comm 1 x]
  exact Real.Gamma_strictMonoOn_Ici.monotoneOn (show (2 : ℝ) ≤ n + 1 by linarith)
    (show (2 : ℝ) ≤ x + 1 by linarith) (by linarith)

/-- The sums for `a ≥ 1`: group the terms by the integer part of `jp`. -/
theorem gammaSeries_large {p a : ℝ} (hp : 1 ≤ p) {k : ℕ} (hk : k ≤ 2) (ha : 1 ≤ a) :
    let f : ℕ → ℝ := fun j => ((j : ℝ) + 1) ^ k * a ^ (((j : ℝ) + 1) * p) / Real.Gamma (1 + ((j : ℝ) + 1) * p)
    Summable f ∧ ∑' j, f j ≤ 2 * a ^ (k + 1) * Real.exp a := by
  intro f
  have ha0 : 0 ≤ a := by linarith
  have hp0 : 0 ≤ p := by linarith
  set g : ℕ → ℝ := fun n => (n : ℝ) ^ k * a ^ (n + 1) / (n ! : ℝ) with hg
  set e : ℕ → ℕ := fun j => ⌊((j : ℝ) + 1) * p⌋₊ with he
  have he1 : ∀ j : ℕ, j + 1 ≤ e j := by
    intro j
    refine Nat.le_floor ?_
    push_cast
    nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hinj : Function.Injective e := by
    refine (strictMono_nat_of_lt_succ fun j => ?_).injective
    have h1 : e j + 1 ≤ e (j + 1) := by
      refine Nat.le_floor ?_
      have h2 : (e j : ℝ) ≤ ((j : ℝ) + 1) * p := Nat.floor_le (by positivity)
      push_cast
      nlinarith
    omega
  have hg0 : ∀ n, 0 ≤ g n := fun n => by positivity
  have hfg : ∀ j, f j ≤ g (e j) := by
    intro j
    have h2 : (e j : ℝ) ≤ ((j : ℝ) + 1) * p := Nat.floor_le (by positivity)
    have h3 : ((j : ℝ) + 1) * p ≤ (e j : ℝ) + 1 := (Nat.lt_floor_add_one _).le
    have h4 : ((j : ℝ) + 1) ≤ (e j : ℝ) := by exact_mod_cast he1 j
    have h5 : a ^ (((j : ℝ) + 1) * p) ≤ a ^ (e j + 1) := by
      rw [← Real.rpow_natCast a (e j + 1)]
      exact Real.rpow_le_rpow_of_exponent_le ha (by push_cast; exact h3)
    have h6 : ((e j)! : ℝ) ≤ Real.Gamma (1 + ((j : ℝ) + 1) * p) :=
      factorial_le_Gamma (le_trans (by omega) (he1 j)) h2
    simp only [f, hg]
    exact div_le_div₀ (by positivity) (mul_le_mul (pow_le_pow_left₀ (by positivity) h4 k) h5
      (Real.rpow_nonneg ha0 _) (by positivity)) (by positivity) h6
  have hf0 : ∀ j, 0 ≤ f j := fun j => by
    have : 0 < Real.Gamma (1 + ((j : ℝ) + 1) * p) := Real.Gamma_pos_of_pos (by positivity)
    have : 0 ≤ a ^ (((j : ℝ) + 1) * p) := Real.rpow_nonneg ha0 _
    simp only [f]; positivity
  have hG : ∃ S, HasSum g S ∧ S ≤ 2 * a ^ (k + 1) * Real.exp a := by
    have hE := Real.exp_pos a
    interval_cases k
    · refine ⟨a * Real.exp a, ((hasSum_exp0 a).mul_left a).congr_fun fun n => ?_, ?_⟩
      · simp only [hg, pow_zero, one_mul, pow_succ]; ring
      · simp only [zero_add, pow_one]
        nlinarith [mul_nonneg ha0 hE.le]
    · refine ⟨a * (a * Real.exp a), ((hasSum_exp1 a).mul_left a).congr_fun fun n => ?_, ?_⟩
      · simp only [hg, pow_succ]; ring
      · have e1 : a * (a * Real.exp a) = a ^ 2 * Real.exp a := by ring
        rw [e1, show 1 + 1 = 2 from rfl]
        nlinarith [mul_nonneg (sq_nonneg a) hE.le]
    · refine ⟨a * (a * (a * Real.exp a + Real.exp a)), ((hasSum_exp2 a).mul_left a).congr_fun fun n => ?_, ?_⟩
      · simp only [hg, pow_succ]; ring
      · have h1 : 0 ≤ a ^ 2 * (a - 1) * Real.exp a := mul_nonneg (mul_nonneg (sq_nonneg a) (by linarith)) hE.le
        rw [show 2 + 1 = 3 from rfl]
        nlinarith
  obtain ⟨S, hS, hSle⟩ := hG
  have hge : Summable (g ∘ e) := hS.summable.comp_injective hinj
  have hf : Summable f := Summable.of_nonneg_of_le hf0 hfg hge
  refine ⟨hf, le_trans ?_ hSle⟩
  rw [← hS.tsum_eq]
  exact Summable.tsum_le_tsum_of_inj e hinj (fun n _ => hg0 n) hfg hf hS.summable

/-- The sums for `a ≤ 1`: every term is at most `a^p` times `(j+1)^2/(j+1)!`. -/
theorem gammaSeries_small {p a : ℝ} (hp : 1 ≤ p) {k : ℕ} (hk : k ≤ 2) (ha0 : 0 ≤ a) (ha : a ≤ 1) :
    let f : ℕ → ℝ := fun j => ((j : ℝ) + 1) ^ k * a ^ (((j : ℝ) + 1) * p) / Real.Gamma (1 + ((j : ℝ) + 1) * p)
    Summable f ∧ ∑' j, f j ≤ (1 * (1 * Real.exp 1 + Real.exp 1)) * a ^ p := by
  intro f
  have hp0 : 0 < p := by linarith
  set g : ℕ → ℝ := fun n => (n : ℝ) ^ 2 * (1 : ℝ) ^ n / (n ! : ℝ) with hg
  have hg0 : ∀ n, 0 ≤ g n := fun n => by positivity
  have hS := hasSum_exp2 1
  have hS' : Summable (fun j => g (j + 1) * a ^ p) :=
    ((summable_nat_add_iff 1).2 hS.summable).mul_right _
  have hfg : ∀ j, f j ≤ g (j + 1) * a ^ p := by
    intro j
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have h1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith
    have h5 : a ^ (((j : ℝ) + 1) * p) ≤ a ^ p :=
      Real.rpow_le_rpow_of_exponent_ge_of_imp ha0 ha (by nlinarith) (fun _ h => absurd h (by nlinarith))
    have h6 : ((j + 1)! : ℝ) ≤ Real.Gamma (1 + ((j : ℝ) + 1) * p) :=
      factorial_le_Gamma (by omega) (by push_cast; nlinarith)
    have h7 : g (j + 1) * a ^ p = ((j : ℝ) + 1) ^ 2 * a ^ p / ((j + 1)! : ℝ) := by
      simp only [hg, one_pow, mul_one]; push_cast; ring
    rw [h7]
    exact div_le_div₀ (by positivity) (mul_le_mul (pow_le_pow_right₀ h1 hk) h5
      (Real.rpow_nonneg ha0 _) (by positivity)) (by positivity) h6
  have hf0 : ∀ j, 0 ≤ f j := fun j => by
    have : 0 < Real.Gamma (1 + ((j : ℝ) + 1) * p) := Real.Gamma_pos_of_pos (by positivity)
    have : 0 ≤ a ^ (((j : ℝ) + 1) * p) := Real.rpow_nonneg ha0 _
    simp only [f]; positivity
  have hf : Summable f := Summable.of_nonneg_of_le hf0 hfg hS'
  refine ⟨hf, (hf.tsum_le_tsum hfg hS').trans ?_⟩
  rw [tsum_mul_right]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ha0 _)
  rw [← hS.tsum_eq]
  exact Summable.tsum_le_tsum_of_inj Nat.succ Nat.succ_injective (fun n _ => hg0 n) (fun _ => le_rfl)
    ((summable_nat_add_iff 1).2 hS.summable) hS.summable

/-- The sums `Σ_{j≥1} j^k a^{jp}/Γ(1+jp)`, `k = 0,1,2`: at most `C a^{k+1} e^a` for `a ≥ 1` (so `C a³ e^a` for `j²`),
at most `C a^p` for `a ≤ 1` (both sides `0` at `a = 0`). -/
theorem gammaSeries_bounds {p : ℝ} (hp : 1 ≤ p) {k : ℕ} (hk : k ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℝ, 0 ≤ a →
      let f : ℕ → ℝ := fun j => ((j : ℝ) + 1) ^ k * a ^ (((j : ℝ) + 1) * p) / Real.Gamma (1 + ((j : ℝ) + 1) * p)
      Summable f ∧ (1 ≤ a → ∑' j, f j ≤ C * a ^ (k + 1) * Real.exp a) ∧ (a ≤ 1 → ∑' j, f j ≤ C * a ^ p) := by
  set C1 : ℝ := 1 * (1 * Real.exp 1 + Real.exp 1) with hC1
  refine ⟨max 2 C1, le_trans (by norm_num) (le_max_left _ _), fun a ha0 => ?_⟩
  intro f
  have hsum : Summable f := by
    rcases le_total 1 a with h | h
    · exact (gammaSeries_large hp hk h).1
    · exact (gammaSeries_small hp hk ha0 h).1
  refine ⟨hsum, fun h => ?_, fun h => ?_⟩
  · refine (gammaSeries_large hp hk h).2.trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      (Real.exp_pos _).le
  · exact (gammaSeries_small hp hk ha0 h).2.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ha0 _))

/-- The majorant for the series, its `ψ`-derivative (factor `jp`) and the factor `j` from `|sin jpφ| ≤ j sin pφ`. -/
theorem summable_besselI_sq {p : ℝ} (hp : 1 ≤ p) {R : ℝ} (hR : 0 ≤ R) :
    Summable (fun j : ℕ => ((j : ℝ) + 1) ^ 2 * besselI (((j : ℝ) + 1) * p) R) := by
  have hp0 : 0 ≤ p := by linarith
  obtain ⟨C, -, hC⟩ := gammaSeries_bounds hp (le_refl 2)
  have hs := (hC (R / 2) (by positivity)).1
  refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) (hs.mul_left (Real.exp R))
  · exact mul_nonneg (by positivity) (besselI_bounds (by positivity) hR).2.1
  · refine (mul_le_mul_of_nonneg_left (besselI_bounds (ν := ((j : ℝ) + 1) * p) (by positivity) hR).2.2
      (by positivity)).trans_eq ?_
    ring

theorem summable_besselI {p : ℝ} (hp : 1 ≤ p) {R : ℝ} (hR : 0 ≤ R) :
    Summable (fun j : ℕ => besselI (((j : ℝ) + 1) * p) R) := by
  have hp0 : 0 ≤ p := by linarith
  refine Summable.of_nonneg_of_le (fun j => (besselI_bounds (by positivity) hR).2.1) (fun j => ?_)
    (summable_besselI_sq hp hR)
  refine le_mul_of_one_le_left (besselI_bounds (by positivity) hR).2.1 ?_
  have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  nlinarith

/-- `Σ_j I_{jp}(w) ≤ C e^{2w}`. -/
theorem tsum_besselI_le {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w r : ℝ, 0 ≤ w → 0 ≤ r → r ≤ 1 → ∀ b : ℝ, w ≤ b →
      ∑' j : ℕ, besselI (((j : ℝ) + 1) * p) (r * w) ≤ C * r ^ p * Real.exp (2 * b) := by
  have hp0 : 0 ≤ p := by linarith
  obtain ⟨C, hC0, hC⟩ := gammaSeries_bounds hp (Nat.zero_le 2)
  refine ⟨C, hC0, fun w r hw hr hr1 b hwb => ?_⟩
  have hrw : 0 ≤ r * w := mul_nonneg hr hw
  have hrwb : r * w ≤ b := (mul_le_of_le_one_left hw hr1).trans hwb
  have hb : 0 ≤ b := hw.trans hwb
  set a : ℝ := b / 2 with ha
  have ha0 : 0 ≤ a := by positivity
  obtain ⟨hs, h1, h2⟩ := hC a ha0
  simp only [pow_zero, one_mul] at hs h1 h2
  set f : ℕ → ℝ := fun j => a ^ (((j : ℝ) + 1) * p) / Real.Gamma (1 + ((j : ℝ) + 1) * p) with hf
  have hle : ∀ j : ℕ, besselI (((j : ℝ) + 1) * p) (r * w) ≤ r ^ p * Real.exp b * f j := by
    intro j
    have hν : 0 ≤ ((j : ℝ) + 1) * p := by positivity
    have hG : 0 < Real.Gamma (1 + ((j : ℝ) + 1) * p) := Real.Gamma_pos_of_pos (by linarith)
    refine (besselI_bounds hν hrw).2.2.trans ?_
    have h3 : (r * w / 2) ^ (((j : ℝ) + 1) * p) ≤ r ^ p * a ^ (((j : ℝ) + 1) * p) := by
      have h4 : (r * w / 2) ^ (((j : ℝ) + 1) * p) ≤ (r * a) ^ (((j : ℝ) + 1) * p) := by
        refine Real.rpow_le_rpow (by positivity) ?_ hν
        rw [ha, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (by linarith) hr
      rw [Real.mul_rpow hr ha0] at h4
      refine h4.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ha0 _))
      have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      exact Real.rpow_le_rpow_of_exponent_ge_of_imp hr hr1 (by nlinarith) (fun _ h => absurd h (by nlinarith))
    have h5 : Real.exp (r * w) ≤ Real.exp b := Real.exp_le_exp.2 hrwb
    have h6 := mul_le_mul h3 h5 (Real.exp_pos _).le
      (mul_nonneg (Real.rpow_nonneg hr _) (Real.rpow_nonneg ha0 _))
    refine (div_le_div_of_nonneg_right h6 hG.le).trans_eq ?_
    simp only [hf]; ring
  have hsum : ∑' j, f j ≤ C * Real.exp b := by
    have hea : a + 1 ≤ Real.exp a := Real.add_one_le_exp a
    have h2a : Real.exp a * Real.exp a = Real.exp b := by
      rw [← Real.exp_add, ha]; ring_nf
    have hE : 1 ≤ Real.exp a := Real.one_le_exp ha0
    rcases le_total 1 a with h | h
    · refine (h1 h).trans ?_
      rw [zero_add, pow_one, mul_assoc, ← h2a]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le) hC0
    · refine (h2 h).trans (mul_le_mul_of_nonneg_left ?_ hC0)
      have h7 : a ^ p ≤ 1 := Real.rpow_le_one ha0 h hp0
      exact h7.trans (Real.one_le_exp hb)
  have hs1 : Summable (fun j => r ^ p * Real.exp b * f j) := hs.mul_left _
  have hs2 : Summable (fun j : ℕ => besselI (((j : ℝ) + 1) * p) (r * w)) := summable_besselI hp hrw
  refine (hs2.tsum_le_tsum hle hs1).trans ?_
  rw [tsum_mul_left]
  refine (mul_le_mul_of_nonneg_left hsum (mul_nonneg (Real.rpow_nonneg hr _) (Real.exp_pos _).le)).trans_eq ?_
  rw [two_mul, Real.exp_add]; ring

/-! ## The kernel -/

/-- The killed kernel `P_t(x,y)` of the sector of aperture `θ` (density in `y` for the area). Index `j+1`, `j : ℕ`.
Meant for `t > 0`. -/
def coneKernel (θ t : ℝ) (x y : ℂ) : ℝ :=
  2 / (θ * t) * Real.exp (-(‖x‖ ^ 2 + ‖y‖ ^ 2) / (2 * t)) *
    ∑' j : ℕ, besselI (((j : ℝ) + 1) * (π / θ)) (‖x‖ * ‖y‖ / t) *
      Real.sin (((j : ℝ) + 1) * (π / θ) * x.arg) * Real.sin (((j : ℝ) + 1) * (π / θ) * y.arg)

theorem one_le_expo {θ : ℝ} (hθ : θ ∈ Ioo 0 π) : 1 ≤ π / θ := by
  rw [le_div_iff₀ hθ.1]; linarith [hθ.2]

theorem abs_term_le {ν z a b : ℝ} (hν : 0 ≤ ν) (hz : 0 ≤ z) :
    |besselI ν z * Real.sin a * Real.sin b| ≤ besselI ν z := by
  have h0 := (besselI_bounds hν hz).2.1
  rw [abs_mul, abs_mul, abs_of_nonneg h0]
  exact (mul_le_of_le_one_right (mul_nonneg h0 (abs_nonneg _)) (Real.abs_sin_le_one _)).trans
    (mul_le_of_le_one_right h0 (Real.abs_sin_le_one _))

/-- The terms are absolutely summable, for all `x, y` and `t > 0`. -/
theorem summable_coneKernel {θ t : ℝ} (hθ : θ ∈ Ioo 0 π) (ht : 0 < t) (x y : ℂ) :
    Summable (fun j : ℕ => |besselI (((j : ℝ) + 1) * (π / θ)) (‖x‖ * ‖y‖ / t) *
      Real.sin (((j : ℝ) + 1) * (π / θ) * x.arg) * Real.sin (((j : ℝ) + 1) * (π / θ) * y.arg)|) := by
  have hp := one_le_expo hθ
  have hp0 : 0 ≤ π / θ := le_trans zero_le_one hp
  have hz : 0 ≤ ‖x‖ * ‖y‖ / t := by positivity
  exact Summable.of_nonneg_of_le (fun j => abs_nonneg _) (fun j => abs_term_le (by positivity) hz)
    (summable_besselI hp hz)

/-- Term by term derivative of the series in `ψ`, up to the sides (all real `ψ`). -/
theorem hasDerivAt_coneSeries {θ z : ℝ} (hθ : θ ∈ Ioo 0 π) (hz : 0 ≤ z) (φ ψ : ℝ) :
    HasDerivAt (fun ψ' => ∑' j : ℕ, besselI (((j : ℝ) + 1) * (π / θ)) z *
        Real.sin (((j : ℝ) + 1) * (π / θ) * φ) * Real.sin (((j : ℝ) + 1) * (π / θ) * ψ'))
      (∑' j : ℕ, besselI (((j : ℝ) + 1) * (π / θ)) z * Real.sin (((j : ℝ) + 1) * (π / θ) * φ) *
        ((((j : ℝ) + 1) * (π / θ)) * Real.cos (((j : ℝ) + 1) * (π / θ) * ψ))) ψ := by
  have hp := one_le_expo hθ
  have hp0 : 0 ≤ π / θ := le_trans zero_le_one hp
  refine hasDerivAt_tsum (𝕜 := ℝ) (F := ℝ) (u := fun j : ℕ => π / θ * (((j : ℝ) + 1) ^ 2 * besselI (((j : ℝ) + 1) * (π / θ)) z))
    (g := fun (j : ℕ) (y : ℝ) => besselI (((j : ℝ) + 1) * (π / θ)) z * Real.sin (((j : ℝ) + 1) * (π / θ) * φ) *
      Real.sin (((j : ℝ) + 1) * (π / θ) * y))
    (g' := fun (j : ℕ) (y : ℝ) => besselI (((j : ℝ) + 1) * (π / θ)) z * Real.sin (((j : ℝ) + 1) * (π / θ) * φ) *
      ((((j : ℝ) + 1) * (π / θ)) * Real.cos (((j : ℝ) + 1) * (π / θ) * y)))
    ((summable_besselI_sq hp hz).mul_left _) (fun j y => ?_) (fun j y => ?_) (y₀ := 0) ?_ ψ
  · have h : HasDerivAt (fun ψ' => Real.sin (((j : ℝ) + 1) * (π / θ) * ψ'))
        (Real.cos (((j : ℝ) + 1) * (π / θ) * y) * (((j : ℝ) + 1) * (π / θ))) y := by
      simpa using ((hasDerivAt_id y).const_mul (((j : ℝ) + 1) * (π / θ))).sin
    exact (h.const_mul _).congr_deriv (by ring)
  · have hν : 0 ≤ ((j : ℝ) + 1) * (π / θ) := by positivity
    have h0 := (besselI_bounds hν hz).2.1
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg hν]
    calc besselI (((j : ℝ) + 1) * (π / θ)) z * |Real.sin (((j : ℝ) + 1) * (π / θ) * φ)| *
          (((j : ℝ) + 1) * (π / θ) * |Real.cos (((j : ℝ) + 1) * (π / θ) * y)|)
        ≤ besselI (((j : ℝ) + 1) * (π / θ)) z * 1 * (((j : ℝ) + 1) * (π / θ) * 1) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) h0)
            (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) hν) (mul_nonneg hν (abs_nonneg _))
            (mul_nonneg h0 zero_le_one)
      _ = π / θ * (((j : ℝ) + 1) * besselI (((j : ℝ) + 1) * (π / θ)) z) := by ring
      _ ≤ π / θ * (((j : ℝ) + 1) ^ 2 * besselI (((j : ℝ) + 1) * (π / θ)) z) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ h0) hp0
          nlinarith
  · simp only [mul_zero, Real.sin_zero]
    exact summable_zero

theorem abs_coneKernel_le_tsum {θ t : ℝ} (hθ : θ ∈ Ioo 0 π) (ht : 0 < t) (x y : ℂ) :
    |coneKernel θ t x y| ≤ 2 / (θ * t) * Real.exp (-(‖x‖ ^ 2 + ‖y‖ ^ 2) / (2 * t)) *
      ∑' j : ℕ, besselI (((j : ℝ) + 1) * (π / θ)) (‖x‖ * ‖y‖ / t) := by
  have hp := one_le_expo hθ
  have hp0 : 0 ≤ π / θ := le_trans zero_le_one hp
  have hz : 0 ≤ ‖x‖ * ‖y‖ / t := by positivity
  have hθ0 := hθ.1
  have hc : 0 ≤ 2 / (θ * t) * Real.exp (-(‖x‖ ^ 2 + ‖y‖ ^ 2) / (2 * t)) := by positivity
  unfold coneKernel
  rw [abs_mul, abs_of_nonneg hc]
  refine mul_le_mul_of_nonneg_left ?_ hc
  have hs := summable_coneKernel hθ ht x y
  have h1 := norm_tsum_le_tsum_norm (f := fun j : ℕ => besselI (((j : ℝ) + 1) * (π / θ)) (‖x‖ * ‖y‖ / t) *
    Real.sin (((j : ℝ) + 1) * (π / θ) * x.arg) * Real.sin (((j : ℝ) + 1) * (π / θ) * y.arg)) hs
  exact h1.trans (hs.tsum_le_tsum (fun j => abs_term_le (by positivity) hz) (summable_besselI hp hz))

/-- Gaussian bound in `y`, uniform for `t` in a compact set and `|x| ≤ 1`, after division by `|x|^p`. -/
theorem abs_coneKernel_le {θ t₀ t₁ : ℝ} (hθ : θ ∈ Ioo 0 π) (h₀ : 0 < t₀) (h₁ : t₀ ≤ t₁) :
    ∃ C c : ℝ, 0 < c ∧ ∀ t ∈ Icc t₀ t₁, ∀ x ∈ sector θ, ‖x‖ ≤ 1 → ∀ y ∈ sector θ,
      |coneKernel θ t x y| ≤ C * ‖x‖ ^ (π / θ) * Real.exp (-c * ‖y‖ ^ 2) := by
  have hp := one_le_expo hθ
  have hθ0 := hθ.1
  have h1pos : 0 < t₁ := lt_of_lt_of_le h₀ h₁
  obtain ⟨C, hC0, hC⟩ := tsum_besselI_le hp
  refine ⟨2 / (θ * t₀) * C * Real.exp (4 * t₁ / t₀ ^ 2), 1 / (4 * t₁), by positivity, ?_⟩
  intro t ht x _ hx1 y _
  have ht0 : 0 < t := lt_of_lt_of_le h₀ ht.1
  set r : ℝ := ‖x‖ with hr
  set s : ℝ := ‖y‖ with hs
  have hr0 : 0 ≤ r := norm_nonneg _
  have hs0 : 0 ≤ s := norm_nonneg _
  have h2 : ∑' j : ℕ, besselI (((j : ℝ) + 1) * (π / θ)) (r * s / t) ≤
      C * r ^ (π / θ) * Real.exp (2 * (s / t₀)) := by
    have h3 := hC (s / t) r (by positivity) hr0 hx1 (s / t₀) (div_le_div_of_nonneg_left hs0 h₀ ht.1)
    rwa [← mul_div_assoc] at h3
  have h4 : 2 / (θ * t) ≤ 2 / (θ * t₀) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (mul_le_mul_of_nonneg_left ht.1 hθ0.le)
  have h5 : Real.exp (-(r ^ 2 + s ^ 2) / (2 * t)) ≤ Real.exp (-s ^ 2 / (2 * t₁)) := by
    refine Real.exp_le_exp.2 ?_
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div₀ (by positivity) (by nlinarith [sq_nonneg r]) (by positivity) (by linarith [ht.2])
  have h6 : Real.exp (-s ^ 2 / (2 * t₁)) * Real.exp (2 * (s / t₀)) ≤
      Real.exp (4 * t₁ / t₀ ^ 2) * Real.exp (-(1 / (4 * t₁)) * s ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h7 : 0 ≤ (s * t₀ - 4 * t₁) ^ 2 / (4 * t₁ * t₀ ^ 2) := div_nonneg (sq_nonneg _) (by positivity)
    have h8 : (s * t₀ - 4 * t₁) ^ 2 / (4 * t₁ * t₀ ^ 2) =
        (4 * t₁ / t₀ ^ 2 + -(1 / (4 * t₁)) * s ^ 2) - (-s ^ 2 / (2 * t₁) + 2 * (s / t₀)) := by
      field_simp
      ring
    linarith
  calc |coneKernel θ t x y|
      ≤ 2 / (θ * t) * Real.exp (-(r ^ 2 + s ^ 2) / (2 * t)) *
          ∑' j : ℕ, besselI (((j : ℝ) + 1) * (π / θ)) (r * s / t) := abs_coneKernel_le_tsum hθ ht0 x y
    _ ≤ 2 / (θ * t₀) * Real.exp (-s ^ 2 / (2 * t₁)) * (C * r ^ (π / θ) * Real.exp (2 * (s / t₀))) := by
        refine mul_le_mul (mul_le_mul h4 h5 (Real.exp_pos _).le (by positivity)) h2 ?_ (by positivity)
        exact tsum_nonneg fun j => (besselI_bounds (mul_nonneg (by positivity) (le_trans zero_le_one hp))
          (by positivity)).2.1
    _ = 2 / (θ * t₀) * C * r ^ (π / θ) * (Real.exp (-s ^ 2 / (2 * t₁)) * Real.exp (2 * (s / t₀))) := by ring
    _ ≤ 2 / (θ * t₀) * C * r ^ (π / θ) *
          (Real.exp (4 * t₁ / t₀ ^ 2) * Real.exp (-(1 / (4 * t₁)) * s ^ 2)) :=
        mul_le_mul_of_nonneg_left h6 (mul_nonneg (mul_nonneg (by positivity) hC0) (Real.rpow_nonneg hr0 _))
    _ = _ := by ring

theorem measurable_besselI_comp (ν : ℝ) {α : Type*} [MeasurableSpace α] {g : α → ℝ}
    (hg : Measurable g) : Measurable fun a => besselI ν (g a) := by
  unfold besselI
  exact Measurable.tsum fun m => ((hg.div_const 2).pow_const _).div_const _

theorem measurable_coneKernel {θ t : ℝ} (hθ : θ ∈ Ioo 0 π) (x : ℂ) : Measurable (coneKernel θ t x) := by
  have hp := one_le_expo hθ
  have hp0 : 0 ≤ π / θ := le_trans zero_le_one hp
  unfold coneKernel
  refine Measurable.mul (by fun_prop) (Measurable.tsum fun j => ?_)
  refine ((measurable_besselI_comp _ (by fun_prop)).mul_const _).mul ?_
  exact Real.measurable_sin.comp (measurable_const.mul Complex.measurable_arg)

theorem integrable_gauss_complex {b : ℝ} (hb : 0 < b) : Integrable (fun y : ℂ => Real.exp (-b * ‖y‖ ^ 2)) := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := ℂ) (b := (b : ℂ)) (by simpa using hb) 0 0
  refine h.norm.congr (ae_of_all _ fun y => ?_)
  simp [Complex.norm_exp, ← Complex.ofReal_pow]

/-- For each `x` and `t > 0` the kernel is integrable over the sector. -/
theorem integrableOn_coneKernel {θ t : ℝ} (hθ : θ ∈ Ioo 0 π) (ht : 0 < t) (x : ℂ) :
    IntegrableOn (coneKernel θ t x) (sector θ) volume := by
  have hp := one_le_expo hθ
  have hθ0 := hθ.1
  obtain ⟨C, hC0, hC⟩ := tsum_besselI_le hp
  refine Integrable.integrableOn ?_
  refine Integrable.mono' ((integrable_gauss_complex (b := 1 / (4 * t)) (by positivity)).const_mul
    (2 / (θ * t) * C * Real.exp (4 * ‖x‖ ^ 2 / t)))
    (measurable_coneKernel hθ x).aestronglyMeasurable (ae_of_all _ fun y => ?_)
  set r : ℝ := ‖x‖ with hr
  set s : ℝ := ‖y‖ with hs
  have hr0 : 0 ≤ r := norm_nonneg _
  have hs0 : 0 ≤ s := norm_nonneg _
  have h2 : ∑' j : ℕ, besselI (((j : ℝ) + 1) * (π / θ)) (r * s / t) ≤ C * Real.exp (2 * (r * s / t)) := by
    have h3 := hC (r * s / t) 1 (by positivity) zero_le_one le_rfl (r * s / t) le_rfl
    rwa [one_mul, Real.one_rpow, mul_one] at h3
  have h6 : Real.exp (-(r ^ 2 + s ^ 2) / (2 * t)) * Real.exp (2 * (r * s / t)) ≤
      Real.exp (4 * r ^ 2 / t) * Real.exp (-(1 / (4 * t)) * s ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h7 : 0 ≤ ((s - 4 * r) ^ 2 + 2 * r ^ 2) / (4 * t) := by positivity
    have h8 : ((s - 4 * r) ^ 2 + 2 * r ^ 2) / (4 * t) =
        (4 * r ^ 2 / t + -(1 / (4 * t)) * s ^ 2) - (-(r ^ 2 + s ^ 2) / (2 * t) + 2 * (r * s / t)) := by
      field_simp
      ring
    linarith
  rw [Real.norm_eq_abs]
  calc |coneKernel θ t x y|
      ≤ 2 / (θ * t) * Real.exp (-(r ^ 2 + s ^ 2) / (2 * t)) *
          ∑' j : ℕ, besselI (((j : ℝ) + 1) * (π / θ)) (r * s / t) := abs_coneKernel_le_tsum hθ ht x y
    _ ≤ 2 / (θ * t) * Real.exp (-(r ^ 2 + s ^ 2) / (2 * t)) * (C * Real.exp (2 * (r * s / t))) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 2 / (θ * t) * C * (Real.exp (-(r ^ 2 + s ^ 2) / (2 * t)) * Real.exp (2 * (r * s / t))) := by ring
    _ ≤ 2 / (θ * t) * C * (Real.exp (4 * r ^ 2 / t) * Real.exp (-(1 / (4 * t)) * s ^ 2)) :=
        mul_le_mul_of_nonneg_left h6 (mul_nonneg (by positivity) hC0)
    _ = _ := by ring

/-! ## The quadrant -/

/-- The pairs of exponents `(a, b)` sorted by the difference `n = a - b` and the minimum `m`. -/
def diffMin : ℤ × ℕ ≃ ℕ × ℕ where
  toFun q := (q.2 + q.1.toNat, q.2 + (-q.1).toNat)
  invFun q := ((q.1 : ℤ) - q.2, min q.1 q.2)
  left_inv q := by
    obtain ⟨n, m⟩ := q
    simp only [Prod.mk.injEq]
    omega
  right_inv q := by
    obtain ⟨a, b⟩ := q
    simp only [Prod.mk.injEq]
    omega

theorem besselI_nat (n : ℕ) (z : ℝ) :
    besselI n z = ∑' m : ℕ, (z / 2) ^ (n + 2 * m) / ((m ! : ℝ) * ((m + n)! : ℝ)) := by
  refine tsum_congr fun m => ?_
  rw [show ((m : ℝ) + n + 1) = ((m + n : ℕ) : ℝ) + 1 by push_cast; ring, Real.Gamma_nat_eq_factorial,
    show ((n : ℝ) + 2 * m) = ((n + 2 * m : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]

/-- The generating function `Σ_{n ∈ ℤ} I_{|n|}(z) e^{inα} = e^{z cos α}`. -/
theorem hasSum_int_besselI {z : ℝ} (hz : 0 ≤ z) (α : ℝ) :
    HasSum (fun n : ℤ => besselI n.natAbs z * Real.cos (n * α)) (Real.exp (z * Real.cos α)) := by
  obtain ⟨u, hu⟩ : ∃ u : ℂ, u = (z / 2 : ℝ) * Complex.exp (α * Complex.I) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℂ, v = (z / 2 : ℝ) * Complex.exp (-(α * Complex.I)) := ⟨_, rfl⟩
  have hexp : ∀ w : ℂ, HasSum (fun n : ℕ => w ^ n / (n ! : ℂ)) (Complex.exp w) := fun w => by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp w
  have hnorm : ∀ w : ℂ, Summable fun n : ℕ => ‖w ^ n / (n ! : ℂ)‖ := fun w => by
    refine (Real.summable_pow_div_factorial ‖w‖).congr fun n => ?_
    rw [norm_div, norm_pow, Complex.norm_natCast]
  have hsum : Summable fun q : ℕ × ℕ => u ^ q.1 / (q.1 ! : ℂ) * (v ^ q.2 / (q.2 ! : ℂ)) :=
    summable_mul_of_summable_norm (R := ℂ) (f := fun n : ℕ => u ^ n / (n ! : ℂ))
      (g := fun n : ℕ => v ^ n / (n ! : ℂ)) (hnorm u) (hnorm v)
  have h2 := HasSum.mul (hexp u) (hexp v) hsum
  have h3 : HasSum (fun q : ℤ × ℕ => u ^ (q.2 + q.1.toNat) / ((q.2 + q.1.toNat)! : ℂ) *
      (v ^ (q.2 + (-q.1).toNat) / ((q.2 + (-q.1).toNat)! : ℂ))) (Complex.exp u * Complex.exp v) :=
    diffMin.hasSum_iff.2 h2
  have hfib : ∀ n : ℤ, HasSum (fun m : ℕ => u ^ (m + n.toNat) / ((m + n.toNat)! : ℂ) *
        (v ^ (m + (-n).toNat) / ((m + (-n).toNat)! : ℂ)))
      ((besselI n.natAbs z : ℂ) * Complex.exp (n * (α * Complex.I))) := by
    intro n
    have hb := (besselI_bounds (ν := (n.natAbs : ℝ)) (Nat.cast_nonneg _) hz).1.hasSum
    change HasSum _ (besselI (n.natAbs : ℝ) z) at hb
    have hb' := (Complex.hasSum_ofReal.2 hb).mul_right (Complex.exp (n * (α * Complex.I)))
    refine hb'.congr_fun fun m => ?_
    have hk : n.toNat + (-n).toNat = n.natAbs := by omega
    have hfac : (((m + n.toNat)! : ℕ) : ℂ) * (((m + (-n).toNat)! : ℕ) : ℂ) =
        (m ! : ℂ) * ((m + n.natAbs)! : ℂ) := by
      rcases Int.natAbs_eq n with h | h
      · have h1 : n.toNat = n.natAbs := by omega
        have h2 : (-n).toNat = 0 := by omega
        rw [h1, h2, add_zero, mul_comm]
      · have h1 : n.toNat = 0 := by omega
        have h2 : (-n).toNat = n.natAbs := by omega
        rw [h1, h2, add_zero]
    have hpow : u ^ (m + n.toNat) * v ^ (m + (-n).toNat) =
        (z / 2 : ℂ) ^ (n.natAbs + 2 * m) * Complex.exp (n * (α * Complex.I)) := by
      have hc : (n : ℂ) = ((n.toNat : ℕ) : ℂ) - (((-n).toNat : ℕ) : ℂ) := by
        have : n = (n.toNat : ℤ) - ((-n).toNat : ℤ) := by omega
        exact_mod_cast this
      rw [hu, hv, mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, mul_mul_mul_comm,
        ← pow_add, ← Complex.exp_add]
      congr 1
      · rw [← hk]; push_cast; ring
      · congr 1
        rw [hc]; push_cast; ring
    have hm : (z / 2) ^ ((n.natAbs : ℝ) + 2 * m) = (z / 2) ^ (n.natAbs + 2 * m) := by
      rw [← Real.rpow_natCast]; push_cast; rfl
    have hm' : Real.Gamma (m + (n.natAbs : ℝ) + 1) = ((m + n.natAbs)! : ℝ) := by
      rw [← Real.Gamma_nat_eq_factorial]; push_cast; rfl
    rw [div_mul_div_comm, hfac, hpow, hm, hm']
    push_cast
    ring
  have h4 := h3.prod_fiberwise hfib
  have h5 := Complex.hasSum_re h4
  have h6 : (Complex.exp u * Complex.exp v).re = Real.exp (z * Real.cos α) := by
    have : u + v = ((z * Real.cos α : ℝ) : ℂ) := by
      rw [hu, hv, ← mul_add, show -((α : ℂ) * Complex.I) = (-(α : ℂ)) * Complex.I by ring]
      push_cast
      rw [Complex.cos]
      ring
    rw [← Complex.exp_add, this, ← Complex.ofReal_exp, Complex.ofReal_re]
  rw [h6] at h5
  refine h5.congr_fun fun n => ?_
  have h7 : (n : ℂ) * (α * Complex.I) = ((n * α : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h7, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- `Σ_{n ≥ 0} 4 I_n(z) sin nφ sin nψ = e^{z cos(φ-ψ)} - e^{z cos(φ+ψ)}`. -/
theorem hasSum_sin_besselI {z : ℝ} (hz : 0 ≤ z) (φ ψ : ℝ) :
    HasSum (fun n : ℕ => 4 * besselI n z * Real.sin (n * φ) * Real.sin (n * ψ))
      (Real.exp (z * Real.cos (φ - ψ)) - Real.exp (z * Real.cos (φ + ψ))) := by
  have h : ∀ α : ℝ, HasSum (fun n : ℕ => 2 * besselI n z * Real.cos (n * α))
      (Real.exp (z * Real.cos α) + besselI 0 z) := by
    intro α
    have h1 := (hasSum_int_besselI hz α).nat_add_neg
    have h0 : besselI ((0 : ℤ).natAbs : ℝ) z * Real.cos (((0 : ℤ) : ℝ) * α) = besselI 0 z := by simp
    rw [h0] at h1
    refine h1.congr_fun fun n => ?_
    simp only [Int.natAbs_natCast, Int.natAbs_neg, Int.cast_neg, Int.cast_natCast, neg_mul, Real.cos_neg]
    ring
  have h2 := (h (φ - ψ)).sub (h (φ + ψ))
  rw [add_sub_add_right_eq_sub] at h2
  refine h2.congr_fun fun n => ?_
  rw [mul_sub, mul_add, Real.cos_sub, Real.cos_add]
  ring

theorem tsum_quadrant {z : ℝ} (hz : 0 ≤ z) (φ ψ : ℝ) :
    ∑' j : ℕ, besselI (((j : ℝ) + 1) * 2) z * Real.sin (((j : ℝ) + 1) * 2 * φ) *
        Real.sin (((j : ℝ) + 1) * 2 * ψ) =
      Real.sinh (z * (Real.cos φ * Real.cos ψ)) * Real.sinh (z * (Real.sin φ * Real.sin ψ)) / 2 := by
  have h := (hasSum_sin_besselI hz φ ψ).add (hasSum_sin_besselI hz φ (ψ - π))
  have hval : Real.exp (z * Real.cos (φ - ψ)) - Real.exp (z * Real.cos (φ + ψ)) +
      (Real.exp (z * Real.cos (φ - (ψ - π))) - Real.exp (z * Real.cos (φ + (ψ - π)))) =
      4 * (Real.sinh (z * (Real.cos φ * Real.cos ψ)) * Real.sinh (z * (Real.sin φ * Real.sin ψ))) := by
    have e1 : Real.cos (φ - (ψ - π)) = -Real.cos (φ - ψ) := by
      rw [show φ - (ψ - π) = (φ - ψ) + π by ring, Real.cos_add_pi]
    have e2 : Real.cos (φ + (ψ - π)) = -Real.cos (φ + ψ) := by
      rw [show φ + (ψ - π) = (φ + ψ) - π by ring, Real.cos_sub_pi]
    rw [e1, e2, Real.cos_sub, Real.cos_add, Real.sinh_eq, Real.sinh_eq]
    set A := z * (Real.cos φ * Real.cos ψ) with hA
    set B := z * (Real.sin φ * Real.sin ψ) with hB
    have f1 : z * (Real.cos φ * Real.cos ψ + Real.sin φ * Real.sin ψ) = A + B := by rw [hA, hB]; ring
    have f2 : z * (Real.cos φ * Real.cos ψ - Real.sin φ * Real.sin ψ) = A - B := by rw [hA, hB]; ring
    have f3 : z * -(Real.cos φ * Real.cos ψ + Real.sin φ * Real.sin ψ) = -A - B := by rw [hA, hB]; ring
    have f4 : z * -(Real.cos φ * Real.cos ψ - Real.sin φ * Real.sin ψ) = -A + B := by rw [hA, hB]; ring
    rw [f1, f2, f3, f4]
    simp only [sub_eq_add_neg, Real.exp_add]
    ring
  rw [hval] at h
  have hinj : Function.Injective fun j : ℕ => 2 * (j + 1) := fun a b hab => by
    simp only at hab
    omega
  have hsin : ∀ n : ℕ, Real.sin (n * (ψ - π)) = (-1) ^ n * Real.sin (n * ψ) := fun n => by
    rw [mul_sub, Real.sin_sub_nat_mul_pi]
  have h' := (hinj.hasSum_iff (fun n hn => ?_)).2 h
  · have h'' : HasSum (fun j : ℕ => 8 * (besselI (((j : ℝ) + 1) * 2) z * Real.sin (((j : ℝ) + 1) * 2 * φ) *
        Real.sin (((j : ℝ) + 1) * 2 * ψ)))
        (4 * (Real.sinh (z * (Real.cos φ * Real.cos ψ)) * Real.sinh (z * (Real.sin φ * Real.sin ψ)))) := by
      refine h'.congr_fun fun j => ?_
      have e : ((2 * (j + 1) : ℕ) : ℝ) = ((j : ℝ) + 1) * 2 := by push_cast; ring
      simp only [Function.comp_apply, hsin]
      rw [Even.neg_one_pow (even_two_mul _), e]
      ring
    have h3 := h''.tsum_eq
    rw [tsum_mul_left] at h3
    linarith
  · rcases Nat.even_or_odd n with ⟨k, hk⟩ | hodd
    · have hk0 : k = 0 := by
        by_contra hk0
        exact hn ⟨k - 1, by simp only; omega⟩
      subst hk0
      simp [hk]
    · rw [hsin, hodd.neg_one_pow]
      ring

/-- The kernel of the quadrant is the product of the two half-line kernels. -/
theorem coneKernel_quadrant {t : ℝ} (ht : 0 < t) {x y : ℂ} (_hx : x ∈ sector (π / 2)) (_hy : y ∈ sector (π / 2)) :
    coneKernel (π / 2) t x y =
      (2 * π * t)⁻¹ * (Real.exp (-(x.re - y.re) ^ 2 / (2 * t)) - Real.exp (-(x.re + y.re) ^ 2 / (2 * t))) *
        (Real.exp (-(x.im - y.im) ^ 2 / (2 * t)) - Real.exp (-(x.im + y.im) ^ 2 / (2 * t))) := by
  have hπ := Real.pi_pos
  have hp : π / (π / 2) = 2 := by field_simp
  have hprod : ∀ a c : ℝ, Real.exp (-(a - c) ^ 2 / (2 * t)) - Real.exp (-(a + c) ^ 2 / (2 * t)) =
      2 * Real.exp (-(a ^ 2 + c ^ 2) / (2 * t)) * Real.sinh (a * c / t) := by
    intro a c
    have e1 : -(a - c) ^ 2 / (2 * t) = -(a ^ 2 + c ^ 2) / (2 * t) + a * c / t := by field_simp; ring
    have e2 : -(a + c) ^ 2 / (2 * t) = -(a ^ 2 + c ^ 2) / (2 * t) + -(a * c / t) := by field_simp; ring
    rw [e1, e2, Real.exp_add, Real.exp_add, Real.sinh_eq]
    ring
  have hxy : Real.exp (-(‖x‖ ^ 2 + ‖y‖ ^ 2) / (2 * t)) =
      Real.exp (-(x.re ^ 2 + y.re ^ 2) / (2 * t)) * Real.exp (-(x.im ^ 2 + y.im ^ 2) / (2 * t)) := by
    rw [← Real.exp_add, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    congr 1
    ring
  have h1 : x.re * y.re / t = ‖x‖ * ‖y‖ / t * (Real.cos x.arg * Real.cos y.arg) := by
    conv_lhs => rw [← Complex.norm_mul_cos_arg x, ← Complex.norm_mul_cos_arg y]
    ring
  have h2 : x.im * y.im / t = ‖x‖ * ‖y‖ / t * (Real.sin x.arg * Real.sin y.arg) := by
    conv_lhs => rw [← Complex.norm_mul_sin_arg x, ← Complex.norm_mul_sin_arg y]
    ring
  unfold coneKernel
  rw [hp, tsum_quadrant (by positivity), ← h1, ← h2, hprod, hprod, hxy]
  field_simp

/-! ## The Gaussian integral of `I_ν` -/

/-- `∫₀^∞ s^{ν+1} e^{-αs²/2} I_ν(βs) ds = β^ν α^{-ν-1} e^{β²/2α}`. -/
theorem integral_besselI_gauss {ν α β : ℝ} (hν : 0 ≤ ν) (hα : 0 < α) (hβ : 0 ≤ β) :
    IntegrableOn (fun s => s ^ (ν + 1) * Real.exp (-α * s ^ 2 / 2) * besselI ν (β * s)) (Ioi 0) ∧
      ∫ s in Ioi (0 : ℝ), s ^ (ν + 1) * Real.exp (-α * s ^ 2 / 2) * besselI ν (β * s) =
        β ^ ν * α ^ (-ν - 1) * Real.exp (β ^ 2 / (2 * α)) := by
  set f : ℝ → ℝ := fun s => s ^ (ν + 1) * Real.exp (-α * s ^ 2 / 2) * besselI ν (β * s) with hf
  set c : ℕ → ℝ := fun m => (β / 2) ^ (ν + 2 * m) / (m.factorial * Real.Gamma (m + ν + 1)) with hc
  set g : ℕ → ℝ → ℝ := fun m s => c m * (s ^ (2 * ν + 2 * m + 1) * Real.exp (-(α / 2) * s ^ (2 : ℝ))) with hg
  have hβ2 : 0 ≤ β / 2 := by positivity
  have hc0 : ∀ m, 0 ≤ c m := fun m => term_nonneg hν hβ m
  have hg0 : ∀ m, ∀ s ∈ Ioi (0 : ℝ), 0 ≤ g m s := fun m s hs => by
    have hs0 : (0 : ℝ) < s := hs
    exact mul_nonneg (hc0 m) (mul_nonneg (Real.rpow_nonneg hs0.le _) (Real.exp_pos _).le)
  have hfg : ∀ s ∈ Ioi (0 : ℝ), HasSum (fun m => g m s) (f s) := by
    intro s hs
    have hs0 : (0 : ℝ) < s := hs
    have h := (hasSum_besselI hν (mul_nonneg hβ hs0.le)).mul_left (s ^ (ν + 1) * Real.exp (-α * s ^ 2 / 2))
    refine h.congr_fun fun m => ?_
    have h1 : (β * s / 2) ^ (ν + 2 * m) = (β / 2) ^ (ν + 2 * m) * s ^ (ν + 2 * m) := by
      rw [← Real.mul_rpow hβ2 hs0.le]; ring_nf
    have h2 : s ^ (2 * ν + 2 * m + 1) = s ^ (ν + 1) * s ^ (ν + 2 * m) := by
      rw [← Real.rpow_add hs0]; ring_nf
    have h3 : -(α / 2) * s ^ (2 : ℝ) = -α * s ^ 2 / 2 := by
      rw [Real.rpow_two]; ring
    simp only [hg, hc]
    rw [h1, h2, h3]
    ring
  have hq : ∀ m : ℕ, (-1 : ℝ) < 2 * ν + 2 * m + 1 := fun m => by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hgi : ∀ m, IntegrableOn (g m) (Ioi 0) := fun m =>
    (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 2) (hq m) (by norm_num) (by positivity)).const_mul _
  have hint : ∀ m : ℕ, ∫ s in Ioi (0 : ℝ), g m s =
      β ^ ν * α ^ (-ν - 1) * ((β ^ 2 / (2 * α)) ^ m / (m ! : ℝ)) := by
    intro m
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 2 * ν + 2 * m + 1) (b := α / 2)
      (by norm_num) (hq m) (by positivity)
    have e1 : (2 * ν + 2 * (m : ℝ) + 1 + 1) / 2 = m + ν + 1 := by ring
    have e2 : -(2 * ν + 2 * (m : ℝ) + 1 + 1) / 2 = -(m + ν + 1) := by ring
    simp only [hg]
    rw [integral_const_mul, h, e1, e2]
    have hG : 0 < Real.Gamma (m + ν + 1) := Real.Gamma_pos_of_pos (by positivity)
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h1 : (β / 2) ^ (ν + 2 * m) = β ^ ν * (β ^ 2) ^ m / ((2 : ℝ) ^ ν * 4 ^ m) := by
      rw [Real.div_rpow hβ (by norm_num), Real.rpow_add_of_nonneg hβ hν (by positivity),
        Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_mul hβ, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_natCast, Real.rpow_natCast, Real.rpow_two, Real.rpow_two]
      norm_num
    have h2 : (α / 2) ^ (-(m + ν + 1 : ℝ)) = α ^ (-ν - 1) / α ^ m * (2 ^ m * 2 ^ ν * 2) := by
      rw [Real.rpow_neg (by positivity), Real.div_rpow hα.le (by norm_num), inv_div,
        show (-ν - 1 : ℝ) = -(ν + 1) by ring, Real.rpow_neg hα.le,
        show (m + ν + 1 : ℝ) = (m : ℝ) + (ν + 1) by ring,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_add hα, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        Real.rpow_natCast, Real.rpow_natCast, Real.rpow_one]
      have : 0 < α ^ (ν + 1) := Real.rpow_pos_of_pos hα _
      field_simp
    have h3 : (β ^ 2 / (2 * α)) ^ m = (β ^ 2) ^ m * 2 ^ m / (4 ^ m * α ^ m) := by
      rw [div_pow, mul_pow, show (4 : ℝ) ^ m = 2 ^ m * 2 ^ m by rw [← mul_pow]; norm_num]
      field_simp
    simp only [hc]
    rw [h1, h2, h3]
    have : 0 < (2 : ℝ) ^ ν := Real.rpow_pos_of_pos two_pos _
    field_simp
  have htot : HasSum (fun m => ∫ s in Ioi (0 : ℝ), g m s) (β ^ ν * α ^ (-ν - 1) * Real.exp (β ^ 2 / (2 * α))) := by
    simp only [hint]
    exact (hasSum_exp0 _).mul_left _
  have hfm : AEStronglyMeasurable f (volume.restrict (Ioi 0)) := by
    have : Measurable f := by
      simp only [hf]
      exact Measurable.mul (by fun_prop) (measurable_besselI_comp _ (by fun_prop))
    exact this.aestronglyMeasurable
  have hf0 : 0 ≤ᵐ[volume.restrict (Ioi 0)] f := by
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun s hs => ?_)
    exact (hfg s hs).nonneg fun m => hg0 m s hs
  have hlin : ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (f s) =
      ENNReal.ofReal (β ^ ν * α ^ (-ν - 1) * Real.exp (β ^ 2 / (2 * α))) := by
    have h1 : ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (f s) =
        ∫⁻ s in Ioi (0 : ℝ), ∑' m, ENNReal.ofReal (g m s) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
      rw [← (hfg s hs).tsum_eq,
        ENNReal.ofReal_tsum_of_nonneg (fun m => hg0 m s hs) (hfg s hs).summable]
    rw [h1, lintegral_tsum fun m => (hgi m).aestronglyMeasurable.aemeasurable.ennreal_ofReal]
    have h2 : ∀ m, ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (g m s) = ENNReal.ofReal (∫ s in Ioi (0 : ℝ), g m s) := by
      intro m
      exact (ofReal_integral_eq_lintegral_ofReal (hgi m)
        ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ (hg0 m)))).symm
    rw [tsum_congr h2, ← ENNReal.ofReal_tsum_of_nonneg
      (fun m => setIntegral_nonneg measurableSet_Ioi (hg0 m)) htot.summable, htot.tsum_eq]
  refine ⟨⟨hfm, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal hf0, hlin]
    exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae hf0 hfm, hlin, ENNReal.toReal_ofReal]
    have h1 : 0 ≤ β ^ ν := Real.rpow_nonneg hβ _
    have h2 : 0 ≤ α ^ (-ν - 1) := Real.rpow_nonneg hα.le _
    positivity

end MoT.Pf.S02_C2i
