import IGBlueprint.Lib.N79_1FseCrv
import IGBlueprint.S48Reverse
import IGBlueprint.S51Boundary
import IGBlueprint.S60Lap
import MoT.S33M1B
import MoT.Sk28Def
import MoT.Pf.S27_F3j
import MoT.S27FO

/-!
# Piece 27.G4, part G: no time after which both paths stay above their left limits

For one path, the probability that such a time lies in a given interval of length `h` is at most a constant times `h ^ (1/2 + δ)`,
`δ = (1/p - 1/2)/2 > 0`; the two paths are independent, so the sum over the intervals of length `h` in `[0,n]` tends to zero (`bubble`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Classical

namespace MoT.S27GC

open MoT.For MoT.Lev MoT.S34J1 MoT.Sk28

/-- A path which stays above its left limit at `a ∈ (r, r+h]` for the time `e`, and stays above the depth `y` for the time `h`, does so for the time `e`. -/
theorem stay {x : ℝ≥0 → ℝ} (hx : IsCadlag x) {r h e a : ℝ≥0} {y : ℝ} (hh : 0 < h) (ha : a ∈ Ioc r (r + h))
    (H : ∀ t ∈ Ioo a (a + e), Function.leftLim x a ≤ x t) (h1 : h ≤ lineTime (fun u => x (r + u) - x r) y) :
    e ≤ lineTime (fun u => x (r + u) - x r) y := by
  have hne : {u : ℝ≥0 | x (r + u) - x r < -y}.Nonempty := by
    by_contra h0
    rw [not_nonempty_iff_eq_empty] at h0
    have h2 : lineTime (fun u => x (r + u) - x r) y = 0 := by
      show sInf {u : ℝ≥0 | x (r + u) - x r < -y} = 0
      rw [h0]; simp
    rw [h2] at h1; exact absurd hh (not_lt.2 h1)
  have hb : ∀ u : ℝ≥0, u < h → x r - y ≤ x (r + u) := fun u hu => by
    by_contra! h3
    have h4 : lineTime (fun u => x (r + u) - x r) y ≤ u := csInf_le (OrderBot.bddBelow _) (show x (r + u) - x r < -y by linarith)
    exact absurd (h1.trans h4) (not_le.2 hu)
  have hbot : (𝓝[<] a).NeBot := nhdsLT_neBot_of_exists_lt ⟨r, ha.1⟩
  have hl : x r - y ≤ Function.leftLim x a := by
    obtain ⟨l, hl⟩ := hx.tendsto_nhdsLT a
    rw [leftLim_eq_of_tendsto hl]
    refine ge_of_tendsto hl ?_
    filter_upwards [Ioo_mem_nhdsLT ha.1] with t ht
    obtain ⟨u, rfl⟩ := exists_add_of_le ht.1.le
    exact hb u (lt_of_add_lt_add_left (ht.2.trans_le ha.2))
  refine le_csInf hne fun u hu => ?_
  by_contra! hue
  have hu' : x (r + u) - x r < -y := hu
  have h5 : h ≤ u := by by_contra! h6; linarith [hb u h6]
  have h7 : a ≤ r + u := ha.2.trans (add_le_add_right h5 r)
  have he : 0 < e := (zero_le (a := u)).trans_lt hue
  rcases h7.lt_or_eq with h8 | h8
  · have := H (r + u) ⟨h8, add_lt_add_of_lt_of_lt ha.1 hue⟩
    linarith
  · have h9 : Function.leftLim x a ≤ x a := by
      refine ge_of_tendsto ((hx.isRightContinuous a).tendsto) ?_
      filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right a he)] with t ht using H t ht
    rw [← h8] at hu'; linarith

section Law

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {X : ℝ≥0 → Ω → ℝ}

/-- The tails of the passage time of the depth `y`. -/
theorem tails {T : Ω → ℝ} (hm : AEMeasurable T P) (h0 : ∀ ω, 0 ≤ T ω) {y b : ℝ}
    (hl : ∀ q : ℝ, 0 ≤ q → ∫ ω, Real.exp (-q * T ω) ∂P = Real.exp (-(y * q ^ b))) {h e : ℝ} (hh : 0 < h) (he : 0 < e) :
    P {ω | T ω ≤ h} ≤ ENNReal.ofReal (Real.exp (1 - y * h⁻¹ ^ b)) ∧ P {ω | e ≤ T ω} ≤ ENNReal.ofReal (2 * (y * e⁻¹ ^ b)) := by
  have hint : ∀ q : ℝ, 0 ≤ q → Integrable (fun ω => Real.exp (-q * T ω)) P := fun q hq => by
    refine Integrable.of_bound (by fun_prop) 1 (.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_one_iff]
    nlinarith [mul_nonneg hq (h0 ω)]
  constructor
  · have hq : 0 ≤ h⁻¹ := (inv_pos.2 hh).le
    have h1 := measure_le_le_exp_mul_mgf (μ := P) (X := T) h (t := -h⁻¹) (by linarith) (hint _ hq)
    rw [mgf, hl _ hq, ← Real.exp_add] at h1
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal (h1.trans_eq ?_)
    congr 1
    rw [neg_neg, inv_mul_cancel₀ hh.ne']; ring
  · have hq : 0 ≤ e⁻¹ := (inv_pos.2 he).le
    have h1 := mul_meas_ge_le_integral_of_nonneg (μ := P) (f := fun ω => 1 - Real.exp (-e⁻¹ * T ω)) (.of_forall fun ω => by
      have : Real.exp (-e⁻¹ * T ω) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith [mul_nonneg hq (h0 ω)]
      show (0 : ℝ) ≤ 1 - _
      linarith) ((integrable_const 1).sub (hint _ hq)) (1 / 2)
    rw [integral_sub (integrable_const 1) (hint _ hq), hl _ hq] at h1
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h1
    have h2 := Real.add_one_le_exp (-(y * e⁻¹ ^ b))
    have h3 : P.real {ω | e ≤ T ω} ≤ P.real {ω | 1 / 2 ≤ 1 - Real.exp (-e⁻¹ * T ω)} := by
      refine measureReal_mono fun ω hω => ?_
      have h4 : -e⁻¹ * T ω ≤ -1 := by
        have := mul_le_mul_of_nonneg_left (show e ≤ T ω from hω) hq
        rw [inv_mul_cancel₀ he.ne'] at this; linarith
      have h5 : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ two_pos (by linarith [Real.add_one_le_exp (1 : ℝ)])
      show 1 / 2 ≤ 1 - Real.exp (-e⁻¹ * T ω)
      linarith [Real.exp_le_exp.2 h4]
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (by linarith)

/-- The probability of a time in `(r, r+h]` after which the path stays above its left limit for the time `e`. -/
theorem stay_prob (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (r : ℝ≥0) {h e : ℝ≥0} (hh : 0 < h) (he : 0 < e) (y : ℝ≥0) :
    P {ω | ∃ a ∈ Ioc r (r + h), ∀ t ∈ Ioo a (a + e), Function.leftLim (path X ω) a ≤ path X ω t} ≤
      ENNReal.ofReal (Real.exp (1 - y * (h : ℝ)⁻¹ ^ (1 / p)) + 2 * (y * (e : ℝ)⁻¹ ^ (1 / p))) := by
  have hS := MoT.Pf.S27_F3.f3_lineTime_subordinator hp (S33M1.shift_stable hX r)
  obtain ⟨h1, h2⟩ := tails (hS.meas y) (fun ω => NNReal.coe_nonneg _) (y := y) (b := 1 / p) (fun q hq => by rw [hS.laplace y q hq, one_mul])
    (h := h) (e := e) (by exact_mod_cast hh) (by exact_mod_cast he)
  rw [ENNReal.ofReal_add (Real.exp_pos _).le (by positivity)]
  refine le_trans (measure_mono_ae ?_) ((measure_union_le _ _).trans (add_le_add h1 h2))
  filter_upwards [hX.cadlag] with ω hω ⟨a, ha, H⟩
  rcases le_total (lineTime (path (fun u ω => X (r + u) ω - X r ω) ω) (y : ℝ)) h with h3 | h3
  · exact .inl (NNReal.coe_le_coe.2 h3)
  · exact .inr (NNReal.coe_le_coe.2 (stay hω hh ha H h3))

end Law

/-- The sum over the intervals of length `1/N` tends to zero. -/
theorem sum_tend {d : ℝ} (hd : 0 < d) (c n : ℝ) :
    Tendsto (fun N : ℝ => n * N * (Real.exp (1 - N ^ d) + c * N ^ (-(1 / 2 + d))) ^ 2) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℝ => Real.exp 1 * ((N ^ d) ^ (1 / (2 * d)) * Real.exp (-1 * N ^ d))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / (2 * d)) 1 one_pos).comp (tendsto_rpow_atTop hd)).const_mul (Real.exp 1)
  have h2 : Tendsto (fun N : ℝ => c * N ^ (-d)) atTop (𝓝 0) := by simpa using (tendsto_rpow_neg_atTop hd).const_mul c
  have h3 := (((h1.add h2).pow 2).const_mul n)
  rw [show n * ((0 : ℝ) + 0) ^ 2 = 0 by ring] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have e1 : (N ^ d) ^ (1 / (2 * d)) = N ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_mul hN.le]; congr 1; field_simp
  have e2 : N ^ (-d) = N ^ (1 / 2 : ℝ) * N ^ (-(1 / 2 + d)) := by
    rw [← Real.rpow_add hN]; congr 1; ring
  have e3 : Real.exp (1 - N ^ d) = Real.exp 1 * Real.exp (-1 * N ^ d) := by rw [← Real.exp_add]; congr 1; ring
  have e4 : N = (N ^ (1 / 2 : ℝ)) ^ 2 := by rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]; norm_num
  rw [e1, e2, e3]
  generalize N ^ (1 / 2 : ℝ) = w at e4 ⊢
  generalize N ^ (-(1 / 2 + d)) = z
  generalize Real.exp (-1 * N ^ d) = v
  rw [e4]; ring

variable {γ : ℝ}

theorem bubble_null (hγ : γ ∈ Ioo (√2) 2) {e : ℝ≥0} (he : 0 < e) (n : ℕ) :
    ((forestLaw γ .left).prod (forestLaw γ .right)) {q | ∃ a ∈ Ioc (0 : ℝ≥0) n,
      ∀ s, ∀ t ∈ Ioo a (a + e), Function.leftLim (pairOf q s).path a ≤ (pairOf q s).path t} = 0 := by
  have hp := index_range hγ
  set p : ℝ := 4 / γ ^ 2 with hpd
  have hp0 : 0 < p := by linarith [hp.1]
  let d : ℝ := (1 / p - 1 / 2) / 2
  have hd : 0 < d := by
    have : 1 / 2 < 1 / p := one_div_lt_one_div_of_lt hp0 hp.2
    show 0 < (1 / p - 1 / 2) / 2
    linarith
  let c : ℝ := 2 * (e : ℝ)⁻¹ ^ (1 / p)
  let R : ℕ → ℝ := fun N => Real.exp (1 - (N : ℝ) ^ d) + c * (N : ℝ) ^ (-(1 / 2 + d))
  have hR0 : ∀ N, 0 ≤ R N := fun N => by positivity
  have hP1 : IsProbabilityMeasure (forestLaw γ .left) := inferInstance
  have hP2 : IsProbabilityMeasure (forestLaw γ .right) := inferInstance
  have key : ∀ (s : Side) (N : ℕ), 0 < N → ∀ r : ℝ≥0, (forestLaw γ s) {G | ∃ a ∈ Ioc r (r + (N : ℝ≥0)⁻¹),
      ∀ t ∈ Ioo a (a + e), Function.leftLim G.path a ≤ G.path t} ≤ ENNReal.ofReal (R N) := fun s N hN r => by
    have hN' : (0 : ℝ≥0) < N := by exact_mod_cast hN
    have hN2 : (0 : ℝ) < N := by exact_mod_cast hN
    refine (stay_prob hp (MoT.S27FO.path_isPosStable (s := s) hγ) r (inv_pos.2 hN') he ((N : ℝ≥0) ^ (-(1 / 2 + d)))).trans_eq ?_
    have e1 : (((N : ℝ≥0) ^ (-(1 / 2 + d)) : ℝ≥0) : ℝ) = (N : ℝ) ^ (-(1 / 2 + d)) := by push_cast; rfl
    have e2 : (N : ℝ) ^ (-(1 / 2 + d)) * ((((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ)⁻¹) ^ (1 / p) = (N : ℝ) ^ d := by
      push_cast
      rw [inv_inv, ← Real.rpow_add hN2]; congr 1
      show -(1 / 2 + (1 / p - 1 / 2) / 2) + 1 / p = (1 / p - 1 / 2) / 2
      ring
    rw [e1, e2]
    congr 2
    show _ = 2 * (e : ℝ)⁻¹ ^ (1 / p) * (N : ℝ) ^ (-(1 / 2 + d))
    ring
  have hb : ∀ N : ℕ, 0 < N → ((forestLaw γ .left).prod (forestLaw γ .right)) {q | ∃ a ∈ Ioc (0 : ℝ≥0) n,
      ∀ s, ∀ t ∈ Ioo a (a + e), Function.leftLim (pairOf q s).path a ≤ (pairOf q s).path t} ≤ ENNReal.ofReal (n * N * R N ^ 2) := fun N hN => by
    have hN' : (0 : ℝ≥0) < N := by exact_mod_cast hN
    let A : (s : Side) → ℕ → Set (Forest γ s) := fun s k => {G | ∃ a ∈ Ioc ((k : ℝ≥0) * (N : ℝ≥0)⁻¹) ((k : ℝ≥0) * (N : ℝ≥0)⁻¹ + (N : ℝ≥0)⁻¹),
      ∀ t ∈ Ioo a (a + e), Function.leftLim G.path a ≤ G.path t}
    have hsub : {q : Forest γ .left × Forest γ .right | ∃ a ∈ Ioc (0 : ℝ≥0) n,
        ∀ s, ∀ t ∈ Ioo a (a + e), Function.leftLim (pairOf q s).path a ≤ (pairOf q s).path t} ⊆
        ⋃ k ∈ Finset.range (n * N), A .left k ×ˢ A .right k := by
      rintro q ⟨a, ha, H⟩
      have h1 : 0 < a * N := mul_pos ha.1 hN'
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ceil_pos.2 h1).ne'
      have h2 : a * N ≤ (k : ℝ≥0) + 1 := by have := Nat.le_ceil (a * N); rw [hk] at this; exact_mod_cast this
      have h3 : (k : ℝ≥0) < a * N := Nat.lt_ceil.1 (by rw [hk]; exact k.lt_succ_self)
      have h4 : a ∈ Ioc ((k : ℝ≥0) * (N : ℝ≥0)⁻¹) ((k : ℝ≥0) * (N : ℝ≥0)⁻¹ + (N : ℝ≥0)⁻¹) := by
        constructor
        · rw [← div_eq_mul_inv, div_lt_iff₀ hN']; exact h3
        · rw [← add_one_mul, ← div_eq_mul_inv, le_div_iff₀ hN']; exact h2
      refine mem_iUnion₂.2 ⟨k, Finset.mem_range.2 ?_, ⟨a, h4, H .left⟩, ⟨a, h4, H .right⟩⟩
      have h5 : (k : ℝ≥0) < (n * N : ℕ) := h3.trans_le (by push_cast; exact mul_le_mul_left ha.2 _)
      exact_mod_cast h5
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
    have h6 : ∀ k ∈ Finset.range (n * N), ((forestLaw γ .left).prod (forestLaw γ .right)) (A .left k ×ˢ A .right k) ≤ ENNReal.ofReal (R N ^ 2) := fun k _ => by
      rw [Measure.prod_prod, sq, ENNReal.ofReal_mul (hR0 N)]
      exact mul_le_mul' (key .left N hN _) (key .right N hN _)
    refine (Finset.sum_le_sum h6).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [← Nat.cast_mul, ENNReal.ofReal_natCast]
  have hlim : Tendsto (fun N : ℕ => ENNReal.ofReal (n * N * R N ^ 2)) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal ((sum_tend hd c n).comp tendsto_natCast_atTop_atTop)
    rwa [ENNReal.ofReal_zero] at this
  refine le_antisymm (ge_of_tendsto hlim ?_) (zero_le (a := _))
  filter_upwards [eventually_gt_atTop 0] with N hN using hb N hN

/-- **No time after which both paths stay above their left limits.** -/
theorem bubble (hγ : γ ∈ Ioo (√2) 2) : ∀ᵐ q ∂(forestLaw γ .left).prod (forestLaw γ .right), ∀ a b : ℝ≥0, a < b →
    ∃ s, ∃ t ∈ Ioo a b, (pairOf q s).path t < Function.leftLim (pairOf q s).path a := by
  have hp := index_range hγ
  have h1 : ∀ᵐ q ∂(forestLaw γ .left).prod (forestLaw γ .right), ∀ n : ℕ, ¬ ∃ a ∈ Ioc (0 : ℝ≥0) n,
      ∀ s, ∀ t ∈ Ioo a (a + (n + 1 : ℝ≥0)⁻¹), Function.leftLim (pairOf q s).path a ≤ (pairOf q s).path t :=
    ae_all_iff.2 fun n => by
      rw [ae_iff]; simp only [not_not]
      exact bubble_null hγ (by positivity) n
  have hS := MoT.Pf.S27_F3.f3_lineTime_subordinator hp (MoT.S27FO.path_isPosStable (s := .left) hγ)
  have h2 : ∀ᵐ G ∂forestLaw γ .left, G.path 0 = 0 ∧ lineTime G.path 0 = 0 := by
    filter_upwards [hS.zero, (MoT.S27FO.path_isPosStable (s := .left) hγ).zero, MoT.Pf.S27_F3.f3_passages hp (MoT.S27FO.path_isPosStable (s := .left) hγ)] with G h3 h4 _
    refine ⟨h4, ?_⟩
    have h5 : lineTime G.path ((0 : ℝ≥0) : ℝ) = 0 := NNReal.coe_eq_zero.1 h3
    simpa using h5
  have h2' : ∀ᵐ G ∂forestLaw γ .left, {t | G.path t < 0}.Nonempty := by
    filter_upwards [MoT.Pf.S27_F3.f3_passages hp (MoT.S27FO.path_isPosStable (s := .left) hγ)] with G h3
    have h5 : {t | G.path t < -(0 : ℝ)}.Nonempty := (h3 0 le_rfl).1
    simpa using h5
  filter_upwards [h1, Measure.quasiMeasurePreserving_fst.ae h2, Measure.quasiMeasurePreserving_fst.ae h2'] with q hq h3 h4 a b hab
  rcases (zero_le (a := a)).eq_or_lt with h0 | h0
  · subst h0
    refine ⟨.left, ?_⟩
    have h5 : Function.leftLim q.1.path 0 = 0 := by
      rw [leftLim_eq_of_isBot (fun t => zero_le (a := t)), h3.1]
    have h6 : sInf {t | q.1.path t < 0} < b := by
      have : lineTime q.1.path 0 = sInf {t | q.1.path t < 0} := by unfold lineTime; simp
      rw [← this, h3.2]; exact hab
    obtain ⟨t, ht, htb⟩ := exists_lt_of_csInf_lt h4 h6
    have ht' : q.1.path t < 0 := ht
    refine ⟨t, ⟨pos_iff_ne_zero.2 fun h => ?_, htb⟩, ?_⟩
    · rw [h, h3.1] at ht'; exact lt_irrefl _ ht'
    · show q.1.path t < Function.leftLim q.1.path 0
      rw [h5]; exact ht'
  · by_contra! hne
    obtain ⟨n1, hn1⟩ := exists_nat_ge a
    obtain ⟨n2, hn2⟩ := exists_nat_one_div_lt (show (0 : ℝ≥0) < b - a from tsub_pos_of_lt hab)
    refine hq (max n1 n2) ⟨a, ⟨h0, hn1.trans (by exact_mod_cast le_max_left _ _)⟩, fun s t ht => hne s t ⟨ht.1, ht.2.trans_le ?_⟩⟩
    have h7 : (((max n1 n2 : ℕ) : ℝ≥0) + 1)⁻¹ ≤ b - a := by
      refine le_trans ?_ hn2.le
      rw [one_div]
      exact inv_anti₀ (by positivity) (by gcongr; exact le_max_right _ _)
    calc a + _ ≤ a + (b - a) := add_le_add_right h7 a
      _ = b := add_tsub_cancel_of_le hab.le

end MoT.S27GC
