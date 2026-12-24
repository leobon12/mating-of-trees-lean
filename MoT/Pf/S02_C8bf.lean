import InteractingSLE.Spec.Sec2.RestartMarkov
import QuantumZipper.Proofs.Probability.TailTrivial
import QuantumZipper.Proofs.Thm18.G4CMeasLusin
import MoT.Pf.S02_C8b2a

/-!
2.C8b, sixth file: the harmonic function integrated against the law at age `u` does not depend on `u`, is positive and
finite, and the index is half the exponent.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE MoT.Lev MoT.Sec2C8b MoT.Pf.S02_C2i
open scoped NNReal ENNReal Real

namespace MoT.Pf.S02_C8bf

noncomputable section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
  {σ ρ β : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ} {ℓ : ℝ≥0 → Ω → ℝ≥0} {n : Measure (C(ℝ≥0, ℂ) × ℝ≥0)}

/-! ## The harmonic function of the sector -/

lemma measurable_harm (p : ℝ) : Measurable (harm p) :=
  (measurable_norm.pow_const p).mul (Real.measurable_sin.comp (Complex.measurable_arg.const_mul p))

lemma one_lt_expo {θ : ℝ} (hθ : θ ∈ Ioo 0 π) : 1 < π / θ := (one_lt_div hθ.1).2 hθ.2

lemma harm_pos {θ : ℝ} (hθ : θ ∈ Ioo 0 π) {y : ℂ} (hy : y ∈ sector θ) : 0 < harm (π / θ) y := by
  have h0 : y ≠ 0 := fun e => by
    rw [e] at hy
    exact lt_irrefl (0 : ℝ) (by simpa using hy.1)
  have p0 : 0 < π / θ := div_pos Real.pi_pos hθ.1
  refine mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.2 h0) _) (Real.sin_pos_of_pos_of_lt_pi (mul_pos p0 hy.1) ?_)
  calc π / θ * y.arg < π / θ * θ := mul_lt_mul_of_pos_left hy.2 p0
    _ = π := div_mul_cancel₀ _ hθ.1.ne'

lemma harm_le (p : ℝ) (y : ℂ) : harm p y ≤ ‖y‖ ^ p :=
  mul_le_of_le_one_right (Real.rpow_nonneg (norm_nonneg _) _) (Real.sin_le_one _)

lemma harm_smul (p : ℝ) {c : ℝ} (hc : 0 < c) (z : ℂ) : harm p (c • z) = c ^ p * harm p z := by
  unfold harm
  rw [norm_smul, Real.norm_of_nonneg hc.le, Complex.real_smul, Complex.arg_real_mul z hc,
    Real.mul_rpow hc.le (norm_nonneg _), mul_assoc]

/-- The killed motion from a point of the sector keeps the mean of `harm`. -/
lemma kernel_harm {θ : ℝ} (hθ : θ ∈ Ioo 0 π) {y : ℂ} (hy : y ∈ sector θ) {t : ℝ≥0} (ht : 0 < t) :
    ∫⁻ z in sector θ, ENNReal.ofReal (coneKernel θ t y z) * ENNReal.ofReal (harm (π / θ) z) =
      ENNReal.ofReal (harm (π / θ) y) := by
  have hK : Measurable fun z => ENNReal.ofReal (coneKernel θ t y z) :=
    ((MoT.Pf.S02_C8b2.measurable_coneKernel₂ hθ).comp measurable_prodMk_left).ennreal_ofReal
  have hh : Measurable fun z => ENNReal.ofReal (harm (π / θ) z) := (measurable_harm _).ennreal_ofReal
  set S : Set C(ℝ≥0, ℂ) := {w | (t : ℝ≥0∞) < exitTime (sector θ) fun u => y + w u} with hSdef
  have hS : MeasurableSet S := measurableSet_lt measurable_const
    (MoT.Pf.S02_C8b2.measurable_exit_right (MoT.Pf.S02_C1.isOpen_sector hθ) y)
  have hev : Measurable fun w : C(ℝ≥0, ℂ) => y + w t := measurable_const.add (ContinuousMap.measurable_eval t)
  have e1 : ∫⁻ z in sector θ, ENNReal.ofReal (coneKernel θ t y z) * ENNReal.ofReal (harm (π / θ) z) =
      ∫⁻ w in S, ENNReal.ofReal (harm (π / θ) (y + w t)) ∂wienerC := by
    have := lintegral_withDensity_eq_lintegral_mul (volume.restrict (sector θ)) hK hh
    rw [← lintegral_map hh hev, MoT.Pf.S02_C8b2.killed_wiener hθ hy ht, this]
    rfl
  obtain ⟨Ω', mΩ', P', 𝓕', Z', W, hZ, h0, hWm, hW, hZW⟩ := MoT.Pf.S02_C8b2.exists_wiener_bm y
  have key := MoT.Pf.S02_C1.integral_harm_killed hθ hZ h0 hy t
  have e2 : ∫ w in S, harm (π / θ) (y + w t) ∂wienerC = harm (π / θ) y := by
    have hm : AEStronglyMeasurable (fun w : C(ℝ≥0, ℂ) => harm (π / θ) (y + w t)) (Measure.map W P') :=
      ((measurable_harm _).comp hev).aestronglyMeasurable
    rw [← hW, setIntegral_map hS hm hWm.aemeasurable]
    have es : W ⁻¹' S = {ω | (t : ℝ≥0∞) < exitTime (sector θ) fun s => Z' s ω} := by
      ext ω
      have : (fun s => Z' s ω) = fun u => y + W ω u := funext (hZW ω)
      show (t : ℝ≥0∞) < exitTime (sector θ) (fun u => y + W ω u) ↔ (t : ℝ≥0∞) < exitTime (sector θ) fun s => Z' s ω
      rw [this]
    rw [es, ← key]
    simp only [hZW]
  have hint : Integrable (fun w => harm (π / θ) (y + w t)) (wienerC.restrict S) := by
    by_contra h
    rw [integral_undef h] at e2
    exact (harm_pos hθ hy).ne e2
  have hnn : 0 ≤ᵐ[wienerC.restrict S] fun w => harm (π / θ) (y + w t) := by
    refine (ae_restrict_mem hS).mono fun w hw => (harm_pos hθ ?_).le
    by_contra hc
    exact not_lt.2 (iInf₂_le (f := fun (s : ℝ≥0) (_ : y + w s ∉ sector θ) => (s : ℝ≥0∞)) t hc) hw
  rw [e1, ← ofReal_integral_eq_lintegral_ofReal hint hnn, e2]

/-! ## `n_u(h)` does not depend on `u` -/

/-- `n_u(h)` as an integral of a nonnegative function. -/
def mass (n : Measure (C(ℝ≥0, ℂ) × ℝ≥0)) (p : ℝ) (u : ℝ≥0) : ℝ≥0∞ := ∫⁻ y, ENNReal.ofReal (harm p y) ∂ageMeas n u

/-! ## Finiteness -/

lemma gauss_half {s : ℝ≥0} (hs : s ≤ 1) {b c : ℝ} (hb : 0 ≤ b) (hc : c ^ 2 = 1) :
    gaussianReal 0 s {x | b ≤ c * x} ≤ ENNReal.ofReal (Real.exp (-(b ^ 2 / 2))) := by
  have hi : Integrable (fun x => Real.exp (b * (c * x))) (gaussianReal 0 s) := by
    simp only [← mul_assoc]
    exact integrable_exp_mul_gaussianReal (b * c)
  have h := measure_ge_le_exp_mul_mgf (μ := gaussianReal 0 s) (X := fun x => c * x) b hb hi
  have e : mgf (fun x => c * x) (gaussianReal 0 s) b = Real.exp (s * b ^ 2 / 2) := by
    have e1 : mgf (fun x => c * x) (gaussianReal 0 s) b = mgf id (gaussianReal 0 s) (c * b) :=
      mgf_const_mul (X := id) (μ := gaussianReal 0 s) (t := b) c
    rw [e1, mgf_id_gaussianReal]
    show Real.exp (0 * (c * b) + s * (c * b) ^ 2 / 2) = _
    rw [mul_pow, hc, one_mul, zero_mul, zero_add]
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal (h.trans ?_)
  rw [e, ← Real.exp_add, Real.exp_le_exp]
  have : (s : ℝ) * b ^ 2 ≤ 1 * b ^ 2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (sq_nonneg _)
  nlinarith

lemma gauss_tail {s : ℝ≥0} (hs : s ≤ 1) {a : ℝ} (ha : 0 ≤ a) :
    planarGaussian s {z | a < ‖z‖} ≤ ENNReal.ofReal (4 * Real.exp (-(a ^ 2 / 8))) := by
  set S : Set ℝ := {x | a / 2 ≤ 1 * x} ∪ {x | a / 2 ≤ -1 * x} with hS
  have hSb : gaussianReal 0 s S ≤ ENNReal.ofReal (2 * Real.exp (-(a ^ 2 / 8))) := by
    have e : (a / 2) ^ 2 / 2 = a ^ 2 / 8 := by ring
    have h1 := gauss_half hs (b := a / 2) (c := 1) (by positivity) (by ring)
    have h2 := gauss_half hs (b := a / 2) (c := -1) (by positivity) (by ring)
    rw [e] at h1 h2
    refine (measure_union_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
    rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _), two_mul]
  have hm : MeasurableSet {z : ℂ | a < ‖z‖} := measurableSet_lt measurable_const measurable_norm
  rw [planarGaussian, Measure.map_apply Complex.measurableEquivRealProd.symm.measurable hm]
  have hsub : Complex.measurableEquivRealProd.symm ⁻¹' {z : ℂ | a < ‖z‖} ⊆ S ×ˢ univ ∪ univ ×ˢ S := by
    intro q hq
    have h1 : a < ‖(⟨q.1, q.2⟩ : ℂ)‖ := hq
    have h2 : a < |q.1| + |q.2| := h1.trans_le (Complex.norm_le_abs_re_add_abs_im _)
    have key : ∀ x : ℝ, a / 2 ≤ |x| → x ∈ S := by
      intro x hx
      rcases le_abs.1 hx with c | c
      · exact Or.inl (show a / 2 ≤ 1 * x by rwa [one_mul])
      · exact Or.inr (show a / 2 ≤ -1 * x by rwa [neg_one_mul])
    rcases le_total (a / 2) |q.1| with c | c
    · exact Or.inl ⟨key _ c, mem_univ _⟩
    · exact Or.inr ⟨mem_univ _, key _ (by linarith)⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one, one_mul]
  refine (add_le_add hSb hSb).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

lemma wiener_tail {s : ℝ≥0} (hs : s ≤ 1) {a : ℝ} (ha : 0 ≤ a) :
    wienerC {w | a < ‖w s - w 0‖} ≤ ENNReal.ofReal (4 * Real.exp (-(a ^ 2 / 8))) := by
  obtain ⟨Ω', mΩ', P', 𝓕', Z', W, hZ, h0, hWm, hW, hZW⟩ := MoT.Pf.S02_C8b2.exists_wiener_bm 0
  have hev : Measurable fun w : C(ℝ≥0, ℂ) => w s - w 0 :=
    (ContinuousMap.measurable_eval s).sub (ContinuousMap.measurable_eval 0)
  have hm : MeasurableSet {z : ℂ | a < ‖z‖} := measurableSet_lt measurable_const measurable_norm
  have e : wienerC.map (fun w => w s - w 0) = planarGaussian s := by
    have h1 := hZ.map_sub 0 s zero_le
    rw [tsub_zero] at h1
    have e2 : (fun ω => Z' s ω - Z' 0 ω) = (fun w : C(ℝ≥0, ℂ) => w s - w 0) ∘ W := by
      funext ω
      simp only [hZW, Function.comp_apply, add_sub_add_left_eq_sub]
    rw [← hW, Measure.map_map hev hWm, ← e2, h1]
  have := Measure.map_apply (μ := wienerC) hev hm
  rw [e] at this
  exact (le_of_eq this.symm).trans (gauss_tail hs ha)

/-- The points of the mesh of step `1/N`. -/
def pt (N k : ℕ) : ℝ≥0 := k / N

/-- The paths which pass the level `r/2` for the first time on the mesh at the point `k`. -/
def firstAt (N k : ℕ) (r : ℝ) : Set (C(ℝ≥0, ℂ) × ℝ≥0) :=
  {q | pt N k < q.2 ∧ (∀ j ∈ Finset.Ico 1 k, ‖q.1 (pt N j)‖ ≤ r / 2) ∧ r / 2 < ‖q.1 (pt N k)‖}

/-- The increment from there to time `1` is large. -/
def jumpAt (N k : ℕ) (r : ℝ) : Set (C(ℝ≥0, ℂ) × ℝ≥0) :=
  firstAt N k r ∩ {q | 1 < q.2 ∧ r / 4 < ‖q.1 1 - q.1 (pt N k)‖}

lemma measurableSet_firstAt (N k : ℕ) (r : ℝ) : MeasurableSet (firstAt N k r) := by
  have hn : ∀ j, Measurable fun q : C(ℝ≥0, ℂ) × ℝ≥0 => ‖q.1 (pt N j)‖ := fun j =>
    (MoT.Pf.S02_C8b2.measurable_eval_fst _).norm
  have h2 : MeasurableSet {q : C(ℝ≥0, ℂ) × ℝ≥0 | ∀ j ∈ Finset.Ico 1 k, ‖q.1 (pt N j)‖ ≤ r / 2} := by
    have e : {q : C(ℝ≥0, ℂ) × ℝ≥0 | ∀ j ∈ Finset.Ico 1 k, ‖q.1 (pt N j)‖ ≤ r / 2} =
        ⋂ j ∈ Finset.Ico 1 k, {q | ‖q.1 (pt N j)‖ ≤ r / 2} := by
      ext q
      simp only [mem_iInter, mem_ofPred_eq]
    rw [e]
    exact Finset.measurableSet_biInter _ fun j _ => measurableSet_le (hn j) measurable_const
  exact (measurableSet_lt measurable_const measurable_snd).inter (h2.inter (measurableSet_lt measurable_const (hn k)))

lemma summable_tail {p : ℝ} (hp : 0 ≤ p) :
    Summable fun j : ℕ => (2 : ℝ) ^ (((j : ℝ) + 1) * p) * Real.exp (-(((2 : ℝ) ^ j / 4) ^ 2 / 8)) := by
  set m := ⌈p⌉₊ + 1 with hm
  have hpm : p ≤ (m : ℝ) - 1 := by
    have := Nat.le_ceil p
    rw [hm]
    push_cast
    linarith
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_)
    ((summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left
      ((2 : ℝ) ^ p * (m.factorial * 128 ^ m)))
  set x : ℝ := ((2 : ℝ) ^ j / 4) ^ 2 / 8 with hx
  have x0 : 0 < x := by positivity
  have hx' : x = 4 ^ j / 128 := by
    rw [hx, div_pow, ← pow_mul, mul_comm j, pow_mul]
    norm_num
    ring
  have h1 : Real.exp (-x) ≤ m.factorial / x ^ m := by
    have h := Real.pow_div_factorial_le_exp x x0.le m
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (pow_pos x0 m), one_mul]
    rwa [div_le_iff₀ (by positivity), mul_comm] at h
  have h2 : (2 : ℝ) ^ (((j : ℝ) + 1) * p) ≤ 2 ^ p * (2 ^ (m - 1)) ^ j := by
    rw [add_mul, one_mul, Real.rpow_add two_pos, mul_comm, mul_comm (j : ℝ), Real.rpow_mul_natCast zero_le_two]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ j) (by positivity)
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [hm]
      simp
    rw [this]
    exact hpm
  refine (mul_le_mul h2 h1 (Real.exp_nonneg _) (by positivity)).trans ?_
  have e4 : (4 : ℝ) ^ j = 2 ^ j * 2 ^ j := by
    rw [← mul_pow]
    norm_num
  have em : ((2 : ℝ) ^ j) ^ m = (2 ^ (m - 1)) ^ j * 2 ^ j := by
    rw [← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    have : m - 1 + 1 = m := by omega
    calc j * m = j * (m - 1 + 1) := by rw [this]
      _ = (m - 1) * j + j := by ring
  have hxm : x ^ m = ((2 ^ (m - 1)) ^ j * 2 ^ j) * ((2 ^ (m - 1)) ^ j * 2 ^ j) / 128 ^ m := by
    rw [hx', div_pow, e4, mul_pow, em]
  have a1 : (1 : ℝ) ≤ (2 ^ (m - 1)) ^ j := one_le_pow₀ (one_le_pow₀ one_le_two)
  have a0 : (0 : ℝ) < (2 ^ (m - 1)) ^ j := lt_of_lt_of_le one_pos a1
  have b0 : (0 : ℝ) < 2 ^ j := by positivity
  have b1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ one_le_two
  rw [hxm, div_pow, one_pow]
  generalize ((2 : ℝ) ^ (m - 1)) ^ j = a at a0 a1 ⊢
  generalize (2 : ℝ) ^ j = b at b0 b1 ⊢
  have e : (2 : ℝ) ^ p * a * ((m.factorial : ℝ) / (a * b * (a * b) / 128 ^ m)) =
      (2 ^ p * (m.factorial * 128 ^ m)) * (1 / (a * b * b)) := by
    field_simp
  rw [e]
  refine mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le b0 ?_) (by positivity)
  calc b = 1 * 1 * b := by ring
    _ ≤ a * b * b := mul_le_mul_of_nonneg_right (mul_le_mul a1 b1 zero_le_one a0.le) b0.le

/-- A bound of the integral of `harm` by a sum over dyadic shells. -/
lemma lintegral_harm_le {X : Type*} [MeasurableSpace X] (μ : Measure X) {g : X → ℂ} (hg : Measurable g) {p : ℝ}
    (p0 : 0 ≤ p) : ∫⁻ x, ENNReal.ofReal (harm p (g x)) ∂μ ≤
      μ univ + ∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (((j : ℝ) + 1) * p)) * μ {x | (2 : ℝ) ^ j < ‖g x‖} := by
  set c : ℕ → ℝ≥0∞ := fun j => ENNReal.ofReal ((2 : ℝ) ^ (((j : ℝ) + 1) * p)) with hc
  have hm : ∀ j : ℕ, MeasurableSet {x | (2 : ℝ) ^ j < ‖g x‖} := fun j => measurableSet_lt measurable_const hg.norm
  have hpt : ∀ x, ENNReal.ofReal (harm p (g x)) ≤
      1 + ∑' j : ℕ, ({x | (2 : ℝ) ^ j < ‖g x‖}).indicator (fun _ => c j) x := by
    intro x
    refine (ENNReal.ofReal_le_ofReal (harm_le p (g x))).trans ?_
    by_cases h1 : ‖g x‖ ≤ 1
    · refine le_add_right ?_
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_one (norm_nonneg _) h1 p0)
    have hex : ∃ j : ℕ, ‖g x‖ ≤ 2 ^ (j + 1) := by
      obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt ‖g x‖ (one_lt_two (α := ℝ))
      exact ⟨j, hj.le.trans (pow_le_pow_right₀ one_le_two (Nat.le_succ j))⟩
    classical
    set j := Nat.find hex with hj
    have hup : ‖g x‖ ≤ 2 ^ (j + 1) := Nat.find_spec hex
    have hlo : (2 : ℝ) ^ j < ‖g x‖ := by
      rcases Nat.eq_zero_or_pos j with e | e
      · rw [e, pow_zero]
        exact not_le.1 h1
      · have := Nat.find_min hex (show j - 1 < Nat.find hex by omega)
        rw [show j - 1 + 1 = j by omega] at this
        exact not_le.1 this
    refine le_add_left (le_trans ?_ (ENNReal.le_tsum j))
    rw [indicator_of_mem (show x ∈ {x | (2 : ℝ) ^ j < ‖g x‖} from hlo)]
    refine ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow (norm_nonneg _) hup p0).trans_eq ?_)
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
    push_cast
    rfl
  refine (lintegral_mono hpt).trans (le_of_eq ?_)
  rw [lintegral_add_left measurable_const, lintegral_one,
    lintegral_tsum fun j => (measurable_const.indicator (hm j)).aemeasurable]
  exact congrArg _ (tsum_congr fun j => lintegral_indicator_const (hm j) (c j))

end

end MoT.Pf.S02_C8bf
