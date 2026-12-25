import MoT.Num.N23_squares

/-! # 23.5: the content of the chord has finite energy -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.N23.Piece

/-- The squares of level `L` which cover the box `|re| ≤ N`, `N⁻¹ ≤ im ≤ N`. -/
def boxIndex (N L : ℕ) : Finset (ℤ × ℕ) :=
  Finset.Icc (-((N : ℤ) * 2 ^ L + 2)) ((N : ℤ) * 2 ^ L + 2) ×ˢ Finset.Icc (2 ^ L / (2 * N)) (N * 2 ^ L + 2)

/-- The same with one more square on every side. -/
def bigIndex (N L : ℕ) : Finset (ℤ × ℕ) :=
  Finset.Icc (-((N : ℤ) * 2 ^ L + 3)) ((N : ℤ) * 2 ^ L + 3) ×ˢ
    Finset.Icc (2 ^ L / (2 * N) - 1) (N * 2 ^ L + 3)

def sumSq (N L : ℕ) (ρ : Measure ℂ) : ℝ≥0∞ :=
  ∑ q ∈ bigIndex N L, (ρ (dyadicSquare (L : ℤ) q.1 q.2)) ^ 2

def box (N : ℕ) : Set ℂ := {z | |z.re| ≤ N ∧ (N : ℝ)⁻¹ ≤ z.im ∧ z.im ≤ N}

theorem boxIndex_subset (N L : ℕ) : boxIndex N L ⊆ bigIndex N L := by
  intro q hq
  simp only [boxIndex, bigIndex, Finset.mem_product, Finset.mem_Icc] at hq ⊢
  omega

theorem low_le {N L : ℕ} (hN : 0 < N) (hL : 8 * N ≤ 2 ^ L) : 4 ≤ 2 ^ L / (2 * N) :=
  (Nat.le_div_iff_mul_le (by omega)).2 (by omega)

theorem mem_boxIndex {N L : ℕ} (hN : 0 < N) {z : ℂ} (hz : z ∈ box N) :
    (⌊z.re * 2 ^ L⌋, ⌊z.im * 2 ^ L⌋₊) ∈ boxIndex N L ∧
      z ∈ dyadicSquare (L : ℤ) ⌊z.re * 2 ^ L⌋ ⌊z.im * 2 ^ L⌋₊ := by
  obtain ⟨h1, h2, h3⟩ := hz
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h2' : (0 : ℝ) < 2 ^ L := by positivity
  have him : (0 : ℝ) ≤ z.im * 2 ^ L :=
    mul_nonneg ((inv_nonneg.2 hN'.le).trans h2) h2'.le
  refine ⟨?_, (mem_square _ _ _ _).2 ⟨⟨Int.floor_le _, Int.lt_floor_add_one _⟩,
    Nat.floor_le him, Nat.lt_floor_add_one _⟩⟩
  have hre := abs_le.1 h1
  have a1 : -((N : ℤ) * 2 ^ L) ≤ ⌊z.re * 2 ^ L⌋ := by
    refine Int.le_floor.2 ?_
    push_cast
    nlinarith [hre.1]
  have a2 : ⌊z.re * 2 ^ L⌋ ≤ (N : ℤ) * 2 ^ L := by
    refine Int.floor_le_iff.2 ?_
    push_cast
    nlinarith [hre.2]
  have a3 : ⌊z.im * 2 ^ L⌋₊ ≤ N * 2 ^ L := by
    refine Nat.floor_le_of_le ?_
    push_cast
    exact mul_le_mul_of_nonneg_right h3 h2'.le
  have a4 : 2 ^ L / (2 * N) ≤ ⌊z.im * 2 ^ L⌋₊ := by
    refine Nat.le_floor ?_
    refine Nat.cast_div_le.trans ?_
    push_cast
    rw [div_le_iff₀ (by positivity)]
    have h4 : 1 ≤ z.im * N := by
      have := mul_le_mul_of_nonneg_right h2 hN'.le
      rwa [inv_mul_cancel₀ hN'.ne'] at this
    nlinarith [mul_le_mul_of_nonneg_right h4 h2'.le]
  simp only [boxIndex, Finset.mem_product, Finset.mem_Icc]
  omega

/-- Two points closer than the side of a square lie in the same or in neighbouring squares. -/
theorem measure_near_le {N L : ℕ} (hN : 0 < N) (hL : 8 * N ≤ 2 ^ L) (ρ : Measure ℂ) {z : ℂ} (hz : z ∈ box N) :
    (ρ.restrict (box N)) {w | dist z w < ((2 : ℝ) ^ L)⁻¹} ≤
      ∑ q ∈ boxIndex N L, (dyadicSquare (L : ℤ) q.1 q.2).indicator (fun _ =>
        ∑ e : Fin 3 × Fin 3,
          ρ (dyadicSquare (L : ℤ) (q.1 + (e.1 : ℕ) - 1) (q.2 + (e.2 : ℕ) - 1))) z := by
  obtain ⟨hq, hzq⟩ := mem_boxIndex (L := L) hN hz
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) hq)
  rw [indicator_of_mem hzq]
  set j := ⌊z.re * 2 ^ L⌋ with hj
  set k := ⌊z.im * 2 ^ L⌋₊ with hk
  have hk1 : 4 ≤ k := by
    have := hq
    simp only [boxIndex, Finset.mem_product, Finset.mem_Icc] at this
    exact (low_le hN hL).trans this.2.1
  have hmeas : MeasurableSet {w : ℂ | dist z w < ((2 : ℝ) ^ L)⁻¹} :=
    (isOpen_lt (continuous_const.dist continuous_id) continuous_const).measurableSet
  rw [Measure.restrict_apply hmeas]
  refine le_trans (measure_mono ?_) (measure_iUnion_fintype_le ρ fun e : Fin 3 × Fin 3 =>
    dyadicSquare (L : ℤ) (j + (e.1 : ℕ) - 1) (k + (e.2 : ℕ) - 1))
  rintro w ⟨hw, hwb⟩
  obtain ⟨-, hwq⟩ := mem_boxIndex (L := L) hN hwb
  have h2' : (0 : ℝ) < 2 ^ L := by positivity
  have hd : ‖z - w‖ * 2 ^ L < 1 := by
    have : ‖z - w‖ < ((2 : ℝ) ^ L)⁻¹ := by rw [← dist_eq_norm]; exact hw
    have := mul_lt_mul_of_pos_right this h2'
    rwa [inv_mul_cancel₀ h2'.ne'] at this
  have hre : |z.re * 2 ^ L - w.re * 2 ^ L| < 1 := by
    rw [← sub_mul, abs_mul, abs_of_pos h2', ← Complex.sub_re]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) h2'.le) hd
  have him : |z.im * 2 ^ L - w.im * 2 ^ L| < 1 := by
    rw [← sub_mul, abs_mul, abs_of_pos h2', ← Complex.sub_im]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm _) h2'.le) hd
  have hzz := (mem_square _ _ _ _).1 hzq
  have hww := (mem_square _ _ _ _).1 hwq
  set j' := ⌊w.re * 2 ^ L⌋
  set k' := ⌊w.im * 2 ^ L⌋₊
  have r := abs_lt.1 hre
  have i := abs_lt.1 him
  have c1 : j - 1 ≤ j' := by
    have : (j : ℝ) - 2 < j' := by linarith [hzz.1.1, hww.1.2, r.2]
    have : j - 2 < j' := by exact_mod_cast this
    omega
  have c2 : j' ≤ j + 1 := by
    have : (j' : ℝ) < j + 2 := by linarith [hzz.1.2, hww.1.1, r.1]
    have : j' < j + 2 := by exact_mod_cast this
    omega
  have c3 : k ≤ k' + 1 := by
    have : (k : ℝ) < k' + 2 := by linarith [hzz.2.1, hww.2.2, i.2]
    have : k < k' + 2 := by exact_mod_cast this
    omega
  have c4 : k' ≤ k + 1 := by
    have : (k' : ℝ) < k + 2 := by linarith [hzz.2.2, hww.2.1, i.1]
    have : k' < k + 2 := by exact_mod_cast this
    omega
  refine mem_iUnion.2 ⟨(⟨(j' - j + 1).toNat, by omega⟩, ⟨k' + 1 - k, by omega⟩), ?_⟩
  have e1 : j + (((j' - j + 1).toNat : ℕ) : ℤ) - 1 = j' := by omega
  have e2 : k + (k' + 1 - k) - 1 = k' := by omega
  show w ∈ dyadicSquare (L : ℤ) (j + (((j' - j + 1).toNat : ℕ) : ℤ) - 1) (k + (k' + 1 - k) - 1)
  rw [e1, e2]
  exact hwq

theorem shift_le {N L : ℕ} (hN : 0 < N) (hL : 8 * N ≤ 2 ^ L) (g : ℤ × ℕ → ℝ≥0∞) (e : Fin 3 × Fin 3) :
    ∑ q ∈ boxIndex N L, g (q.1 + (e.1 : ℕ) - 1, q.2 + (e.2 : ℕ) - 1) ≤ ∑ q ∈ bigIndex N L, g q := by
  have hlow := low_le hN hL
  rw [← Finset.sum_image (f := g) (g := fun q : ℤ × ℕ => (q.1 + (e.1 : ℕ) - 1, q.2 + (e.2 : ℕ) - 1))]
  · refine Finset.sum_le_sum_of_subset ?_
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
    simp only [boxIndex, bigIndex, Finset.mem_product, Finset.mem_Icc] at hp ⊢
    have h1 := e.1.isLt
    have h2 := e.2.isLt
    omega
  · intro p hp q hq h
    have h1 : p ∈ boxIndex N L := hp
    have h2 : q ∈ boxIndex N L := hq
    simp only [boxIndex, Finset.mem_product, Finset.mem_Icc] at h1 h2
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (by omega) (by omega)

/-- The pairs of points closer than `2^{-L}` are counted by the squares of the squares of level `L`. -/
theorem lintegral_near_le {N L : ℕ} (hN : 0 < N) (hL : 8 * N ≤ 2 ^ L) (ρ : Measure ℂ) :
    ∫⁻ z in box N, (ρ.restrict (box N)) {w | dist z w < ((2 : ℝ) ^ L)⁻¹} ∂ρ ≤ 18 * sumSq N L ρ := by
  have hbm : MeasurableSet (box N) :=
    ((measurableSet_le Complex.measurable_re.norm measurable_const).inter
      ((measurableSet_le measurable_const Complex.measurable_im).inter
        (measurableSet_le Complex.measurable_im measurable_const)))
  refine (setLIntegral_mono' hbm fun z hz => measure_near_le hN hL ρ hz).trans ?_
  refine (setLIntegral_le_lintegral _ _).trans ?_
  rw [lintegral_finsetSum _ fun q _ => measurable_const.indicator (measurableSet_square _ _ _)]
  simp only [lintegral_indicator_const (measurableSet_square _ _ _), Finset.sum_mul]
  set f : ℤ × ℕ → ℝ≥0∞ := fun q => ρ (dyadicSquare (L : ℤ) q.1 q.2) with hf
  have hab : ∀ a b : ℝ≥0∞, a * b ≤ a ^ 2 + b ^ 2 := by
    intro a b
    rcases le_total a b with h | h
    · exact (mul_le_mul_left h b).trans (by rw [← sq]; exact le_add_self)
    · exact (mul_le_mul_right h a).trans (by rw [← sq]; exact le_self_add)
  have h1 : ∑ q ∈ boxIndex N L, f q ^ 2 ≤ sumSq N L ρ :=
    Finset.sum_le_sum_of_subset (boxIndex_subset N L)
  calc ∑ q ∈ boxIndex N L, ∑ e : Fin 3 × Fin 3, f (q.1 + (e.1 : ℕ) - 1, q.2 + (e.2 : ℕ) - 1) * f q
      ≤ ∑ q ∈ boxIndex N L, ∑ e : Fin 3 × Fin 3,
          (f (q.1 + (e.1 : ℕ) - 1, q.2 + (e.2 : ℕ) - 1) ^ 2 + f q ^ 2) :=
        Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun e _ => hab _ _
    _ = ∑ e : Fin 3 × Fin 3, ∑ q ∈ boxIndex N L,
          (f (q.1 + (e.1 : ℕ) - 1, q.2 + (e.2 : ℕ) - 1) ^ 2 + f q ^ 2) := Finset.sum_comm
    _ ≤ ∑ _e : Fin 3 × Fin 3, (sumSq N L ρ + sumSq N L ρ) := by
        refine Finset.sum_le_sum fun e _ => ?_
        rw [Finset.sum_add_distrib]
        exact add_le_add (shift_le hN hL (fun q => f q ^ 2) e) h1
    _ = 18 * sumSq N L ρ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-- The sum over the levels, weighted as for the energy of order `q`. -/
def energySum (N : ℕ) (q : ℝ) (ρ : Measure ℂ) : ℝ≥0∞ :=
  ∑' i : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (8 * N + i + 1)) ^ q) * sumSq N (8 * N + i) ρ

theorem level_ge (N i : ℕ) : 8 * N ≤ 2 ^ (8 * N + i) :=
  (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _))

/-- A finite weighted sum of squares gives finite energy on the box. -/
theorem energy_box {N : ℕ} (hN : 0 < N) {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (ρ : Measure ℂ)
    (h : energySum N q ρ ≠ ∞) :
    ∫⁻ z in box N, ∫⁻ w in box N, edist z w ^ (-p) ∂ρ ∂ρ < ⊤ := by
  set n0 := 8 * N with hn0
  set c : ℕ → ℝ≥0∞ := fun i => ENNReal.ofReal (((2 : ℝ) ^ (n0 + i + 1)) ^ p) with hc
  have hsum : ∑' i, c i * sumSq N (n0 + i) ρ ≠ ∞ := by
    refine ne_top_of_le_ne_top h (ENNReal.tsum_le_tsum fun i => mul_le_mul_left ?_ _)
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two) hpq)
  have hterm : ∀ i, sumSq N (n0 + i) ρ ≠ ∞ := by
    intro i hi
    have h1 := ne_top_of_le_ne_top hsum (ENNReal.le_tsum i)
    rw [hi, ENNReal.mul_top] at h1
    · exact h1 rfl
    · exact (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (by positivity) _)).ne'
  have hsq : ∀ (i : ℕ) (x : ℤ × ℕ), x ∈ bigIndex N (n0 + i) →
      (ρ (dyadicSquare ((n0 + i : ℕ) : ℤ) x.1 x.2)) ^ 2 ≤ sumSq N (n0 + i) ρ := fun i x hx =>
    Finset.single_le_sum (f := fun x : ℤ × ℕ => (ρ (dyadicSquare ((n0 + i : ℕ) : ℤ) x.1 x.2)) ^ 2)
      (fun _ _ => zero_le) hx
  have hbox : ρ (box N) ≠ ∞ := by
    have hsub : box N ⊆ ⋃ x ∈ boxIndex N (n0 + 0), dyadicSquare ((n0 + 0 : ℕ) : ℤ) x.1 x.2 := by
      intro z hz
      obtain ⟨h1, h2⟩ := mem_boxIndex (L := n0 + 0) hN hz
      exact mem_biUnion h1 h2
    refine ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun x hx => ?_)
      ((measure_mono hsub).trans (measure_biUnion_finset_le _ _))
    intro htop
    have h1 := hsq 0 x (boxIndex_subset _ _ hx)
    rw [htop, ENNReal.top_pow two_ne_zero, top_le_iff] at h1
    exact hterm 0 h1
  have hatom : ∀ z ∈ box N, ρ {z} = 0 := by
    intro z hz
    have h1 : ∀ i, ρ {z} ^ 2 ≤ c i * sumSq N (n0 + i) ρ := by
      intro i
      obtain ⟨hx, hzx⟩ := mem_boxIndex (L := n0 + i) hN hz
      refine (pow_le_pow_left' (measure_mono (singleton_subset_iff.2 hzx)) 2).trans
        ((hsq i _ (boxIndex_subset _ _ hx)).trans (le_mul_of_one_le_left' ?_))
      exact ENNReal.one_le_ofReal.2 (Real.one_le_rpow (one_le_pow₀ one_le_two) hp.le)
    have h2 : ρ {z} ^ 2 ≤ 0 :=
      ge_of_tendsto' (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hsum) h1
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h2 (zero_le))
  set μ := ρ.restrict (box N) with hμ
  have : IsFiniteMeasure μ := ⟨by rw [hμ, Measure.restrict_apply_univ]; exact hbox.lt_top⟩
  set near : ℕ → ℂ → ℝ≥0∞ := fun i z => μ {w | dist z w < ((2 : ℝ) ^ (n0 + i))⁻¹} with hnear
  have hmnear : ∀ i, Measurable (near i) := fun i =>
    measurable_measure_prodMk_left (ν := μ) (s := {x : ℂ × ℂ | dist x.1 x.2 < ((2 : ℝ) ^ (n0 + i))⁻¹})
      (isOpen_lt continuous_dist continuous_const).measurableSet
  have hbm : MeasurableSet (box N) :=
    ((measurableSet_le Complex.measurable_re.norm measurable_const).inter
      ((measurableSet_le measurable_const Complex.measurable_im).inter
        (measurableSet_le Complex.measurable_im measurable_const)))
  set a : ℝ≥0∞ := ENNReal.ofReal (((2 : ℝ) ^ n0) ^ p) with ha
  have hin : ∀ z ∈ box N, ∫⁻ w, edist z w ^ (-p) ∂μ ≤ a * μ univ + ∑' i, c i * near i z := by
    intro z hz
    have h0 : ∀ᵐ w ∂μ, w ≠ z := by
      refine ae_iff.2 ?_
      have : {w : ℂ | ¬w ≠ z} = {z} := by ext; simp
      rw [this, hμ]
      exact le_antisymm ((Measure.restrict_apply_le _ _).trans (hatom z hz).le) (zero_le)
    have hmb : ∀ i : ℕ, MeasurableSet {w : ℂ | dist z w < ((2 : ℝ) ^ (n0 + i))⁻¹} := fun i =>
      (isOpen_lt (continuous_const.dist continuous_id) continuous_const).measurableSet
    have hpt : ∀ᵐ w ∂μ, edist z w ^ (-p) ≤
        a + ∑' i, ({w : ℂ | dist z w < ((2 : ℝ) ^ (n0 + i))⁻¹}.indicator (fun _ => c i)) w := by
      filter_upwards [h0] with w hw
      have hd : 0 < dist z w := dist_pos.2 (Ne.symm hw)
      have key : ∀ M : ℕ, ((2 : ℝ) ^ M)⁻¹ ≤ dist z w →
          edist z w ^ (-p) ≤ ENNReal.ofReal (((2 : ℝ) ^ M) ^ p) := by
        intro M hM
        have h2M : (0 : ℝ) < ((2 : ℝ) ^ M)⁻¹ := by positivity
        rw [edist_dist, ENNReal.ofReal_rpow_of_pos hd]
        refine ENNReal.ofReal_le_ofReal ?_
        refine (Real.rpow_le_rpow_of_nonpos h2M hM (neg_nonpos.2 hp.le)).trans_eq ?_
        rw [Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv]
      by_cases hfar : ((2 : ℝ) ^ n0)⁻¹ ≤ dist z w
      · exact (key _ hfar).trans le_self_add
      have hex : ∃ i : ℕ, ((2 : ℝ) ^ (n0 + i + 1))⁻¹ ≤ dist z w := by
        obtain ⟨i, hi⟩ := exists_pow_lt_of_lt_one hd (show (2 : ℝ)⁻¹ < 1 by norm_num)
        refine ⟨i, le_trans ?_ hi.le⟩
        rw [inv_pow]
        exact inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two (by omega))
      set i := Nat.find hex with hi
      have h1 := Nat.find_spec hex
      have h2 : dist z w < ((2 : ℝ) ^ (n0 + i))⁻¹ := by
        rcases Nat.eq_zero_or_pos i with h0i | h0i
        · rw [h0i, add_zero]; exact not_le.1 hfar
        · have h3 := Nat.find_min hex (show i - 1 < Nat.find hex by omega)
          rw [show n0 + (i - 1) + 1 = n0 + i by omega] at h3
          exact not_le.1 h3
      refine (key _ h1).trans (le_add_left (le_trans ?_ (ENNReal.le_tsum i)))
      rw [indicator_of_mem (show w ∈ {w : ℂ | dist z w < ((2 : ℝ) ^ (n0 + i))⁻¹} from h2)]
    refine (lintegral_mono_ae hpt).trans_eq ?_
    rw [lintegral_add_left measurable_const, lintegral_const,
      lintegral_tsum fun i => (measurable_const.indicator (hmb i)).aemeasurable]
    simp only [lintegral_indicator_const (hmb _), hnear]
  have hout : ∫⁻ z in box N, ∫⁻ w in box N, edist z w ^ (-p) ∂ρ ∂ρ ≤
      a * μ univ * μ univ + ∑' i, c i * (18 * sumSq N (n0 + i) ρ) := by
    rw [← hμ]
    refine (lintegral_mono_ae ((ae_restrict_iff' hbm).2 (ae_of_all _ hin))).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_const,
      lintegral_tsum fun i => ((hmnear i).const_mul _).aemeasurable]
    refine add_le_add le_rfl (ENNReal.tsum_le_tsum fun i => ?_)
    rw [lintegral_const_mul _ (hmnear i)]
    exact mul_le_mul_right (lintegral_near_le hN (level_ge N i) ρ) _
  refine lt_of_le_of_lt hout (ENNReal.add_lt_top.2 ⟨?_, ?_⟩)
  · exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))
      (measure_lt_top _ _)
  · have : ∑' i, c i * (18 * sumSq N (n0 + i) ρ) = 18 * ∑' i, c i * sumSq N (n0 + i) ρ := by
      rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun i => by ring
    rw [this]
    exact ENNReal.mul_lt_top (by norm_num) hsum.lt_top

theorem card_bigIndex {N L : ℕ} : (bigIndex N L).card ≤ (2 * N + 7) * (N + 4) * 4 ^ L := by
  have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have h4 : (4 : ℕ) ^ L = 2 ^ L * 2 ^ L := by rw [← mul_pow]; norm_num
  rw [bigIndex, Finset.card_product, Int.card_Icc, Nat.card_Icc, h4]
  have a : ((N : ℤ) * 2 ^ L + 3 + 1 - -((N : ℤ) * 2 ^ L + 3)).toNat ≤ (2 * N + 7) * 2 ^ L := by
    refine Int.toNat_le.2 ?_
    push_cast
    have : (1 : ℤ) ≤ 2 ^ L := by exact_mod_cast h1
    nlinarith
  have b : N * 2 ^ L + 3 + 1 - (2 ^ L / (2 * N) - 1) ≤ (N + 4) * 2 ^ L := by
    refine (Nat.sub_le _ _).trans ?_
    nlinarith
  refine (Nat.mul_le_mul a b).trans_eq ?_
  ring

/-- **23.5, a.** ("locally finite p-energy"). -/
theorem n23_5_energy (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (m : Curve → Measure ℝ) (hm : IsChordContent γ m) :
    ∀ᵐ A ∂adjLaw (γ ^ 2) 0 0, ∀ p : ℝ, 0 < p → p < dim γ → HasFiniteEnergy ((m A).map (point A)) p := by
  obtain ⟨ρ, C, hρ, hρm, hC⟩ := content_version hm
  set d := dim γ with hd
  have hd1 : 1 < d := by
    have : 0 < γ ^ 2 := pow_pos hγ.1 2
    rw [hd]; unfold dim; linarith
  set q : ℕ → ℝ := fun i => d - d / ((i : ℝ) + 2) with hq
  have hmS : ∀ N L, Measurable fun A => sumSq N L (ρ A) := fun N L =>
    Finset.measurable_fun_sum _ fun x _ =>
      ((Measure.measurable_coe (measurableSet_square _ _ _)).comp hρ).pow_const 2
  have hae : ∀ N i : ℕ, 0 < N → ∀ᵐ A ∂adjLaw (γ ^ 2) 0 0, energySum N (q i) (ρ A) < ∞ := by
    intro N i hN
    have hqd : q i - d < 0 := by
      have : 0 < d / ((i : ℝ) + 2) := div_pos (by linarith) (by positivity)
      simp only [hq]; linarith
    refine ae_lt_top (Measurable.tsum fun l => (hmS _ _).const_mul _) (ne_of_lt ?_)
    unfold energySum
    rw [lintegral_tsum fun l => ((hmS _ _).const_mul _).aemeasurable]
    set M : ℝ := ((4 * N : ℝ)⁻¹) ^ (d - 2) with hM
    set B : ℝ := (((2 * N + 7) * (N + 4) : ℕ) : ℝ) * C * M * (2 : ℝ) ^ (q i) with hB
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have hM0 : 0 ≤ M := Real.rpow_nonneg (by positivity) _
    have hB0 : 0 ≤ B := by positivity
    set r : ℝ := (2 : ℝ) ^ (q i - d) with hr
    have hr0 : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
    have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hqd
    have key : ∀ l : ℕ, ∫⁻ A, ENNReal.ofReal (((2 : ℝ) ^ (8 * N + l + 1)) ^ (q i)) *
        sumSq N (8 * N + l) (ρ A) ∂adjLaw (γ ^ 2) 0 0 ≤ ENNReal.ofReal (B * r ^ (8 * N + l)) := by
      intro l
      set L := 8 * N + l with hL
      have hL8 : 8 * N ≤ 2 ^ L := level_ge N l
      rw [lintegral_const_mul _ (hmS _ _)]
      have hsq : ∫⁻ A, sumSq N L (ρ A) ∂adjLaw (γ ^ 2) 0 0 ≤ (bigIndex N L).card •
          (C * ENNReal.ofReal ((2 : ℝ) ^ (-d * ((L : ℤ) : ℝ))) *
            (ENNReal.ofReal M * ENNReal.ofReal (((2 : ℝ) ^ (-(L : ℤ))) ^ 2))) := by
        unfold sumSq
        rw [lintegral_finsetSum _ (fun x _ => ?_)]
        swap
        · exact ((Measure.measurable_coe (measurableSet_square _ _ _)).comp hρ).pow_const 2
        refine Finset.sum_le_card_nsmul _ _ _ fun x hx => ?_
        have hx' := hx
        simp only [bigIndex, Finset.mem_product, Finset.mem_Icc] at hx'
        have hlow := low_le hN hL8
        refine moment_le hγ hC _ _ _ (by omega) (by positivity) fun z hz => ?_
        have h1 := ((mem_square _ _ _ _).1 hz).2.1
        have h2 : (2 ^ L : ℝ) ≤ 4 * N * x.2 := by
          have h3 : 2 ^ L < 2 * N * (2 ^ L / (2 * N) + 1) := Nat.lt_mul_div_succ _ (by omega)
          have h4 : 2 ^ L ≤ 4 * N * x.2 := by
            have h5 : 2 ^ L / (2 * N) + 1 ≤ 2 * x.2 := by omega
            have h6 := Nat.mul_le_mul_left (2 * N) h5
            have h7 : 2 * N * (2 * x.2) = 4 * N * x.2 := by ring
            omega
          exact_mod_cast h4
        have h2L : (0 : ℝ) < 2 ^ L := by positivity
        rw [inv_le_iff_one_le_mul₀ (by positivity)]
        have h8 : (2 ^ L : ℝ) ≤ 2 ^ L * (z.im * (4 * N)) := by
          calc (2 ^ L : ℝ) ≤ 4 * N * x.2 := h2
            _ ≤ 4 * N * (z.im * 2 ^ L) := mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = 2 ^ L * (z.im * (4 * N)) := by ring
        exact le_of_mul_le_mul_left (by rwa [mul_one]) h2L
      refine (mul_le_mul_right hsq _).trans ?_
      have hcard := card_bigIndex (N := N) (L := L)
      have e1 : (2 : ℝ) ^ (-d * ((L : ℤ) : ℝ)) = ((2 : ℝ) ^ (-d)) ^ L := by
        rw [Int.cast_natCast, Real.rpow_mul_natCast (by norm_num)]
      have e2 : ((2 : ℝ) ^ (-(L : ℤ))) ^ 2 = ((4 : ℝ) ^ L)⁻¹ := by
        rw [zpow_neg, zpow_natCast, inv_pow, ← pow_mul, mul_comm, pow_mul]
        norm_num
      have e3 : ((2 : ℝ) ^ (L + 1)) ^ (q i) = ((2 : ℝ) ^ (q i)) ^ L * (2 : ℝ) ^ (q i) := by
        rw [← Real.rpow_natCast_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
          Real.rpow_natCast, pow_succ]
      have e4 : r = (2 : ℝ) ^ (q i) * (2 : ℝ) ^ (-d) := by
        rw [hr, ← Real.rpow_add (by norm_num), sub_eq_add_neg]
      rw [e1, e2, e3, nsmul_eq_mul]
      refine (mul_le_mul_right (mul_le_mul_left (Nat.cast_le.2 hcard) _) _).trans_eq ?_
      have h2d : (0 : ℝ) ≤ (2 : ℝ) ^ (-d) := Real.rpow_nonneg (by norm_num) _
      have h2q : (0 : ℝ) ≤ (2 : ℝ) ^ (q i) := Real.rpow_nonneg (by norm_num) _
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul C.coe_nonneg, ← ENNReal.ofReal_mul hM0, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [e4, hB, mul_pow]
      push_cast
      field_simp
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum key) ?_
    have hs : Summable fun l : ℕ => B * r ^ (8 * N + l) := by
      simp only [pow_add, ← mul_assoc]
      exact (summable_geometric_of_lt_one hr0 hr1).mul_left _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun l => mul_nonneg hB0 (pow_nonneg hr0 _)) hs]
    exact ENNReal.ofReal_lt_top
  have hall : ∀ᵐ A ∂adjLaw (γ ^ 2) 0 0, ∀ N i : ℕ, 0 < N → energySum N (q i) (ρ A) < ∞ := by
    refine ae_all_iff.2 fun N => ae_all_iff.2 fun i => ?_
    by_cases hN : 0 < N
    · filter_upwards [hae N i hN] with A hA using fun _ => hA
    · exact ae_of_all _ fun _ h => absurd h hN
  filter_upwards [hall, hρm] with A hA hAρ
  intro p hp hpd K hK hKc
  rw [← hAρ]
  obtain ⟨i, hi⟩ : ∃ i : ℕ, p ≤ q i := by
    obtain ⟨i, hi⟩ := exists_nat_gt (d / (d - p))
    refine ⟨i, ?_⟩
    have h1 : 0 < d - p := by linarith
    have h2 : d / ((i : ℝ) + 2) ≤ d - p := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ h1] at hi
      nlinarith
    simp only [hq]; linarith
  obtain ⟨N, hN, hKN⟩ : ∃ N : ℕ, 0 < N ∧ K ⊆ box N := by
    rcases K.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, h ▸ empty_subset _⟩
    obtain ⟨z0, hz0, hmin⟩ := hKc.exists_isMinOn h Complex.continuous_im.continuousOn
    obtain ⟨R, hR⟩ := hKc.isBounded.exists_norm_le
    have h0 : 0 < z0.im := hK hz0
    obtain ⟨N, hN⟩ := exists_nat_gt (max R z0.im⁻¹)
    have hNR : R < N := (le_max_left _ _).trans_lt hN
    have hNi : z0.im⁻¹ < N := (le_max_right _ _).trans_lt hN
    have hN0 : (0 : ℝ) < N := (inv_pos.2 h0).trans hNi
    refine ⟨N, by exact_mod_cast hN0, fun z hz => ⟨?_, ?_, ?_⟩⟩
    · exact (Complex.abs_re_le_norm z).trans ((hR z hz).trans hNR.le)
    · exact (inv_le_of_inv_le₀ h0 hNi.le).trans (hmin hz)
    · exact (le_abs_self _).trans ((Complex.abs_im_le_norm z).trans ((hR z hz).trans hNR.le))
  refine lt_of_le_of_lt ?_ (energy_box hN hp hi (ρ A) (hA N i hN).ne)
  refine (lintegral_mono_set hKN).trans (lintegral_mono fun z => lintegral_mono_set hKN)

end MoT.N23.Piece
