import MoT.Num.N23_RootDef

/-! # 23.5: a random measure with scale invariant interval laws is a multiple of Lebesgue measure -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.N23.Piece

/-- **23.5, c.** -/
theorem n23_ratio {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] (ρ : α → Measure ℝ)
    (hρ : Measurable ρ) (hfin : ∀ᵐ x ∂μ, ∀ b : ℝ, ρ x (Ioc 0 b) ≠ ∞)
    (hlaw : ∀ a b : ℝ, 0 ≤ a → a < b →
      μ.map (fun x => ρ x (Ioc a b) / ENNReal.ofReal (b - a)) = μ.map (fun x => ρ x (Ioc 0 1))) :
    ∀ᵐ x ∂μ, ∃ C : ℝ≥0∞, (ρ x).restrict (Ioi 0) = C • (volume : Measure ℝ).restrict (Ioi 0) := by
  have hF : ∀ a b : ℝ, Measurable fun x => ρ x (Ioc a b) / ENNReal.ofReal (b - a) := fun a b =>
    ((Measure.measurable_coe measurableSet_Ioc).comp hρ).div_const _
  set φ : ℝ≥0∞ → ℝ := fun y => Real.exp (-y.toReal) with hφ
  have hφm : Measurable φ := Real.measurable_exp.comp ENNReal.measurable_toReal.neg
  set g : ℝ → ℝ → α → ℝ := fun a b x => φ (ρ x (Ioc a b) / ENNReal.ofReal (b - a)) with hg
  have hgi : ∀ a b : ℝ, Integrable (g a b) μ := by
    intro a b
    refine Integrable.of_bound (hφm.comp (hF a b)).aestronglyMeasurable 1 (ae_of_all _ fun x => ?_)
    rw [hg, hφ]
    dsimp only
    rw [Real.norm_eq_abs, Real.abs_exp]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 ENNReal.toReal_nonneg)
  have hgv : ∀ a b : ℝ, 0 ≤ a → a < b → ∫ x, g a b x ∂μ = ∫ x, φ (ρ x (Ioc 0 1)) ∂μ := by
    intro a b ha hab
    have h01 : Measurable fun x => ρ x (Ioc 0 1) := (Measure.measurable_coe measurableSet_Ioc).comp hρ
    rw [← integral_map h01.aemeasurable hφm.aestronglyMeasurable, ← hlaw a b ha hab,
      integral_map (hF a b).aemeasurable hφm.aestronglyMeasurable]
  -- two neighbouring intervals of the same length have the same mass
  have hpair : ∀ a h : ℝ, 0 ≤ a → 0 < h → ∀ᵐ x ∂μ, ρ x (Ioc a (a + h)) = ρ x (Ioc (a + h) (a + h + h)) := by
    intro a h ha hh
    set X : α → ℝ := fun x => (ρ x (Ioc a (a + h)) / ENNReal.ofReal (a + h - a)).toReal with hX
    set Y : α → ℝ := fun x => (ρ x (Ioc (a + h) (a + h + h)) / ENNReal.ofReal (a + h + h - (a + h))).toReal
      with hY
    have e1 : ENNReal.ofReal (a + h - a) = ENNReal.ofReal h := by rw [add_sub_cancel_left]
    have e2 : ENNReal.ofReal (a + h + h - (a + h)) = ENNReal.ofReal h := by rw [add_sub_cancel_left]
    have hh0 : ENNReal.ofReal h ≠ 0 := (ENNReal.ofReal_pos.2 hh).ne'
    have hfinI : ∀ᵐ x ∂μ, ∀ u v : ℝ, 0 ≤ u → ρ x (Ioc u v) ≠ ∞ := by
      filter_upwards [hfin] with x hx u v hu
      exact ne_top_of_le_ne_top (hx v) (measure_mono (Ioc_subset_Ioc_left hu))
    have hmid : ∀ᵐ x ∂μ, g a (a + h + h) x = Real.exp (-((X x + Y x) / 2)) := by
      filter_upwards [hfinI] with x hx
      have hu : ρ x (Ioc a (a + h + h)) = ρ x (Ioc a (a + h)) + ρ x (Ioc (a + h) (a + h + h)) := by
        rw [← Ioc_union_Ioc_eq_Ioc (show a ≤ a + h by linarith) (show a + h ≤ a + h + h by linarith),
          measure_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc]
      simp only [hg, hφ, hX, hY, e1, e2, hu]
      congr 2
      rw [show a + h + h - a = 2 * h by ring, ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.toReal_div,
        ENNReal.toReal_add (hx _ _ ha) (hx _ _ (by linarith)), ENNReal.toReal_ofReal (by linarith),
        ENNReal.toReal_ofReal hh.le]
      field_simp
    have hsq : ∀ᵐ x ∂μ, (g a (a + h) x + g (a + h) (a + h + h) x) / 2 - g a (a + h + h) x =
        (Real.exp (-(X x / 2)) - Real.exp (-(Y x / 2))) ^ 2 / 2 := by
      filter_upwards [hmid] with x hx
      have h1 : g a (a + h) x = Real.exp (-(X x / 2)) ^ 2 := by
        rw [sq, ← Real.exp_add]; simp only [hg, hφ, hX]; congr 1; ring
      have h2 : g (a + h) (a + h + h) x = Real.exp (-(Y x / 2)) ^ 2 := by
        rw [sq, ← Real.exp_add]; simp only [hg, hφ, hY]; congr 1; ring
      have h3 : Real.exp (-((X x + Y x) / 2)) = Real.exp (-(X x / 2)) * Real.exp (-(Y x / 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h1, h2, hx, h3]; ring
    set D : α → ℝ := fun x => (g a (a + h) x + g (a + h) (a + h + h) x) / 2 - g a (a + h + h) x with hD
    have hDi : Integrable D μ := (((hgi _ _).add (hgi _ _)).div_const 2).sub (hgi _ _)
    have hD0 : ∫ x, D x ∂μ = 0 := by
      rw [hD, integral_sub (show Integrable (fun x => (g a (a + h) x + g (a + h) (a + h + h) x) / 2) μ from
        ((hgi _ _).add (hgi _ _)).div_const 2) (hgi _ _), integral_div,
        integral_add (hgi _ _) (hgi _ _), hgv _ _ ha (by linarith), hgv _ _ (by linarith) (by linarith),
        hgv _ _ ha (by linarith)]
      ring
    have hDn : 0 ≤ᵐ[μ] D := by
      filter_upwards [hsq] with x hx
      show 0 ≤ D x
      rw [hD]; dsimp only; rw [hx]; positivity
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hDn hDi).1 hD0, hsq, hfinI] with x hx hx2 hx3
    have h0 : (Real.exp (-(X x / 2)) - Real.exp (-(Y x / 2))) ^ 2 / 2 = 0 := by
      rw [← hx2]; exact hx
    have h1 : Real.exp (-(X x / 2)) = Real.exp (-(Y x / 2)) := by
      have : (Real.exp (-(X x / 2)) - Real.exp (-(Y x / 2))) ^ 2 = 0 := by linarith
      exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
    have h2 : X x = Y x := by
      have := Real.exp_injective h1
      linarith
    simp only [hX, hY, e1, e2] at h2
    have h3 := (ENNReal.toReal_eq_toReal_iff' (ENNReal.div_ne_top (hx3 _ _ ha) hh0)
      (ENNReal.div_ne_top (hx3 _ _ (by linarith)) hh0)).1 h2
    have := congrArg (· * ENNReal.ofReal h) h3
    simpa only [ENNReal.div_mul_cancel hh0 ENNReal.ofReal_ne_top] using this
  have hall : ∀ᵐ x ∂μ, ∀ n k : ℕ, ρ x (Ioc ((k : ℝ) / 2 ^ n) ((k + 1 : ℕ) / 2 ^ n)) =
      ρ x (Ioc (((k + 1 : ℕ) : ℝ) / 2 ^ n) ((k + 2 : ℕ) / 2 ^ n)) := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun k => ?_
    have h2 : (0 : ℝ) < 2 ^ n := by positivity
    have e1 : (k : ℝ) / 2 ^ n + 1 / 2 ^ n = ((k + 1 : ℕ) : ℝ) / 2 ^ n := by push_cast; ring
    have e2 : ((k + 1 : ℕ) : ℝ) / 2 ^ n + 1 / 2 ^ n = ((k + 2 : ℕ) : ℝ) / 2 ^ n := by push_cast; ring
    have := hpair ((k : ℝ) / 2 ^ n) (1 / 2 ^ n) (by positivity) (by positivity)
    rwa [e1, e2] at this
  filter_upwards [hall, hfin] with x hx hxf
  set G : ℝ → ℝ := fun b => (ρ x (Ioc 0 b)).toReal with hG
  have hmono : Monotone G := fun a b hab =>
    ENNReal.toReal_mono (hxf b) (measure_mono (Ioc_subset_Ioc_right hab))
  have hfinI : ∀ u v : ℝ, 0 ≤ u → ρ x (Ioc u v) ≠ ∞ := fun u v hu =>
    ne_top_of_le_ne_top (hxf v) (measure_mono (Ioc_subset_Ioc_left hu))
  have hsplit : ∀ a b : ℝ, 0 ≤ a → a ≤ b → ρ x (Ioc 0 b) = ρ x (Ioc 0 a) + ρ x (Ioc a b) := by
    intro a b ha hab
    rw [← Ioc_union_Ioc_eq_Ioc ha hab, measure_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc]
  -- every dyadic interval of one level has the same mass
  set I : ℕ → ℕ → ℝ≥0∞ := fun n k => ρ x (Ioc ((k : ℝ) / 2 ^ n) ((k + 1 : ℕ) / 2 ^ n)) with hI
  have hsame : ∀ n k, I n k = I n 0 := by
    intro n k
    induction k with
    | zero => rfl
    | succ k ih => exact (hx n k).symm.trans ih
  have hdy : ∀ n k : ℕ, G ((k : ℝ) / 2 ^ n) = k * (I n 0).toReal := by
    intro n k
    induction k with
    | zero => simp [hG]
    | succ k ih =>
      have h2 : (0 : ℝ) < 2 ^ n := by positivity
      have h1 := hsplit ((k : ℝ) / 2 ^ n) (((k + 1 : ℕ) : ℝ) / 2 ^ n) (by positivity)
        (by gcongr; exact_mod_cast Nat.le_succ k)
      have h3 : G (((k + 1 : ℕ) : ℝ) / 2 ^ n) = G ((k : ℝ) / 2 ^ n) + (I n k).toReal := by
        simp only [hG, hI]
        rw [h1, ENNReal.toReal_add (hxf _) (hfinI _ _ (by positivity))]
      rw [h3, ih, hsame n k]
      push_cast
      ring
  set c : ℝ := G 1 with hc
  have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
  have hunit : ∀ n : ℕ, (I n 0).toReal = c / 2 ^ n := by
    intro n
    have h := hdy n (2 ^ n)
    have h2 : (0 : ℝ) < 2 ^ n := by positivity
    rw [Nat.cast_pow, Nat.cast_ofNat, div_self h2.ne'] at h
    rw [hc, h]
    field_simp
  have hGl : ∀ b : ℝ, 0 ≤ b → G b = c * b := by
    intro b hb
    have key : ∀ n : ℕ, |G b - c * b| ≤ c * (1 / 2) ^ n := by
      intro n
      have h2 : (0 : ℝ) < 2 ^ n := by positivity
      set k := ⌊b * 2 ^ n⌋₊ with hk
      have k1 : (k : ℝ) / 2 ^ n ≤ b := by
        rw [div_le_iff₀ h2]; exact Nat.floor_le (mul_nonneg hb h2.le)
      have k2 : b ≤ ((k + 1 : ℕ) : ℝ) / 2 ^ n := by
        rw [le_div_iff₀ h2]; push_cast; exact (Nat.lt_floor_add_one _).le
      have l1 := hmono k1
      have l2 := hmono k2
      rw [hdy, hunit] at l1 l2
      have m1 : c * ((k : ℝ) / 2 ^ n) ≤ c * b := mul_le_mul_of_nonneg_left k1 hc0
      have m2 : c * b ≤ c * (((k + 1 : ℕ) : ℝ) / 2 ^ n) := mul_le_mul_of_nonneg_left k2 hc0
      have a1 : (k : ℝ) * (c / 2 ^ n) = c * ((k : ℝ) / 2 ^ n) := by ring
      have a2 : ((k + 1 : ℕ) : ℝ) * (c / 2 ^ n) = c * (((k + 1 : ℕ) : ℝ) / 2 ^ n) := by ring
      have a3 : c * (((k + 1 : ℕ) : ℝ) / 2 ^ n) = c * ((k : ℝ) / 2 ^ n) + c * (1 / 2) ^ n := by
        rw [div_pow, one_pow]; push_cast; ring
      rw [a1] at l1
      rw [a2] at l2
      rw [abs_le]
      constructor <;> linarith
    have h0 : Tendsto (fun n : ℕ => c * (1 / 2 : ℝ) ^ n) atTop (𝓝 (c * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul c
    rw [mul_zero] at h0
    have := abs_nonpos_iff.1 (ge_of_tendsto' h0 key)
    linarith
  refine ⟨ρ x (Ioc 0 1), ?_⟩
  have hc1 : ρ x (Ioc 0 1) = ENNReal.ofReal c := (ENNReal.ofReal_toReal (hxf 1)).symm
  have : IsLocallyFiniteMeasure ((ρ x).restrict (Ioi 0)) := by
    refine ⟨fun a => ⟨Iio (a + 1), Iio_mem_nhds (lt_add_one a), ?_⟩⟩
    rw [Measure.restrict_apply measurableSet_Iio]
    refine (measure_mono fun y hy => ?_).trans_lt (hxf (a + 1)).lt_top
    exact ⟨hy.2, hy.1.le⟩
  refine Measure.ext_of_Ioc _ _ fun a b _ => ?_
  have hi : Ioc a b ∩ Ioi 0 = Ioc (max a 0) b := by
    ext y
    simp only [mem_inter_iff, mem_Ioc, mem_Ioi, max_lt_iff]
    tauto
  rw [Measure.smul_apply, Measure.restrict_apply measurableSet_Ioc, Measure.restrict_apply measurableSet_Ioc,
    hi, Real.volume_Ioc, hc1, smul_eq_mul]
  have ha0 : 0 ≤ max a 0 := le_max_right _ _
  rcases lt_or_ge (max a 0) b with h | h
  swap
  · rw [Ioc_eq_empty (not_lt.2 h), ENNReal.ofReal_of_nonpos (sub_nonpos.2 h), measure_empty, mul_zero]
  have h1 := congrArg ENNReal.toReal (hsplit (max a 0) b ha0 h.le)
  rw [ENNReal.toReal_add (hxf _) (hfinI _ _ ha0)] at h1
  change G b = G (max a 0) + _ at h1
  rw [hGl b (ha0.trans h.le), hGl _ ha0] at h1
  rw [← ENNReal.ofReal_mul hc0, ← ENNReal.ofReal_toReal (hfinI (max a 0) b ha0)]
  congr 1
  linear_combination -h1

end MoT.N23.Piece
