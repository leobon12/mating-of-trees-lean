import MoT.Num.N24_7Def
import IGBlueprint.Lib.N5_2
import IGBlueprint.Lib.N11_3FinStp

/-!
# 24.7: the pieces of a rational wedge are rational crosscuts
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint

namespace MoT.Num.N24_7

/-- The wedge with rational centre `c`, direction `e` and size `ρ`. -/
def Ln (c e : ℂ) (ρ τ : ℝ) : ℂ := c + e * ⟨τ, ρ - |τ|⟩

/-- An affine leg. -/
def leg (A D : ℂ) (τ : ℝ) : ℂ := A + τ • D

theorem leg_eq (A D : ℂ) : leg A D = AffineMap.lineMap (k := ℝ) A (A + D) := by
  funext τ; rw [AffineMap.lineMap_apply]; simp [leg, add_comm]

theorem leg_Icc (A D : ℂ) {a b : ℝ} (h : a ≤ b) : leg A D '' Icc a b = segment ℝ (leg A D a) (leg A D b) := by
  rw [leg_eq, ← segment_eq_Icc h, image_segment]

theorem leg_Ioo (A D : ℂ) {a b : ℝ} (h : a < b) : leg A D '' Ioo a b = openSegment ℝ (leg A D a) (leg A D b) := by
  rw [leg_eq, ← openSegment_eq_Ioo h, image_openSegment]

theorem rat_add {p q : ℂ} (hp : RatPoint p) (hq : RatPoint q) : RatPoint (p + q) := by
  obtain ⟨a, b, rfl⟩ := hp; obtain ⟨c, d, rfl⟩ := hq
  exact ⟨a + c, b + d, by apply Complex.ext <;> simp⟩

theorem rat_mul {p q : ℂ} (hp : RatPoint p) (hq : RatPoint q) : RatPoint (p * q) := by
  obtain ⟨a, b, rfl⟩ := hp; obtain ⟨c, d, rfl⟩ := hq
  exact ⟨a * c - b * d, a * d + b * c, by apply Complex.ext <;> simp⟩

variable {c e : ℂ}

/-- The right leg, continued. -/
def rt (c e : ℂ) (ρ : ℝ) : ℝ → ℂ := leg (c + e * ⟨0, ρ⟩) (e * ⟨1, -1⟩)
/-- The left leg, continued. -/
def lt (c e : ℂ) (ρ : ℝ) : ℝ → ℂ := leg (c + e * ⟨0, ρ⟩) (e * ⟨1, 1⟩)

theorem rt_eq (ρ τ : ℝ) : rt c e ρ τ = c + e * ⟨τ, ρ - τ⟩ := by
  rw [rt, leg, add_assoc, ← mul_smul_comm, ← mul_add]; congr 2; apply Complex.ext <;> simp; ring
theorem lt_eq (ρ τ : ℝ) : lt c e ρ τ = c + e * ⟨τ, ρ + τ⟩ := by
  rw [lt, leg, add_assoc, ← mul_smul_comm, ← mul_add]; congr 2; apply Complex.ext <;> simp

theorem Ln_rt {ρ τ : ℝ} (h : 0 ≤ τ) : Ln c e ρ τ = rt c e ρ τ := by rw [rt_eq, Ln, abs_of_nonneg h]
theorem Ln_lt {ρ τ : ℝ} (h : τ ≤ 0) : Ln c e ρ τ = lt c e ρ τ := by rw [lt_eq, Ln, abs_of_nonpos h, sub_neg_eq_add]

theorem rat_rt (hc : RatPoint c) (he : RatPoint e) (ρ q : ℚ) : RatPoint (rt c e ρ q) := by
  rw [rt_eq]; exact rat_add hc (rat_mul he ⟨q, ρ - q, by apply Complex.ext <;> simp⟩)
theorem rat_lt (hc : RatPoint c) (he : RatPoint e) (ρ q : ℚ) : RatPoint (lt c e ρ q) := by
  rw [lt_eq]; exact rat_add hc (rat_mul he ⟨q, ρ + q, by apply Complex.ext <;> simp⟩)

theorem Ln_cont (ρ : ℝ) : Continuous (Ln c e ρ) := by
  have : Ln c e ρ = fun τ : ℝ => c + e * ((τ : ℂ) + ((ρ - |τ| : ℝ) : ℂ) * Complex.I) := by
    funext τ; rw [Ln]; congr 2; apply Complex.ext <;> simp
  rw [this]
  have h : Continuous fun τ : ℝ => ((ρ - |τ| : ℝ) : ℂ) := Complex.continuous_ofReal.comp (by fun_prop)
  exact continuous_const.add (continuous_const.mul (Complex.continuous_ofReal.add (h.mul continuous_const)))

theorem Ln_inj (he : e ≠ 0) (ρ : ℝ) : Function.Injective (Ln c e ρ) := fun _ _ h =>
  congrArg Complex.re (mul_left_cancel₀ he (add_left_cancel h))

theorem simple_piece (he : e ≠ 0) (ρ : ℝ) {t r : ℝ} (h : t < r) : ∃ k : Curve, k.Simple ∧ k.trace = pt '' (Ln c e ρ '' Icc t r) := by
  let m : ℝ → ℝ := fun s => (r - t) * s + t
  have hm : Continuous m := by fun_prop
  have hc : ContinuousOn (fun s => pt (Ln c e ρ (m s))) unitInterval := (OnePoint.continuous_coe.comp ((Ln_cont ρ).comp hm)).continuousOn
  refine ⟨Curve.ofFun fun s => pt (Ln c e ρ (m s)), Lib.N11_3Fin.simple_ofFun hc fun a _ b _ hab => ?_, ?_⟩
  · have := Ln_inj he ρ (OnePoint.coe_injective hab)
    exact mul_left_cancel₀ (sub_pos.2 h).ne' (add_right_cancel this)
  · rw [Lib.N5_2.trace_ofFun hc]
    have e1 : m '' unitInterval = Icc t r := by
      show (fun s => (r - t) * s + t) '' Icc 0 1 = _
      rw [image_affine_Icc' (sub_pos.2 h)]; simp
    rw [← e1, image_image, image_image]

/-- **A piece of the wedge which ends on the right leg is a rational crosscut.** -/
theorem crosscut (hc : RatPoint c) (he : RatPoint e) (e0 : e ≠ 0) (ρ : ℚ) {t r : ℝ} (h : t < r) (hr : 0 < r) :
    RatCrosscut (Ln c e ρ '' Icc t r) (Ln c e ρ t) (Ln c e ρ r) := by
  have key : ∀ (M : ℂ), RatPoint M → (∃ r', RatPoint r' ∧ Ln c e ρ t ∈ openSegment ℝ M r') → (∃ r', RatPoint r' ∧ Ln c e ρ r ∈ openSegment ℝ M r') →
      Ln c e ρ '' Icc t r = segment ℝ (Ln c e ρ t) M ∪ segment ℝ M (Ln c e ρ r) → RatCrosscut (Ln c e ρ '' Icc t r) (Ln c e ρ t) (Ln c e ρ r) := by
    intro M hM h1 h2 h3
    refine ⟨2, fun i => if i = 0 then Ln c e ρ t else if i = 1 then M else Ln c e ρ r, le_rfl, rfl, rfl, fun i hi => ?_, h1, h2, ?_, simple_piece e0 ρ h⟩
    · obtain rfl : i = 1 := by have := hi.1; have := hi.2; omega
      exact hM
    · rw [h3]
      ext z
      simp only [mem_union, mem_iUnion, mem_Iio, exists_prop]
      constructor
      · rintro (k | k)
        · exact ⟨0, by norm_num, k⟩
        · exact ⟨1, by norm_num, k⟩
      · rintro ⟨i, hi, k⟩
        obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        · exact Or.inl k
        · exact Or.inr k
  obtain ⟨q', hq'⟩ := exists_rat_gt r
  obtain ⟨q, hq⟩ := exists_rat_lt t
  rcases le_or_gt 0 t with ht | ht
  · obtain ⟨m, hm1, hm2⟩ := exists_rat_btwn h
    refine key (rt c e ρ m) (rat_rt hc he ρ m) ⟨_, rat_rt hc he ρ q, ?_⟩ ⟨_, rat_rt hc he ρ q', ?_⟩ ?_
    · rw [Ln_rt ht, openSegment_symm, rt, ← leg_Ioo _ _ (hq.trans hm1)]
      exact mem_image_of_mem _ ⟨hq, hm1⟩
    · rw [Ln_rt hr.le, rt, ← leg_Ioo _ _ (hm2.trans hq')]
      exact mem_image_of_mem _ ⟨hm2, hq'⟩
    · rw [image_congr (fun τ hτ => Ln_rt (ht.trans hτ.1) : ∀ τ ∈ Icc t r, Ln c e ρ τ = rt c e ρ τ), Ln_rt ht, Ln_rt hr.le, rt, ← leg_Icc _ _ hm1.le, ← leg_Icc _ _ hm2.le,
        ← image_union, Icc_union_Icc_eq_Icc hm1.le hm2.le]
  · have e1 : rt c e ρ 0 = lt c e ρ 0 := by rw [rt_eq, lt_eq]; simp
    refine key (rt c e ρ (0 : ℝ)) (by simpa using rat_rt hc he ρ 0) ⟨_, rat_lt hc he ρ q, ?_⟩ ⟨_, rat_rt hc he ρ q', ?_⟩ ?_
    · rw [e1, Ln_lt ht.le, openSegment_symm, lt, ← leg_Ioo _ _ (hq.trans ht)]
      exact mem_image_of_mem _ ⟨hq, ht⟩
    · rw [Ln_rt hr.le, rt, ← leg_Ioo _ _ (hr.trans hq')]
      exact mem_image_of_mem _ ⟨hr, hq'⟩
    · rw [← Icc_union_Icc_eq_Icc ht.le hr.le, image_union, image_congr (fun τ hτ => Ln_lt hτ.2 : ∀ τ ∈ Icc t 0, Ln c e ρ τ = lt c e ρ τ),
        image_congr (fun τ hτ => Ln_rt hτ.1 : ∀ τ ∈ Icc 0 r, Ln c e ρ τ = rt c e ρ τ), Ln_lt ht.le, Ln_rt hr.le, lt, leg_Icc _ _ ht.le, ← lt, ← e1, rt, leg_Icc _ _ hr.le]

theorem dense_rat (z : ℂ) {ε : ℝ} (hε : 0 < ε) : ∃ q, RatPoint q ∧ ‖q - z‖ < ε := by
  obtain ⟨a, ha⟩ := exists_rat_near z.re (half_pos hε)
  obtain ⟨b, hb⟩ := exists_rat_near z.im (half_pos hε)
  refine ⟨⟨a, b⟩, ⟨a, b, rfl⟩, (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_⟩
  simp only [Complex.sub_re, Complex.sub_im]
  rw [abs_sub_comm] at ha hb
  linarith

end MoT.Num.N24_7
