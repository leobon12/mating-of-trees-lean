import MoT.S24N13A
import MoT.S24N13B
import MoT.S04L6C

/-!
# 24.N13, part D: one band, for one sample

`TT e n` is the part of the band on the bank of the tag which is off the unit half-disk about the tag, `SS e n` the same band on the other bank.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal

namespace MoT.S24N13

open MoT.Anc MoT.S03F3 MoT.Sk24t
open S04L6 (wS le_wS side bnd side_sub measurableSet_side log_bnd)

variable {γ : ℝ}

def TT (e : Bool) (n : ℕ) : Set ℝ := (Ioi 0 \ nearTag) ∩ side .right (pos e n)
def SS (e : Bool) (n : ℕ) : Set ℝ := side .left (pos e n)

theorem mT (e : Bool) (n : ℕ) : MeasurableSet (TT e n) := (measurableSet_Ioi.diff measurableSet_Ioo).inter (measurableSet_side _ _)
theorem mS (e : Bool) (n : ℕ) : MeasurableSet (SS e n) := measurableSet_side _ _

theorem far {x : ℝ} (h : x ∉ nearTag) : 1 ≤ |x - Real.exp 1| := by
  by_contra h1
  have h2 := abs_lt.1 (not_le.1 h1)
  exact h ⟨by linarith [h2.1], by linarith [h2.2]⟩

theorem T_sub : Ioi 0 \ nearTag ⊆ E0 := by
  rintro x ⟨h1, h2⟩ (h | h)
  · rw [h] at h1; exact lt_irrefl _ (show (0 : ℝ) < 0 from h1)
  · refine h2 ?_
    rw [h]; exact ⟨by linarith, by linarith⟩

theorem TT_sub (e : Bool) (n : ℕ) : TT e n ⊆ E0 := inter_subset_left.trans T_sub

theorem S_neg {e : Bool} {n : ℕ} {x : ℝ} (hx : x ∈ SS e n) : x < 0 := by
  have h : 0 < Side.left.sign * x := hx.2
  simp only [Side.sign] at h
  linarith

theorem SS_sub (e : Bool) (n : ℕ) : SS e n ⊆ E0 := by
  intro x hx h
  have h1 := S_neg hx
  have := Real.exp_pos 1
  rcases h with h | h
  · linarith
  · have h2 : x = Real.exp 1 := h
    linarith

theorem T_cover : Ioi 0 \ nearTag ⊆ ⋃ i : Bool × ℕ, TT i.1 i.2 := by
  intro x hx
  have h0 : 0 < x := hx.1
  obtain ⟨e, n, h1, h2⟩ := exists_pos (Real.log x)
  refine mem_iUnion.2 ⟨(e, n), hx, ?_⟩
  have h3 : Side.right.sign * x = x := by simp [Side.sign]
  show Side.right.sign * x ∈ Icc (Real.exp (pos e n)) (Real.exp (pos e n + 1)) ∩ Ioi 0
  rw [h3]
  exact ⟨⟨(Real.le_log_iff_exp_le h0).1 h1, (Real.log_le_iff_le_exp h0).1 h2⟩, h0⟩

theorem ww_eq (γ : ℝ) (X : C(ℝ, ℝ)) (x : ℝ) : ww γ X (x : ℂ) = X (Real.log ‖x‖) + mm γ (x : ℂ) := by
  unfold ww mm; rw [Complex.norm_real]

/-- The density of the length with respect to the lateral length. -/
def dn (γ : ℝ) (X : C(ℝ, ℝ)) (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (γ / 2 * ww γ X x))

theorem dn_up (hγ : Zip.Range γ) (h0 : 0 < γ) (X : C(ℝ, ℝ)) {e : Bool} {n : ℕ} {x : ℝ} (hx : x ∈ TT e n) :
    dn γ X x ≤ ENNReal.ofReal (Real.exp (γ / 2 * kap γ)) * ENNReal.ofReal (Real.exp (-(γ / 2 * cDr γ * n))) * wS (γ / 2) (pos e n) X := by
  have h1 := log_bnd (side_sub _ _ hx.2)
  have h2 := mm_up h0 hx.1.1 (far hx.1.2)
  have h3 := mul_le_mul_of_nonneg_left (abs_ge h1) (cDr_pos hγ).le
  rw [Complex.norm_real] at h2
  refine le_trans ?_ (mul_le_mul' le_rfl (le_wS (γ / 2) X h1))
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  rw [ww_eq]
  nlinarith

theorem dn_ratio (hγ : Zip.Range γ) (h0 : 0 < γ) (X : C(ℝ, ℝ)) {e : Bool} {n : ℕ} {x y : ℝ} (hx : x ∈ TT e n) (hy : y ∈ SS e n) :
    dn γ X x ≤ ENNReal.ofReal (Real.exp (γ / 2 * (2 * kap γ + cDr γ))) * oS (γ / 2) (pos e n) X * dn γ X y := by
  have h1 := log_bnd (side_sub _ _ hx.2)
  have h1' := log_bnd (side_sub _ _ hy)
  have h2 := mm_up h0 hx.1.1 (far hx.1.2)
  have h2' := mm_low h0 (S_neg hy)
  have h3 := mul_le_mul_of_nonneg_left (abs_sub_le h1' h1) (cDr_pos hγ).le
  rw [Complex.norm_real] at h2 h2'
  refine le_trans ?_ (mul_le_mul' (mul_le_mul' le_rfl (le_oS (γ / 2) X h1 h1')) le_rfl)
  unfold dn
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  rw [ww_eq, ww_eq]
  nlinarith

/-! ## Measurability -/

theorem measurable_tag (γ : ℝ) : Measurable fun G : HField => tagFld γ (cDr γ) 1 G 0 := by
  have h : Measurable fun h : HField => shift h 0 := Lib.N2_3R.measurable_fld_iff.2 fun ψ => by
    simp only [S03F1.shift_eval]
    exact (Lib.N25_2.measurable_eval ψ).add_const _
  exact h.comp (Lib.N25_2.measurable_add_fld _)

theorem measurable_x0 (γ : ℝ) : Measurable (x0 γ) := by
  have h : x0 γ = fun G => qLen γ (tagFld γ (cDr γ) 1 G 0) Side.left.ray := funext fun G => bankTotal_eq _ _ _
  rw [h]
  exact (Measure.measurable_coe (measurable_const_mul _ measurableSet_Ioi)).comp ((S33P1.measurable_qLen γ).comp (measurable_tag γ))

/-- The length on the band of the tag for `u = 0`. -/
def RR (γ : ℝ) (e : Bool) (n : ℕ) (G : HField) : ℝ≥0∞ := edgeLen γ E0 (tagFld γ (cDr γ) 1 G 0) (TT e n)

theorem measurable_RR (γ : ℝ) (e : Bool) (n : ℕ) : Measurable (RR γ e n) :=
  (Measure.measurable_coe (mT e n)).comp ((S03A2M.edge_borel γ (S33P1.flat_half open_E0)).1.comp (measurable_tag γ))

/-! ## The two bounds of a band -/

/-- The lateral length of the band on the bank `s`. -/
def lat (γ : ℝ) (s : Side) (e : Bool) (n : ℕ) (Y : HField) : ℝ≥0∞ := qLen γ (latField γ Y) (side s (pos e n))

theorem measurable_lat (γ : ℝ) (s : Side) (e : Bool) (n : ℕ) : Measurable (lat γ s e n) :=
  (Measure.measurable_coe (measurableSet_side _ _)).comp ((S33P1.measurable_qLen γ).comp (S04L6.measurable_latField γ))

theorem two_bounds (hγ : Zip.Range γ) (h0 : 0 < γ) (e : Bool) (n : ℕ) {X : C(ℝ, ℝ)} {Y : HField}
    (H : edgeLen γ E0 (tagFld γ (cDr γ) 1 (fr (X, Y)) 0) = ((qLen γ (latField γ Y)).restrict E0).withDensity (dn γ X))
    (hx : x0 γ (fr (X, Y)) ≠ 0) :
    RR γ e n (fr (X, Y)) ≤ ENNReal.ofReal (Real.exp (γ / 2 * kap γ)) * ENNReal.ofReal (Real.exp (-(γ / 2 * cDr γ * n))) *
      wS (γ / 2) (pos e n) X * lat γ .right e n Y ∧
    RR γ e n (fr (X, Y)) * lat γ .left e n Y ≤
      ENNReal.ofReal (Real.exp (γ / 2 * (2 * kap γ + cDr γ))) * oS (γ / 2) (pos e n) X * lat γ .right e n Y * x0 γ (fr (X, Y)) := by
  set M := edgeLen γ E0 (tagFld γ (cDr γ) 1 (fr (X, Y)) 0) with hM
  set ν := qLen γ (latField γ Y) with hν
  have mono : ν (TT e n) ≤ lat γ .right e n Y := measure_mono inter_subset_right
  have val : ∀ {B : Set ℝ}, MeasurableSet B → B ⊆ E0 → M B = ∫⁻ x in B, dn γ X x ∂ν := fun {B} mB hB => by
    rw [H, withDensity_apply _ mB, Measure.restrict_restrict mB, inter_eq_left.2 hB]
  have hT : RR γ e n (fr (X, Y)) = ∫⁻ x in TT e n, dn γ X x ∂ν := val (mT e n) (TT_sub e n)
  refine ⟨?_, ?_⟩
  · rw [hT]
    refine (setLIntegral_mono measurable_const fun x hx => dn_up hγ h0 X hx).trans ?_
    rw [setLIntegral_const]
    exact mul_le_mul' le_rfl mono
  · have hS : M (SS e n) ≤ x0 γ (fr (X, Y)) := by
      have e1 : x0 γ (fr (X, Y)) = qLen γ (tagFld γ (cDr γ) 1 (fr (X, Y)) 0) Side.left.ray := bankTotal_eq _ _ _
      have hn : qLen γ (tagFld γ (cDr γ) 1 (fr (X, Y)) 0) ≠ 0 := fun h => hx (by rw [e1, h]; rfl)
      rw [hM, ← qLen_off hn (SS_sub e n), e1]
      exact measure_mono fun x hx => hx.2
    set K := ENNReal.ofReal (Real.exp (γ / 2 * (2 * kap γ + cDr γ))) * oS (γ / 2) (pos e n) X with hK
    have h1 : ∀ y ∈ SS e n, RR γ e n (fr (X, Y)) ≤ K * lat γ .right e n Y * dn γ X y := fun y hy => by
      rw [hT]
      refine (setLIntegral_mono measurable_const fun x hx => dn_ratio hγ h0 X hx hy).trans ?_
      rw [setLIntegral_const]
      refine (mul_le_mul' le_rfl mono).trans (le_of_eq ?_)
      ring
    have hfin : oS (γ / 2) (pos e n) X ≠ ⊤ := by
      refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (S04L6.wS_lt_top (γ / 2) (pos e n) X).ne (S04L6.wS_lt_top (-(γ / 2)) (pos e n) X).ne)
        (oS_le fun s hs t ht => ?_)
      refine le_trans (le_of_eq ?_) (mul_le_mul' (le_wS (γ / 2) X hs) (le_wS (-(γ / 2)) X ht))
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2; ring
    calc RR γ e n (fr (X, Y)) * lat γ .left e n Y = ∫⁻ _ in SS e n, RR γ e n (fr (X, Y)) ∂ν := by rw [setLIntegral_const]; rfl
      _ ≤ ∫⁻ y in SS e n, K * lat γ .right e n Y * dn γ X y ∂ν := setLIntegral_mono' (mS e n) h1
      _ ≤ K * lat γ .right e n Y * ∫⁻ y in SS e n, dn γ X y ∂ν := by
          have md : AEMeasurable (dn γ X) (ν.restrict (SS e n)) := by
            have hc : ContinuousOn (fun x : ℝ => γ / 2 * ww γ X (x : ℂ)) (SS e n) :=
              continuousOn_const.mul ((cont_ww X).comp Complex.continuous_ofReal.continuousOn fun x hx => Or.inr ⟨x, SS_sub e n hx, rfl⟩)
            exact ((Real.continuous_exp.comp_continuousOn hc).aemeasurable (mS e n)).ennreal_ofReal
          rw [lintegral_const_mul'' _ md]
      _ = K * lat γ .right e n Y * M (SS e n) := by rw [val (mS e n) (SS_sub e n)]
      _ ≤ _ := mul_le_mul' le_rfl hS

end MoT.S24N13
