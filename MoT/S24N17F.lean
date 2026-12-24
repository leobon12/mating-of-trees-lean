import MoT.S24N17E
import MoT.S24N17D

/-!
# 24.N17, terminal control, part F: the mass of the event for one large size

`mass_cells`: the sum of the test functions of the cells has an integral `≤ K √e / a` times the mass of `Y > R`; `K` does not depend on `R`.
`cover`: path by path, the event of `eq:terminal` is in one of the cells.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.S24N17

open MoT.Lev MoT.Sk24 MoT.Pf.S02_C1 MoT.Pf.S02_C0

lemma sinh_le_mul_cosh {x : ℝ} (hx : 0 ≤ x) : Real.sinh x ≤ x * Real.cosh x := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Real.sinh) (f' := Real.cosh) (s := Icc 0 x) (x := 0) (y := x)
    (C := Real.cosh x) (fun y _ => (Real.hasDerivAt_sinh y).hasDerivWithinAt)
    (fun y hy => by rw [Real.norm_eq_abs, abs_of_pos (Real.cosh_pos y), Real.cosh_le_cosh, abs_of_nonneg hy.1, abs_of_nonneg hx]; exact hy.2)
    (convex_Icc _ _) ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩
  rw [Real.sinh_zero, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sinh_nonneg_iff.2 hx), abs_of_nonneg hx] at this
  linarith

lemma sq_le_sinh {x : ℝ} (hx : 0 ≤ x) : x ^ 2 / 4 ≤ Real.sinh x := by
  have h1 := Real.quadratic_le_exp_of_nonneg hx
  have h2 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  rw [Real.sinh_eq]; linarith

/-- The constant for `l = 1/√e` and the time `2e`. -/
lemma kappa_le {a e d : ℝ} (he : 0 < e) (hd : 0 < d) (hda : d < a / 2) :
    Real.exp ((1 / √e) ^ 2 * (2 * e)) * (a / Real.sinh (1 / √e * a)) * Real.sinh (1 / √e * d) ≤ Real.exp 2 * 8 * √e / a * d := by
  have ha : 0 < a := by linarith
  have hr : 0 < √e := Real.sqrt_pos.2 he
  set l := 1 / √e with hl
  have hl0 : 0 < l := by positivity
  have e1 : l ^ 2 * (2 * e) = 2 := by rw [hl, div_pow, Real.sq_sqrt he.le]; field_simp
  rw [e1]
  set x := l * a / 2 with hx
  have hx0 : 0 < x := by positivity
  have hs : 0 < Real.sinh x := Real.sinh_pos_iff.2 hx0
  have hc := Real.cosh_pos x
  have e2 : Real.sinh (l * a) = 2 * Real.sinh x * Real.cosh x := by rw [← Real.sinh_two_mul]; congr 1; rw [hx]; ring
  have e3 : Real.sinh (l * d) ≤ l * d * Real.cosh x := by
    refine (sinh_le_mul_cosh (by positivity)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [Real.cosh_le_cosh, abs_of_pos (by positivity), abs_of_pos hx0, hx]
    nlinarith
  have e4 : a / Real.sinh (l * a) * Real.sinh (l * d) ≤ x / Real.sinh x * d := by
    rw [e2]
    calc a / (2 * Real.sinh x * Real.cosh x) * Real.sinh (l * d) ≤ a / (2 * Real.sinh x * Real.cosh x) * (l * d * Real.cosh x) :=
          mul_le_mul_of_nonneg_left e3 (by positivity)
      _ = x / Real.sinh x * d := by rw [hx]; field_simp
  have e5 : x / Real.sinh x ≤ 8 * √e / a := by
    have h1 : 8 * √e / a = 4 / x := by rw [hx, hl]; field_simp; norm_num
    rw [h1, div_le_div_iff₀ hs hx0]
    nlinarith [sq_le_sinh hx0.le]
  calc Real.exp 2 * (a / Real.sinh (l * a)) * Real.sinh (l * d) = Real.exp 2 * (a / Real.sinh (l * a) * Real.sinh (l * d)) := by ring
    _ ≤ Real.exp 2 * (8 * √e / a * d) :=
        mul_le_mul_of_nonneg_left (e4.trans (mul_le_mul_of_nonneg_right e5 hd.le)) (Real.exp_pos _).le
    _ = _ := by ring

/-- The weight `e^{-X} Y` of an end point `A(X,Y)` with `Y > R` and `X < σ a / 2`. -/
def Wt (σ ρ R a : ℝ) (z : ℂ) : ℝ≥0∞ :=
  {z : ℂ | R < σ * z.im ∧ side (angle ρ) z < a / 2}.indicator (fun z => ENNReal.ofReal (Real.exp (-(σ * side (angle ρ) z)) * (σ * z.im))) z

lemma measurable_Wt (σ ρ R a : ℝ) : Measurable (Wt σ ρ R a) := by
  have h := (continuous_side (angle ρ)).measurable
  have hS : MeasurableSet {z : ℂ | R < σ * z.im ∧ side (angle ρ) z < a / 2} :=
    (measurableSet_lt measurable_const (show Measurable fun z : ℂ => σ * z.im by fun_prop)).inter (measurableSet_lt h measurable_const)
  exact Measurable.indicator (by fun_prop) hS

lemma Wt_ne_top (σ ρ R a : ℝ) (z : ℂ) : Wt σ ρ R a z ≠ ⊤ := by
  unfold Wt indicator; split_ifs <;> simp

lemma Wt_le (σ ρ R a : ℝ) (z : ℂ) : Wt σ ρ R a z ≤ tilt R (-(σ * side (angle ρ) z), -(σ * z.im)) := by
  unfold Wt tilt
  by_cases h : z ∈ {z : ℂ | R < σ * z.im ∧ side (angle ρ) z < a / 2}
  · rw [indicator_of_mem h, ite_eq_left (by simpa using h.1)]; simp
  · rw [indicator_of_notMem h]; exact zero_le

/-- The time cells after `s₀`. -/
def cell (s₀ e : ℝ≥0) (k : ℕ) : Set ℝ≥0 := {T | s₀ < T ∧ ⌊T / e⌋₊ = k}

/-- The beginnings of the windows. -/
def beg (s₀ e : ℝ≥0) (k : ℕ) : ℝ≥0 := if k ≤ 1 then s₀ else (k - 1 : ℕ) * e

lemma beg_pos {s₀ e : ℝ≥0} (h0 : 0 < s₀) (he : 0 < e) (k : ℕ) : 0 < beg s₀ e k := by
  unfold beg
  split_ifs with h
  · exact h0
  · exact mul_pos (Nat.cast_pos.2 (by omega)) he

lemma cell_spec {s₀ e : ℝ≥0} (he : 0 < e) {k : ℕ} {T : ℝ≥0} (hT : T ∈ cell s₀ e k) :
    (beg s₀ e k < T ∧ T - beg s₀ e k ≤ 2 * e) ∧ ∀ u, s₀ ≤ u → T - e ≤ u → beg s₀ e k ≤ u := by
  obtain ⟨h1, h2⟩ := hT
  have h3 : (k : ℝ≥0) * e ≤ T := (le_div_iff₀ he).1 (h2 ▸ Nat.floor_le (zero_le : 0 ≤ T / e))
  have h4 : T < (k + 1) * e := (div_lt_iff₀ he).1 (h2 ▸ Nat.lt_floor_add_one (T / e))
  unfold beg
  split_ifs with h
  · refine ⟨⟨h1, tsub_le_self.trans (h4.le.trans ?_)⟩, fun u hu _ => hu⟩
    refine mul_le_mul_left ?_ e
    have : (k : ℝ≥0) ≤ 1 := by exact_mod_cast h
    calc (k : ℝ≥0) + 1 ≤ 1 + 1 := add_le_add this le_rfl
      _ = 2 := by norm_num
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    push_cast at h3 h4
    have h5 : (j : ℝ≥0) * e + e ≤ T := by rwa [add_mul, one_mul] at h3
    refine ⟨⟨(lt_add_of_pos_right _ he).trans_le h5, tsub_le_iff_right.2 (h4.le.trans (le_of_eq (by ring)))⟩, fun u _ hu => ?_⟩
    exact (le_tsub_of_add_le_right h5).trans hu

lemma measurableSet_cell (s₀ e : ℝ≥0) (k : ℕ) : MeasurableSet (cell s₀ e k) :=
  measurableSet_Ioi.inter ((Nat.measurable_floor.comp (measurable_id.div_const e)) (measurableSet_singleton k))

lemma disjoint_cell (s₀ e : ℝ≥0) : Pairwise (Function.onFun Disjoint (cell s₀ e)) := fun _ _ hij =>
  Set.disjoint_left.2 fun _ h1 h2 => hij (h1.2.symm.trans h2.2)

section Mass

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {σ ρ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ} {ℓ : ℝ≥0 → Ω → ℝ≥0}

/-- The sum of the test functions of the cells. -/
def Gs (σ ρ : ℝ) (Z : ℝ≥0 → Ω → ℝ × ℝ) (R a δ : ℝ) (s₀ e : ℝ≥0) (q : Ω × ℝ≥0) : ℝ≥0∞ :=
  ∑' k, Phi (Wt σ ρ R a) (foot σ ρ) δ (cell s₀ e k) (beg s₀ e k)
    (q.2, window (backPath σ ρ (path Z q.1) q.2) (beg s₀ e k) (q.2 - beg s₀ e k))

theorem mass_cells [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {F : Ω → Set ℝ≥0} {β : ℝ} (hℓ : IsLocalTime 𝓕 F Z β ℓ P)
    (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P) (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) {C₀ : ℝ≥0}
    (h3 : ∀ s : ℝ≥0, 0 < s → ∀ Φ : ℝ≥0 × C(ℝ≥0, ℂ) → ℝ≥0∞, Measurable Φ →
      potInt P ℓ (fun ω T => if s < T then Φ (T, window (backPath σ ρ (path Z ω) T) s (T - s)) else 0) =
        C₀ * ∫⁻ T in Ioi s, (∫⁻ y in Lev.sector (angle ρ), ENNReal.ofReal (entrance (expo ρ) s y) *
          killedInt (angle ρ) (T - s) y (fun x => Φ (T, x))) ∂leb)
    (h3' : ∀ ψ : ℂ → ℝ≥0∞, Measurable ψ → potInt P ℓ (fun ω T => ψ (whiten σ ρ (-Z T ω))) =
      C₀ * ∫⁻ y in Lev.sector (angle ρ), ψ y * ENNReal.ofReal (potDens (expo ρ) y))
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C) (hcomp : Comp σ ρ c C) {R a δ : ℝ} (ha : 0 < a) (haR : 4 * (σ * a) ≤ R)
    (hδ : 3 * a / Real.sin (angle ρ) ≤ δ) {s₀ e : ℝ≥0} (h0 : 0 < s₀) (he : 0 < e) :
    AEMeasurable (Gs σ ρ Z R a δ s₀ e) (recPot P ℓ) ∧
    ∫⁻ q, Gs σ ρ Z R a δ s₀ e q ∂recPot P ℓ ≤
      ENNReal.ofReal (C / c * 4 ^ (expo ρ + 1) * (Real.exp 2 * 8) * √e / a) * potInt P ℓ (fun ω T => tilt R (Z T ω)) := by
  have hθ : angle ρ ∈ Ioo 0 π := angle_mem hρ
  have hξ := continuous_foot σ ρ
  have hm : ∀ k, AEMeasurable (fun q : Ω × ℝ≥0 => Phi (Wt σ ρ R a) (foot σ ρ) δ (cell s₀ e k) (beg s₀ e k)
      (q.2, window (backPath σ ρ (path Z q.1) q.2) (beg s₀ e k) (q.2 - beg s₀ e k))) (recPot P ℓ) := fun k =>
    (measurable_Phi (measurable_Wt σ ρ R a) hξ δ (measurableSet_cell s₀ e k) _).comp_aemeasurable
      (measurable_snd.aemeasurable.prodMk ((aem_window hℓ hZ h𝓕).2 _))
  refine ⟨AEMeasurable.tsum hm, ?_⟩
  unfold Gs
  rw [lintegral_tsum hm]
  have e1 : ∀ k, ∫⁻ q, Phi (Wt σ ρ R a) (foot σ ρ) δ (cell s₀ e k) (beg s₀ e k)
      (q.2, window (backPath σ ρ (path Z q.1) q.2) (beg s₀ e k) (q.2 - beg s₀ e k)) ∂recPot P ℓ =
        potInt P ℓ (fun ω T => Phi (Wt σ ρ R a) (foot σ ρ) δ (cell s₀ e k) (beg s₀ e k)
          (T, window (backPath σ ρ (path Z ω) T) (beg s₀ e k) (T - beg s₀ e k))) := fun k => lintegral_recPot hℓ (hm k)
  simp only [e1]
  refine (pot_cells hρ h3 (measurable_Wt σ ρ R a) hξ δ (measurableSet_cell s₀ e) (beg_pos h0 he)
    fun k T hT => (cell_spec he hT).1.1).trans ?_
  set K : ℝ := C / c * 4 ^ (expo ρ + 1) * (Real.exp 2 * 8) * √e / a with hK
  have h40 : (0 : ℝ) < 4 ^ (expo ρ + 1) := Real.rpow_pos_of_pos (by norm_num) _
  have hK0 : 0 ≤ K := by positivity
  set ψ : ℂ → ℝ≥0∞ := fun z => tilt R (-(σ * side (angle ρ) z), -(σ * z.im)) with hψ
  have mψ : Measurable ψ := by
    have h := (continuous_side (angle ρ)).measurable
    have mt : Measurable (tilt R) := by
      unfold tilt; exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) (by fun_prop) measurable_const
    exact mt.comp (Measurable.prodMk (h.const_mul σ).neg (by fun_prop))
  have e2 : potInt P ℓ (fun ω T => tilt R (Z T ω)) = potInt P ℓ (fun ω T => ψ (whiten σ ρ (-Z T ω))) := by
    refine congrArg (potInt P ℓ) (funext fun ω => funext fun T => ?_)
    simp only [hψ]
    rw [side_whiten hσ hρ, whiten_im, mul_div_cancel₀ _ hσ.ne', mul_div_cancel₀ _ hσ.ne']
    simp
  rw [e2, h3' ψ mψ, mul_left_comm]
  refine mul_le_mul_right ?_ _
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator (Pf.S02_C1.isOpen_sector hθ).measurableSet]
  refine lintegral_mono fun z => ?_
  by_cases hz : z ∈ Lev.sector (angle ρ)
  swap
  · have hb : ∀ k (T : ℝ≥0) (w : Cx), bk (angle ρ) (beg s₀ e k) (Wt σ ρ R a) (foot σ ρ) δ (T - beg s₀ e k, z, w) = 0 := fun k T w =>
      indicator_of_notMem (fun h => hz (by simpa [frm] using h.1 0 zero_le)) _
    simp only [hb, lintegral_zero, tsum_zero]
    exact zero_le
  rw [indicator_of_mem hz]
  by_cases hW : Wt σ ρ R a z = 0
  · have hb : ∀ k (T : ℝ≥0) (w : Cx), bk (angle ρ) (beg s₀ e k) (Wt σ ρ R a) (foot σ ρ) δ (T - beg s₀ e k, z, w) = 0 := fun k T w => by
      unfold bk indicator; split_ifs <;> simp [hW]
    simp only [hb, lintegral_zero, tsum_zero]
    exact zero_le
  have hzW : z ∈ {z : ℂ | R < σ * z.im ∧ side (angle ρ) z < a / 2} := by
    by_contra hn
    exact hW (indicator_of_notMem hn _)
  have hz' := hz
  rw [sector_eq hθ] at hz'
  have hr : 0 < √(e : ℝ) := Real.sqrt_pos.2 he
  have h4 : 4 * a ≤ z.im := by
    have := haR.trans hzW.1.le
    nlinarith
  have hU : 0 ≤ potDens (expo ρ) z := by
    have := (Pf.S02_C3.harm_pos hθ hz).le
    change 0 ≤ 2 / π * harm (π / angle ρ) z / ‖z‖ ^ (2 * (π / angle ρ))
    positivity
  have key := good_bound hσ hρ hc hC hcomp hz (l := 1 / √(e : ℝ)) (by positivity) (by linarith [hzW.2] : side (angle ρ) z < a) h4 hδ
    (Wt_ne_top σ ρ R a z) (2 * e) (measurableSet_cell s₀ e) (disjoint_cell s₀ e) (beg_pos h0 he) (fun k T hT => (cell_spec he hT).1)
  refine key.trans ?_
  have hk := kappa_le (a := a) (e := e) (d := side (angle ρ) z) he hz'.2 hzW.2
  have e3 : C / c * 4 ^ (expo ρ + 1) / side (angle ρ) z * potDens (expo ρ) z *
      (Real.exp ((1 / √(e : ℝ)) ^ 2 * (2 * e : ℝ≥0)) * (a / Real.sinh (1 / √(e : ℝ) * a)) * Real.sinh (1 / √(e : ℝ) * side (angle ρ) z)) ≤
        K * potDens (expo ρ) z := by
    have hd := hz'.2
    push_cast
    calc _ ≤ C / c * 4 ^ (expo ρ + 1) / side (angle ρ) z * potDens (expo ρ) z * (Real.exp 2 * 8 * √(e : ℝ) / a * side (angle ρ) z) :=
          mul_le_mul_of_nonneg_left hk (by positivity)
      _ = K * potDens (expo ρ) z := by rw [hK]; field_simp
  calc Wt σ ρ R a z * ENNReal.ofReal _ ≤ ψ z * ENNReal.ofReal (K * potDens (expo ρ) z) :=
        mul_le_mul' (Wt_le σ ρ R a z) (ENNReal.ofReal_le_ofReal e3)
    _ = ENNReal.ofReal K * (ψ z * ENNReal.ofReal (potDens (expo ρ) z)) := by rw [ENNReal.ofReal_mul hK0]; ring

/-- **Path by path.** On the event with `u ≥ s₀` the weight is at most the sum of the test functions. -/
theorem cover (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) {ω : Ω} (hc : Continuous (path Z ω)) (h0 : Z 0 ω = 0) {T : ℝ≥0} {R a δ : ℝ} {s₀ e : ℝ≥0}
    (he : 0 < e) (hs : s₀ < T) (hY : R < -(Z T ω).2) (hX : -(Z T ω).1 < σ * a / 2) {u : ℝ≥0} (hu : s₀ ≤ u) (hu1 : T - e ≤ u) (hu2 : u ≤ T)
    (h : δ < ‖backPath σ ρ (path Z ω) T u - whiten σ ρ (0, -(Z T ω).2)‖) : tilt R (Z T ω) ≤ Gs σ ρ Z R a δ s₀ e (ω, T) := by
  set k := ⌊T / e⌋₊ with hk
  have hT : T ∈ cell s₀ e k := ⟨hs, rfl⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := cell_spec he hT
  refine le_trans ?_ (ENNReal.le_tsum k)
  have hcb : Continuous (backPath σ ρ (path Z ω) T) :=
    (continuous_whiten σ ρ).comp ((hc.comp (by fun_prop)).sub continuous_const)
  have hw : ∀ v, window (backPath σ ρ (path Z ω) T) (beg s₀ e k) (T - beg s₀ e k) v =
      backPath σ ρ (path Z ω) T (beg s₀ e k + min v (T - beg s₀ e k)) := fun v => S02CE.window_apply hcb _ _ _
  have hend : window (backPath σ ρ (path Z ω) T) (beg s₀ e k) (T - beg s₀ e k) (T - beg s₀ e k) = whiten σ ρ (-Z T ω) := by
    rw [hw, min_self, add_tsub_cancel_of_le h1.le, backPath, tsub_self]
    change whiten σ ρ (Z 0 ω - Z T ω) = _
    rw [h0, zero_sub]
  have hfoot : foot σ ρ (whiten σ ρ (-Z T ω)) = whiten σ ρ (0, -(Z T ω).2) := by
    rw [foot, whiten_im, mul_div_cancel₀ _ hσ.ne']; rfl
  simp only [Phi]
  rw [indicator_of_mem hT, hend, indicator_of_mem, Pi.one_apply, mul_one]
  · unfold Wt tilt
    rw [indicator_of_mem, ite_eq_left hY, side_whiten hσ hρ, whiten_im, mul_div_cancel₀ _ hσ.ne', mul_div_cancel₀ _ hσ.ne']
    · simp
    · refine ⟨?_, ?_⟩
      · rw [whiten_im, mul_div_cancel₀ _ hσ.ne']; exact hY
      · rw [side_whiten hσ hρ, div_lt_iff₀ hσ]
        change -(Z T ω).1 < _
        linarith
  · refine ⟨u - beg s₀ e k, ?_⟩
    rw [hend, hfoot, hw, min_eq_left (tsub_le_tsub_right hu2 _), add_tsub_cancel_of_le (h3 u hu hu1)]
    exact h

end Mass

end MoT.S24N17
