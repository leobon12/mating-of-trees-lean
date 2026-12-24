import MoT.S02BSA
import MoT.Pf.S02_C8b3

/-!
# 2.C8b (e), part B: from the sector to the quadrant

The whitening map takes the axis `b` to a side of the sector. `rays`: a measure on the two sides, seen from the axis `b`, with `r = |A e_b| x`.
`joint`: the statement for a gap measure of the quadrant whose image is a gap measure of the sector.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE MoT.Lev MoT.Sec2C8b MoT.S02C9 MoT.Sk02x MoT.Pf.S02_C0
open MoT.Pf.S02_C8b3 (lin lin' lin_apply lin'_lin W measurable_W sin_pos side onSides_apply exit_axes)
open scoped NNReal ENNReal Real

namespace MoT.S02BS

variable {σ ρ : ℝ}

/-- The direction of the side of the sector which belongs to the axis `b`. -/
def dir (θ : ℝ) (b : Bool) : ℂ := bif b then 1 else Complex.exp (θ * Complex.I)

lemma whiten_ax (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (b : Bool) (x : ℝ) :
    whiten σ ρ (axPt b x) = (((σ * Real.sin (angle ρ))⁻¹ * x : ℝ) : ℂ) * dir (angle ρ) b := by
  have h1 := (sin_pos hρ).ne'
  have h2 := hσ.ne'
  cases b <;> apply Complex.ext
  · simp only [MoT.Pf.S02_C8b3.whiten_re, dir, axPt, Bool.cond_false, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    ring
  · simp only [MoT.Pf.S02_C8b3.whiten_im, dir, axPt, Bool.cond_false, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    field_simp
  · simp only [MoT.Pf.S02_C8b3.whiten_re, dir, axPt, Bool.cond_true, mul_one, Complex.ofReal_re]
    ring
  · simp only [MoT.Pf.S02_C8b3.whiten_im, dir, axPt, Bool.cond_true, mul_one, Complex.ofReal_im, zero_div]

lemma norm_dir (θ : ℝ) (b : Bool) : ‖dir θ b‖ = 1 := by
  cases b
  · exact Complex.norm_exp_ofReal_mul_I θ
  · exact norm_one

/-- The points of the axis `b` at distance in `A`. -/
def onAx (b : Bool) (A : Set ℝ) : Set (ℝ × ℝ) := {w | cr b w ∈ A ∧ cr (!b) w = 0}

lemma measurableSet_onAx (b : Bool) {A : Set ℝ} (hA : MeasurableSet A) : MeasurableSet (onAx b A) :=
  ((cr b).measurable hA).inter ((cr (!b)).measurable (measurableSet_singleton 0))

lemma lin'_dir (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (b : Bool) (r : ℝ) :
    lin' σ ρ ((r : ℂ) * dir (angle ρ) b) = axPt b (σ * Real.sin (angle ρ) * r) := by
  have h := lin'_lin hσ hρ (axPt b (σ * Real.sin (angle ρ) * r))
  rwa [lin_apply, whiten_ax hσ hρ, inv_mul_cancel_left₀ (mul_pos hσ (sin_pos hρ)).ne'] at h

lemma axPt_mem_onAx {b b' : Bool} {A : Set ℝ} (hA0 : A ⊆ Ioi 0) (x : ℝ) : axPt b x ∈ onAx b' A ↔ b = b' ∧ x ∈ A := by
  have h0 : (0 : ℝ) ∉ A := fun h => lt_irrefl (0 : ℝ) (hA0 h)
  cases b <;> cases b' <;> simp [onAx, axPt, cr, h0]

/-- The mass of the axis `b` under a measure on the two sides. -/
lemma rays (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (b : Bool) {A : Set ℝ} (hA : MeasurableSet A) (hA0 : A ⊆ Ioi 0) (g : ℂ → ℝ) :
    onSides (angle ρ) g (lin' σ ρ ⁻¹' onAx b A) =
      ∫⁻ x in A, ENNReal.ofReal ‖whiten σ ρ (axPt b 1)‖ * ENNReal.ofReal (g (whiten σ ρ (axPt b x))) := by
  set κ := σ * Real.sin (angle ρ) with hκ
  have hκ0 : 0 < κ := mul_pos hσ (sin_pos hρ)
  have hn : ‖whiten σ ρ (axPt b 1)‖ = κ⁻¹ := by
    rw [whiten_ax hσ hρ, norm_mul, norm_dir, mul_one, mul_one, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 hκ0).le]
  have hp : ∀ b', (fun r : ℝ => (r : ℂ) * dir (angle ρ) b') ⁻¹' (lin' σ ρ ⁻¹' onAx b A) ∩ Ioi 0 =
      if b' = b then {r | κ * r ∈ A} ∩ Ioi 0 else ∅ := fun b' => by
    ext r
    rw [mem_inter_iff, mem_preimage, mem_preimage, lin'_dir hσ hρ, axPt_mem_onAx hA0]
    by_cases h : b' = b <;> simp [h, hκ]
  have hs : ∀ d : ℂ, ∫⁻ r in {r | κ * r ∈ A} ∩ Ioi 0, ENNReal.ofReal (g ((r : ℂ) * d)) =
      ∫⁻ x in A, ENNReal.ofReal κ⁻¹ * ENNReal.ofReal (g (((κ⁻¹ * x : ℝ) : ℂ) * d)) := fun d =>
    side hκ0 hA hA0 fun r => ENNReal.ofReal (g ((r : ℂ) * d))
  have ht := hp true
  have hf := hp false
  simp only [dir, Bool.cond_true, Bool.cond_false, mul_one] at ht hf
  rw [onSides_apply _ _ ((lin' σ ρ).continuous.measurable (measurableSet_onAx b hA)), ht, hf, hn]
  simp only [whiten_ax hσ hρ, ← hκ]
  cases b
  · simpa [dir] using hs (dir (angle ρ) false)
  · simpa [dir] using hs 1

lemma endp_W (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (q : Mk) (T : Set (ℝ × ℝ)) : (W σ ρ q).1 (W σ ρ q).2 ∈ lin' σ ρ ⁻¹' T ↔ endp q ∈ T := by
  change lin' σ ρ (lin σ ρ (q.1 q.2)) ∈ T ↔ _
  rw [lin'_lin hσ hρ]; rfl

lemma mem_Ax_iff {b : Bool} {A : Set ℝ} (hA0 : A ⊆ Ioi 0) (q : Mk) : (q ∈ Ax b ∧ cr b (endp q) ∈ A) ↔ endp q ∈ onAx b A :=
  ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hA0 h.1, h.2⟩, h.1⟩⟩

lemma window_W (q : Mk) (s t : ℝ≥0) : window (fun u => whiten σ ρ (q.1 u)) s t = shf s t (W σ ρ q).1 :=
  window_eq_shf s t (W σ ρ q).1

/-- **Window and end point, in the quadrant.** -/
theorem joint (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) {n : Measure Mk} {H : ℝ} (hH : 0 ≤ H)
    (hpath : ∀ᵐ q ∂n.map (W σ ρ), q.1 0 = 0 ∧ ∀ s ∈ Ioo 0 q.2, q.1 s ∈ Lev.sector (angle ρ))
    (hmk : MoT.Pf.S02_C8b2.GapMarkov (angle ρ) (n.map (W σ ρ))) {s t : ℝ≥0} (hs : 0 < s)
    (hent : ageMeas (n.map (W σ ρ)) s =
      (volume.restrict (Lev.sector (angle ρ))).withDensity fun y => ENNReal.ofReal (H * entrance (expo ρ) s y))
    (b : Bool) {A : Set ℝ} (hA : MeasurableSet A) (hA0 : A ⊆ Ioi 0) {Φ : C(ℝ≥0, ℂ) → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ q, {q : Mk | s + t < q.2 ∧ q ∈ Ax b ∧ cr b (endp q) ∈ A}.indicator
        (fun q => Φ (window (fun u => whiten σ ρ (q.1 u)) s t)) q ∂n =
      ∫⁻ x in A, ENNReal.ofReal (H * ‖whiten σ ρ (axPt b 1)‖) *
        ∫⁻ y in Lev.sector (angle ρ), ENNReal.ofReal (entrance (expo ρ) s y) *
          killedInt (angle ρ) t y (fun z => Φ z * ENNReal.ofReal (exitDens (expo ρ) (whiten σ ρ (axPt b x)) (z t))) := by
  have hθ := MoT.Pf.S02_C8b2.angle_mem hρ
  set E := lin' σ ρ ⁻¹' onAx b A with hE
  have hEm : MeasurableSet E := (lin' σ ρ).continuous.measurable (measurableSet_onAx b hA)
  set κ := ‖whiten σ ρ (axPt b 1)‖ with hκ
  have hW : Measurable (W σ ρ) := measurable_W
  have hal : MeasurableSet {q : C(ℝ≥0, ℂ) × ℝ≥0 | s + t < q.2} := measurableSet_lt measurable_const measurable_snd
  have hf : Measurable fun q : C(ℝ≥0, ℂ) × ℝ≥0 => Φ (shf s t q.1) * E.indicator 1 (q.1 q.2) :=
    (hΦ.comp ((measurable_shf s t).comp measurable_fst)).mul
      ((measurable_one.indicator hEm).comp MoT.Pf.S02_C8b2.measurable_eval₂)
  -- the left side in the sector
  have h1 : ∫⁻ q, {q : Mk | s + t < q.2 ∧ q ∈ Ax b ∧ cr b (endp q) ∈ A}.indicator
        (fun q => Φ (window (fun u => whiten σ ρ (q.1 u)) s t)) q ∂n =
      ∫⁻ q in {q | s + t < q.2}, Φ (shf s t q.1) * E.indicator 1 (q.1 q.2) ∂n.map (W σ ρ) := by
    rw [← lintegral_indicator hal, lintegral_map (hf.indicator hal) hW]
    refine lintegral_congr fun q => ?_
    have hm : (W σ ρ q).1 q.2 ∈ E ↔ q ∈ Ax b ∧ cr b (endp q) ∈ A := (endp_W hσ hρ q _).trans (mem_Ax_iff hA0 q).symm
    have h2 : (W σ ρ q).2 = q.2 := rfl
    simp only [indicator_apply, mem_ofPred_eq, window_W, h2]
    by_cases h3 : s + t < q.2 <;> by_cases h4 : q ∈ Ax b ∧ cr b (endp q) ∈ A <;> simp [h3, h4, hm]
  rw [h1, window_exit hθ hpath hmk hH hs hent hΦ hEm]
  -- the exit law on the axis
  have hd := MoT.S02C10B.measurable_exitDens₂ (expo ρ)
  have hax : Measurable fun x : ℝ => whiten σ ρ (axPt b x) := by
    simp only [whiten_ax hσ hρ]; fun_prop
  have he : Measurable fun a : C(ℝ≥0, ℂ) × ℝ =>
      Φ a.1 * (ENNReal.ofReal κ * ENNReal.ofReal (exitDens (expo ρ) (whiten σ ρ (axPt b a.2)) (a.1 t))) :=
    (hΦ.comp measurable_fst).mul (measurable_const.mul
      (hd.comp ((hax.comp measurable_snd).prodMk ((MoT.S02C10B.measurable_eval t).comp measurable_fst))).ennreal_ofReal)
  have h2 : ∀ z : C(ℝ≥0, ℂ), Φ z * exitTo (angle ρ) E (z t) =
      ∫⁻ x in A, Φ z * (ENNReal.ofReal κ * ENNReal.ofReal (exitDens (expo ρ) (whiten σ ρ (axPt b x)) (z t))) := fun z => by
    rw [exitTo, rays hσ hρ b hA hA0]
    refine (lintegral_const_mul _ ?_).symm
    exact measurable_const.mul (hd.comp (hax.prodMk measurable_const)).ennreal_ofReal
  have := MoT.S02C10B.isFinite_pathM hθ hs t
  simp only [h2]
  rw [lintegral_lintegral_swap he.aemeasurable, ← lintegral_const_mul _ (by exact he.lintegral_prod_left')]
  refine lintegral_congr fun x => ?_
  have hx : Measurable fun z : C(ℝ≥0, ℂ) => Φ z * ENNReal.ofReal (exitDens (expo ρ) (whiten σ ρ (axPt b x)) (z t)) :=
    hΦ.mul (hd.comp (measurable_const.prodMk (MoT.S02C10B.measurable_eval t))).ennreal_ofReal
  have h3 := MoT.S02C10B.lintegral_pathM hθ s t hx
  refine Eq.trans ?_ (congrArg _ h3.symm)
  rw [ENNReal.ofReal_mul hH, mul_assoc, ← lintegral_const_mul _ hx]
  exact congrArg _ (lintegral_congr fun z => mul_left_comm _ _ _)

end MoT.S02BS
