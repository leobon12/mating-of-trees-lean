import MoT.Pf.S24_N14j

/-!
# 24.N14, part (c): convergence near the tag, for fixed radial paths
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped NNReal ENNReal Real Classical BoundedContinuousFunction RealInnerProductSpace

namespace MoT.Pf.S24_N14

variable {n k l : ℕ}

theorem reg_zero (U : Window) : regular U (fun _ => (0 : ℝ)) = 0 := by
  have h : ∀ φ : Test U, (0 : Fld U) φ = ∫ z, (0 : ℝ) * φ z := fun φ => by simp
  have h' : ∀ φ : Test U, regular U (fun _ => (0 : ℝ)) φ = ∫ z, (0 : ℝ) * φ z := by
    unfold regular
    exact Classical.epsilon_spec (p := fun h : Fld U => ∀ φ : Test U, h φ = ∫ z, (0 : ℝ) * φ z) ⟨0, h⟩
  exact IGBlueprint.Lib.N25_2.fld_ext fun φ => (h' φ).trans (h φ).symm

theorem reg_congr {U : Window} {u v : ℂ → ℝ} (h : EqOn u v (points U)) : regular U u = regular U v := by
  have e : (fun f : Fld U => ∀ φ : Test U, f φ = ∫ z, u z * φ z)
      = fun f : Fld U => ∀ φ : Test U, f φ = ∫ z, v z * φ z := by
    funext f
    refine forall_congr fun φ => ?_
    have : ∫ z, u z * φ z = ∫ z, v z * φ z := by
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      by_cases hz : z ∈ points U
      · show u z * φ z = v z * φ z
        rw [h hz]
      · have : φ z = 0 := image_eq_zero_of_notMem_tsupport fun c => hz (φ.tsupport_subset c)
        simp [this]
    rw [this]
  unfold regular
  rw [e]

theorem len_gauss {γ : ℝ}
    (hlp : ∀ v : ℝ, 0 ≤ v → ∀ᵐ h ∂gaussField hWin latH, ∀ t : ℝ, 0 ≤ t → ∀ w : ℂ → ℝ,
      ContinuousOn w (points hWin ∪ onLine {0}ᶜ) → (Measurable fun x : ℝ => w x) →
      Len γ (h + regular hWin fun z => (t - γ) * Real.log ‖z + (Real.exp v : ℂ)‖ + w z))
    (hγ : 0 ≤ γ) : ∀ᵐ h ∂gaussField hWin latH, Len γ h := by
  filter_upwards [hlp 0 le_rfl] with h hh
  have := hh γ hγ (fun _ => 0) continuousOn_const measurable_const
  have e : (fun z : ℂ => (γ - γ) * Real.log ‖z + (Real.exp 0 : ℂ)‖ + 0) = fun _ => (0 : ℝ) := by
    funext z
    ring
  rwa [e, reg_zero, add_zero] at this

/-- The field near the tag, for a fixed last time `H`. -/
def near (γ m M H s : ℝ) (β : Two) (z : ℂ) : ℝ :=
  s + m + splitPath (d γ) (β, M) (H - Real.log ‖z‖).toNNReal - M - Q γ * Real.log ‖z‖
    + eps γ ((Real.exp (-H) : ℂ) * z)

/-- The same with the radial part written by the two-sided path. -/
def nearC (γ m H s : ℝ) (c : Two) (z : ℂ) : ℝ :=
  s + m + hat 2 (d γ) (0, c) (min (Real.log ‖z‖) H) - Q γ * Real.log ‖z‖ + eps γ ((Real.exp (-H) : ℂ) * z)

theorem near_eq {γ m M s : ℝ} {β : Two} (h1 : Fine (d γ) β.1) (h2 : ∀ i, β.2 i (0 : ℝ≥0) = 0) :
    near γ m M (lastAt 2 (d γ) β.1 M) s β = nearC γ m (lastAt 2 (d γ) β.1 M) s β.swap := by
  funext z
  unfold near nearC
  have := split_all (M := M) h1 h2 (Real.log ‖z‖)
  linear_combination this

theorem fine_swap {e : ℝ} {β : Two} (h1 : Fine e β.1) (h2 : ∀ i, β.2 i (0 : ℝ≥0) = 0) : Fine2 β.swap :=
  ⟨h2, h1.1⟩

theorem eps_meas (γ a : ℝ) : Measurable fun z : ℂ => eps γ ((a : ℂ) * z) := by
  unfold eps
  exact measurable_const.mul (Real.measurable_log.comp
    (measurable_norm.comp (measurable_const.add ((measurable_const.mul measurable_id).div_const _))))

theorem nearC_meas (γ m H s : ℝ) {c : Two} (hc : Fine2 c) : Measurable (nearC γ m H s c) := by
  have hl : Measurable fun z : ℂ => Real.log ‖z‖ := Real.measurable_log.comp measurable_norm
  unfold nearC
  exact (((measurable_const.add ((hat_cont (d γ) hc).measurable.comp (hl.min measurable_const))).sub
    (measurable_const.mul hl)).add (eps_meas γ _))

theorem one_add_ne {a H : ℝ} {z : ℂ} (ha : a = Real.exp (-H)) (hz : ‖z‖ < Real.exp H ∨ 0 < z.im) :
    1 + (a : ℂ) * z / (Real.exp 1 : ℂ) ≠ 0 := by
  intro h
  have he : (Real.exp 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
  have h1 : (a : ℂ) * z = -(Real.exp 1 : ℂ) := by
    field_simp at h
    linear_combination h
  have ha0 : 0 < a := ha ▸ Real.exp_pos _
  rcases hz with hz | hz
  · have h2 := congrArg norm h1
    rw [norm_mul, norm_neg, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ha0.le,
      Real.norm_of_nonneg (Real.exp_pos _).le] at h2
    have h3 : a * ‖z‖ < 1 := by
      have := mul_lt_mul_of_pos_left hz ha0
      rwa [ha, ← Real.exp_add, neg_add_cancel, Real.exp_zero, ← ha] at this
    linarith [Real.one_lt_exp_iff.2 one_pos]
  · have h2 := congrArg Complex.im h1
    rw [Complex.im_ofReal_mul, Complex.neg_im, Complex.ofReal_im, neg_zero] at h2
    exact (mul_pos ha0 hz).ne' h2

theorem nearC_cont (γ m H s : ℝ) {c : Two} (hc : Fine2 c) :
    ContinuousOn (nearC γ m H s c) (points hWin ∪ onLine {x | x ≠ 0 ∧ |x| < Real.exp H}) := by
  set S := points hWin ∪ onLine {x | x ≠ 0 ∧ |x| < Real.exp H} with hS
  have hne : ∀ z ∈ S, z ≠ 0 := by
    intro z hz
    refine ne_zero_line (z := z) ?_
    rcases hz with hz | hz
    · exact Or.inl hz
    · obtain ⟨x, hx, rfl⟩ := hz
      exact Or.inr ⟨x, hx.1, rfl⟩
  have hb : ∀ z ∈ S, ‖z‖ < Real.exp H ∨ 0 < z.im := by
    intro z hz
    rcases hz with hz | hz
    · exact Or.inr hz
    · obtain ⟨x, hx, rfl⟩ := hz
      exact Or.inl (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hx.2)
  have hl := log_norm_cont hne
  have heps : ContinuousOn (fun z => eps γ ((Real.exp (-H) : ℂ) * z)) S := by
    unfold eps
    refine continuousOn_const.mul (ContinuousOn.log ?_ fun z hz => ?_)
    · exact (continuous_const.add ((continuous_const.mul continuous_id).div_const _)).norm.continuousOn
    · exact norm_ne_zero_iff.2 (one_add_ne rfl (hb z hz))
  unfold nearC
  exact ((continuousOn_const.add ((hat_cont (d γ) hc).comp_continuousOn (hl.inf continuousOn_const))).sub
    (continuousOn_const.mul hl)).add heps

/-- Almost surely the length of the field near the tag exists. -/
theorem len_near {γ : ℝ} (hγ : 0 ≤ γ)
    (hlp : ∀ v : ℝ, 0 ≤ v → ∀ᵐ h ∂gaussField hWin latH, ∀ t : ℝ, 0 ≤ t → ∀ w : ℂ → ℝ,
      ContinuousOn w (points hWin ∪ onLine {0}ᶜ) → (Measurable fun x : ℝ => w x) →
      Len γ (h + regular hWin fun z => (t - γ) * Real.log ‖z + (Real.exp v : ℂ)‖ + w z))
    (m : ℝ) {H : ℝ} (hH : 0 ≤ H) {c : Two} (hc : Fine2 c) :
    ∀ᵐ h ∂gaussField hWin latH, ∀ s : ℝ, Len γ (h + regular hWin (nearC γ m H s c)) := by
  filter_upwards [hlp (H + 1) (by linarith)] with h hh
  intro s
  set w : ℂ → ℝ := fun z => s + m + hat 2 (d γ) (0, c) (min (Real.log ‖z‖) H) - Q γ * Real.log ‖z‖
    + γ / 2 * (H + 1) with hw
  have hwc : ContinuousOn w (points hWin ∪ onLine {0}ᶜ) := by
    have hl := log_norm_cont (U := points hWin ∪ onLine {0}ᶜ) fun z hz => ne_zero_line hz
    exact ((continuousOn_const.add ((hat_cont (d γ) hc).comp_continuousOn (hl.inf continuousOn_const))).sub
      (continuousOn_const.mul hl)).add continuousOn_const
  have hwm : Measurable w := by
    have hl : Measurable fun z : ℂ => Real.log ‖z‖ := Real.measurable_log.comp measurable_norm
    exact (((measurable_const.add ((hat_cont (d γ) hc).measurable.comp (hl.min measurable_const))).sub
      (measurable_const.mul hl)).add measurable_const)
  have := hh (γ / 2) (by linarith) w hwc (hwm.comp Complex.measurable_ofReal)
  have e : regular hWin (nearC γ m H s c)
      = regular hWin fun z => (γ / 2 - γ) * Real.log ‖z + (Real.exp (H + 1) : ℂ)‖ + w z := by
    refine reg_congr fun z hz => ?_
    have hz0 : 0 < z.im := hz
    have h1 : z + (Real.exp (H + 1) : ℂ) ≠ 0 := by
      intro c0
      have := congrArg Complex.im c0
      rw [Complex.add_im, Complex.ofReal_im, add_zero, Complex.zero_im] at this
      exact hz0.ne' this
    have h2 : 1 + (Real.exp (-H) : ℂ) * z / (Real.exp 1 : ℂ)
        = (z + (Real.exp (H + 1) : ℂ)) * (Real.exp (-(H + 1)) : ℂ) := by
      have e1 : (Real.exp (-H) : ℂ) / (Real.exp 1 : ℂ) = (Real.exp (-(H + 1)) : ℂ) := by
        rw [← Complex.ofReal_div, ← Real.exp_sub, show -H - 1 = -(H + 1) by ring]
      have e2 : (Real.exp (H + 1) : ℂ) * (Real.exp (-(H + 1)) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
      rw [add_mul, e2, ← e1]
      ring
    have h3 : eps γ ((Real.exp (-H) : ℂ) * z)
        = γ / 2 * (H + 1) - γ / 2 * Real.log ‖z + (Real.exp (H + 1) : ℂ)‖ := by
      unfold eps b
      rw [h2, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.log_mul (norm_ne_zero_iff.2 h1) (Real.exp_pos _).ne', Real.log_exp]
      ring
    unfold nearC
    rw [h3]
    simp only [hw]
    ring
  rwa [e]

theorem eps_small {γ a K : ℝ} (hγ : 0 ≤ γ) (ha : 0 ≤ a) {z : ℂ} (hz : ‖z‖ ≤ K) (hsmall : a * K ≤ 1 / 2) :
    |eps γ ((a : ℂ) * z)| ≤ γ * (a * K) := by
  set w : ℂ := (a : ℂ) * z / (Real.exp 1 : ℂ) with hw
  have he1 : (1 : ℝ) ≤ Real.exp 1 := (Real.one_lt_exp_iff.2 one_pos).le
  have hwn : ‖w‖ ≤ a * K := by
    rw [hw, norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ha,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (div_le_self (mul_nonneg ha (norm_nonneg _)) he1).trans (mul_le_mul_of_nonneg_left hz ha)
  have ht : ‖w‖ ≤ 1 / 2 := hwn.trans hsmall
  have hu : ‖1 + w‖ ≤ 1 + ‖w‖ := (norm_add_le _ _).trans_eq (by rw [norm_one])
  have hl : 1 - ‖w‖ ≤ ‖1 + w‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-w)
    rwa [norm_one, norm_neg, sub_neg_eq_add] at this
  have hpos : 0 < ‖1 + w‖ := lt_of_lt_of_le (by linarith) hl
  have h1 : Real.log ‖1 + w‖ ≤ 2 * ‖w‖ :=
    (Real.log_le_sub_one_of_pos hpos).trans (by linarith [norm_nonneg w])
  have h2 : -(2 * ‖w‖) ≤ Real.log ‖1 + w‖ := by
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos hpos)
    have h3 : ‖1 + w‖⁻¹ ≤ 1 + 2 * ‖w‖ := by
      rw [inv_le_iff_one_le_mul₀ hpos]
      nlinarith [norm_nonneg w]
    linarith
  have h4 : |Real.log ‖1 + w‖| ≤ 2 * (a * K) :=
    abs_le.2 ⟨by linarith, by linarith⟩
  unfold eps b
  rw [← hw, abs_mul, abs_neg, abs_of_nonneg (by linarith : (0 : ℝ) ≤ γ / 2)]
  calc γ / 2 * |Real.log ‖1 + w‖| ≤ γ / 2 * (2 * (a * K)) := mul_le_mul_of_nonneg_left h4 (by linarith)
    _ = _ := by ring

end MoT.Pf.S24_N14
