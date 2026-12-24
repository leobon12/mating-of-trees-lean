import MoT.LevCone
import MoT.Pf.S02_Dynkin
import MoT.Pf.S02_Hit
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-!
# Section 2, piece C1: exit from the sector, and `h`

The boundary of the sector, the properties of `h`, the exit from the sector and `E_x[h(B_t); t < τ] = h(x)`.
All moments of the running maximum are `MoT.Pf.S02_Dynkin.integrable_sup_pow`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology InnerProductSpace
open scoped NNReal ENNReal Real Laplacian

namespace MoT.Pf.S02_C1

open MoT.Lev InteractingSLE

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

/-! ## The sector as an intersection of two half planes -/

/-- The linear form that is positive below the side of angle `θ`. -/
def side (θ : ℝ) (z : ℂ) : ℝ := Real.sin θ * z.re - Real.cos θ * z.im

lemma side_polar (θ : ℝ) (z : ℂ) : side θ z = ‖z‖ * Real.sin (θ - z.arg) := by
  unfold side
  rw [Real.sin_sub, ← Complex.norm_mul_cos_arg z, ← Complex.norm_mul_sin_arg z]
  simp only [Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
  linear_combination (-Real.sin θ) * Complex.norm_mul_cos_arg z + Real.cos θ * Complex.norm_mul_sin_arg z

lemma continuous_side (θ : ℝ) : Continuous (side θ) := by
  unfold side
  fun_prop

lemma side_add_smul (θ ε : ℝ) (z w : ℂ) : side θ (z + ε • w) = side θ z + ε * side θ w := by
  simp only [side, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

variable {θ : ℝ}

lemma sector_eq (hθ : θ ∈ Ioo 0 π) : sector θ = {z : ℂ | 0 < z.im ∧ 0 < side θ z} := by
  ext z
  show (0 < z.arg ∧ z.arg < θ) ↔ (0 < z.im ∧ 0 < side θ z)
  rcases eq_or_ne z 0 with rfl | hz
  · simp [side]
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
  have him : z.im = ‖z‖ * Real.sin z.arg := (Complex.norm_mul_sin_arg z).symm
  have h1 := Complex.neg_pi_lt_arg z
  have h2 := Complex.arg_le_pi z
  constructor
  · rintro ⟨ha, hb⟩
    refine ⟨?_, ?_⟩
    · rw [him]
      exact mul_pos hr (Real.sin_pos_of_pos_of_lt_pi ha (hb.trans hθ.2))
    · rw [side_polar]
      exact mul_pos hr (Real.sin_pos_of_pos_of_lt_pi (sub_pos.2 hb) (by linarith [hθ.2]))
  · rintro ⟨hi, hs⟩
    rw [him] at hi
    rw [side_polar] at hs
    have hsin : 0 < Real.sin z.arg := pos_of_mul_pos_right hi hr.le
    have hsin' : 0 < Real.sin (θ - z.arg) := pos_of_mul_pos_right hs hr.le
    have ha : 0 < z.arg := by
      by_contra h
      exact absurd (Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.1 h) h1.le) (not_le.2 hsin)
    have ha' : z.arg < π := h2.lt_of_ne fun h => by simp [h] at hsin
    refine ⟨ha, ?_⟩
    by_contra h
    exact absurd (Real.sin_nonpos_of_nonpos_of_neg_pi_le (sub_nonpos.2 (not_lt.1 h))
      (by linarith [hθ.1])) (not_le.2 hsin')

lemma isOpen_sector (hθ : θ ∈ Ioo 0 π) : IsOpen (sector θ) := by
  rw [sector_eq hθ]
  exact (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt continuous_const (continuous_side θ))

lemma closure_sector (hθ : θ ∈ Ioo 0 π) : closure (sector θ) = {z : ℂ | 0 ≤ z.im ∧ 0 ≤ side θ z} := by
  rw [sector_eq hθ]
  refine Set.Subset.antisymm (closure_minimal (fun z hz => ⟨hz.1.le, hz.2.le⟩)
    ((isClosed_le continuous_const Complex.continuous_im).inter
      (isClosed_le continuous_const (continuous_side θ)))) fun z hz => ?_
  set w : ℂ := ⟨Real.cos (θ / 2), Real.sin (θ / 2)⟩ with hw
  have hw1 : 0 < w.im := Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])
  have hw2 : 0 < side θ w := by
    have : side θ w = Real.sin (θ - θ / 2) := by rw [Real.sin_sub]; rfl
    rw [this, sub_half]
    exact hw1
  have ht : Tendsto (fun ε : ℝ => z + ε • w) (𝓝[>] 0) (𝓝 z) := by
    have h : Continuous fun ε : ℝ => z + ε • w := by fun_prop
    have := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using this
  refine mem_closure_of_tendsto ht (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) => ⟨?_, ?_⟩)
  · rw [Complex.add_im, Complex.smul_im, smul_eq_mul]
    exact add_pos_of_nonneg_of_pos hz.1 (mul_pos hε hw1)
  · rw [side_add_smul]
    exact add_pos_of_nonneg_of_pos hz.2 (mul_pos hε hw2)

/-- A point of the closure other than the vertex has argument in `[0, θ]`. -/
lemma arg_mem_of_closure (hθ : θ ∈ Ioo 0 π) {z : ℂ} (hz : z ≠ 0) (h : z ∈ closure (sector θ)) :
    z.arg ∈ Icc 0 θ := by
  rw [closure_sector hθ] at h
  obtain ⟨hi, hs⟩ := h
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
  have ha : 0 ≤ z.arg := Complex.arg_nonneg_iff.2 hi
  refine ⟨ha, ?_⟩
  by_contra hc
  rw [not_le] at hc
  have h2 := Complex.arg_le_pi z
  rw [side_polar] at hs
  have : Real.sin (θ - z.arg) < 0 :=
    Real.sin_neg_of_neg_of_neg_pi_lt (sub_neg.2 hc) (by linarith [hθ.1])
  exact absurd hs (not_le.2 (mul_neg_of_pos_of_neg hr this))

theorem frontier_sector (hθ : θ ∈ Ioo 0 π) :
    frontier (sector θ) = {ξ : ℂ | ξ = 0 ∨ (ξ ≠ 0 ∧ (ξ.arg = 0 ∨ ξ.arg = θ))} := by
  ext ξ
  rw [(isOpen_sector hθ).frontier_eq]
  show (ξ ∈ closure (sector θ) ∧ ¬(0 < ξ.arg ∧ ξ.arg < θ)) ↔ (ξ = 0 ∨ (ξ ≠ 0 ∧ (ξ.arg = 0 ∨ ξ.arg = θ)))
  rcases eq_or_ne ξ 0 with rfl | hz
  · simp [closure_sector hθ, side]
  simp only [hz, false_or, ne_eq, not_false_eq_true, true_and]
  constructor
  · rintro ⟨hc, hn⟩
    have h := arg_mem_of_closure hθ hz hc
    rcases h.1.lt_or_eq with h0 | h0
    · exact Or.inr (le_antisymm h.2 (not_lt.1 fun h' => hn ⟨h0, h'⟩))
    · exact Or.inl h0.symm
  · intro h
    have hr : 0 < ‖ξ‖ := norm_pos_iff.2 hz
    refine ⟨?_, fun h' => ?_⟩
    · rw [closure_sector hθ]
      refine ⟨?_, ?_⟩
      · rw [← Complex.norm_mul_sin_arg ξ]
        rcases h with h | h <;> rw [h]
        · simp
        · exact mul_nonneg hr.le (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2.le)
      · rw [side_polar]
        rcases h with h | h <;> rw [h]
        · rw [sub_zero]
          exact mul_nonneg hr.le (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2.le)
        · simp
    · rcases h with h | h
      · exact h'.1.ne' h
      · exact h'.2.ne h

/-! ## The function `h` -/

lemma expo_pos (hθ : θ ∈ Ioo 0 π) : 0 < π / θ := div_pos Real.pi_pos hθ.1

lemma harm_eq_im (p : ℝ) : harm p = fun z : ℂ => (z ^ (p : ℂ)).im := by
  funext z
  rw [Complex.cpow_ofReal_im, mul_comm z.arg]
  rfl

lemma abs_harm_le (p : ℝ) (z : ℂ) : |harm p z| ≤ ‖z‖ ^ p := by
  unfold harm
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) p)]
  exact mul_le_of_le_one_right (Real.rpow_nonneg (norm_nonneg z) p) (Real.abs_sin_le_one _)

lemma sector_subset_slitPlane (hθ : θ ∈ Ioo 0 π) : sector θ ⊆ Complex.slitPlane := by
  intro z hz
  rw [sector_eq hθ] at hz
  exact Or.inr hz.1.ne'

lemma analyticAt_pow (hθ : θ ∈ Ioo 0 π) {z : ℂ} (hz : z ∈ sector θ) (p : ℝ) :
    AnalyticAt ℂ (fun w : ℂ => w ^ (p : ℂ)) z :=
  analyticAt_id.cpow analyticAt_const (sector_subset_slitPlane hθ hz)

lemma continuousOn_harm (hθ : θ ∈ Ioo 0 π) : ContinuousOn (harm (π / θ)) (closure (sector θ)) := by
  intro z hz
  refine ContinuousAt.continuousWithinAt ?_
  have hp := expo_pos hθ
  rcases eq_or_ne z 0 with rfl | hz0
  · have h0 : harm (π / θ) 0 = 0 := by simp [harm, Real.zero_rpow hp.ne']
    unfold ContinuousAt
    rw [h0]
    refine squeeze_zero_norm (fun w => abs_harm_le _ w) ?_
    have h : Continuous fun w : ℂ => ‖w‖ ^ (π / θ) := continuous_norm.rpow_const fun _ => Or.inr hp.le
    have := h.tendsto 0
    rwa [norm_zero, Real.zero_rpow hp.ne'] at this
  · have ha := arg_mem_of_closure hθ hz0 hz
    have hs : z ∈ Complex.slitPlane := by
      refine Complex.mem_slitPlane_iff_arg.2 ⟨?_, hz0⟩
      exact (ha.2.trans_lt hθ.2).ne
    rw [harm_eq_im]
    exact Complex.continuous_im.continuousAt.comp
      (continuousAt_id.cpow continuousAt_const hs)

theorem harm_props (hθ : θ ∈ Ioo 0 π) :
    (∀ ξ ∈ frontier (sector θ), harm (π / θ) ξ = 0) ∧ HarmonicOnNhd (harm (π / θ)) (sector θ) ∧
      ContinuousOn (harm (π / θ)) (closure (sector θ)) ∧ ∀ z, |harm (π / θ) z| ≤ ‖z‖ ^ (π / θ) := by
  have hp := expo_pos hθ
  refine ⟨fun ξ hξ => ?_, fun z hz => ?_, continuousOn_harm hθ, abs_harm_le _⟩
  · rw [frontier_sector hθ] at hξ
    rcases hξ with rfl | ⟨-, h | h⟩
    · simp [harm, Real.zero_rpow hp.ne']
    · simp [harm, h]
    · simp [harm, h, div_mul_cancel₀ π hθ.1.ne']
  · rw [harm_eq_im]
    exact (analyticAt_pow hθ hz _).harmonicAt_im

/-! ## Exit from the sector -/

section exit
variable {θ : ℝ} {B : ℝ≥0 → Ω → ℂ} {x : ℂ}

theorem ae_exitTime_sector_lt_top (hθ : θ ∈ Ioo 0 π) (hB : IsPlanarBrownian 𝓕 B P) (hx : ∀ ω, B 0 ω = x) :
    ∀ᵐ ω ∂P, exitTime (sector θ) (B · ω) < ⊤ := by
  have hsub : sector θ ⊆ QuantumZipper.H := fun z hz => by
    rw [sector_eq hθ] at hz
    exact hz.1
  by_cases hxH : x ∈ QuantumZipper.H
  · filter_upwards [MoT.Pf.S02_Hit.ae_exitTime_H_lt_top hB hx hxH] with ω h
    exact (exitTime_mono hsub).trans_lt h
  · refine ae_of_all _ fun ω => ?_
    have h : (fun t => B t ω) 0 ∉ sector θ := by
      show B 0 ω ∉ sector θ
      rw [hx ω]
      exact fun h => hxH (hsub h)
    rw [exitTime_eq_zero_of_not_mem h]
    exact ENNReal.zero_lt_top

theorem ae_exitPoint_sector (hθ : θ ∈ Ioo 0 π) (hB : IsPlanarBrownian 𝓕 B P) (hx : ∀ ω, B 0 ω = x) (hxG : x ∈ sector θ) :
    ∀ᵐ ω ∂P, exitPoint (sector θ) (B · ω) ∈ frontier (sector θ) ∧ exitPoint (sector θ) (B · ω) ≠ 0 := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact absurd hxG.1 (by simp)
  filter_upwards [ae_exitTime_sector_lt_top hθ hB hx, MoT.Pf.S02_Hit.ae_ne_of_ne hB hx hx0] with ω ht h0
  refine ⟨exitPoint_mem_frontier (isOpen_sector hθ) (hB.continuous ω) ?_ ht.ne, h0 _⟩
  show B 0 ω ∈ sector θ
  rw [hx ω]; exact hxG

theorem integral_harm_killed (hθ : θ ∈ Ioo 0 π) (hB : IsPlanarBrownian 𝓕 B P) (hx : ∀ ω, B 0 ω = x)
    (hxG : x ∈ sector θ) (t : ℝ≥0) :
    ∫ ω in {ω | (t : ℝ≥0∞) < exitTime (sector θ) (B · ω)}, harm (π / θ) (B t ω) ∂P = harm (π / θ) x := by
  have hp := expo_pos hθ
  obtain ⟨n, hn⟩ := exists_nat_ge (π / θ)
  set v : ℝ × ℂ → ℝ := fun q => harm (π / θ) q.2 with hv
  have hcont : ContinuousOn v (Icc 0 (t : ℝ) ×ˢ closure (sector θ)) :=
    (continuousOn_harm hθ).comp continuousOn_snd fun q hq => hq.2
  have hgrow : ∀ s ∈ Icc 0 (t : ℝ), ∀ z ∈ closure (sector θ), |v (s, z)| ≤ 1 * (1 + ‖z‖) ^ n := by
    intro s _ z _
    rw [one_mul]
    have h1 : (1 : ℝ) ≤ 1 + ‖z‖ := le_add_of_nonneg_right (norm_nonneg z)
    calc |v (s, z)| ≤ ‖z‖ ^ (π / θ) := abs_harm_le _ z
      _ ≤ (1 + ‖z‖) ^ (π / θ) :=
          Real.rpow_le_rpow (norm_nonneg z) (le_add_of_nonneg_left zero_le_one) hp.le
      _ ≤ (1 + ‖z‖) ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 hn
      _ = (1 + ‖z‖) ^ n := Real.rpow_natCast _ _
  have hsmooth : ContDiffOn ℝ 3 v (Ioo 0 (t : ℝ) ×ˢ sector θ) := by
    intro q hq
    refine ContDiffAt.contDiffWithinAt ?_
    have h1 : ContDiffAt ℝ 3 (harm (π / θ)) q.2 := by
      rw [harm_eq_im]
      exact Complex.imCLM.contDiff.contDiffAt.comp q.2
        ((analyticAt_pow hθ hq.2 _).contDiffAt.restrict_scalars ℝ)
    exact h1.comp q contDiffAt_snd
  have hheat : ∀ s ∈ Ioo 0 (t : ℝ), ∀ z ∈ sector θ, MoT.Pf.S02_Dynkin.heatOp v (s, z) = 0 := by
    intro s _ z hz
    have h := ((harm_props hθ).2.1 z hz).2.self_of_nhds
    simp only [MoT.Pf.S02_Dynkin.heatOp, hv, deriv_const, zero_add]
    rw [h]
    simp
  have key := MoT.Pf.S02_Dynkin.dynkin_time_killed hB hx (isOpen_sector hθ) hxG t hcont hgrow hsmooth hheat
    (fun s _ z hz => (harm_props hθ).1 z hz)
  simpa only [hv] using key

end exit

end MoT.Pf.S02_C1
