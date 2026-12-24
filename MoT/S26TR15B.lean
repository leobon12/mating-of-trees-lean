import MoT.S26TR15A
import MoT.S26TRAD
import MoT.Pf.S02_B6
import MoT.S02C9K
import MoT.S19BRB
import MoT.Sk26tDef

/-!
# 26.Tr15, part B: the sample with lengths multiplied by a constant

`exists_scaled`: from a sample one gets, for each `c > 0`, a sample in which all lengths are `c` times and all times `c²` times the old ones; the timed
disk of an interval is `bigger γ c` of the old one. `exists_clock`: a clock with a count exists for every planar Brownian motion of the cone.
`Decodes.scaled`: the decoder of the new sample.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S26TR15

open MoT.Sfc MoT.Lev MoT.Sk26 MoT.Sk26t MoT.Pf.S02_C0
open MoT.S26TRA
open MoT.Sec2 (scaleMark)
open MoT.S02C9 (Mk scaleMark_eq measurable_scaleMark)

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

theorem small {γ : ℝ} (h : γ ∈ Ioo (√2) 2) : γ ∈ Ioo (0 : ℝ) 2 := ⟨(Real.sqrt_nonneg 2).trans_lt h.1, h.2⟩

theorem sq_mem {γ : ℝ} (h : γ ∈ Ioo (√2) 2) : 2 < γ ^ 2 ∧ γ ^ 2 < 4 := by
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  exact ⟨by nlinarith [h.1, Real.sqrt_nonneg 2], by nlinarith [h.2, (small h).1]⟩

/-- The correlation is in `(0,1)`. -/
theorem corr_mem {γ : ℝ} (hγ : γ ∈ Ioo (√2) 2) : 0 < Sk26t.corr γ ∧ Sk26t.corr γ < 1 := by
  obtain ⟨h3, h4⟩ := sq_mem hγ
  refine ⟨neg_pos.2 (Real.cos_neg_of_pi_div_two_lt_of_lt ?_ ?_), ?_⟩
  · nlinarith [Real.pi_pos]
  · nlinarith [Real.pi_pos]
  · have h : Real.cos π < Real.cos (π * γ ^ 2 / 4) :=
      Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) le_rfl (by nlinarith [Real.pi_pos])
    rw [Real.cos_pi] at h
    show -Real.cos (π * γ ^ 2 / 4) < 1
    linarith

theorem expo_corr {γ : ℝ} (hγ : γ ∈ Ioo (√2) 2) : expo (Sk26t.corr γ) = 4 / γ ^ 2 := by
  obtain ⟨h3, h4⟩ := sq_mem hγ
  exact expo_eq ⟨by linarith, h4.le⟩

/-- Each planar Brownian motion of the cone has a clock of its ancestor-free times. -/
theorem exists_clock [IsProbabilityMeasure P] {σ ρ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ} (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) :
    ∃ ℓ : ℝ≥0 → Ω → ℝ≥0, (∀ t, AEMeasurable (ℓ t) P) ∧ ∀ᵐ ω ∂P, IsClock (ancFree (path Z ω)) (path ℓ ω) ∧
      GapClock (expo ρ / 2) (ancFree (path Z ω)) (path ℓ ω) := by
  have hρ' : -1 < ρ ∧ ρ < 1 := ⟨by linarith [hρ.1], hρ.2⟩
  obtain ⟨Z', 𝓖, hZ', h𝓖, hae⟩ := exists_isIncrFilt hσ hρ' hZ
  obtain ⟨β, h0, h1, ℓ, hℓ⟩ := Pf.S02_B6.lemma_2_1 (Pf.S02_C5.lemma_2_3 hσ hρ' hZ' h𝓖)
  obtain ⟨n, hn0, hβ, hS⟩ := S02C9.exists_sett hσ hρ hZ' h𝓖 ⟨h0, h1⟩ hℓ
  refine ⟨ℓ, fun t => ((hℓ.adapted t).mono (𝓖.le t) le_rfl).aemeasurable, ?_⟩
  filter_upwards [hae, hℓ.clock, hℓ.gaps hS.h1] with ω h2 h3 h4
  have e : path Z' ω = path Z ω := funext h2
  rw [e] at h3 h4
  exact ⟨h3, hβ ▸ h4⟩

variable {γ σ : ℝ} {h : Ω → PlaneField} {ξ : Ω → Contour} {ℓ : ℝ≥0 → Ω → ℝ≥0}

/-- **The enlarged sample.** -/
theorem exists_scaled (hγ : γ ∈ Ioo (√2) 2) (hS : Sample γ σ P h ξ ℓ) {c : ℝ≥0} (hc : 0 < c) :
    ∃ (h' : Ω → PlaneField) (ξ' : Ω → Contour) (ℓ' : ℝ≥0 → Ω → ℝ≥0), Sample γ σ P h' ξ' ℓ' ∧
      ∀ᵐ x ∂P, (∀ t, futPath γ (h' x) (quantumCurve γ (h' x) (ξ' x)) t =
          (c : ℝ) • futPath γ (h x) (quantumCurve γ (h x) (ξ x)) ((c ^ 2)⁻¹ * t)) ∧
        ∀ a b q, IsTimedDisk γ (h x) (quantumCurve γ (h x) (ξ x)) a b q →
          IsTimedDisk γ (h' x) (quantumCurve γ (h' x) (ξ' x)) ((c : ℝ) ^ 2 * a) ((c : ℝ) ^ 2 * b) (bigger γ c q) := by
  have hγ0 := small hγ
  have hC := hS.coupled
  have := hC.prob
  have hc' : (0 : ℝ) < c := NNReal.coe_pos.2 hc
  set b : ℝ := lift γ c with hb
  have e1 : Real.exp (γ * b) = (c : ℝ) ^ 2 := exp_lift hγ0.1 hc
  have e2 : Real.exp (-(γ * b)) = ((c : ℝ) ^ 2)⁻¹ := by rw [Real.exp_neg, e1]
  have e3 : Real.exp (γ * b / 2) = c := by
    have h1 : Real.exp (γ * b / 2) ^ 2 = (c : ℝ) ^ 2 := by rw [← Real.exp_nat_mul, ← e1]; congr 1; push_cast; ring
    exact (pow_left_inj₀ (Real.exp_pos _).le hc'.le two_ne_zero).1 h1
  obtain ⟨h', ξ', s, hC', -, hs, -, h1⟩ := SkB.n17_7 γ hγ0 P h ξ hC (fun _ => b) aemeasurable_const (indepFun_const_left _ _)
  have h2 : ∀ᵐ x ∂P, (shift (h x) b, retime (quantumCurve γ (h x) (ξ x)) fun t => Real.exp (-(γ * b)) * t) =
      similar γ (s x : ℂ) (h' x, quantumCurve γ (h' x) (ξ' x)) := h1.mono fun x hx => by rw [← hx.1]; exact hx.2
  have h3 := lengthPair_similar hγ0 hC hC' (Real.exp_pos _) hs h2
  have hZ : ∀ᵐ x ∂P, ∀ t, futPath γ (h' x) (quantumCurve γ (h' x) (ξ' x)) t =
      (c : ℝ) • futPath γ (h x) (quantumCurve γ (h x) (ξ x)) ((c ^ 2)⁻¹ * t) := by
    filter_upwards [h1, h3, MoT.S19BRB.n19_7_moves γ hγ0 P h ξ hC b 1 one_ne_zero] with x k1 k3 k4 t
    have k5 := congrFun k4.2.2.1 (t : ℝ)
    rw [k1.1, k3, e3, e2] at k5
    show lengthPair γ (h' x) (quantumCurve γ (h' x) (ξ' x)) t = (c : ℝ) • lengthPair γ (h x) (quantumCurve γ (h x) (ξ x)) (((c ^ 2)⁻¹ * t : ℝ≥0) : ℝ)
    rw [k5]; push_cast; rfl
  have hBM : IsPlanarBM σ (Sk26t.corr γ) (fun t x => futPath γ (h' x) (quantumCurve γ (h' x) (ξ' x)) t) P := by
    have hd : ((c ^ 2)⁻¹ : ℝ≥0) ≠ 0 := by positivity
    have e : (Real.sqrt ((c ^ 2)⁻¹ : ℝ≥0))⁻¹ = c := by
      rw [NNReal.coe_inv, NNReal.coe_pow, Real.sqrt_inv, Real.sqrt_sq hc'.le, inv_inv]
    have k := isPlanarBM_scale hS.bm hd
    rw [e] at k
    exact isPlanarBM_congr k hZ
  obtain ⟨ℓ', l1, l2⟩ := exists_clock hS.pos (corr_mem hγ) hBM
  have e4 : expo (Sk26t.corr γ) / 2 = 2 / γ ^ 2 := by rw [expo_corr hγ]; ring
  rw [e4] at l2
  refine ⟨h', ξ', ℓ', ⟨hC', hS.pos, hBM, l1, l2.mono fun x hx => hx.1, l2.mono fun x hx => hx.2⟩, hZ.and ?_⟩
  filter_upwards [h2] with x k a b' q H
  refine timed_bigger hγ0.1 hc (hs x) (congrArg Prod.fst k) (fun t => ?_) H
  have k5 := congrArg (fun p : PlaneField × Contour => p.2.η t) k
  rw [div_eq_inv_mul, ← e2]
  exact k5

/-- The mark of a gap of the enlarged path. -/
theorem gapExc_scaled {z z' : ℝ≥0 → ℝ × ℝ} (hz : Continuous z) {c : ℝ≥0} (hc : 0 < c) (H : ∀ t, z' t = (c : ℝ) • z ((c ^ 2)⁻¹ * t)) (a b : ℝ≥0) :
    gapExc z' (c ^ 2 * a) (c ^ 2 * b) = scaleMark c (gapExc z a b) := by
  have h2 : c ^ 2 ≠ 0 := by positivity
  have hz' : Continuous z' := by rw [show z' = fun t => (c : ℝ) • z ((c ^ 2)⁻¹ * t) from funext H]; fun_prop
  have happ : ∀ {w : ℝ≥0 → ℝ × ℝ}, Continuous w → ∀ a b u, (gapExc w a b).1 u = w (a + min u (b - a)) - w a := fun {w} hw a b u => by
    have hc : Continuous (piece w a b) := by unfold piece; fun_prop
    show toC (piece w a b) u = _
    rw [toC, dite_eq_left hc]; rfl
  refine Prod.ext (ContinuousMap.ext fun u => ?_) ?_
  · rw [happ hz', scaleMark_eq]
    show _ = (c : ℝ) • (gapExc z a b).1 (u / c ^ 2)
    rw [happ hz, H, H, smul_sub]
    congr 3
    · rw [mul_add, ← mul_assoc, inv_mul_cancel₀ h2, one_mul, ← mul_tsub, mul_min_of_nonneg _ _ zero_le, ← mul_assoc, inv_mul_cancel₀ h2, one_mul,
        div_eq_inv_mul]
    · rw [← mul_assoc, inv_mul_cancel₀ h2, one_mul]
  · rw [scaleMark_eq]
    exact (mul_tsub _ _ _).symm

theorem scale_inv {c : ℝ≥0} (hc : 0 < c) (q : Mk) : scaleMark c⁻¹ (scaleMark c q) = q := by
  simp only [scaleMark_eq]
  refine Prod.ext (ContinuousMap.ext fun u => ?_) ?_
  · show ((c⁻¹ : ℝ≥0) : ℝ) • (c : ℝ) • q.1 (u / (c⁻¹) ^ 2 / c ^ 2) = q.1 u
    rw [smul_smul, NNReal.coe_inv, inv_mul_cancel₀ (NNReal.coe_ne_zero.2 hc.ne'), one_smul]
    congr 1; field_simp
  · show (c⁻¹) ^ 2 * (c ^ 2 * q.2) = q.2
    field_simp

theorem measurable_bigger (γ : ℝ) (c : ℝ≥0) : Measurable (bigger γ c) := by
  have h1 : Measurable fun q : TDisk => shift q.1 (lift γ c) := S04C3.meas_shift (f := fun q : TDisk => q.1) (t := fun _ => lift γ c) measurable_fst measurable_const
  refine h1.prodMk ?_
  exact (ContinuousMap.continuous_precomp _).measurable.comp measurable_snd

/-- **The decoder of the enlarged sample.** -/
theorem decodes_scaled {Ψ : Mk → TDisk} (hΨ : Decodes γ P h ξ Ψ) {h' : Ω → PlaneField} {ξ' : Ω → Contour} {c : ℝ≥0} (hc : 0 < c)
    (hZ : ∀ᵐ x ∂P, Continuous (futPath γ (h x) (quantumCurve γ (h x) (ξ x))))
    (H : ∀ᵐ x ∂P, (∀ t, futPath γ (h' x) (quantumCurve γ (h' x) (ξ' x)) t =
          (c : ℝ) • futPath γ (h x) (quantumCurve γ (h x) (ξ x)) ((c ^ 2)⁻¹ * t)) ∧
        ∀ a b q, IsTimedDisk γ (h x) (quantumCurve γ (h x) (ξ x)) a b q →
          IsTimedDisk γ (h' x) (quantumCurve γ (h' x) (ξ' x)) ((c : ℝ) ^ 2 * a) ((c : ℝ) ^ 2 * b) (bigger γ c q)) :
    Decodes γ P h' ξ' fun q => bigger γ c (Ψ (scaleMark c⁻¹ q)) := by
  refine ⟨(measurable_bigger γ c).comp (hΨ.meas.comp (measurable_scaleMark _)), ?_⟩
  filter_upwards [hΨ.reads, hZ, H] with x h1 h2 h3
  intro η' z' a b hab
  have h2c : (c ^ 2 : ℝ≥0) ≠ 0 := by positivity
  have hF : ancFree z' = (fun t => c ^ 2 * t) '' ancFree (futPath γ (h x) (quantumCurve γ (h x) (ξ x))) := by
    rw [show z' = fun t => (c : ℝ) • futPath γ (h x) (quantumCurve γ (h x) (ξ x)) ((c ^ 2)⁻¹ * t) from funext h3.1]
    exact Pf.S02_C5.ancFree_scale _ (NNReal.coe_pos.2 hc) (by positivity)
  have hg : IsGap (ancFree (futPath γ (h x) (quantumCurve γ (h x) (ξ x)))) ((c ^ 2)⁻¹ * a) ((c ^ 2)⁻¹ * b) := by
    have hm : ∀ t, t ∈ ancFree z' ↔ (c ^ 2)⁻¹ * t ∈ ancFree (futPath γ (h x) (quantumCurve γ (h x) (ξ x))) := fun t => by
      rw [hF]
      exact ⟨fun ⟨s, hs, e⟩ => by rw [← e, inv_mul_cancel_left₀ h2c]; exact hs, fun ht => ⟨_, ht, mul_inv_cancel_left₀ h2c t⟩⟩
    refine ⟨mul_lt_mul_of_pos_left hab.lt (by positivity), (hm a).1 hab.left, (hm b).1 hab.right, fun t ht hF' => ?_⟩
    refine hab.empty (c ^ 2 * t) ⟨?_, ?_⟩ ((hm _).2 (by rw [inv_mul_cancel_left₀ h2c]; exact hF'))
    · have := mul_lt_mul_of_pos_left ht.1 (show 0 < c ^ 2 by positivity); rwa [mul_inv_cancel_left₀ h2c] at this
    · have := mul_lt_mul_of_pos_left ht.2 (show 0 < c ^ 2 by positivity); rwa [mul_inv_cancel_left₀ h2c] at this
  have h4 := h3.2 _ _ _ (h1 _ _ hg)
  have ea : ∀ a : ℝ≥0, c ^ 2 * ((c ^ 2)⁻¹ * a) = a := fun a => mul_inv_cancel_left₀ h2c a
  have ea' : ∀ a : ℝ≥0, (c : ℝ) ^ 2 * (((c ^ 2)⁻¹ * a : ℝ≥0) : ℝ) = a := fun a => by
    rw [← NNReal.coe_pow, ← NNReal.coe_mul, ea]
  rw [ea', ea'] at h4
  have h5 := gapExc_scaled h2 hc h3.1 ((c ^ 2)⁻¹ * a) ((c ^ 2)⁻¹ * b)
  rw [ea, ea] at h5
  show IsTimedDisk γ (h' x) η' a b (bigger γ c (Ψ (scaleMark c⁻¹ (gapExc z' a b))))
  rw [h5, scale_inv hc]
  exact h4

end MoT.S26TR15
