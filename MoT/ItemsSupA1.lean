import IGBlueprint.Lib.N72_9FinTch
import IGBlueprint.Lib.N76_7Fin
import IGBlueprint.Lib.N8_2ArcCloseSet
import IGBlueprint.S76Quantum
import IGBlueprint.S77Ordered
import LQGMetric.Papers.CONF.S3D112M2
import LQGMetric.Papers.CONF.S3D127A1
import MoT.S10Sg
import MoT.S04L4E

/-!
# Supplement to items 1.1 to 1.5: the formulas (1.2) and (1.4) to (1.7)

* `item_1_1_weights`: weight, angle and drift; the formulas (1.4) to (1.7) of the paper.
* `item_1_1_length`: the boundary length of the items is the limit (1.2) of the paper, with constant `1`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Items

/-! ## The weights -/

/-- The weight of the `α`-quantum wedge: (1.4) of the paper, `W = γ (γ/2 + Q - α)`. -/
def Sup.wedgeWeight (γ α : ℝ) : ℝ := γ * (γ / 2 + Q γ - α)

/-- The weight of the `α`-quantum cone: (1.5) of the paper, `W = 2 γ (Q - α)`. -/
def Sup.coneWeight (γ α : ℝ) : ℝ := 2 * γ * (Q γ - α)

private theorem Q_eq (γ : ℝ) : Q γ = 2 / γ + γ / 2 := rfl

/-- **Section 1.1.2 and 1.2, the formulas (1.4) to (1.7)** (pages 12, 14 and 20 of the paper). An `α`-quantum wedge looks near its first mark like a
free field with the additional singularity `-α log |z|`. Its weight is `W = γ (γ/2 + Q - α)` (1.4); the weight of an `α`-quantum cone is
`W = 2 γ (Q - α)` (1.5). The items speak of weights only. This theorem says that the weights in the items are those of the paper.

*In Lean:* `wedge γ W` and `cone γ W` are defined by a radial Brownian motion with drift `wedgeDrift γ W` and `coneDrift γ W`.
1. `Q = 2/γ + γ/2`.
2. If `W` is given by (1.4), the drift of the wedge is `Q - α`, as in Definition 4.5 of the paper.
3. If `W` is given by (1.5), the drift of the cone is `Q - α`, as in Definition 4.10.
4. The wedge is thick (`W ≥ γ²/2`) exactly if `α ≤ Q`.
5. `W > 0` exactly if `α < Q + γ/2`.
6. The cone has `W > 0` exactly if `α < Q`.
7. (1.6): `W - 2 = 2 + γ² - 2 α γ` for the cone: the weight `ρ` of the whole-plane `SLE_{γ²}(ρ)` in Theorem 1.5.
8. (1.7): a cone of parameter `α` and a wedge of parameter `α'` have equal weights exactly if `α = α'/2 + 1/γ`.
9. The special values: the `γ`-wedge has weight `2`, the `γ`-cone has weight `4 - γ²`. -/
theorem item_1_1_weights (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    Q γ = 2 / γ + γ / 2 ∧
    (∀ α, wedgeDrift γ (Sup.wedgeWeight γ α) = Q γ - α) ∧
    (∀ α, coneDrift γ (Sup.coneWeight γ α) = Q γ - α) ∧
    (∀ α, γ ^ 2 / 2 ≤ Sup.wedgeWeight γ α ↔ α ≤ Q γ) ∧
    (∀ α, 0 < Sup.wedgeWeight γ α ↔ α < Q γ + γ / 2) ∧
    (∀ α, 0 < Sup.coneWeight γ α ↔ α < Q γ) ∧
    (∀ α, Sup.coneWeight γ α - 2 = 2 + γ ^ 2 - 2 * α * γ) ∧
    (∀ α α', Sup.coneWeight γ α = Sup.wedgeWeight γ α' ↔ α = α' / 2 + 1 / γ) ∧
    Sup.wedgeWeight γ γ = 2 ∧ Sup.coneWeight γ γ = 4 - γ ^ 2 := by
  have h : 0 < γ := hγ.1
  have h0 : γ ≠ 0 := h.ne'
  refine ⟨rfl, fun α => ?_, fun α => ?_, fun α => ?_, fun α => ?_, fun α => ?_, fun α => ?_, fun α α' => ?_, ?_, ?_⟩
  · unfold wedgeDrift Sup.wedgeWeight; field_simp; ring
  · unfold coneDrift Sup.coneWeight; field_simp
  · unfold Sup.wedgeWeight; constructor <;> intro H <;> nlinarith
  · unfold Sup.wedgeWeight; rw [mul_pos_iff_of_pos_left h]; constructor <;> intro H <;> linarith
  · unfold Sup.coneWeight; rw [mul_pos_iff_of_pos_left (by positivity)]; exact sub_pos
  · unfold Sup.coneWeight; rw [Q_eq]; field_simp; ring
  · unfold Sup.coneWeight Sup.wedgeWeight; rw [Q_eq]; constructor
    · intro H; field_simp at H ⊢; linarith
    · rintro rfl; field_simp; ring
  · unfold Sup.wedgeWeight; rw [Q_eq]; field_simp; ring
  · unfold Sup.coneWeight; rw [Q_eq]; field_simp; ring

/-! ## The length: the constant is one -/

section Length

open MoT.S10
open QuantumZipper (neumannH kernelCov qBoundaryMeasure IsVagueLimitR)
open scoped Convolution ComplexConjugate

private abbrev r0 : ℂ → ℝ := edgeBump

private theorem r0_cont : Continuous r0 := edgeBump_smooth.continuous
private theorem r0_supp : HasCompactSupport r0 := by
  refine HasCompactSupport.intro (isCompact_closedBall (Complex.I / 2) (1/4)) fun x hx => edgeBump_zero ?_
  rw [mem_closedBall_iff_norm, not_le] at hx; exact hx.le
private def U (z : ℂ) : ℝ := ∫ w, -Real.log ‖z - w‖ * r0 w
private theorem U_eq : U = (r0 ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] fun z => -Real.log ‖z‖) := by
  funext z; unfold U convolution
  exact integral_congr_ae (ae_of_all _ fun w => by simp [mul_comm])
private theorem U_cont : Continuous U := by
  rw [U_eq]
  exact r0_supp.continuous_convolution_left _ r0_cont (S04L4.loc_log.neg)
private theorem int_L (z : ℂ) : Integrable fun w => -Real.log ‖z - w‖ * r0 w := by
  have h := r0_supp.convolutionExists_left (ContinuousLinearMap.mul ℝ ℝ) r0_cont (S04L4.loc_log.neg) z
  exact h.congr (ae_of_all _ fun w => by simp [mul_comm])
private theorem star_int (f : ℂ → ℝ) : ∫ z, f (star z) = ∫ z, f z :=
  (Complex.conjLIE.measurePreserving).integral_comp Complex.conjLIE.toHomeomorph.measurableEmbedding f
private theorem star_integrable {f : ℂ → ℝ} (h : Integrable f) : Integrable fun z => f (star z) :=
  (Complex.conjLIE.measurePreserving.integrable_comp_emb Complex.conjLIE.toHomeomorph.measurableEmbedding).2 h
private theorem norm_star_sub (z w : ℂ) : ‖z - star w‖ = ‖star z - w‖ := by
  rw [← norm_star (star z - w), star_sub, star_star]
private theorem int_L' (z : ℂ) : Integrable fun w => -Real.log ‖z - w‖ * r0 (star w) := by
  refine (star_integrable (int_L (star z))).congr (ae_of_all _ fun w => ?_)
  show -Real.log ‖star z - star w‖ * r0 (star w) = _
  rw [← star_sub, norm_star]
private theorem U_star (z : ℂ) : ∫ w, -Real.log ‖z - w‖ * r0 (star w) = U (star z) := by
  unfold U; rw [← star_int]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  show -Real.log ‖z - star w‖ * r0 (star (star w)) = -Real.log ‖star z - w‖ * r0 w
  rw [star_star, norm_star_sub]
private theorem innerE (z : ℂ) : ∫ w, -Real.log ‖z - w‖ * evenPart r0 w = (U z + U (star z)) / 2 := by
  have e : (fun w => -Real.log ‖z - w‖ * evenPart r0 w) = fun w => (1/2 : ℝ) * (-Real.log ‖z - w‖ * r0 w + -Real.log ‖z - w‖ * r0 (star w)) := by
    funext w; unfold evenPart; ring
  rw [e, integral_const_mul, integral_add (int_L z) (int_L' z), U_star]; unfold U; ring
private def F (z : ℂ) : ℝ := (U z + U (star z)) / 2
private theorem F_cont : Continuous F := (U_cont.add (U_cont.comp continuous_star)).div_const 2
private theorem F_star (z : ℂ) : F (star z) = F z := by unfold F; rw [star_star, add_comm]
private theorem int_F : Integrable fun z => F z * r0 z := (F_cont.mul r0_cont).integrable_of_hasCompactSupport r0_supp.mul_left
private theorem energy_even : logEnergy (evenPart r0) = ∫ z, F z * r0 z := by
  have h1 : Integrable fun z => F z * r0 (star z) := (star_integrable int_F).congr (ae_of_all _ fun z => by simp only [F_star])
  have h2 : ∫ z, F z * r0 (star z) = ∫ z, F z * r0 z := by
    rw [← star_int fun z => F z * r0 z]; exact integral_congr_ae (ae_of_all _ fun z => by simp only [F_star])
  have e : ∀ z, ∫ w, -Real.log ‖z - w‖ * evenPart r0 z * evenPart r0 w = (1/2:ℝ) * (F z * r0 z + F z * r0 (star z)) := by
    intro z
    have : (fun w => -Real.log ‖z - w‖ * evenPart r0 z * evenPart r0 w) = fun w => evenPart r0 z * (-Real.log ‖z - w‖ * evenPart r0 w) := by
      funext w; ring
    rw [this, integral_const_mul, innerE]; unfold evenPart F; ring
  unfold logEnergy; simp_rw [e]
  rw [integral_const_mul, integral_add int_F h1, h2]; ring
private theorem dens_int (f : ℂ → ℝ) : ∫ x, f x ∂(eta 0 0) = ∫ x, r0 x * f x := by
  have e : eta 0 0 = volume.withDensity fun z => ENNReal.ofReal (r0 z) := by
    unfold eta dens
    congr 1; funext z
    rw [edT_coe]; simp [atScale, r0]
  rw [e, integral_withDensity_eq_integral_toReal_smul (show Measurable fun z => ENNReal.ofReal (r0 z) from ENNReal.measurable_ofReal.comp r0_cont.measurable) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun z => by simp only [ENNReal.toReal_ofReal (edgeBump_nonneg z), smul_eq_mul])
private theorem K0_eq : K0 = 2 * logEnergy (evenPart edgeBump) := by
  have e : ∀ x : ℂ, ∫ y, neumannH x y ∂(eta 0 0) = 2 * F x := by
    intro x
    have h3 : Integrable fun y => -Real.log ‖star x - y‖ * r0 y := int_L (star x)
    rw [dens_int]
    have : (fun y => r0 y * neumannH x y) = fun y => -Real.log ‖x - y‖ * r0 y + -Real.log ‖star x - y‖ * r0 y := by
      funext y
      show r0 y * (-Real.log ‖x - y‖ - Real.log ‖x - star y‖) = _
      rw [norm_star_sub]; ring
    rw [this, integral_add (int_L x) h3]; unfold F U; ring
  show kernelCov neumannH (eta 0 0) (eta 0 0) = _
  unfold kernelCov; simp_rw [e]
  rw [dens_int, show logEnergy (evenPart edgeBump) = ∫ z, F z * r0 z from energy_even, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun z => by ring)
private theorem cL_one (γ : ℝ) : cL γ = 1 := by unfold cL; rw [K0_eq]; simp
/-- **The boundary length (1.2)** (page 7 of the paper): the length `ν_h` is the limit as `ε → 0` of `ε^{γ²/4} e^{γ h_ε(x)/2} dx`, where `h_ε(x)`
is the mean of the field on the semicircle of radius `ε` around the boundary point `x`.

*In Lean:* the length in the items is defined by the sequence `lenSeq γ h` of smooth averages, with a normalizing constant. For a free field `G`
on the half-plane with free boundary conditions let `x = smp (G ω)` be the family of its averages; then `bdryApprox γ x j` is the measure
`ε^{γ²/4} e^{γ h_ε(t)/2} dt` with semicircle averages, `ε = 2^{-j}`. Almost surely
1. it has a vague limit along `ε = 2^{-j}`;
2. `lenSeq γ (G ω)` has the same limit, with no constant;
3. so on the two open half-lines the length `qLen` of the items is this limit. (At the mark `0` the length of the items has no mass by
   definition.)

*Difference from the paper.* The paper takes the limit along all `ε`, or along powers of two; here it is along powers of two. -/
theorem item_1_1_length {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {G : Ω → HField} (hG : S03F1.IsFree hWin S03F1.kerH P G) (hm : Measurable G)
    {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    ∀ᵐ ω ∂P, ∃ ν : Measure ℝ, IsVagueLimitR (QuantumZipper.bdryApprox γ (smp (G ω))) ν ∧ IsVagueLimitR (lenSeq γ (G ω)) ν ∧ qLen γ (G ω) = ν.restrict {0}ᶜ := by
  have := hG.prob
  filter_upwards [ae_vague hG hm hγ.1 hγ.2, QuantumZipper.BdryExist.ae_isVagueLimitR_qBoundaryMeasure (smp_free hG hm) hγ.1 hγ.2] with ω H H'
  rw [cL_one, ENNReal.ofReal_one, one_smul] at H
  exact ⟨_, H', H, S10.qLen_eq (limit_restrict H isOpen_compl_singleton)⟩

end Length

end MoT.Items
