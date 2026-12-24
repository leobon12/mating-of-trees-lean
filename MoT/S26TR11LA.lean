import MoT.Sk24tDef
import MoT.S33P1Def
import MoT.S33P3AC
import MoT.Pf.S24_N11
import MoT.Sk03JoinB

/-!
# 26.Tr11, 24.6 part A: the observations are Borel functions of the field

Repeated from the join `Sk24tJoinA` (which a piece does not import), with the proved versions of the pieces where they exist.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S26TR11.Lim

open MoT.Sk24t MoT.Anc MoT.For

local instance : SecondCountableTopology Sph := Lib.CurveBorel.sph_secondCountable
local instance : BorelSpace Sph := ⟨rfl⟩

theorem measurable_pt : Measurable (pt : ℂ → Sph) := (OnePoint.continuous_coe).measurable
theorem measurable_realPt : Measurable (realPt : ℝ → Sph) := measurable_pt.comp Complex.measurable_ofReal

theorem measurable_bank (γ : ℝ) (s : Side) : Measurable fun h : HField => bankTotal γ h s := by
  simp_rw [bankTotal_eq]
  exact (Measure.measurable_coe (measurable_const_mul _ measurableSet_Ioi)).comp (S33P1.measurable_qLen γ)

theorem measurable_perimeter (γ : ℝ) : Measurable (perimeter γ) :=
  ((measurable_bank γ .left).add (measurable_bank γ .right)).ennreal_toReal

theorem qLen_props (γ : ℝ) (h : HField) : qLen γ h ({0}ᶜ : Set ℝ)ᶜ = 0 ∧ ∀ K, IsCompact K → K ⊆ {0}ᶜ → qLen γ h K < ⊤ := by
  unfold qLen qLenOn
  split_ifs with H
  · exact ⟨H.choose_spec.1, H.choose_spec.2.1⟩
  · simp

/-- A cut of the line without `0` into countably many sets which stay away from `0` and `∞`. -/
def ringNo (x : ℝ) : ℕ := if x = 0 then 0 else ⌊|x|⌋₊ + ⌊|x|⁻¹⌋₊

theorem measurable_ringNo : Measurable ringNo :=
  Measurable.ite (measurableSet_singleton 0) measurable_const
    ((Nat.measurable_floor.comp measurable_norm).add (Nat.measurable_floor.comp measurable_norm.inv))

theorem ring_fin (γ : ℝ) (h : HField) (n : ℕ) : qLen γ h (ringNo ⁻¹' {n}) < ⊤ := by
  have hsub : ringNo ⁻¹' {n} ⊆ ({0}ᶜ : Set ℝ)ᶜ ∪ (Metric.closedBall 0 ((n : ℝ) + 1) ∩ {x | ((n : ℝ) + 1)⁻¹ ≤ |x|}) := by
    intro x hx
    by_cases h0 : x = 0
    · exact Or.inl (by simp [h0])
    · right
      have hx' : ⌊|x|⌋₊ + ⌊|x|⁻¹⌋₊ = n := by
        have : ringNo x = n := hx
        rwa [ringNo, ite_eq_right h0] at this
      have hp : 0 < |x| := abs_pos.2 h0
      have h1 : |x| < n + 1 := (Nat.lt_floor_add_one _).trans_le (by
        have : ⌊|x|⌋₊ ≤ n := by omega
        have : (⌊|x|⌋₊ : ℝ) ≤ n := by exact_mod_cast this
        linarith)
      have h2 : |x|⁻¹ < n + 1 := (Nat.lt_floor_add_one _).trans_le (by
        have : ⌊|x|⁻¹⌋₊ ≤ n := by omega
        have : (⌊|x|⁻¹⌋₊ : ℝ) ≤ n := by exact_mod_cast this
        linarith)
      refine ⟨by simpa using h1.le, ?_⟩
      exact (inv_le_comm₀ (by positivity) hp).2 h2.le
  refine lt_of_le_of_lt ((measure_mono hsub).trans (measure_union_le _ _)) (ENNReal.add_lt_top.2 ⟨?_, ?_⟩)
  · rw [(qLen_props γ h).1]; exact ENNReal.zero_lt_top
  · refine (qLen_props γ h).2 _ ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_abs)) ?_
    rintro x ⟨-, hx⟩ h0
    have h0' : x = 0 := h0
    have : ((n : ℝ) + 1)⁻¹ ≤ 0 := by simpa [h0'] using hx
    exact absurd this (not_le.2 (by positivity))

theorem measurable_int_area {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {f : HField × ℂ → ℝ} (hf : Measurable f) :
    Measurable fun k : HField => ∫ z, f (k, z) ∂qArea γ k := by
  have hQ : Measurable (qArea γ : HField → Measure ℂ) := (MoT.Sk03.lem3_1 hγ).2.2.1 hWin
  have := Pf.S24_N11.sfinite_area γ hQ
  exact (hf.stronglyMeasurable.integral_kernel_prod_right' (κ := (⟨qArea γ, hQ⟩ : Kernel HField ℂ))).measurable

theorem measurable_int_len (γ : ℝ) {f : HField × ℝ → ℝ} (hf : Measurable f) :
    Measurable fun k : HField => ∫ x, f (k, x) ∂qLen γ k := by
  obtain ⟨κ, h1, h2⟩ := S33P3A.exists_ker (S33P1.measurable_qLen γ) measurable_ringNo
  have h2 : ∀ k, κ k = qLen γ k := fun k => h2 k (ring_fin γ k)
  have := (hf.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable
  simpa only [h2] using this

theorem measurable_tagObs {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (φ : ℕ → C(Sph, ℝ)) {H : HField → ℝ} (hH : Measurable H) (R : ℝ) :
    Measurable (tagObs γ φ H R) := by
  have hE : Measurable fun k => Real.exp (H k) := hH.exp
  refine Measurable.prodMk (Measurable.of_eval fun i => ?_) (Measurable.prodMk (Measurable.of_eval fun i => ?_)
    (Measurable.prodMk ((measurable_bank γ .right).ennreal_toReal.const_mul _) (measurable_realPt.comp (hE.mul_const _).neg)))
  · refine (measurable_int_area hγ (f := fun q => φ i (pt (Real.exp (H q.1) * (q.2 - Real.exp 1)))) ?_).const_mul _
    exact (φ i).continuous.measurable.comp (measurable_pt.comp
      ((Complex.measurable_ofReal.comp (hE.comp measurable_fst)).mul (measurable_snd.sub_const _)))
  · refine (measurable_int_len γ (f := fun q => φ i (realPt (Real.exp (H q.1) * (q.2 - Real.exp 1)))) ?_).const_mul _
    exact (φ i).continuous.measurable.comp (measurable_realPt.comp ((hE.comp measurable_fst).mul (measurable_snd.sub_const _)))

theorem measurable_diskObs {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (φ : ℕ → C(Sph, ℝ)) : Measurable (diskObs γ φ) := by
  refine Measurable.prodMk (Measurable.of_eval fun i => ?_) (Measurable.prodMk (Measurable.of_eval fun i => ?_)
    (Measurable.prodMk (measurable_perimeter γ) measurable_const))
  · exact measurable_int_area hγ (f := fun q => φ i (pt q.2)) ((φ i).continuous.measurable.comp (measurable_pt.comp measurable_snd))
  · exact measurable_int_len γ (f := fun q => φ i (realPt q.2)) ((φ i).continuous.measurable.comp (measurable_realPt.comp measurable_snd))

end MoT.S26TR11.Lim
