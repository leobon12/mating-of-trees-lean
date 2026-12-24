/-
23.I1, the versions of the quantum curve and of the pair which `t23_3_indep` and `t23_3_cond` can use: a curve which is
continuous for every sample with a measurable value at each time, and the pair as a random element of `C(ℝ, ℝ²)`.

The curve is the one of `MoT.Pf.S17_N7.exists_version`. The pair is made from the continuous version of Theorem 19.3.

This rests on 17.N17.3 (`MoT.Sfc.quantum_clock`), Theorem 19.3 (`MoT.Sfc.thm19_3`) and 3.1 (`MoT.Anc.anc_3_1`).
-/
import MoT.Pf.S17_N7b
import MoT.Pf.S19_N7

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Sfc

namespace MoT.Pf.S23_I1v

/-- A process on the line with a.e. measurable values and a.s. continuous paths has a version which is a measurable
element of the space of continuous paths. -/
theorem exists_measurable_path {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (Z : Ω → ℝ → ℝ × ℝ)
    (hm : ∀ t, AEMeasurable (fun x => Z x t) P) (hc : ∀ᵐ x ∂P, Continuous (Z x)) :
    ∃ W : Ω → C(ℝ, ℝ × ℝ), Measurable W ∧ ∀ᵐ x ∂P, ⇑(W x) = Z x := by
  classical
  have hq : ∀ᵐ x ∂P, ∀ q : ℚ, Z x q = (hm q).mk _ x := ae_all_iff.2 fun q => (hm q).ae_eq_mk
  obtain ⟨N, hsub, hN, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 (hc.and hq))
  have good : ∀ x, x ∉ N → Continuous (Z x) ∧ ∀ q : ℚ, Z x q = (hm q).mk _ x := fun x hx =>
    not_not.1 fun h => hx (hsub h)
  let W : Ω → C(ℝ, ℝ × ℝ) := fun x => if h : x ∈ N then 0 else ⟨Z x, (good x h).1⟩
  refine ⟨W, ?_, ?_⟩
  · rw [ContinuousMap.measurable_iff_eval]
    intro t
    obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 (Rat.denseRange_cast (𝕜 := ℝ) t)
    choose q hqu using hu
    refine measurable_of_tendsto_metrizable (f := fun n x => if x ∈ N then 0 else (hm (q n)).mk _ x)
      (fun n => Measurable.ite hN measurable_const (hm (q n)).measurable_mk) (tendsto_pi_nhds.2 fun x => ?_)
    by_cases hx : x ∈ N
    · simp only [W, dif_pos hx, if_pos hx]
      exact tendsto_const_nhds
    · simp only [W, dif_neg hx, if_neg hx, ContinuousMap.coe_mk]
      refine (((good x hx).1.tendsto t).comp hlim).congr fun n => ?_
      rw [Function.comp_apply, ← hqu n, (good x hx).2]
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx
    simp only [W, dif_neg hx, ContinuousMap.coe_mk]

end MoT.Pf.S23_I1v

theorem i23_1_versions {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω)
    (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) :
    ∃ (η : Ω → ℝ → ℂ) (Z : Ω → C(ℝ, ℝ × ℝ)),
      (∀ t, Measurable fun x => η x t) ∧ (∀ x, Continuous (η x)) ∧ Measurable Z ∧
      (∀ᵐ x ∂P, η x = (quantumCurve γ (h x) (ξ x)).η) ∧
      ∀ᵐ x ∂P, IsPair γ (h x) (quantumCurve γ (h x) (ξ x)) (Z x) := by
  obtain ⟨V⟩ := MoT.Pf.S17_N7.exists_version hγ hC
  obtain ⟨σ, r, -, -, H⟩ := MoT.Pf.S19_N7.thm19_3 γ hγ
  obtain ⟨hB, hpair, -⟩ := H P h ξ hC
  obtain ⟨W, hW, he⟩ := MoT.Pf.S23_I1v.exists_measurable_path
    (fun x => lengthPair γ (h x) (quantumCurve γ (h x) (ξ x))) hB.meas (hpair.mono fun x hx => hx.1)
  refine ⟨fun x => (V.η x).η, W, fun t => V.eval id (fun _ => t) measurable_id measurable_const,
    fun x => (V.proper x).1, hW, ?_, ?_⟩
  · filter_upwards [V.ae_eq] with x hx
    rw [hx.2]
  · filter_upwards [hpair, he] with x hx e
    rw [e]
    exact hx
