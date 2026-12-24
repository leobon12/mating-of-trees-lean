import MoT.S26TR15B
import MoT.S26TR11B
import MoT.S26TR12Def
import MoT.S26TRH

/-!
# 26.Tr12, part EB: lemmas for the law of area and size

A Borel form of the centred area, the selected gap, the size read from the mark, and the law of an almost sure limit.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal BoundedContinuousFunction Real Classical

namespace MoT.S26TR12

open MoT.Sfc MoT.Lev MoT.Sk26 MoT.Sk26t MoT.For MoT.Pf.S24_N10 MoT.S26TR11

/-- A Borel form of `centred`. -/
theorem exists_centred : ∃ c : Measure ℂ → Measure ℂ, Measurable c ∧ ∀ m, IsHalfArea m → c m = centred m := by
  have hF : MeasurableSet {m : Measure ℂ | m univ < ⊤} := measurableSet_lt (Measure.measurable_coe .univ) measurable_const
  refine ⟨fun m => centredArea ((if m univ < ⊤ then m else 0).map cay) 1, ?_, fun m hm => ?_⟩
  · refine S26TR4.n26_Tr4.1 _ (fun m : Measure ℂ => (if m univ < ⊤ then m else 0).map cay) (fun _ => 1) ?_ (fun m => ?_) measurable_const
    · exact (Measure.measurable_map _ measurable_cay).comp (Measurable.ite hF measurable_id measurable_const)
    · split_ifs with h
      · have : IsFiniteMeasure m := ⟨h⟩; infer_instance
      · infer_instance
  · have h1 : m univ < ⊤ := hm.1.1
    show centredArea ((if m univ < ⊤ then m else 0).map cay) 1 = _
    rw [ite_eq_left h1]; exact (centred_cay hm).2

variable {γ σ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} {ℓ m : ℝ≥0 → Ω → ℝ≥0}

/-- The selected label is the label of a gap, for every property of the sample. -/
theorem ae_sel (hγ : γ ∈ Ioo (√2) 2) (hS : Sample γ σ P h ξ ℓ) {j : Side} {v₀ : ℝ≥0} (hv : 0 < v₀) {N : Measure (Ω × ℝ≥0)}
    (hN : IsSelected P ℓ (futZ γ h ξ) j 1 v₀ N) {p : Ω → Prop} (hp : ∀ᵐ x ∂P, p x) :
    ∀ᵐ q ∂N, p q.1 ∧ Continuous (path (futZ γ h ξ) q.1) ∧ IsGap (ancFree (path (futZ γ h ξ) q.1)) (invL (path ℓ q.1) q.2) (invR (path ℓ q.1) q.2) := by
  have := hS.coupled.prob
  have hρ := S26TRH.corr_mem hγ
  have h1 := (S26TR6.n26_Tr6 hS.pos hρ hS.bm hS.meas hS.clock (by
    have e := MoT.S26TR15.expo_corr hγ
    unfold Sk26t.corr at e
    rw [e, show 4 / γ ^ 2 / 2 = 2 / γ ^ 2 by ring]; exact hS.count) j one_pos hv).2.1
  have hac := S26J2.selected_map_ac hN h1.ne'
  have tr : ∀ {p : Ω → Prop}, (∀ᵐ x ∂P, p x) → ∀ᵐ q ∂N, p q.1 := fun hp => ae_of_ae_map measurable_fst.aemeasurable (hac.ae_le hp)
  filter_upwards [tr hp, tr hS.bm.cont, tr hS.clock, hN.mem] with q a b ck hsel
  have h0 : (0 : ℝ≥0) ∈ ancFree (path (futZ γ h ξ) q.1) := fun s hs h => absurd (hs.trans h.1) (lt_irrefl _)
  have ck' : IsClock (ancFree (path (futZ γ h ξ) q.1)) (path ℓ q.1) := ck
  refine ⟨a, b, ?_⟩
  rw [SGAP.isGap_iff ck' h0, Pf.S27_G1.clock_invR ck' q.2]
  exact ⟨hsel.1, rfl, rfl⟩

/-- The size of the jump is read from the mark. -/
theorem size_mark {l : ℝ≥0 → ℝ≥0} {z : ℝ≥0 → ℝ × ℝ} (hz : Continuous z) {v : ℝ≥0} (hv : invL l v ≤ invR l v) (j : Side) :
    coord j ((gapMark l z v).1 (gapMark l z v).2) = jumpSize l z j v := by
  have h1 : (gapMark l z v).2 = invR l v - invL l v := rfl
  rw [h1, S26TRH.mark_apply hz v le_rfl, add_tsub_cancel_of_le hv]
  rfl

/-- The law of an almost sure limit. -/
theorem lim_law {W V E : Type} [MeasurableSpace W] [MeasurableSpace V] [TopologicalSpace E] [HasOuterApproxClosed E] [MeasurableSpace E] [BorelSpace E]
    {Q : Measure W} {D : Measure V} [IsProbabilityMeasure Q] [IsProbabilityMeasure D] {X : ℕ → W → E} {G : W → E} {G' : V → E}
    (hX : ∀ k, AEMeasurable (X k) Q) (hG : AEMeasurable G Q) (hG' : AEMeasurable G' D) (h : ∀ᵐ w ∂Q, Tendsto (fun k => X k w) atTop (𝓝 (G w)))
    (hl : ∀ Φ : E →ᵇ ℝ, Tendsto (fun k => ∫ w, Φ (X k w) ∂Q) atTop (𝓝 (∫ v, Φ (G' v) ∂D))) : Q.map G = D.map G' := by
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun Φ => ?_
  rw [integral_map hG Φ.continuous.measurable.aestronglyMeasurable, integral_map hG' Φ.continuous.measurable.aestronglyMeasurable]
  refine tendsto_nhds_unique ?_ (hl Φ)
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖Φ‖) (fun k => (Φ.continuous.measurable.comp_aemeasurable (hX k)).aestronglyMeasurable)
    (integrable_const _) (fun k => Eventually.of_forall fun w => Φ.norm_coe_le_norm _) (h.mono fun w hw => (Φ.continuous.tendsto _).comp hw)

theorem measurable_smul_meas (a : ℝ≥0∞) : Measurable fun m : Measure ℂ => a • m :=
  Measure.measurable_of_measurable_coe _ fun s hs => by
    simp only [Measure.smul_apply, smul_eq_mul]
    exact (Measure.measurable_coe hs).const_mul a

end MoT.S26TR12
