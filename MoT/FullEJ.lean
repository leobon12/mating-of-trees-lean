import MoT.FullEI
import MoT.FullC

/-!
# Items for every embedding, part J: items 1.11 and 1.12

`item1_11_any`: the pair of lengths determines the decorated surface, field and curve up to `z ↦ a z`, by Borel maps chosen before the space.
`item1_12_any`: so do the observations on a mesh in the limit, in the mean square.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Full

open MoT.Sfc MoT.Pf.S17_N17_2 MoT.S19BRB IGBlueprint.Lib IGBlueprint.Lib.N32_3Fin

local notation "I" => unitInterval

variable {γ : ℝ}

/-! ## The loop of the curve is measurable -/

def lp (c : Contour) (u : ℝ) : Sph := if u ∈ Ioo (0 : ℝ) 1 then pt (c.η (Real.log (u / (1 - u)))) else pole

def rawLoop (c : Contour) : RawCurve :=
  if h : c ∈ Gd then ⟨fun u => lp c u, (SkB.continuousOn_loop h.1).comp_continuous continuous_subtype_val Subtype.prop⟩ else ContinuousMap.const _ pole

theorem rawLoop_apply (c : Contour) (u : I) : rawLoop c u = if c ∈ Gd then lp c u else pole := by
  unfold rawLoop
  split_ifs <;> rfl

theorem loop_eq {c : Contour} (hc : c ∈ Gd) : loop c = Curve.ofRaw (rawLoop c) :=
  N1_2.ofFun_eq_ofRaw fun u => by rw [rawLoop_apply, ite_eq_left hc]; rfl

section Out

attribute [-instance] curveTopology
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

theorem meas_rawLoop : Measurable rawLoop := by
  refine ContinuousMap.measurable_iff_eval.2 fun u => ?_
  by_cases hu : (u : ℝ) ∈ Ioo (0 : ℝ) 1
  · have h : (fun c => rawLoop c u) = fun c => if c ∈ Gd then pt (cur (Real.log (u / (1 - u))) c) else pole := by
      funext c
      rw [rawLoop_apply]
      by_cases hc : c ∈ Gd
      · simp only [ite_eq_left hc, lp, ite_eq_left hu, cur]
      · simp only [ite_eq_right hc]
    rw [h]
    exact Measurable.ite meas_gd (PathMeasurable.measurable_pt.comp (meas_cur.comp (measurable_const.prodMk measurable_id))) measurable_const
  · have h : (fun c => rawLoop c u) = fun _ => pole := by
      funext c
      rw [rawLoop_apply, lp, ite_eq_right hu, ite_self]
    rw [h]; exact measurable_const

theorem meas_ofLoop : Measurable fun c : Contour => Curve.ofRaw (rawLoop c) := CurveBorel.continuous_ofRaw.measurable.comp meas_rawLoop

end Out

/-- The decorated surface as a Borel function of field and curve. -/
def sph (γ : ℝ) (p : PlaneField × Contour) : DSphere γ 1 := DSphere.mk γ (p.1, fun _ => Curve.ofRaw (rawLoop p.2))

theorem measurable_sph (γ : ℝ) : Measurable (sph γ) :=
  (DSphere.measurable_mk γ 1).comp (measurable_fst.prodMk (measurable_pi_iff.2 fun _ => meas_ofLoop.comp measurable_snd))

theorem sph_eq {p : PlaneField × Contour} (h : p.2 ∈ Gd) : onSphere₁ γ p.1 p.2 = sph γ p := by
  unfold onSphere₁ sph; rw [loop_eq h]

/-! ## Item 1.11 -/

theorem gd_dilate {c : Contour} (hc : c ∈ Gd) {m : ℂ} (hm : m ≠ 0) : dilate m c ∈ Gd :=
  ⟨proper_dilate hc.1 hm, (mul_left_surjective₀ hm).comp hc.2⟩

theorem dilate_inv {m : ℂ} (hm : m ≠ 0) (c : Contour) : dilate m⁻¹ (dilate m c) = c := by
  cases c; exact congrArg Contour.mk (funext fun t => inv_mul_cancel_left₀ hm _)

/-- **Item 1.11 for every embedding.** -/
theorem item1_11_any (γ : ℝ) (hγ : γ ∈ Ioo 0 2) : DeterminesAny γ := by
  obtain ⟨G, hG, B⟩ := MoT.Full.item1_11 γ hγ
  refine ⟨G, fun z => sph γ (G z), hG, (measurable_sph γ).comp hG, fun {Ω} _ P h ξ hC => ?_⟩
  have := hC.prob
  obtain ⟨h₀, ξ₀, hC₀, H⟩ := exists_moved hγ hC
  refine ae_strip (ν := (volume : Measure I)) ?_
  filter_upwards [H, ae_pair hγ hC hC₀ H, B _ h₀ ξ₀ hC₀] with q ⟨m, X⟩ g1 ⟨θ, g2⟩
  rw [g1.2]
  set z := lengthPair γ (h₀ q) (quantumCurve γ (h₀ q) (ξ₀ q)) with hz
  have hθ : cis θ ≠ 0 := Complex.exp_ne_zero _
  have h0 : m * cis θ ≠ 0 := mul_ne_zero X.ne hθ
  have e : (h q.1, quantumCurve γ (h q.1) (ξ q.1)) = similar γ (m * cis θ) (G z) := by
    rw [X.sim, g2, similar_similar γ X.ne hθ]
  refine ⟨⟨_, h0, e⟩, ?_⟩
  have e1 : h q.1 = chg γ ⊤ (fun w => (m * cis θ)⁻¹ * w) (G z).1 := congrArg Prod.fst e
  have e2 : quantumCurve γ (h q.1) (ξ q.1) = dilate (m * cis θ) (G z).2 := congrArg Prod.snd e
  have hgd : (G z).2 ∈ Gd := by
    have h1 : dilate (m * cis θ) (G z).2 ∈ Gd := by rw [← e2, X.curve]; exact gd_dilate ⟨X.proper, X.onto⟩ X.ne
    rw [← dilate_inv h0 (G z).2]; exact gd_dilate h1 (inv_ne_zero h0)
  rw [e2, e1, onSphere₁_mul γ h0 _ hgd.1, sph_eq hgd]

/-! ## Item 1.12 -/

/-- **Item 1.12 for every embedding.** -/
theorem item1_12_any (γ : ℝ) (hγ : γ ∈ Ioo 0 2) : MeshAny γ := by
  intro f hf hb
  obtain ⟨g, hg, B⟩ := MoT.Full.item1_12_mesh γ hγ f hf hb
  refine ⟨g, hg, fun {Ω} _ P h ξ hC => ?_⟩
  have := hC.prob
  obtain ⟨h₀, ξ₀, hC₀, H⟩ := exists_moved hγ hC
  obtain ⟨σ, r, -, -, H3⟩ := MoT.SkB.thm19_3 γ hγ
  refine (B _ h₀ ξ₀ hC₀).congr fun n => ?_
  have hD : AEMeasurable (fun q => f (onSphere₁ γ (h₀ q) (quantumCurve γ (h₀ q) (ξ₀ q))) -
      g n fun j => lengthPair γ (h₀ q) (quantumCurve γ (h₀ q) (ξ₀ q)) (j / n)) (P.prod (volume : Measure I)) :=
    (hf.comp_aemeasurable (MoT.SkB.thm17_1 γ hγ _ _ _ hC₀ 0).1).sub ((hg n).comp_aemeasurable (aemeasurable_pi_iff.2 fun j => (H3 _ _ _ hC₀).1.meas _))
  have e : ∀ᵐ q ∂P.prod (volume : Measure I), (f (onSphere₁ γ (h q.1) (quantumCurve γ (h q.1) (ξ q.1))) -
      g n fun j => lengthPair γ (h q.1) (quantumCurve γ (h q.1) (ξ q.1)) (j / n)) =
      f (onSphere₁ γ (h₀ q) (quantumCurve γ (h₀ q) (ξ₀ q))) - g n fun j => lengthPair γ (h₀ q) (quantumCurve γ (h₀ q) (ξ₀ q)) (j / n) := by
    filter_upwards [H, ae_pair hγ hC hC₀ H] with q ⟨m, X⟩ g1
    rw [g1.2, X.curve, X.field, onSphere₁_mul γ X.ne _ X.proper]
  have hm := (map_strip (F := fun x => f (onSphere₁ γ (h x) (quantumCurve γ (h x) (ξ x))) -
      g n fun j => lengthPair γ (h x) (quantumCurve γ (h x) (ξ x)) (j / n)) hD e).1
  rw [← eLpNorm_strip (ν := (volume : Measure I)) hm]
  exact (eLpNorm_congr_ae e).symm

end MoT.Full
