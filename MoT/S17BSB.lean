import MoT.S17BSA
import MoT.S17BRB
import MoT.Pf.S17_N7c

/-!
# S17BS, second part: `S17BS.n17_7_check`

`turn (r, c)` is the curve `c` dilated by `e^{-r}`, in area time, as a Borel function of `(r, c)`; for each `r` it keeps the law of the curve
(17.N17.2). With `r` the frame of `h + b`, which does not depend on the curve, the new pair is again a coupling, independent of `b`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical
open MoT.Sfc
open IGBlueprint.Lib.N32_2Fin (pole_iff)
open IGBlueprint.Lib.N32_3Fin (Gd meas_gd cur meas_cur)

namespace MoT.S17BS

open MoT.S17BR (pairLaw pair_law coupled_of_law cone_prob pair_prob)
open MoT.Pf.S17_N7 (dil Moves ae_moves good_shift good_dil clocked_dil)

/-- The curve dilated by `e^{-r}`, in area time. -/
def turn (p : ℝ × Contour) : Contour :=
  ⟨fun t => ((Real.exp p.1 : ℝ) : ℂ)⁻¹ * cur (Complex.normSq ((Real.exp p.1 : ℝ) : ℂ) * t) p.2⟩

theorem exp_ne' (r : ℝ) : ((Real.exp r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos r).ne'

theorem gd_of_atArea {c : Contour} (h : c.atArea) : c ∈ Gd :=
  S17BR.Timed.gd ⟨c, OrderIso.refl ℝ, h, rfl, rfl⟩

theorem turn_eq {c : Contour} (h : c ∈ Gd) (r : ℝ) : turn (r, c) = dil ((Real.exp r : ℝ) : ℂ) c := by
  refine congrArg Contour.mk (funext fun t => ?_)
  show _ * cur _ c = _ * c.η _
  rw [show cur (Complex.normSq ((Real.exp r : ℝ) : ℂ) * t) c = c.η (Complex.normSq ((Real.exp r : ℝ) : ℂ) * t) from ite_eq_left h]

theorem continuous_turn (p : ℝ × Contour) : Continuous (turn p).η := by
  obtain ⟨r, c⟩ := p
  by_cases h : c ∈ Gd
  · have e : (turn (r, c)).η = fun t => ((Real.exp r : ℝ) : ℂ)⁻¹ * c.η (Complex.normSq ((Real.exp r : ℝ) : ℂ) * t) := by
      rw [turn_eq h]; rfl
    rw [e]
    exact continuous_const.mul (h.1.1.comp (continuous_const.mul continuous_id))
  · have e : (turn (r, c)).η = fun _ => 0 := funext fun t => by
      show _ * cur _ c = 0
      rw [show cur (Complex.normSq ((Real.exp r : ℝ) : ℂ) * t) c = 0 from ite_eq_right h, mul_zero]
    rw [e]; exact continuous_const

theorem measurable_turn : Measurable turn := by
  refine MoT.Pf.S17_N17_2.meas_contour _ (fun t => ?_) ?_
  · have h1 : Measurable fun p : ℝ × Contour => ((Real.exp p.1 : ℝ) : ℂ) :=
      Complex.measurable_ofReal.comp (Real.measurable_exp.comp measurable_fst)
    have h2 : Measurable fun p : ℝ × Contour => Complex.normSq ((Real.exp p.1 : ℝ) : ℂ) * t :=
      (Complex.continuous_normSq.measurable.comp h1).mul_const t
    exact h1.inv.mul (meas_cur.comp (h2.prodMk measurable_snd))
  · have : (fun p : ℝ × Contour => decide (Continuous (turn p).η)) = fun _ => true :=
      funext fun p => decide_eq_true (continuous_turn p)
    rw [this]; exact measurable_const

theorem curve_atArea {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : ∀ᵐ c ∂curveLaw γ, c.atArea :=
  (MoT.Pf.S17_N1.n17_1 γ hγ).mono fun _ h => h.1

theorem turn_law {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (r : ℝ) : (curveLaw γ).map (fun c => turn (r, c)) = curveLaw γ := by
  refine Eq.trans (Measure.map_congr ?_) (MoT.Pf.S17_N17_2.curveLaw_dilate γ hγ _ (inv_ne_zero (exp_ne' r))).2
  filter_upwards [curve_atArea hγ] with c hc
  rw [turn_eq (gd_of_atArea hc), clocked_dil hc (exp_ne' r)]

/-- The constant, the new field, the new curve. -/
def step (γ : ℝ) (p : ℝ × (PlaneField × Contour)) : ℝ × (PlaneField × Contour) :=
  (p.1, (nrm γ (p.1, p.2.1), turn (frm γ (p.1, p.2.1), p.2.2)))

theorem mp_step {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
    MeasurePreserving (step γ) (ρ.prod (pairLaw γ)) (ρ.prod (pairLaw γ)) := by
  have := cone_prob hγ
  have := MoT.Pf.S17_N17_3b.curve_prob hγ
  have h1 : MeasurePreserving (fun p : ℝ × PlaneField => (p.1, nrm γ (p.1, p.2))) (ρ.prod (coneField γ (4 - γ ^ 2)))
      (ρ.prod (coneField γ (4 - γ ^ 2))) :=
    (MeasurePreserving.id ρ).skew_product (g := fun c g => nrm γ (c, g)) (measurable_nrm γ) (ae_of_all _ (nrm_law hγ))
  have h2 := h1.skew_product (μc := curveLaw γ) (μd := curveLaw γ) (g := fun p c => turn (frm γ p, c))
    (measurable_turn.comp (((measurable_frm γ).comp measurable_fst).prodMk measurable_snd)) (ae_of_all _ fun p => turn_law hγ _)
  have h3 := measurePreserving_prodAssoc ρ (coneField γ (4 - γ ^ 2)) (curveLaw γ)
  exact h3.comp (h2.comp h3.symm)

variable {Ω : Type} [MeasurableSpace Ω]

/-- **17.N17.7**, our form (`S17BS.n17_7_check`). The factor is `e^S`, with `S` the first zero of the radial part of `h + b`. -/
theorem n17_7 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ)
    (b : Ω → ℝ) (hb : AEMeasurable b P) (hi : IndepFun b (fun x => (h x, ξ x)) P) :
    ∃ (h' : Ω → PlaneField) (ξ' : Ω → Contour) (s : Ω → ℝ), Coupled γ P h' ξ' ∧ AEMeasurable s P ∧ (∀ x, 0 < s x) ∧
      IndepFun b (fun x => (h' x, ξ' x)) P ∧
      ∀ᵐ x ∂P, quantumCurve γ (shift (h x) (b x)) (ξ x) =
          retime (quantumCurve γ (h x) (ξ x)) (fun t => Real.exp (-(γ * b x)) * t) ∧
        (shift (h x) (b x), quantumCurve γ (shift (h x) (b x)) (ξ x)) =
          similar γ (s x : ℂ) (h' x, quantumCurve γ (h' x) (ξ' x)) := by
  have := hC.prob
  have := pair_prob hγ
  have hlaw := pair_law hC
  have : IsProbabilityMeasure (P.map b) := inferInstance
  have hjm : AEMeasurable (fun x => (b x, (h x, ξ x))) P := hb.prodMk hlaw.1
  have hj : P.map (fun x => (b x, (h x, ξ x))) = (P.map b).prod (pairLaw γ) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hb hlaw.1).1 hi, hlaw.2]
  have hS := mp_step hγ (P.map b)
  set S : Ω → ℝ := fun x => frm γ (b x, h x) with hSd
  set W : Ω → PlaneField × Contour := fun x => (nrm γ (b x, h x), turn (S x, ξ x)) with hWd
  have hW : AEMeasurable (fun x => (b x, W x)) P := hS.measurable.comp_aemeasurable hjm
  have hWl : P.map (fun x => (b x, W x)) = (P.map b).prod (pairLaw γ) := by
    have e := AEMeasurable.map_map_of_aemeasurable hS.measurable.aemeasurable hjm
    rw [hj, hS.map_eq] at e
    exact e.symm
  have hWm : AEMeasurable W P := measurable_snd.comp_aemeasurable hW
  have hW2 : P.map W = pairLaw γ := by
    have e := AEMeasurable.map_map_of_aemeasurable (g := Prod.snd) measurable_snd.aemeasurable hW
    rw [hWl] at e
    exact e.symm.trans measurePreserving_snd.map_eq
  refine ⟨fun x => (W x).1, fun x => (W x).2, fun x => Real.exp (S x), coupled_of_law hγ ⟨hWm, hW2⟩, ?_, fun x => Real.exp_pos _,
    (indepFun_iff_map_prod_eq_prod_map_map hb hWm).2 (by rw [hWl, hW2]), ?_⟩
  · exact Real.measurable_exp.comp_aemeasurable
      ((measurable_frm γ).comp_aemeasurable (hb.prodMk hC.field.1))
  · have hm : ∀ᵐ x ∂P, Moves γ (h x) := ae_of_ae_map hC.field.1 (by rw [hC.field.2]; exact ae_moves hγ)
    filter_upwards [hm, MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC, MoT.Pf.S17_N17_3.ae_coupled hγ hC] with x h1 h2 h3
    obtain ⟨-, -, -, -, -, τ, hτ, -, -⟩ := h2
    have hg : MoT.Pf.S17_N7.Good γ (h x) (ξ x) := ⟨h3.2.1.1, τ, hτ⟩
    have hs := good_shift h1 hg (b x)
    have ha := exp_ne' (S x)
    have hd := good_dil (h1.shift (b x)) hs.1 ha
    refine ⟨by rw [hs.2, neg_mul], ?_⟩
    have e1 : (W x).1 = chg γ ⊤ (mulChart ((Real.exp (S x) : ℝ) : ℂ)) (shift (h x) (b x)) := act_eq γ _ _
    have e2 : (W x).2 = dil ((Real.exp (S x) : ℝ) : ℂ) (ξ x) := turn_eq (gd_of_atArea h3.2.1) _
    have e3 : quantumCurve γ (W x).1 (W x).2 =
        dilate ((Real.exp (S x) : ℝ) : ℂ)⁻¹ (quantumCurve γ (shift (h x) (b x)) (ξ x)) := by rw [e1, e2]; exact hd.2
    refine Prod.ext ?_ ?_
    · show _ = chg γ ⊤ (mulChart ((Real.exp (S x) : ℝ) : ℂ)⁻¹) (W x).1
      rw [e1, chg_comp γ (conf_mul_plane ha) (conf_mul_plane (inv_ne_zero ha)),
        show mulChart ((Real.exp (S x) : ℝ) : ℂ) ∘ mulChart ((Real.exp (S x) : ℝ) : ℂ)⁻¹ = id from
          funext fun z => mul_inv_cancel_left₀ ha z, chg_id]
    · show _ = dilate ((Real.exp (S x) : ℝ) : ℂ) (quantumCurve γ (W x).1 (W x).2)
      rw [e3]
      exact congrArg Contour.mk (funext fun t => (mul_inv_cancel_left₀ ha _).symm)

end MoT.S17BS
