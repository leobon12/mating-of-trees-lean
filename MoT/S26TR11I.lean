import MoT.S26TR11F
import MoT.S26TR11D

/-!
# 26.Tr11, part I: the paths of the coupling are measurable, and every curve of a timed disk is the solution of the relation `Tm`

`selD`, `tagD`: the path with the time interval of the selected gap, and of the tagged bead of the experiment `n`, read backwards in units of length `R n`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S26TR11

open MoT.Sfc MoT.Lev MoT.Sk24 MoT.Sk26 MoT.Sk26t

/-- The path of a contour as a continuous map, `0` if it is not continuous. -/
def pathC (c : Contour) : C(ℝ, ℂ) := if h : Continuous c.η then ⟨c.η, h⟩ else 0

theorem pathC_apply {c : Contour} (h : Continuous c.η) (t : ℝ) : pathC c t = c.η t := by
  unfold pathC; rw [dite_eq_left h]; rfl

theorem measurable_pathC : Measurable pathC := by
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  have h : Measurable fun c : Contour => (c.η, decide (Continuous c.η)) := comap_measurable _
  have h1 : MeasurableSet {c : Contour | Continuous c.η} := by
    have := (measurable_snd.comp h) (measurableSet_singleton true)
    convert this using 1
    ext c; simp
  have h2 : Measurable fun c : Contour => if Continuous c.η then c.η t else 0 := Measurable.ite h1 (Pf.S19_N19_2.measurable_eta t) measurable_const
  convert h2 using 1
  funext c
  by_cases hc : Continuous c.η
  · rw [pathC_apply hc]; exact (if_pos hc).symm
  · unfold pathC; rw [dite_eq_right hc]; exact (if_neg hc).symm

/-- The path in turned and scaled time. -/
def turnP (r : ℝ) (c : C(ℝ, ℂ)) : C(ℝ, ℂ) := ⟨fun t => c (Side.left.sign * t / r ^ 2), by fun_prop⟩

theorem measurable_turnP (r : ℝ) : Measurable (turnP r) :=
  ContinuousMap.measurable_iff_eval.2 fun t => ContinuousMap.measurable_eval (Side.left.sign * t / r ^ 2)

variable {γ σ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} {ℓ m : ℝ≥0 → Ω → ℝ≥0}
  {v₀ : ℝ≥0} {N : Measure (Ω × ℝ≥0)} {R un : ℕ → ℝ≥0} {Q : Measure (Joint Ω)}

/-- The path and the interval of the selected gap. -/
def selD (γ : ℝ) (h : Ω → PlaneField) (ξ : Ω → Contour) (ℓ : ℝ≥0 → Ω → ℝ≥0) (w : Joint Ω) : Dt :=
  (pathC (quantumCurve γ (h w.1.1) (ξ w.1.1)), invL (path ℓ w.1.1) w.1.2, invR (path ℓ w.1.1) w.1.2 - invL (path ℓ w.1.1) w.1.2)

/-- The path and the interval of a tagged bead. -/
def tagD (γ : ℝ) (h : Ω → PlaneField) (ξ : Ω → Contour) (m : ℝ≥0 → Ω → ℝ≥0) (R : ℝ≥0) (q : Exper Ω) : Dt :=
  (turnP (R : ℝ)⁻¹ (pathC (quantumCurve γ (h q.1.1) (ξ q.1.1))), -(tagClose m (futZ γ h ξ) q / R ^ 2 : ℝ),
    -(tagOpen m (futZ γ h ξ) q / R ^ 2 : ℝ) - -(tagClose m (futZ γ h ξ) q / R ^ 2 : ℝ))

theorem aem_path (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) : AEMeasurable (fun x => pathC (quantumCurve γ (h x) (ξ x))) P := by
  have := hC.prob
  have h1 : P.map (fun x => (h x, ξ x)) = (coneField γ (4 - γ ^ 2)).prod (curveLaw γ) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hC.field.1 hC.curve.1).1 hC.indep, hC.field.2, hC.curve.2]
  have h2 := (MoT.S17BR.n17_6_meas_check γ hγ).1
  rw [← h1] at h2
  exact measurable_pathC.comp_aemeasurable (h2.comp_aemeasurable (hC.field.1.prodMk hC.curve.1))

theorem ac_sel (hγ : γ ∈ Ioo (√2) 2) (hS : Sample γ σ P h ξ ℓ) (hm : MinClock γ P (futZ γ h ξ) m) (hv : 0 < v₀)
    (hN : IsSelected P ℓ (futZ γ h ξ) .left 1 v₀ N) (hQ : IsCoupling P N ℓ m (futZ γ h ξ) R un Q) :
    Q.map (fun w => w.1.1) ≪ P ∧ ∀ n, Q.map (fun w => (w.2 n).1.1) ≪ P := by
  have hf : Measurable fun w : Joint Ω => w.1.1 := measurable_fst.comp measurable_fst
  have hg : ∀ n, Measurable fun w : Joint Ω => (w.2 n).1.1 := fun n =>
    measurable_fst.comp (measurable_fst.comp ((measurable_pi_apply n).comp measurable_snd))
  constructor
  · refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
    rw [Measure.map_apply hf hA]
    exact measure_eq_zero_iff_ae_notMem.2 (S26TRH.transfer hγ hS hm hv hN hQ (measure_eq_zero_iff_ae_notMem.1 h0)).1
  · refine fun n => Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
    rw [Measure.map_apply (hg n) hA]
    exact measure_eq_zero_iff_ae_notMem.2 ((S26TRH.transfer hγ hS hm hv hN hQ (measure_eq_zero_iff_ae_notMem.1 h0)).2.mono fun w hw => hw n)

theorem aem_sel (hγ : γ ∈ Ioo (√2) 2) (hS : Sample γ σ P h ξ ℓ) (hm : MinClock γ P (futZ γ h ξ) m) (hv : 0 < v₀)
    (hN : IsSelected P ℓ (futZ γ h ξ) .left 1 v₀ N) (hQ : IsCoupling P N ℓ m (futZ γ h ξ) R un Q) :
    AEMeasurable (selD γ h ξ ℓ) Q := by
  have hγ' : γ ∈ Ioo (0 : ℝ) 2 := ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩
  have hf : Measurable fun w : Joint Ω => w.1.1 := measurable_fst.comp measurable_fst
  have hNP : N.map Prod.fst ≪ P := S26J2.selected_map_ac hN (S26J2.selInt_ne_zero hγ hS hv)
  have hl : AEMeasurable (fun q : Ω × ℝ≥0 => (invL (path ℓ q.1) q.2, invR (path ℓ q.1) q.2)) (Q.map Prod.fst) := by
    rw [hQ.actual]
    exact (S26J2.aem_invL hS.meas hS.clock hNP).prodMk (S26J2.aem_invR hS.meas hS.clock hNP)
  have h2 := hl.comp_measurable measurable_fst
  have h3 : AEMeasurable (fun w : Joint Ω => pathC (quantumCurve γ (h w.1.1) (ξ w.1.1))) Q :=
    ((aem_path hγ' hS.coupled).mono_ac (ac_sel hγ hS hm hv hN hQ).1).comp_measurable hf
  exact h3.prodMk ((measurable_fst.coe_nnreal_real.comp_aemeasurable h2).prodMk
    ((measurable_snd.coe_nnreal_real.comp_aemeasurable h2).sub (measurable_fst.coe_nnreal_real.comp_aemeasurable h2)))

theorem aem_tag (hγ : γ ∈ Ioo (√2) 2) (hS : Sample γ σ P h ξ ℓ) (hm : MinClock γ P (futZ γ h ξ) m) (hv : 0 < v₀)
    (hN : IsSelected P ℓ (futZ γ h ξ) .left 1 v₀ N) (hQ : IsCoupling P N ℓ m (futZ γ h ξ) R un Q) {O : ℕ → Joint Ω → HField × ℝ}
    (D : TagData γ h ξ m R Q O) (n : ℕ) :
    AEMeasurable (fun w => (tagD γ h ξ m (R n) (w.2 n), (expStart m (futZ γ h ξ) (R n) (w.2 n) : ℝ))) Q := by
  have hγ' : γ ∈ Ioo (0 : ℝ) 2 := ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩
  have he : Measurable fun w : Joint Ω => (w.2 n).1 := measurable_fst.comp ((measurable_pi_apply n).comp measurable_snd)
  obtain ⟨t1, t2⟩ := D.time n
  have h3 : AEMeasurable (fun w : Joint Ω => pathC (quantumCurve γ (h (w.2 n).1.1) (ξ (w.2 n).1.1))) Q :=
    ((aem_path hγ' hS.coupled).mono_ac ((ac_sel hγ hS hm hv hN hQ).2 n)).comp_measurable (measurable_fst.comp he)
  have a1 := ((t1.coe_nnreal_real).div_const ((R n : ℝ) ^ 2)).neg
  have a2 := ((t2.coe_nnreal_real).div_const ((R n : ℝ) ^ 2)).neg
  exact (((measurable_turnP _).comp_aemeasurable h3).prodMk (a2.prodMk (a1.sub a2))).prodMk
    ((((measurable_snd.comp he).aemeasurable.sub t2).div_const _).coe_nnreal_real)

/-- **The curves on the coupling.** Almost surely the selected gap and all tagged beads have timed disks, and their curves are the solutions of `Tm`. -/
theorem curves_ae (hγ : γ ∈ Ioo (√2) 2) (hS : Sample γ σ P h ξ ℓ) (hm : MinClock γ P (futZ γ h ξ) m) (hv : 0 < v₀)
    (hN : IsSelected P ℓ (futZ γ h ξ) .left 1 v₀ N) (hQ : IsCoupling P N ℓ m (futZ γ h ξ) R un Q) {Rec : Measure ℂ → HField}
    (hRec : ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
        ∀ a b : ℝ≥0, IsGap (ancFree (futPath γ (h x) η)) a b →
          ∃ q, IsTimedDisk γ (h x) η a b q ∧ q.2 (b - a) = pole ∧ DiskCurve (b - a) 0 (b - a) q.curve ∧ Rec (qArea γ q.1) = q.1) :
    let η : Ω → Contour := fun x => quantumCurve γ (h x) (ξ x)
    ∀ᵐ w ∂Q, (∃ q, IsSelDisk γ h η ℓ w q ∧ Rec (qArea γ q.1) = q.1) ∧ (∀ q, IsSelDisk γ h η ℓ w q → (∃ G, Tm (selD γ h ξ ℓ w) (G, q.2)) ∧
      ∀ y, Tm (selD γ h ξ ℓ w) y → y.2 = q.2) ∧ ∀ n, (∃ q', IsTagDisk γ h η m (futZ γ h ξ) (R n) (w.2 n) q') ∧
        ∀ q', IsTagDisk γ h η m (futZ γ h ξ) (R n) (w.2 n) q' → (∃ G, Tm (tagD γ h ξ m (R n) (w.2 n)) (G, q'.2)) ∧
          ∀ y, Tm (tagD γ h ξ m (R n) (w.2 n)) y → y.2 = q'.2 := by
  intro η
  have hγ' : γ ∈ Ioo (0 : ℝ) 2 := ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩
  have hprob := hS.coupled.prob
  have tr : ∀ {p : Ω → Prop}, (∀ᵐ x ∂P, p x) → (∀ᵐ w ∂Q, p w.1.1) ∧ ∀ᵐ w ∂Q, ∀ n, p (w.2 n).1.1 :=
    fun hp => S26TRH.transfer hγ hS hm hv hN hQ hp
  have hc := Pf.S17_N17_3.quantum_clock γ hγ' P h ξ hS.coupled
  have hmem : ∀ᵐ w ∂Q, w.1.2 ∈ selLabels (path ℓ w.1.1) (path (futZ γ h ξ) w.1.1) .left 1 v₀ :=
    ae_of_ae_map (f := Prod.fst) measurable_fst.aemeasurable (by rw [hQ.actual]; exact hN.mem)
  filter_upwards [(tr hc).1, (tr hc).2, (tr hS.clock).1, (tr hRec).1, (tr (MoT.S26B.n26_B γ hγ P h ξ hS.coupled)).2, hmem, hQ.bead]
    with w c1 c2 ck hD hB hsel bead
  have hgap : IsGap (ancFree (path (futZ γ h ξ) w.1.1)) (invL (path ℓ w.1.1) w.1.2) (invR (path ℓ w.1.1) w.1.2) := by
    have h0 : (0 : ℝ≥0) ∈ ancFree (path (futZ γ h ξ) w.1.1) := fun s hs h => absurd (hs.trans h.1) (lt_irrefl _)
    have ck' : IsClock (ancFree (path (futZ γ h ξ) w.1.1)) (path ℓ w.1.1) := ck
    rw [SGAP.isGap_iff ck' h0, Pf.S27_G1.clock_invR ck' w.1.2]
    exact ⟨hsel.1, rfl, rfl⟩
  have hc1 : Continuous (η w.1.1).η := c1.2.1.1
  refine ⟨?_, fun q hq => ?_, fun n => ?_⟩
  · obtain ⟨q, hq, -, -, h4⟩ := hD _ _ hgap
    exact ⟨q, hq, h4⟩
  · exact ⟨exists_tm hq (pathC_apply hc1), fun y T => T.eq (pathC_apply hc1) hq⟩
  · have hc2 : Continuous (η (w.2 n).1.1).η := (c2 n).2.1.1
    have hct : ∀ t, turnP (R n : ℝ)⁻¹ (pathC (η (w.2 n).1.1)) t = (turnC .left (R n : ℝ)⁻¹ (η (w.2 n).1.1)).η t :=
      fun t => pathC_apply hc2 _
    refine ⟨?_, fun q hq => ⟨exists_tm hq hct, fun y T => T.eq hct hq⟩⟩
    have hR' : (0 : ℝ) < R n := by exact_mod_cast hQ.scale.1 n
    obtain ⟨d, hd, -⟩ := hB n _ _ (bead n).1 .left (R n : ℝ)⁻¹ (inv_pos.2 hR')
    refine ⟨d, ?_⟩
    have e1 : ∀ t : ℝ, -(t / (R n : ℝ) ^ 2) = -((R n : ℝ)⁻¹ ^ 2 * t) := fun t => by rw [inv_pow]; ring
    show IsTimedDisk _ _ _ _ _ _
    rw [e1, e1]; exact hd

end MoT.S26TR11
