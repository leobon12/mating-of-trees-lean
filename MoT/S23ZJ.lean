import MoT.S23ZE
import MoT.S23ZG
import MoT.S23ZH
import MoT.S23ZI
import QuantumZipper.Proofs.Zipper.WedgeRC3All2
import QuantumZipper.Proofs.Zipper.WedgeShiftInt

/-!
# The first-hit field on the model space and its sample

On `base` the wedge distribution `rawF` stands in the last-zero chart. Seen from the first zero of its radial path it is `hitF`, which has the
law of the first-hit chart (`hit_law`). Almost surely the sample of `hitF` has at all dyadic circles the values of the reference wedge `refW`
rescaled by the same factor (`ae_hit`). For a fixed radial path this is the change of a free field under a fixed dilation and a fixed radial function;
the two sides are measurable, so Fubini's theorem gives the statement on `base`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding H
open QuantumZipper (IsAdmissibleH Hbar H FieldSample evalReg avgReg radius IsRegularWith radius_pos H_subset_Hbar foldedCircle
  wedgeField lateralPart radAvgReg wedgePath Qc foldH dyadicRoundC)
open QuantumZipper.Factorization (coords reconstruct dyadicIndex)
open QuantumZipper.WedgeMeas (resc)
open MoT.S03F1 (kerH IsFree)
open MoT.S10 (smp molT ep smp_free)
open MoT.Anc (Lat)
open MoT.S04L4 (Tme fieldOf measurable_fieldOf radF radZ dil shR)
open scoped NNReal ENNReal Real

namespace MoT.S23Z

/-! ## Fubini's theorem for an equality -/

theorem ae_prod_of_eq {A B : Type} [MeasurableSpace A] [MeasurableSpace B] {μ : Measure A} {ν : Measure B} [SFinite μ] [SFinite ν]
    {f g : A × B → ℝ} (hf : AEMeasurable f (μ.prod ν)) (hg : AEMeasurable g (μ.prod ν))
    (h : ∀ᵐ a ∂μ, ∀ᵐ b ∂ν, f (a, b) = g (a, b)) : ∀ᵐ q ∂μ.prod ν, f q = g q := by
  have hS : MeasurableSet {q | hf.mk f q = hg.mk g q} := measurableSet_eq_fun hf.measurable_mk hg.measurable_mk
  have h1 : ∀ᵐ q ∂μ.prod ν, hf.mk f q = hg.mk g q := by
    refine (Measure.ae_prod_iff_ae_ae hS).2 ?_
    filter_upwards [h, Measure.ae_ae_of_ae_prod hf.ae_eq_mk, Measure.ae_ae_of_ae_prod hg.ae_eq_mk] with a h1 h2 h3
    filter_upwards [h1, h2, h3] with b k1 k2 k3
    exact k2.symm.trans (k1.trans k3)
  filter_upwards [h1, hf.ae_eq_mk, hg.ae_eq_mk] with q k1 k2 k3
  exact k2.trans (k1.trans k3.symm)

/-! ## Circles -/

theorem adm_fc (w : ℂ) {ρ : ℝ} (hρ : 0 < ρ) : IsAdmissibleH (foldedCircle w ρ) := by
  rw [← QuantumZipper.WedgeTK.fc_foldH_eq w ρ]
  exact QuantumZipper.isAdmissibleH_foldedCircle (QuantumZipper.CircleFubini.foldH_mem_Hbar' w) hρ

theorem dilM_fc {s : ℝ} (hs : 0 < s) (w : ℂ) (ρ : ℝ) : dilM s (foldedCircle w ρ) = foldedCircle ((s : ℂ) * w) (s * ρ) :=
  QuantumZipper.WedgeTK.fc_map_mul w ρ hs

/-- The regularized value of a free sample at a fixed circle is its raw value. -/
theorem ae_raw_circ {w : ℂ} {ρ : ℝ} (hρ : 0 < ρ) : ∀ᵐ k ∂pin, evalReg (smp k) (foldedCircle w ρ) = smp k (foldedCircle w ρ) := by
  obtain ⟨G, hG⟩ := QuantumZipper.WedgeTK.exists_isRegVersion (smp_free free_pin measurable_id)
  filter_upwards [hG.reg, hG.raw (foldH w) (QuantumZipper.CircleFubini.foldH_mem_Hbar' w) ρ hρ] with k h1 h2
  have h3 := h1.evalReg_fc w hρ
  refine h3.trans (h2.trans ?_)
  show smp k (foldedCircle (foldH w) ρ) = _
  rw [QuantumZipper.WedgeTK.fc_foldH_eq]

theorem log_mul_norm {s : ℝ} (hs : 0 < s) {z : ℂ} (hz : z ≠ 0) : Real.log ‖(s : ℂ) * z‖ = Real.log ‖z‖ + Real.log s := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, Real.log_mul hs.ne' (norm_ne_zero_iff.2 hz), add_comm]

/-- Dilation of a field with a radial function added. -/
theorem chg_add_rad (γ : ℝ) {s : ℝ} (hs : 0 < s) (h : HField) (q q' : C(ℝ, ℝ)) (hq : ∀ t, q' t = q (t + Real.log s)) :
    chg γ hWin (mulChart (s : ℂ)) (h + regular hWin fun z => q (Real.log ‖z‖)) =
      chg γ hWin (mulChart (s : ℂ)) h + regular hWin fun z => q' (Real.log ‖z‖) := by
  refine Lib.N25_2.fld_ext fun φ => ?_
  have hc : Conf (mulChart (s : ℂ)) hWin hWin := S03F3.conf_smul hs
  obtain ⟨ψ, hψ, -⟩ := Lib.N21_2Fin.exists_push hc.diff hc.inj hc.maps φ
  have e1 : ∀ T : HField, chg γ hWin (mulChart (s : ℂ)) T φ = T ψ + ∫ z, corr γ (mulChart (s : ℂ)) z * φ z := fun T => by
    unfold chg
    exact hψ.apply hc.diff hc.inj hc.maps (hc.corr_cont γ) T
  have e2 : ∫ z, q (Real.log ‖z‖) * ψ z = ∫ z, q' (Real.log ‖z‖) * φ z := by
    refine (hψ.integral hc.diff hc.inj hc.maps fun z => q (Real.log ‖z‖)).trans (integral_congr_ae ?_)
    filter_upwards [Measure.ae_ne volume (0 : ℂ)] with z hz
    show q (Real.log ‖(s : ℂ) * z‖) * φ z = _
    rw [log_mul_norm hs hz, hq]
  rw [S03S2.add_app, e1, e1, S03S2.add_app, S03S2.reg_apply (S03F3.radFld_loc.1 q), S03S2.reg_apply (S03F3.radFld_loc.1 q'), e2]
  ring

/-- The value of a rescaled sample at a probability measure. -/
theorem rescale_apply (x : FieldSample) (Q₀ : ℝ) {s : ℝ} (hs : 0 < s) (μ : Measure ℂ) [IsProbabilityMeasure μ] :
    QuantumZipper.rescale x Q₀ s μ = evalReg x (dilM s μ) + Q₀ * Real.log s := by
  have e : ∀ z : ℂ, Real.log ‖deriv (fun z : ℂ => (s : ℂ) * z) z‖ = Real.log s := fun z => by
    have : deriv (fun z : ℂ => (s : ℂ) * z) z = s := by simp
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  show evalReg x (μ.map fun z => (s : ℂ) * z) + Q₀ * ∫ z, Real.log ‖deriv (fun z : ℂ => (s : ℂ) * z) z‖ ∂μ = _
  simp only [e, integral_const, probReal_univ, one_smul]
  rfl

/-! ## The first-hit field -/

variable {γ α : ℝ}

/-- The first zero of the radial path of the wedge. -/
def tP (γ α : ℝ) (q : Base) : ℝ := fz (pth (Qc γ - α) q.1)

/-- The wedge distribution seen from the first zero of its radial path. -/
def hitF (γ α : ℝ) (q : Base) : HField := chg γ hWin (mulChart ((Real.exp (tP γ α q) : ℝ) : ℂ)) (rawF γ α q)

theorem measurable_tP (γ α : ℝ) : Measurable (tP γ α) := measurable_fz.comp ((measurable_pth _).comp measurable_fst)

theorem shift_neg_zero (h : HField) : shift h (-0) = h := Lib.N25_2.fld_ext fun φ => by
  rw [S04L4.shift_apply, neg_zero, zero_mul, add_zero]

/-- **The law of the first-hit field.** -/
theorem hit_law (hα : α < Qc γ) : AEMeasurable (hitF γ α) base ∧
    base.map (hitF γ α) = ((radF 2 (Qc γ - α)).prod (gaussField hWin latH)).map (fieldOf γ) := by
  have hv : Lat hWin latH 2 := .strip
  have hd : 0 < Qc γ - α := sub_pos.2 hα
  obtain ⟨m0, h0⟩ := rawF_law hα
  have hT : ∀ᵐ f ∂radZ 2 (Qc γ - α), Tme f := S04L4.ae_tme_Z 2 (Qc γ - α)
  obtain ⟨-, m1, h1, -⟩ := latR_spec
  have hTp : ∀ᵐ p ∂wiener.prod wiener, Tme (pth (Qc γ - α) p) := by
    rw [← pth_law hα] at hT
    exact ae_of_ae_map (measurable_pth _).aemeasurable hT
  have m2 : Measurable fun q : Base => (pth (Qc γ - α) q.1, m1.mk _ q.2) :=
    ((measurable_pth _).comp measurable_fst).prodMk (m1.measurable_mk.comp measurable_snd)
  have h2 : MeasurePreserving (fun q : Base => (pth (Qc γ - α) q.1, m1.mk _ q.2)) base ((radZ 2 (Qc γ - α)).prod (gaussField hWin latH)) := by
    refine ⟨m2, ?_⟩
    have h3 := Measure.map_prod_map (wiener.prod wiener) pin (measurable_pth (Qc γ - α)) m1.measurable_mk
    rw [pth_law hα, ← Measure.map_congr m1.ae_eq_mk, h1] at h3
    exact h3.symm
  have h3 := (S04L4.mp_skew hv (mp_recF two_pos hd) measurable_fz).comp h2
  have e : hitF γ α =ᵐ[base] fieldOf γ ∘ ((fun q : C(ℝ, ℝ) × HField => (recF q.1, dil hWin (fz q.1) q.2)) ∘
      fun q : Base => (pth (Qc γ - α) q.1, m1.mk _ q.2)) := by
    have e1 : ∀ᵐ q ∂base, Tme (pth (Qc γ - α) q.1) := Measure.quasiMeasurePreserving_fst.ae hTp
    have e2 : ∀ᵐ q ∂base, latWith latR q.2 = m1.mk _ q.2 := Measure.quasiMeasurePreserving_snd.ae m1.ae_eq_mk
    filter_upwards [e1, e2] with q a b
    have e3 : rawF γ α q = fieldOf γ (pth (Qc γ - α) q.1, m1.mk _ q.2) := by
      unfold rawF S04L4.fieldOf
      rw [b]
      exact (ite_eq_left a).symm
    have e4 := S04L4.fieldOf_chart γ hv a (fz (pth (Qc γ - α) q.1)) 0 (m1.mk _ q.2)
    rw [shift_neg_zero, ← e3] at e4
    exact e4
  refine ⟨((measurable_fieldOf γ).comp h3.measurable).aemeasurable.congr e.symm, ?_⟩
  rw [Measure.map_congr e, ← Measure.map_map (measurable_fieldOf γ) h3.measurable, h3.map_eq]

/-! ## Growth of the radial function -/

theorem linG_of {q : C(ℝ, ℝ)} (h : ∃ K M : ℝ, 0 ≤ M ∧ ∀ s, 0 ≤ s → |q (-s)| ≤ K + M * s) : LinG q := fun a => by
  obtain ⟨K, M, hM, h⟩ := h
  obtain ⟨K', hK'⟩ := QuantumZipper.F1.exists_bound_ge (f := fun τ => q (-τ)) (q.continuous.comp continuous_neg) h hM (-a)
  refine ⟨K', M, hM, fun s hs => ?_⟩
  have := hK' (-s) (neg_le_neg hs)
  simpa only [neg_neg, abs_neg] using this

theorem ae_path : ∀ᵐ q ∂base, ∀ x, refA γ α (-x) q = pth (Qc γ - α) q.1 x :=
  Measure.quasiMeasurePreserving_fst.ae (ae_wedge α (Qc γ))

theorem ae_rad : ∀ᵐ q ∂base, ∀ x, radAvgReg (smp q.2) (Real.exp x) = latR q.2 x :=
  Measure.quasiMeasurePreserving_snd.ae (rad_all free_pin measurable_id latR_spec.2.2.2)

theorem ae_linG : ∀ᵐ q ∂base, LinG (rr γ α q) := by
  filter_upwards [ae_path (γ := γ) (α := α), ae_rad, QuantumZipper.F1.ae_growth_radAvgReg smp_base,
    QuantumZipper.F1.ae_growth_wedge (refA_process γ α)] with q h1 h2 h3 h4
  have k1 : LinG (pth (Qc γ - α) q.1) := linG_of (by
    obtain ⟨K, M, hM, h⟩ := h4
    refine ⟨K, M, hM, fun s hs => ?_⟩
    rw [← h1 (-s), neg_neg]; exact h s hs)
  have k2 : LinG (latR q.2) := linG_of (by
    obtain ⟨K, M, hM, h⟩ := h3
    refine ⟨K, M, hM, fun s hs => ?_⟩
    rw [← h2 (-s)]; exact h s hs)
  have k3 := (k1.add k2.neg).add (linG_affine (-Q γ) 0)
  have e : (fun s => pth (Qc γ - α) q.1 s + -latR q.2 s + (-Q γ * s + 0)) = rr γ α q := funext fun s => by
    show _ = pth (Qc γ - α) q.1 s - latR q.2 s - Q γ * s
    ring
  rwa [e] at k3

/-! ## The two samples at one circle -/

/-- The reference wedge at a circle. -/
theorem refW_circ {q : Base} (h1 : ∀ x, refA γ α (-x) q = pth (Qc γ - α) q.1 x) (h2 : ∀ x, radAvgReg (smp q.2) (Real.exp x) = latR q.2 x)
    {w : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (h3 : evalReg (smp q.2) (foldedCircle w ρ) = smp q.2 (foldedCircle w ρ))
    (h4 : Integrable (fun u => radAvgReg (smp q.2) ‖u‖) (foldedCircle w ρ))
    (h5 : Integrable (fun u => refA γ α (-Real.log ‖u‖) q) (foldedCircle w ρ)) :
    refW γ α q (foldedCircle w ρ) = smp q.2 (foldedCircle w ρ) + ∫ z, rr γ α q (Real.log ‖z‖) ∂foldedCircle w ρ := by
  have hl : Integrable (fun u : ℂ => Qc γ * -Real.log ‖u‖) (foldedCircle w ρ) :=
    (QuantumZipper.CoordReg.integrable_log_norm_foldedCircle w ρ).neg.const_mul _
  have e : ∫ z, rr γ α q (Real.log ‖z‖) ∂foldedCircle w ρ =
      (∫ z, (Qc γ * -Real.log ‖z‖ + refA γ α (-Real.log ‖z‖) q) ∂foldedCircle w ρ) - ∫ z, radAvgReg (smp q.2) ‖z‖ ∂foldedCircle w ρ := by
    have h7 : Integrable (fun u : ℂ => Qc γ * -Real.log ‖u‖ + refA γ α (-Real.log ‖u‖) q) (foldedCircle w ρ) := hl.add h5
    rw [← integral_sub h7 h4]
    refine integral_congr_ae ?_
    filter_upwards [QuantumZipper.F1.ae_ne_zero_fc w hρ] with z hz
    have h6 := h2 (Real.log ‖z‖)
    rw [Real.exp_log (norm_pos_iff.2 hz)] at h6
    show pth (Qc γ - α) q.1 (Real.log ‖z‖) - latR q.2 (Real.log ‖z‖) - Qc γ * Real.log ‖z‖ =
      Qc γ * -Real.log ‖z‖ + refA γ α (-Real.log ‖z‖) q - radAvgReg (smp q.2) ‖z‖
    rw [h1, h6]
    ring
  rw [e]
  show evalReg (smp q.2) (foldedCircle w ρ) - (∫ z, radAvgReg (smp q.2) ‖z‖ ∂foldedCircle w ρ) +
    ∫ z, (Qc γ * -Real.log ‖z‖ + refA γ α (-Real.log ‖z‖) q) ∂foldedCircle w ρ = _
  rw [h3]
  ring

/-- **The sample of the dilated wedge distribution at one circle**, when the dilation is well behaved there. -/
theorem smp_circ {q : Base} {s : ℝ} (hs : 0 < s) (hg : LinG (rr γ α q)) {w : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hc : Tendsto (fun n => chg γ hWin (mulChart (s : ℂ)) q.2 (molT (foldedCircle w ρ) (ep (foldedCircle w ρ) n))) atTop
      (𝓝 (smp q.2 (dilM s (foldedCircle w ρ)) + Q γ * Real.log s * (foldedCircle w ρ univ).toReal))) :
    smp (chg γ hWin (mulChart (s : ℂ)) (rawF γ α q)) (foldedCircle w ρ) =
      smp q.2 (foldedCircle ((s : ℂ) * w) (s * ρ)) + (∫ z, rr γ α q (Real.log ‖z‖) ∂foldedCircle ((s : ℂ) * w) (s * ρ)) +
        Q γ * Real.log s := by
  obtain ⟨r, hr⟩ : ∃ r : C(ℝ, ℝ), ∀ t, r t = rr γ α q (t + Real.log s) := ⟨⟨fun t => rr γ α q (t + Real.log s), by fun_prop⟩, fun _ => rfl⟩
  have hgr : LinG r := by
    have : (r : ℝ → ℝ) = fun t => rr γ α q (t + Real.log s) := funext hr
    rw [this]; exact hg.shift _
  have h := smp_add_rad (adm_fc w hρ) (QuantumZipper.CoordReg.integrable_log_norm_foldedCircle w ρ) (QuantumZipper.F1.ae_ne_zero_fc w hρ) r hgr hc
  have e : ∫ z, rr γ α q (Real.log ‖z‖) ∂foldedCircle ((s : ℂ) * w) (s * ρ) = ∫ z, r (Real.log ‖z‖) ∂foldedCircle w ρ := by
    refine (QuantumZipper.F1.integral_fc_mul hs w ρ fun z => rr γ α q (Real.log ‖z‖)).trans (integral_congr_ae ?_)
    filter_upwards [QuantumZipper.F1.ae_ne_zero_fc w hρ] with z hz
    show rr γ α q (Real.log ‖(s : ℂ) * z‖) = _
    rw [log_mul_norm hs hz, hr]
  rw [rawF_eq, chg_add_rad γ hs q.2 (rr γ α q) r hr, h, e, dilM_fc hs, measure_univ, ENNReal.toReal_one]
  ring

theorem aem_rescW (γ α : ℝ) (μ : Measure ℂ) [SFinite μ] :
    AEMeasurable (fun q => QuantumZipper.rescale (refW γ α q) (Qc γ) (Real.exp (tP γ α q)) μ) base := by
  have h1 : AEMeasurable (fun q => coords (refW γ α q)) base :=
    QuantumZipper.WedgeMeas.aemeasurable_coords_wedgeField smp_base.measurable_coord (refA_process γ α)
  have h2 : AEMeasurable (fun q => (coords (refW γ α q), Real.exp (tP γ α q))) base :=
    h1.prodMk (Real.measurable_exp.comp (measurable_tP γ α)).aemeasurable
  refine ((QuantumZipper.WedgeMeas.measurable_resc_apply (Qc γ) μ).comp_aemeasurable h2).congr (ae_of_all _ fun q => ?_)
  exact congrFun (QuantumZipper.Factorization.coordChange_congr (QuantumZipper.Factorization.avgReg_reconstruct_coords (refW γ α q)) _ _) μ

/-- **One circle.** -/
theorem ae_circ (hα : α < Qc γ) (w : ℂ) {ρ : ℝ} (hρ : 0 < ρ) : ∀ᵐ q ∂base,
    smp (hitF γ α q) (foldedCircle w ρ) = QuantumZipper.rescale (refW γ α q) (Qc γ) (Real.exp (tP γ α q)) (foldedCircle w ρ) := by
  have m1 : AEMeasurable (fun q => smp (hitF γ α q) (foldedCircle w ρ)) base :=
    (S10.measurable_smp (foldedCircle w ρ)).comp_aemeasurable (hit_law hα).1
  refine ae_prod_of_eq m1 (aem_rescW γ α (foldedCircle w ρ)) ?_
  have a1 := Measure.ae_ae_of_ae_prod (ae_path (γ := γ) (α := α))
  have a2 := Measure.ae_ae_of_ae_prod ae_rad
  have a3 := Measure.ae_ae_of_ae_prod (ae_linG (γ := γ) (α := α))
  have a4 := Measure.ae_ae_of_ae_prod
    (QuantumZipper.F1.wedgeRC3AllStmt_holds γ α base _ _ smp_base (refA_process γ α) (indep_base γ α))
  have a5 := Measure.ae_ae_of_ae_prod
    (QuantumZipper.F1.wedgeCircleIntStmt_holds γ α base _ _ smp_base (refA_process γ α) (indep_base γ α))
  filter_upwards [a1, a2, a3, a4, a5] with p b1 b2 b3 b4 b5
  obtain ⟨s, hs⟩ : ∃ s, s = Real.exp (fz (pth (Qc γ - α) p)) := ⟨_, rfl⟩
  have hs0 : 0 < s := hs ▸ Real.exp_pos _
  have hsρ : 0 < s * ρ := mul_pos hs0 hρ
  filter_upwards [b1, b2, b3, b4, b5, ae_tendsto_dil free_pin γ hs0 (adm_fc w hρ), ae_raw_circ (w := (s : ℂ) * w) hsρ] with k c1 c2 c3 c4 c5 c6 c7
  have e1 : hitF γ α (p, k) = chg γ hWin (mulChart (s : ℂ)) (rawF γ α (p, k)) := by rw [hs]; rfl
  have e2 : Real.exp (tP γ α (p, k)) = s := hs.symm
  have h1 := smp_circ (q := (p, k)) hs0 c3 hρ c6
  have h2 := refW_circ (q := (p, k)) c1 c2 hsρ c7 (c5 _ _ hsρ).1 (c5 _ _ hsρ).2
  have h3 : evalReg (refW γ α (p, k)) (foldedCircle ((s : ℂ) * w) (s * ρ)) = refW γ α (p, k) (foldedCircle ((s : ℂ) * w) (s * ρ)) := c4 _ _ hsρ
  show smp (hitF γ α (p, k)) (foldedCircle w ρ) = QuantumZipper.rescale (refW γ α (p, k)) (Qc γ) (Real.exp (tP γ α (p, k))) (foldedCircle w ρ)
  rw [e1, e2, h1, rescale_apply _ _ hs0, dilM_fc hs0, h3, h2]
  rfl

/-- **The sample of the first-hit field is the rescaled wedge** at all dyadic circles, hence for all regularized averages. -/
theorem ae_hit (hα : α < Qc γ) : ∀ᵐ q ∂base,
    coords (smp (hitF γ α q)) = coords (QuantumZipper.rescale (refW γ α q) (Qc γ) (Real.exp (tP γ α q))) := by
  have h : ∀ᵐ q ∂base, ∀ i : ℕ, smp (hitF γ α q) (foldedCircle (dyadicIndex i).1 (radius (dyadicIndex i).2)) =
      QuantumZipper.rescale (refW γ α q) (Qc γ) (Real.exp (tP γ α q)) (foldedCircle (dyadicIndex i).1 (radius (dyadicIndex i).2)) :=
    ae_all_iff.2 fun i => ae_circ hα _ (radius_pos _)
  filter_upwards [h] with q hq
  exact funext hq

theorem avg_of_coords {x y : FieldSample} (h : coords x = coords y) : avgReg x = avgReg y := by
  rw [← QuantumZipper.Factorization.avgReg_reconstruct_coords x, h, QuantumZipper.Factorization.avgReg_reconstruct_coords]

end MoT.S23Z
