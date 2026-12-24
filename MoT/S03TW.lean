import MoT.Sec03F3
import MoT.S24BRBG

/-!
# 3.F3 and 3.F1 in the words of the files of Half 2: `S03TW.f3_split`, `S03TW.f1_translate`

`S03TW.f3_split` is `S03F3.radial_half`: the radial path `R h` is cut at zero into its two one-sided parts, divided by `√2`; the lateral part is
`h - R h (log ‖z‖)`. `S03TW.f1_translate` is `S24BRB.exists_mean` (the average about the tag is a limit of smooth averages, and the field less this average is the
pinned field). The constant is a limit of centered Gaussians (`gauss_lim`), and it is seen on `{|z| > 1}`, as the smooth averages of the old field about
its own pin tend to zero and live there.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped NNReal ENNReal Real Classical

namespace MoT.S03TW

open Sec3F3

/-! ## 3.F3 -/

/-- The two one-sided paths of a path on the line, divided by `√2`. -/
def halves (X : C(ℝ, ℝ)) : HalfPath × HalfPath :=
  (⟨fun t => (√2)⁻¹ * X t, by fun_prop⟩, ⟨fun t => (√2)⁻¹ * X (-t), by fun_prop⟩)

theorem meas_halves : Measurable halves := by
  refine Measurable.prodMk ?_ ?_
  · rw [ContinuousMap.measurable_iff_eval]
    exact fun t => (continuous_eval_const (t : ℝ)).measurable.const_mul _
  · rw [ContinuousMap.measurable_iff_eval]
    exact fun t => (continuous_eval_const (-(t : ℝ))).measurable.const_mul _

theorem radial_halves (X : C(ℝ, ℝ)) : Sec3F3.radial (halves X) = fun z => X (Real.log ‖z‖) := by
  have h2 : √2 ≠ 0 := by positivity
  funext z
  unfold Sec3F3.radial
  split_ifs with h
  · show √2 * ((√2)⁻¹ * X ((Real.log ‖z‖).toNNReal : ℝ)) = _
    rw [Real.coe_toNNReal _ h, mul_inv_cancel_left₀ h2]
  · show √2 * ((√2)⁻¹ * X (-((-Real.log ‖z‖).toNNReal : ℝ))) = _
    rw [Real.coe_toNNReal _ (by linarith [not_le.1 h]), neg_neg, mul_inv_cancel_left₀ h2]

theorem meas_radFld : Measurable (S03F3.radFld hWin) := by
  refine Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_
  have e : (fun X => S03F3.radFld hWin X φ) = fun X : C(ℝ, ℝ) => ∫ z, X (Real.log ‖z‖) * φ z :=
    funext fun X => Lib.N25_2.regular_apply (S03F3.loc_half X) φ
  rw [e]
  exact S03F3.GPath.meas_int (Real.measurable_log.comp measurable_norm) φ.continuous.measurable

theorem map_halves : (S03F3.radLaw 2).map halves = wiener.prod wiener := by
  have h0 : ∀ᵐ w ∂wiener, (w : HalfPath) 0 = 0 := isWiener_wiener.eval_zero_ae_eq_zero
  have p1 : MeasurePreserving (fun b : TwoSided => b.1) twoSided wiener := measurePreserving_fst
  have p2 : MeasurePreserving (fun b : (Fin 3 → HalfPath) × (Fin 3 → HalfPath) => b.1 0)
      ((Measure.pi fun _ => wiener).prod (Measure.pi fun _ => wiener)) wiener :=
    (measurePreserving_eval (fun _ : Fin 3 => wiener) 0).comp measurePreserving_fst
  have p : MeasurePreserving (fun b : TwoSided => (b.1, b.2.1 0)) twoSided (wiener.prod wiener) :=
    (MeasurePreserving.id wiener).prod p2
  have a1 := p1.quasiMeasurePreserving.ae h0
  have a2 : ∀ᵐ b ∂twoSided, b.2.1 0 0 = 0 := (p2.comp measurePreserving_snd).quasiMeasurePreserving.ae h0
  have h2 : √2 ≠ 0 := by positivity
  rw [S03F3.radLaw, Measure.map_map meas_halves (S03F3.measurable_radPath 2), ← p.map_eq]
  refine Measure.map_congr ?_
  filter_upwards [a1, a2] with b h1 h3
  refine Prod.ext ?_ ?_
  · ext t
    show (√2)⁻¹ * (√2 * ((b.1 (t : ℝ).toNNReal - b.1 0) + (b.2.1 0 (-(t : ℝ)).toNNReal - b.2.1 0 0))) = b.1 t
    rw [inv_mul_cancel_left₀ h2, Real.toNNReal_coe, Real.toNNReal_of_nonpos (by simp : -(t : ℝ) ≤ 0), h1, h3]
    ring
  · ext t
    show (√2)⁻¹ * (√2 * ((b.1 (-(t : ℝ)).toNNReal - b.1 0) + (b.2.1 0 (- -(t : ℝ)).toNNReal - b.2.1 0 0))) = b.2.1 0 t
    rw [inv_mul_cancel_left₀ h2, neg_neg, Real.toNNReal_coe, Real.toNNReal_of_nonpos (by simp : -(t : ℝ) ≤ 0), h1, h3]
    ring

theorem pinned_eq : pinned = Sk24t.freeH := rfl

theorem f3_split : ∃ Φ : HField → (HalfPath × HalfPath) × HField, Measurable Φ ∧
      pinned.map Φ = (wiener.prod wiener).prod (gaussField hWin latH) ∧
      ∀ᵐ h ∂pinned, h = (Φ h).2 + regular hWin (MoT.Sec3F3.radial (Φ h).1) := by
  obtain ⟨R, mR, hR⟩ := S03F3.radial_half
  obtain ⟨⟨h1, h2⟩, -⟩ := hR S24BRB.gauss_id
  have mY : Measurable fun h : HField => h - S03F3.radFld hWin (R h) := by
    refine Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_
    exact (LQGMetric.measurable_distOn_apply φ).sub ((LQGMetric.measurable_distOn_apply φ).comp (meas_radFld.comp mR))
  have hP : IsProbabilityMeasure (S03F3.radLaw 2) := (S03F3.radLaw_spec zero_le_two).1
  have hL : IsProbabilityMeasure (gaussField hWin latH) := (S03F3.gauss_self S03F3.exists_latH).1
  refine ⟨fun h => (halves (R h), h - S03F3.radFld hWin (R h)), (meas_halves.comp mR).prodMk mY, ?_, Eventually.of_forall fun h => ?_⟩
  · have e : (fun h : HField => (halves (R h), h - S03F3.radFld hWin (R h))) =
        Prod.map halves id ∘ fun h : HField => (R h, h - S03F3.radFld hWin (R h)) := rfl
    rw [e, ← Measure.map_map (meas_halves.prodMap measurable_id) (mR.prodMk mY), pinned_eq]
    refine (congrArg (Measure.map (Prod.map halves id)) h2).trans ?_
    rw [← Measure.map_prod_map _ _ meas_halves measurable_id, map_halves, Measure.map_id]
  · show h = h - S03F3.radFld hWin (R h) + regular hWin (Sec3F3.radial (halves (R h)))
    rw [radial_halves]
    exact (sub_add_cancel h _).symm

/-! ## 3.F1 -/

/-- An almost sure limit of centered Gaussian variables is a centered Gaussian variable. -/
theorem gauss_lim {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {Y : Ω → ℝ} {v : ℕ → ℝ≥0}
    (hX : ∀ n, AEMeasurable (X n) P) (hY : AEMeasurable Y P) (hl : ∀ n, P.map (X n) = gaussianReal 0 (v n))
    (hc : ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (Y ω))) : ∃ V : ℝ≥0, P.map Y = gaussianReal 0 V := by
  have : IsProbabilityMeasure (P.map Y) := inferInstance
  have key : ∀ t : ℝ, Tendsto (fun n => ((Real.exp (-(v n * t ^ 2 / 2)) : ℝ) : ℂ)) atTop (𝓝 (charFun (P.map Y) t)) := by
    intro t
    have h1 : ∀ n, ((Real.exp (-(v n * t ^ 2 / 2)) : ℝ) : ℂ) = ∫ ω, Complex.exp (t * X n ω * Complex.I) ∂P := fun n => by
      rw [← integral_map (φ := X n) (f := fun x : ℝ => Complex.exp (t * x * Complex.I)) (hX n) (by fun_prop), ← charFun_apply_real, hl n,
        charFun_gaussianReal]
      push_cast
      congr 1; ring
    simp only [h1]
    rw [charFun_apply_real, integral_map hY (by fun_prop)]
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => ?_) (integrable_const _) (fun n => ae_of_all _ fun ω => ?_) ?_
    · exact ((by fun_prop : Measurable fun x : ℝ => Complex.exp (t * x * Complex.I)).comp_aemeasurable (hX n)).aestronglyMeasurable
    · rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
    · filter_upwards [hc] with ω h
      exact ((by fun_prop : Continuous fun x : ℝ => Complex.exp (t * x * Complex.I)).tendsto _).comp h
  have hre : ∀ t : ℝ, Tendsto (fun n => Real.exp (-(v n * t ^ 2 / 2))) atTop (𝓝 (charFun (P.map Y) t).re) := fun t => by
    have := (Complex.continuous_re.tendsto _).comp (key t)
    simpa only [Function.comp_def, Complex.ofReal_re] using this
  obtain ⟨t, ht, hpos⟩ : ∃ t : ℝ, t ≠ 0 ∧ 0 < (charFun (P.map Y) t).re := by
    have hcont : Continuous fun t : ℝ => (charFun (P.map Y) t).re := Complex.continuous_re.comp continuous_charFun
    have h0 : 0 < (charFun (P.map Y) (0 : ℝ)).re := by simp
    have h1 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < (charFun (P.map Y) t).re := nhdsWithin_le_nhds (hcont.continuousAt.eventually (lt_mem_nhds h0))
    obtain ⟨t, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨t, h3, h2⟩
  have hv : Tendsto (fun n => (v n : ℝ)) atTop (𝓝 (-Real.log (charFun (P.map Y) t).re * 2 / t ^ 2)) := by
    have h1 := ((Real.continuousAt_log hpos.ne').tendsto.comp (hre t)).neg.mul_const 2 |>.div_const (t ^ 2)
    refine h1.congr fun n => ?_
    simp only [Function.comp_def, Real.log_exp]
    field_simp
  set V := -Real.log (charFun (P.map Y) t).re * 2 / t ^ 2
  have hV : 0 ≤ V := ge_of_tendsto' hv fun n => (v n).coe_nonneg
  refine ⟨V.toNNReal, Measure.ext_of_charFun (funext fun s => ?_)⟩
  refine tendsto_nhds_unique (key s) ?_
  have h1 : Tendsto (fun n => ((Real.exp (-(v n * s ^ 2 / 2)) : ℝ) : ℂ)) atTop (𝓝 ((Real.exp (-(V * s ^ 2 / 2)) : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp ((hv.mul_const _).div_const 2).neg)
  convert h1 using 2
  rw [charFun_gaussianReal, Real.coe_toNNReal V hV]
  push_cast
  congr 1
  ring

theorem out_eq : S24BRB.outW = extWin :=
  TopologicalSpace.Opens.ext (Set.ext fun _ => S24BRB.mem_out)

open S24BRB in
/-- The average about the tag is a function of the field on `{|z| > 1}` (the first part of `S24BRB.outer`, for which no lengths are needed). -/
theorem const_outer {ρ : ℕ → HTest} (hm : ∀ k, ∫ z, ρ k z = 1) (hs : ∀ k, tsupport (ρ k) ⊆ ring 1 (3 / 8))
    (h0 : ∀ᵐ G ∂Sk24t.freeH, Tendsto (fun k => G (ρ k)) atTop (𝓝 0)) : ∃ F : Fld outW → ℝ, Measurable F ∧ ∀ᵐ G ∂Sk24t.freeH,
      av ρ (mv 1 G) = F (restrictField outW (pn ρ (mv 1 G))) := by
  choose ψ _ hψ using fun k => rest_test S24N15A.far_le (ρ k) fun z hz => ring_far ⟨(ρ k).tsupport_subset hz, hs k hz⟩
  have mb : Measurable (bkO 1) := measurable_chg 1 conf_out
  refine ⟨fun w => -limUnder atTop fun k => bkO 1 w (ψ k), (measurable_limUnder fun k => (LQGMetric.measurable_distOn_apply (ψ k)).comp mb).neg, ?_⟩
  filter_upwards [h0] with G h1
  set g := pn ρ (mv 1 G)
  set A := av ρ (mv 1 G) with hA
  have e1 : G = shift (bk 1 g) A := by
    rw [← bk_shift, show shift g A = mv 1 G by show shift (shift _ _) _ = _; rw [shift_shift, neg_add_cancel, S11T.shift_zero], bk_mv]
  have h3 : Tendsto (fun k => bkO 1 (restrictField outW g) (ψ k)) atTop (𝓝 (-A)) := by
    have h4 := h1.add_const (-A)
    rw [zero_add] at h4
    refine h4.congr fun k => ?_
    rw [← bk_far, ← hψ, show G (ρ k) = shift (bk 1 g) A (ρ k) by rw [← e1], S03F1.shift_eval, hm]; ring
  show A = -limUnder _ _
  rw [h3.limUnder_eq, neg_neg]

open S24BRB in
theorem f1_translate : ∃ (c : HField → ℝ) (Ψ : Fld extWin → ℝ) (v : ℝ≥0), Measurable c ∧ Measurable Ψ ∧
      let T : HField → HField := fun h =>
        S03F1.comp hWin (fun z => z + Real.exp 1) h + regular hWin (fun _ => -c h)
      AEMeasurable T pinned ∧ pinned.map T = pinned ∧ pinned.map c = gaussianReal 0 v ∧
      ∀ᵐ h ∂pinned, c h = Ψ (restrictField extWin (T h)) := by
  obtain ⟨ρ, hm, hs, h0, hcv, hlaw, -⟩ := exists_mean 1
  have ho := const_outer hm hs h0
  rw [out_eq] at ho
  obtain ⟨F, mF, hF⟩ := ho
  have hT : ∀ h : HField, S03F1.comp hWin (fun z => z + Real.exp 1) h + regular hWin (fun _ => -av ρ (mv 1 h)) = pn ρ (mv 1 h) := fun h => by
    have e : (fun z : ℂ => z + Real.exp 1) = For.affChart 1 (Real.exp 1) := by funext z; simp [For.affChart]
    rw [e, ← mv_comp (γ := 1) h]; rfl
  have mc : Measurable fun h : HField => av ρ (mv 1 h) := (measurable_av ρ).comp (measurable_mv 1)
  choose ψ hψ using fun n => mv_eval (γ := 1) (ρ n)
  have hG := fun n => ((S03F1.isGauss_iff_gau.1 gauss_id).law ker_kerS' (φ := ψ n) trivial).2
  obtain ⟨v, hv⟩ := gauss_lim (P := Sk24t.freeH) (X := fun n G => G (ψ n)) (fun n => (LQGMetric.measurable_distOn_apply (ψ n)).aemeasurable)
    mc.aemeasurable hG (hcv.mono fun G h => by simpa only [hψ] using h.lim)
  refine ⟨fun h => av ρ (mv 1 h), F, v, mc, mF, ?_⟩
  simp only [hT]
  exact ⟨((measurable_pn ρ).comp (measurable_mv 1)).aemeasurable, hlaw, hv, hF⟩

end MoT.S03TW
