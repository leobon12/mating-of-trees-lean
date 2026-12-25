import MoT.Num.N23_ZipBase
import MoT.S15A51D
import MoT.S10Sg
import MoT.S10BrG
import MoT.Sk03JoinD
import MoT.S11C1C
import MoT.S15O3A
import MoT.SRO3
import MoT.S03S2F
import MoT.S03S2G
import QuantumZipper.Proofs.LQG.RegularSample
import QuantumZipper.Proofs.LQG.AllOffsets
import QuantumZipper.Proofs.LQG.RegularClosure
import QuantumZipper.Proofs.Zipper.LocLenRules
import QuantumZipper.Proofs.Zipper.LocLenBridge
import QuantumZipper.Proofs.Zipper.LocLenR2bRead

/-!
# `n23_zip`: the two boundary lengths of the wedge of weight `4`

The length of the field of weight `4`, read in the chart of the dictionary, is `cL γ` times the length of its
sample. The field is the free field pinned on the unit semicircle plus a function which is continuous away from
the origin; both lengths follow from those of the free field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open MoT.Anc MoT.Sk11 MoT.Zip
open QuantumZipper (FieldSample foldedCircle foldH dyadicRoundC dyadicRound radius avgReg evalReg rescale
  coordChange ofFun canonical scaleParam Qc bdryApprox qBoundaryMeasure IsRegularSample IsVagueLimitOnR
  IsAdmissibleH Hbar)
open QuantumZipper.LocLen (arcLen HasBdryLimitOn)
open QuantumZipper.TReg (beta cpl measurable_cpl)
open MoT.S10 (smp molT mol ep)
open scoped NNReal ENNReal Real

namespace MoT.N23.Zip

variable {γ : ℝ} {Y : HField → FieldSample} {b : HField → ℝ}

/-! ## Dilations -/

theorem rule_dil {β : ℝ} (hβ : 0 < β) {h : HField} (H : EdgeRule γ hWin {0}ᶜ h) :
    EdgeRule γ hWin {0}ᶜ (chg γ hWin (mulChart (β : ℂ)) h) := by
  have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hβ.ne'
  have hmul : Continuous fun z : ℂ => (β : ℂ) * z := continuous_const.mul continuous_id
  have hcm : Conf (mulChart (β : ℂ)) hWin hWin := conf_mul_half hβ
  have h0 : ∀ J : Set ℝ, ∀ X : HField, edgeLen γ J X Jᶜ = 0 := by
    intro J X
    unfold edgeLen
    split_ifs with he
    · exact he.choose_spec.1
    · simp
  have hmap : edgeLen γ {0}ᶜ (chg γ hWin (mulChart (β : ℂ)) h) = (edgeLen γ {0}ᶜ h).map fun y => y / β := by
    have hc : EdgeChart (mulChart (β : ℂ)) hWin hWin {0}ᶜ {0}ᶜ (fun x => β * x) := by
      refine ⟨hcm, flatEdge_half isOpen_compl_singleton, fun x hx => ⟨mul_ne_zero hβ.ne' hx, ?_⟩⟩
      have := (hmul.tendsto (x : ℂ)).mono_left (nhdsWithin_le_nhds (s := points hWin))
      push_cast
      exact this
    have h3 := (H (fun _ => 0) continuousOn_const hWin (mulChart (β : ℂ)) {0}ᶜ _ hc).2.2
    rw [MoT.S11C1.regular_zero_add] at h3
    ext S hS
    rw [Measure.map_apply (measurable_div_const β) hS, ← measure_inter_conull (h0 {0}ᶜ (chg γ hWin (mulChart (β : ℂ)) h)),
      h3 (S ∩ {0}ᶜ) inter_subset_right (hS.inter (measurableSet_singleton 0).compl)]
    have e : (fun x => β * x) '' (S ∩ {0}ᶜ) = (fun y => y / β) ⁻¹' S ∩ {0}ᶜ := by
      ext y
      constructor
      · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
        refine ⟨?_, mul_ne_zero hβ.ne' hx0⟩
        show β * x / β ∈ S
        rwa [mul_div_cancel_left₀ x hβ.ne']
      · rintro ⟨hy, hy0⟩
        exact ⟨y / β, ⟨hy, div_ne_zero hy0 hβ.ne'⟩, mul_div_cancel₀ y hβ.ne'⟩
    simp only [mul_zero, Real.exp_zero, ENNReal.ofReal_one, setLIntegral_one]
    rw [e, measure_inter_conull (h0 {0}ᶜ h)]
  intro u hu V ψ I g hc
  have hdiv : ContinuousOn (fun z => u (z / β)) (points hWin ∪ onLine {0}ᶜ) := by
    refine hu.comp (continuous_id.div_const _).continuousOn ?_
    rintro z (hz | ⟨x, hx, rfl⟩)
    · left
      show 0 < (z / (β : ℂ)).im
      rw [Complex.div_ofReal_im]
      exact div_pos hz hβ
    · exact Or.inr ⟨x / β, div_ne_zero hx hβ.ne', by push_cast; rfl⟩
  have hc' : EdgeChart (mulChart (β : ℂ) ∘ ψ) V hWin I {0}ᶜ (fun x => β * g x) := by
    refine ⟨⟨hcm.diff.comp hc.1.diff hc.1.maps, hcm.inj.comp hc.1.inj hc.1.maps, hcm.maps.comp hc.1.maps⟩,
      hc.2.1, fun x hx => ⟨mul_ne_zero hβ.ne' (hc.2.2 x hx).1, ?_⟩⟩
    have := (hmul.tendsto (g x : ℂ)).comp (hc.2.2 x hx).2
    push_cast
    exact this
  have key : chg γ V ψ (chg γ hWin (mulChart (β : ℂ)) h + regular hWin u) =
      chg γ V (mulChart (β : ℂ) ∘ ψ) (h + regular hWin fun z => u (z / β)) := by
    have hu' : ContinuousOn (fun z => u (z / β)) (points hWin) := hdiv.mono subset_union_left
    have e1 := MoT.S03S2.chg_add γ hcm h hu'
    have e2 : (fun z => (fun w : ℂ => u (w / β)) (mulChart (β : ℂ) z)) = u := by
      funext z
      show u ((β : ℂ) * z / β) = u z
      rw [mul_div_cancel_left₀ z hβc]
    rw [e2] at e1
    rw [← e1, chg_comp γ hcm hc.1]
  obtain ⟨h1, h2, h3⟩ := H _ hdiv V _ I _ hc'
  rw [← key] at h1 h2 h3
  refine ⟨h1, h2, fun B hB hBm => ?_⟩
  rw [h3 B hB hBm, hmap]
  set e : ℝ ≃ᵐ ℝ := (Homeomorph.mulRight₀ (β⁻¹) (inv_ne_zero hβ.ne')).toMeasurableEquiv with he
  have hee : (fun y : ℝ => y / β) = e := by
    funext y
    simp [he, div_eq_mul_inv]
  have hpre : e ⁻¹' (g '' B) = (fun x => β * g x) '' B := by
    rw [← hee]
    ext y
    constructor
    · rintro ⟨x, hx, hxy⟩
      refine ⟨x, hx, ?_⟩
      show β * g x = y
      rw [hxy]
      exact mul_div_cancel₀ y hβ.ne'
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x, hx, ?_⟩
      show g x = β * g x / β
      rw [mul_div_cancel_left₀ _ hβ.ne']
  rw [hee, MeasurableEquiv.restrict_map, lintegral_map_equiv, hpre]
  refine lintegral_congr fun y => ?_
  have : ((e y : ℝ) : ℂ) = (y : ℂ) / β := by
    rw [← hee]
    push_cast
    rfl
  rw [this]

theorem qLen_dil {β : ℝ} (hβ : 0 < β) {h : HField} (H : EdgeRule γ hWin {0}ᶜ h) {a c : ℝ} (hac : c ≤ 0 ∨ 0 ≤ a) :
    qLen γ (chg γ hWin (mulChart (β : ℂ)) h) (Ioo a c) = qLen γ h (Ioo (β * a) (β * c)) := by
  have hsub : Ioo a c ⊆ ({0}ᶜ : Set ℝ) := by
    rintro t ⟨h1, h2⟩ (rfl : t = 0)
    rcases hac with h | h <;> linarith
  have hc : EdgeChart (mulChart (β : ℂ)) hWin hWin {0}ᶜ {0}ᶜ (fun x => β * x) := by
    refine ⟨conf_mul_half hβ, flatEdge_half isOpen_compl_singleton, fun x hx => ⟨mul_ne_zero hβ.ne' hx, ?_⟩⟩
    have hmul : Continuous fun z : ℂ => (β : ℂ) * z := continuous_const.mul continuous_id
    have := (hmul.tendsto (x : ℂ)).mono_left (nhdsWithin_le_nhds (s := points hWin))
    push_cast
    exact this
  have := MoT.S11C1.rule0 H hc hsub measurableSet_Ioo
  rw [image_mul_left_Ioo hβ] at this
  exact this

/-! ## Folded circles away from the origin -/

theorem fc_ae (c : ℂ) {r : ℝ} (hr : 0 ≤ r) : ∀ᵐ z ∂foldedCircle c r, z ∈ Hbar ∧ ‖c‖ - r ≤ ‖z‖ := by
  have hS : MeasurableSet {z : ℂ | z ∈ Hbar ∧ ‖c‖ - r ≤ ‖z‖} :=
    ((isClosed_le continuous_const Complex.continuous_im).inter
      (isClosed_le continuous_const continuous_norm)).measurableSet
  have hF : Measurable foldH := QuantumZipper.measurable_foldH
  unfold QuantumZipper.foldedCircle
  rw [ae_map_iff hF.aemeasurable hS]
  unfold QuantumZipper.circleUnif
  refine Measure.ae_smul_measure ?_ _
  refine (ae_map_iff (continuous_circleMap c r).measurable.aemeasurable (hF hS)).2 (ae_of_all _ fun θ => ?_)
  have h1 : ‖circleMap c r θ - c‖ = r := by
    rw [circleMap_sub_center, norm_circleMap_zero, abs_of_nonneg hr]
  have h2 : ‖c‖ - r ≤ ‖circleMap c r θ‖ := by
    have := norm_sub_norm_le c (circleMap c r θ)
    rw [norm_sub_rev] at this
    linarith
  show foldH (circleMap c r θ) ∈ Hbar ∧ ‖c‖ - r ≤ ‖foldH (circleMap c r θ)‖
  unfold QuantumZipper.foldH
  split_ifs with h
  · exact ⟨h, h2⟩
  · refine ⟨?_, by rwa [Complex.norm_conj]⟩
    show 0 ≤ (starRingEnd ℂ (circleMap c r θ)).im
    rw [Complex.conj_im]
    linarith [not_le.1 h]

theorem dyC_mem {w : ℂ} (hw : w ∈ Hbar) (n : ℕ) : dyadicRoundC n w ∈ Hbar := by
  show 0 ≤ dyadicRound n w.im
  unfold QuantumZipper.dyadicRound
  exact div_nonneg (by exact_mod_cast Int.floor_nonneg.2 (mul_nonneg (by positivity) hw)) (by positivity)

theorem dyC_countable : (⋃ n : ℕ, range (dyadicRoundC n)).Countable := by
  refine countable_iUnion fun n => ?_
  refine (countable_range fun p : ℤ × ℤ => (⟨(p.1 : ℝ) / (2 : ℝ) ^ n, (p.2 : ℝ) / (2 : ℝ) ^ n⟩ : ℂ)).mono ?_
  rintro _ ⟨z, rfl⟩
  refine ⟨(⌊(2 : ℝ) ^ n * z.re⌋, ⌊(2 : ℝ) ^ n * z.im⌋), ?_⟩
  unfold QuantumZipper.dyadicRoundC QuantumZipper.dyadicRound
  rfl

theorem radius_tendsto : Tendsto radius atTop (𝓝 0) := by
  unfold QuantumZipper.radius
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-! ## Two samples which agree on the dyadic circles away from the origin -/

section Agree

variable {x y : FieldSample} {ρ0 : ℝ}
  (hag : ∀ (n : ℕ) (w : ℂ), w ∈ Hbar → ∀ l : ℕ, ρ0 < ‖dyadicRoundC n w‖ - radius l →
    x (foldedCircle (dyadicRoundC n w) (radius l)) = y (foldedCircle (dyadicRoundC n w) (radius l)))
include hag

theorem avg_agree {w : ℂ} (hw : w ∈ Hbar) {l : ℕ} (h : ρ0 + radius l < ‖w‖) : avgReg x l w = avgReg y l w := by
  unfold QuantumZipper.avgReg limUnder
  rw [Filter.map_congr]
  filter_upwards [(QuantumZipper.RegClosure.tendsto_dyadicRoundC w).norm.eventually (lt_mem_nhds h)] with n hn
  exact hag n w hw l (by linarith)

theorem res_agree {β : ℝ} (hβ : 0 < β) (Q : ℝ) (c : ℂ) {r : ℝ} (hr : 0 ≤ r) (h : ρ0 < β * (‖c‖ - r)) :
    rescale x Q β (foldedCircle c r) = rescale y Q β (foldedCircle c r) := by
  unfold QuantumZipper.rescale QuantumZipper.coordChange
  congr 1
  have hmul : Measurable fun z : ℂ => (β : ℂ) * z := measurable_const.mul measurable_id
  have hae : ∀ᵐ w ∂(foldedCircle c r).map (fun z => (β : ℂ) * z), w ∈ Hbar ∧ β * (‖c‖ - r) ≤ ‖w‖ := by
    have hS : MeasurableSet {w : ℂ | w ∈ Hbar ∧ β * (‖c‖ - r) ≤ ‖w‖} :=
      ((isClosed_le continuous_const Complex.continuous_im).inter
        (isClosed_le continuous_const continuous_norm)).measurableSet
    rw [ae_map_iff hmul.aemeasurable hS]
    filter_upwards [fc_ae c hr] with z hz
    refine ⟨?_, ?_⟩
    · show 0 ≤ ((β : ℂ) * z).im
      rw [Complex.im_ofReal_mul]
      exact mul_nonneg hβ.le hz.1
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ.le]
      exact mul_le_mul_of_nonneg_left hz.2 hβ.le
  unfold QuantumZipper.evalReg limUnder
  rw [Filter.map_congr]
  filter_upwards [radius_tendsto.eventually (gt_mem_nhds (sub_pos.2 h))] with l hl
  refine integral_congr_ae ?_
  filter_upwards [hae] with w hw
  exact avg_agree hag hw.1 (by linarith [hw.2])

theorem res_avg {β : ℝ} (hβ : 0 < β) (Q : ℝ) {k : ℕ} {t : ℝ} (h : ρ0 < β * (|t| - 2 * radius k)) :
    avgReg (rescale x Q β) k t = avgReg (rescale y Q β) k t := by
  have hr : 0 < radius k := QuantumZipper.radius_pos k
  unfold QuantumZipper.avgReg limUnder
  rw [Filter.map_congr]
  have ht : |t| - radius k < ‖(t : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]; linarith
  filter_upwards [(QuantumZipper.RegClosure.tendsto_dyadicRoundC (t : ℂ)).norm.eventually (lt_mem_nhds ht)] with n hn
  refine res_agree hag hβ Q _ hr.le (h.trans_le (mul_le_mul_of_nonneg_left ?_ hβ.le))
  linarith

end Agree

/-! ## The sample of the free field plus a function which is continuous away from the origin -/

theorem smp_add {H : HField} {m mj : ℂ → ℝ} (hm : ContinuousOn m {z | z ≠ 0}) (hmj : Continuous mj) {ρ0 : ℝ}
    (he : ∀ z : ℂ, ρ0 ≤ ‖z‖ → mj z = m z) {d : ℂ} (hd : d ∈ Hbar) {r : ℝ} (hr : 0 < r) (h0 : ρ0 < ‖d‖ - r)
    (hT : Tendsto (fun n => H (molT (foldedCircle d r) (ep (foldedCircle d r) n))) atTop
      (𝓝 (smp H (foldedCircle d r)))) :
    smp (H + regular hWin m) (foldedCircle d r) = (smp H + ofFun mj) (foldedCircle d r) := by
  set μ := foldedCircle d r with hμdef
  have hμ : IsAdmissibleH μ := QuantumZipper.isAdmissibleH_foldedCircle hd hr
  have hμf : IsFiniteMeasure μ := hμ.1
  have hae : ∀ᵐ t ∂μ, ‖d‖ - r ≤ ‖t‖ := by
    filter_upwards [fc_ae d hr.le] with z hz using hz.2
  obtain ⟨R, hR0, hR⟩ := MoT.S10.adm_bdd hμ
  have hloc : LocallyIntegrableOn m (points hWin) := by
    refine MoT.S03S2.loc_cont (hm.mono fun z (hz : 0 < z.im) => ?_)
    rintro rfl
    simp at hz
  have hε := MoT.S10.ep_spec hμ
  have e1 : ∀ n, (H + regular hWin m) (molT μ (ep μ n)) = H (molT μ (ep μ n)) + ∫ x, m x ∂mol μ (ep μ n) := by
    intro n
    have hpos := (hε.1 n).1
    rw [MoT.S03S2.add_app, MoT.S03S2.reg_apply hloc]
    congr 1
    have hwd : ∫ x, m x ∂(volume.withDensity fun z => ENNReal.ofReal (molT μ (ep μ n) z)) =
        ∫ z, (ENNReal.ofReal (molT μ (ep μ n) z)).toReal • m z :=
      integral_withDensity_eq_integral_toReal_smul
        (ENNReal.measurable_ofReal.comp (molT μ (ep μ n)).continuous.measurable)
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) m
    rw [← MoT.S10.withDensity_molT hμ hpos]
    refine Eq.trans ?_ hwd.symm
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    have hnn : 0 ≤ molT μ (ep μ n) z := by
      rw [MoT.S10.molT_coe hμ hpos]
      exact MoT.S10.molD_nonneg z
    show m z * molT μ (ep μ n) z = (ENNReal.ofReal (molT μ (ep μ n) z)).toReal • m z
    rw [ENNReal.toReal_ofReal hnn, smul_eq_mul, mul_comm]
  have hbeta : ∀ᵐ p ∂μ.prod beta, (0 ≤ p.1.im ∧ ‖p.1‖ ≤ R) ∧ ‖p.2‖ ≤ 1 / 2 := by
    have h1 : ∀ᵐ p ∂μ.prod beta, 0 ≤ p.1.im ∧ ‖p.1‖ ≤ R :=
      (measurePreserving_fst (μ := μ) (ν := beta)).quasiMeasurePreserving.ae hR
    have h2 : ∀ᵐ p ∂μ.prod beta, ‖p.2‖ ≤ 1 / 2 :=
      Measure.quasiMeasurePreserving_snd.ae QuantumZipper.TReg.beta_ae_norm_le
    exact h1.and h2
  have hshift : ∀ (ε : ℝ) (p : ℂ × ℂ), 0 ≤ ε → ‖p.2‖ ≤ 1 / 2 → ‖cpl ε p - p.1‖ ≤ 2 * ε := by
    intro ε p hε0 hp
    have : cpl ε p - p.1 = (ε : ℂ) * (Complex.I + p.2) := by
      unfold QuantumZipper.TReg.cpl
      ring
    have hn : ‖Complex.I + p.2‖ ≤ 2 := (norm_add_le _ _).trans (by rw [Complex.norm_I]; linarith)
    rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε0, mul_comm]
    exact mul_le_mul_of_nonneg_right hn hε0
  have hmol : ∀ᶠ n in atTop, ∫ x, m x ∂mol μ (ep μ n) = ∫ x, mj x ∂mol μ (ep μ n) := by
    have hpos : 0 < (‖d‖ - r - ρ0) / 2 := by linarith
    filter_upwards [hε.2.1.eventually (gt_mem_nhds hpos)] with n hn
    refine integral_congr_ae ?_
    have hS : MeasurableSet {x : ℂ | ρ0 ≤ ‖x‖} := (isClosed_le continuous_const continuous_norm).measurableSet
    have : ∀ᵐ x ∂mol μ (ep μ n), ρ0 ≤ ‖x‖ := by
      unfold MoT.S10.mol
      rw [ae_map_iff (measurable_cpl _).aemeasurable hS]
      have h1 : ∀ᵐ p ∂μ.prod beta, ‖d‖ - r ≤ ‖p.1‖ :=
        (measurePreserving_fst (μ := μ) (ν := beta)).quasiMeasurePreserving.ae hae
      filter_upwards [h1, hbeta] with p hp hp'
      have h3 := hshift (ep μ n) p (hε.1 n).1.le hp'.2
      have h4 := norm_sub_norm_le p.1 (cpl (ep μ n) p)
      rw [norm_sub_rev] at h4
      linarith
    filter_upwards [this] with x hx using (he x hx).symm
  have hlim : Tendsto (fun n => ∫ x, mj x ∂mol μ (ep μ n)) atTop (𝓝 (∫ x, mj x ∂μ)) := by
    have e2 : ∀ n, ∫ x, mj x ∂mol μ (ep μ n) = ∫ p, mj (cpl (ep μ n) p) ∂μ.prod beta := fun n =>
      integral_map (measurable_cpl _).aemeasurable hmj.aestronglyMeasurable
    have e3 : ∫ x, mj x ∂μ = ∫ p, mj p.1 ∂μ.prod beta := by
      rw [integral_fun_fst]
      simp
    simp only [e2, e3]
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) (R + 2)).exists_bound_of_continuousOn hmj.continuousOn
    refine tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => (hmj.measurable.comp (measurable_cpl _)).aestronglyMeasurable) (integrable_const _)
      (fun n => ?_) (ae_of_all _ fun p => ?_)
    · filter_upwards [hbeta] with p hp
      refine hC _ (mem_closedBall_zero_iff.2 ?_)
      have h3 := hshift (ep μ n) p (hε.1 n).1.le hp.2
      have h4 := norm_sub_norm_le (cpl (ep μ n) p) p.1
      linarith [(hε.1 n).2, hp.1.2]
    · refine (hmj.tendsto _).comp ?_
      have h5 : Tendsto (fun n => p.1 + (ep μ n : ℂ) * (Complex.I + p.2)) atTop
          (𝓝 (p.1 + ((0 : ℝ) : ℂ) * (Complex.I + p.2))) :=
        tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto 0 |>.comp hε.2.1).mul_const _)
      simp only [Complex.ofReal_zero, zero_mul, add_zero] at h5
      exact h5
  have hfin : Tendsto (fun n => (H + regular hWin m) (molT μ (ep μ n))) atTop
      (𝓝 (smp H μ + ∫ x, mj x ∂μ)) := by
    refine (hT.add hlim).congr' ?_
    filter_upwards [hmol] with n hn
    rw [e1, hn]
  exact hfin.limUnder_eq

/-! ## The free field and the wedge -/

theorem twoBM_cont : ∀ᵐ p ∂fieldSample hWin latH, Continuous (twoBM 2 p.1) := by
  have h0 : ∀ᵐ w ∂wiener, (w : HalfPath) 0 = 0 := isWiener_wiener.eval_zero_ae_eq_zero
  have h1 : ∀ᵐ b ∂twoSided, b.1 0 = 0 := (measurePreserving_fst (μ := wiener)).quasiMeasurePreserving.ae h0
  have h2 : ∀ᵐ b ∂twoSided, b.2.1 0 0 = 0 :=
    ((measurePreserving_eval (fun _ : Fin 3 => wiener) 0).comp
      (measurePreserving_fst.comp measurePreserving_snd)).quasiMeasurePreserving.ae h0
  suffices h : ∀ᵐ b ∂twoSided, Continuous (twoBM 2 b) from
    (Measure.quasiMeasurePreserving_fst (μ := twoSided) (ν := gaussField hWin latH)).ae h
  filter_upwards [h1, h2] with b a a'
  unfold twoBM
  refine continuous_const.mul (Continuous.if_le (by fun_prop) (by fun_prop) continuous_const continuous_id fun x hx => ?_)
  rw [← hx]; simp [a, a']

theorem wd_congr {μ : Measure ℝ} {D D' : ℝ → ℝ≥0∞} {S : Set ℝ} (hS : MeasurableSet S) (hD : ∀ t ∈ S, D t = D' t)
    {f : ℝ → ℝ} (hf : ∀ t ∉ S, f t = 0) : ∫ t, f t ∂μ.withDensity D = ∫ t, f t ∂μ.withDensity D' := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hf,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := μ.withDensity D') hf,
    restrict_withDensity hS, restrict_withDensity hS, withDensity_congr_ae (ae_restrict_of_forall_mem hS hD)]

theorem away {K : Set ℝ} (hK : IsCompact K) (h0 : K ⊆ {0}ᶜ) : ∃ δ > 0, ∀ t ∈ K, δ ≤ |t| := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  obtain ⟨t0, ht0, hmin⟩ := hK.exists_isMinOn hne continuous_abs.continuousOn
  exact ⟨|t0|, abs_pos.2 (h0 ht0), fun t ht => hmin ht⟩

/-- Almost surely both lengths of the field of weight `4` are read from one measure. -/
theorem thick_len (hγ : γ ∈ Ioo 0 2) : ∀ᵐ h ∂thickField γ 4, ∃ ν : Measure ℝ,
    IsVagueLimitOnR {0}ᶜ (lenSeq γ h) (ENNReal.ofReal (MoT.S10.cL γ) • ν) ∧
      ∀ β : ℝ, 0 < β → IsVagueLimitOnR {0}ᶜ (bdryApprox γ (rescale (smp h) (Qc γ) β)) (ν.map fun t => t / β) := by
  have hW : γ ^ 2 / 2 ≤ 4 := by nlinarith [hγ.1, hγ.2]
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  unfold thickField
  refine MoT.S15O3.ae_map_law (MoT.SRO3.aemeasurable_thick hγ hW) ?_
  set F0 := gaussField hWin (MoT.S03F1.pinKer MoT.S03F1.kerH MoT.S03F1.semi) with hF0
  have hfree : MoT.S03F1.IsFree hWin MoT.S03F1.kerH F0 (id : HField → HField) :=
    (MoT.S03S2.free_pinned .half MoT.S03F1.semi_pin.1).2
  have hP : IsProbabilityMeasure F0 := hfree.prob
  have hX := MoT.S10.smp_free hfree measurable_id
  have hF : ∀ᵐ H ∂F0, QuantumZipper.IsVagueLimitR (lenSeq γ H)
        (ENNReal.ofReal (MoT.S10.cL γ) • qBoundaryMeasure γ (smp H)) ∧ IsRegularSample (smp H) ∧
      QuantumZipper.HasBdryLimit γ (smp H) (qBoundaryMeasure γ (smp H)) ∧
      ∀ d ∈ ⋃ n : ℕ, range (dyadicRoundC n), d ∈ Hbar → ∀ l : ℕ,
        Tendsto (fun n => H (molT (foldedCircle d (radius l)) (ep (foldedCircle d (radius l)) n))) atTop
          (𝓝 (smp H (foldedCircle d (radius l)))) := by
    have hT : ∀ᵐ H ∂F0, ∀ d ∈ ⋃ n : ℕ, range (dyadicRoundC n), d ∈ Hbar → ∀ l : ℕ,
        Tendsto (fun n => H (molT (foldedCircle d (radius l)) (ep (foldedCircle d (radius l)) n))) atTop
          (𝓝 (smp H (foldedCircle d (radius l)))) := by
      refine (ae_ball_iff dyC_countable).2 fun d _ => ?_
      by_cases hd : d ∈ Hbar
      · have := ae_all_iff.2 fun l : ℕ => MoT.S10.ae_tendsto_smp hfree
          (QuantumZipper.isAdmissibleH_foldedCircle hd (QuantumZipper.radius_pos l))
        filter_upwards [this] with H hH _ l using hH l
      · exact ae_of_all _ fun H h => absurd h hd
    filter_upwards [MoT.S10.ae_vague hfree measurable_id hγ.1 hγ.2,
      QuantumZipper.RegSample.ae_isRegularSample hX, QuantumZipper.AllOffsets.ae_hasBdryLimit hX hγ.1 hγ.2,
      hT] with H h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  have hl := (MoT.Sk03.text_radial).1
  rw [hF0, ← hl.2] at hF
  have hpull := ae_of_ae_map hl.1 hF
  have hgood : ∀ᵐ p ∂fieldSample hWin latH, MoT.S03S2.Good p.1 :=
    (Measure.quasiMeasurePreserving_fst (μ := twoSided) (ν := gaussField hWin latH)).ae MoT.S03S2.good_ae
  filter_upwards [hpull, hgood, twoBM_cont] with p hp hb htw
  obtain ⟨hv, hreg, hρ, hT⟩ := hp
  set H : HField := p.2 + regular hWin fun z => twoBM 2 p.1 (Real.log ‖z‖) with hH
  set f : ℝ → ℝ := fun s => firstHit 2 (wedgeDrift γ 4) p.1 s - Q γ * s - twoBM 2 p.1 s with hfdef
  have hf : Continuous f :=
    ((MoT.S03S2.cont_first hb 2 _).sub (continuous_const.mul continuous_id)).sub htw
  set m : ℂ → ℝ := fun z => f (Real.log ‖z‖) with hmdef
  have hm : ContinuousOn m {z | z ≠ 0} :=
    hf.comp_continuousOn (continuous_norm.continuousOn.log fun z hz => norm_ne_zero_iff.2 hz)
  have hsub : points hWin ⊆ {z : ℂ | z ≠ 0} := by
    rintro z (hz : 0 < z.im) rfl
    simp at hz
  have hloc : LocallyIntegrableOn m (points hWin) := MoT.S03S2.loc_cont (hm.mono hsub)
  have hsplit : radField γ (firstHit 2 (wedgeDrift γ 4) p.1) p.2 = H + regular hWin m := by
    have h1 : LocallyIntegrableOn (fun z => twoBM 2 p.1 (Real.log ‖z‖)) (points hWin) :=
      MoT.S03S2.loc_cont (htw.comp_continuousOn
        (continuous_norm.continuousOn.log fun z hz => norm_ne_zero_iff.2 (hsub hz)))
    rw [hH, add_assoc, ← MoT.S03S2.reg_add h1 hloc]
    unfold radField
    congr 1
    refine MoT.S03S2.reg_congr fun z _ => ?_
    simp only [hmdef, hfdef]
    ring
  rw [hsplit]
  set ρ := qBoundaryMeasure γ (smp H) with hρdef
  set ν : Measure ℝ := (ρ.restrict {0}ᶜ).withDensity fun t => ENNReal.ofReal (Real.exp (γ / 2 * m t)) with hνdef
  refine ⟨ν, ?_, fun β hβ => ?_⟩
  · have := MoT.S10.local_rule hloc hm hv
    rwa [Measure.restrict_smul, withDensity_smul_measure] at this
  have hρlf : IsLocallyFiniteMeasure ρ := hρ.1
  have hon : HasBdryLimitOn γ (smp H) {0}ᶜ (ρ.restrict {0}ᶜ) := by
    refine ⟨by rw [Measure.restrict_apply (measurableSet_singleton 0).compl.compl]; simp,
      fun K hK _ => (Measure.restrict_apply_le _ _).trans_lt hK.measure_lt_top, fun g hg hgc hgU => ?_⟩
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun t ht => image_eq_zero_of_notMem_tsupport fun h => ht (hgU h))]
    exact hρ.2 g hg hgc
  -- The approximation of `m` by a continuous function, equal to it at distance `(j+1)⁻¹` from the origin.
  have main : ∀ K : Set ℝ, IsCompact K → K ⊆ {0}ᶜ → ∃ (x' : FieldSample) (ν' : Measure ℝ) (A : Set ℝ),
      IsVagueLimitOnR {0}ᶜ (bdryApprox γ (rescale x' (Qc γ) β)) (ν'.map fun t => t / β) ∧
      MeasurableSet A ∧ (fun t => t / β) ⁻¹' K ⊆ A ∧ ν.restrict A = ν'.restrict A ∧
      ∀ᶠ k in atTop, ∀ t ∈ K, avgReg (rescale x' (Qc γ) β) k t = avgReg (rescale (smp (H + regular hWin m)) (Qc γ) β) k t := by
    intro K hK hK0
    obtain ⟨δ, hδ, hKδ⟩ := away hK hK0
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt (show 0 < β * δ / 4 by positivity)
    set c : ℝ := 1 / ((j : ℝ) + 1) with hc
    have hc0 : 0 < c := by positivity
    set mj : ℂ → ℝ := fun z => f (Real.log (max ‖z‖ c)) with hmjdef
    have hmj : Continuous mj :=
      hf.comp ((continuous_norm.max continuous_const).log fun z => (lt_max_of_lt_right hc0).ne')
    have he : ∀ z : ℂ, c ≤ ‖z‖ → mj z = m z := fun z hz => by
      simp only [hmjdef, hmdef, max_eq_left hz]
    have hregj : IsRegularSample (smp H + ofFun mj) := hreg.add_ofFun' hmj.continuousOn
    have h1 := hon.add_ofFun hreg isOpen_compl_singleton isOpen_univ (fun _ _ => mem_univ _)
      (φ := mj) hmj.continuousOn
    have h2 := h1.rescale hregj hγ.1 hβ
    have hpre : (fun u => β * u) ⁻¹' ({0}ᶜ : Set ℝ) = {0}ᶜ := by
      ext u
      simp [hβ.ne']
    rw [hpre] at h2
    set A : Set ℝ := {t | c ≤ |t|} with hA
    have hAm : MeasurableSet A := (isClosed_le continuous_const continuous_abs).measurableSet
    refine ⟨_, _, A, h2.isVagueLimitOnR (hregj.rescale' (Qc γ) hβ), hAm, fun t ht => ?_, ?_, ?_⟩
    · have h3 := hKδ _ ht
      rw [abs_div, abs_of_pos hβ, le_div_iff₀ hβ] at h3
      show c ≤ |t|
      nlinarith
    · rw [hνdef, restrict_withDensity hAm, restrict_withDensity hAm]
      refine withDensity_congr_ae (ae_restrict_of_forall_mem hAm fun t ht => ?_)
      have h4 : mj (t : ℂ) = m (t : ℂ) := he _ (by rw [Complex.norm_real, Real.norm_eq_abs]; exact ht)
      simp only [h4]
    · have hag : ∀ (n : ℕ) (w : ℂ), w ∈ Hbar → ∀ l : ℕ, c < ‖dyadicRoundC n w‖ - radius l →
          (smp H + ofFun mj) (foldedCircle (dyadicRoundC n w) (radius l)) =
            smp (H + regular hWin m) (foldedCircle (dyadicRoundC n w) (radius l)) := by
        intro n w hw l hl
        have hd := dyC_mem hw n
        exact (smp_add hm hmj he hd (QuantumZipper.radius_pos l) hl
          (hT _ (mem_iUnion.2 ⟨n, w, rfl⟩) hd l)).symm
      filter_upwards [radius_tendsto.eventually (gt_mem_nhds (show 0 < δ / 4 by positivity))] with k hk t ht
      refine res_avg hag hβ (Qc γ) (hj.trans_le ?_)
      have h3 := hKδ t ht
      nlinarith
  refine ⟨?_, fun K hK hK0 => ?_, fun g hg hgc hgU => ?_⟩
  · rw [compl_compl, Measure.map_apply (measurable_div_const β) (measurableSet_singleton 0)]
    have e : (fun t : ℝ => t / β) ⁻¹' {0} = {0} := by
      ext t
      simp [hβ.ne']
    rw [e, hνdef]
    exact withDensity_absolutelyContinuous _ _
      (by rw [Measure.restrict_apply (measurableSet_singleton 0)]; simp)
  · obtain ⟨x', ν', A, hV, hAm, hKA, hres, -⟩ := main K hK hK0
    have h3 := hV.2.1 K hK hK0
    rw [Measure.map_apply (measurable_div_const β) hK.measurableSet] at h3 ⊢
    rwa [← Measure.restrict_eq_self ν hKA, hres, Measure.restrict_eq_self ν' hKA]
  · obtain ⟨x', ν', A, hV, hAm, hKA, hres, hav⟩ := main (tsupport g) hgc hgU
    have h0 : ∀ t ∉ A, g (t / β) = 0 := fun t ht =>
      image_eq_zero_of_notMem_tsupport fun h => ht (hKA h)
    have hint : ∫ t, g t ∂(ν.map fun t => t / β) = ∫ t, g t ∂(ν'.map fun t => t / β) := by
      rw [integral_map (measurable_div_const β).aemeasurable hg.aestronglyMeasurable,
        integral_map (measurable_div_const β).aemeasurable hg.aestronglyMeasurable,
        ← setIntegral_eq_integral_of_forall_compl_eq_zero h0,
        ← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := ν') h0, hres]
    rw [hint]
    refine (hV.2.2 g hg hgc hgU).congr' ?_
    filter_upwards [hav] with k hk
    unfold QuantumZipper.bdryApprox
    refine wd_congr (isClosed_tsupport g).measurableSet (fun t ht => ?_)
      (fun t ht => image_eq_zero_of_notMem_tsupport ht)
    rw [hk t ht]

theorem wedge_len (hγ : γ ∈ Ioo 0 2) (hD : Dictionary γ Y b) :
    ∀ᵐ h ∂thickField γ 4, EdgeRule γ hWin {0}ᶜ (chg γ hWin (mulChart (b h)) h) ∧
      ∀ a c : ℝ, c ≤ 0 ∨ 0 ≤ a →
        qLen γ (chg γ hWin (mulChart (b h)) h) (Ioo a c) = ENNReal.ofReal (MoT.S10.cL γ) * arcLen γ (Y h) a c := by
  have hW : γ ^ 2 / 2 ≤ 4 := by nlinarith [hγ.1, hγ.2]
  filter_upwards [MoT.S15A51.rule_thick hγ hW, thick_len hγ, hD.scale, hD.reg] with h hR hlen hsc hre
  obtain ⟨ν, hlen, hbd⟩ := hlen
  have hβ := hD.pos h
  refine ⟨rule_dil hβ hR, fun a c hac => ?_⟩
  have hsub : Ioo a c ⊆ ({0}ᶜ : Set ℝ) := by
    rintro t ⟨h1, h2⟩ (rfl : t = 0)
    rcases hac with h | h <;> linarith
  rw [qLen_dil hβ hR hac, MoT.S10.qLen_eq hlen, Measure.smul_apply, smul_eq_mul]
  congr 1
  have e : canonical γ (smp h) = rescale (smp h) (Qc γ) (b h) := by
    rw [hsc]
    rfl
  have hbdry : bdryApprox γ (Y h) = bdryApprox γ (rescale (smp h) (Qc γ) (b h)) := by
    funext k
    unfold QuantumZipper.bdryApprox
    rw [hre, e]
  rw [QuantumZipper.LocLen.arcLen_congr_bdry hbdry, QuantumZipper.LocLen.arcLen_eq_of_isVagueLimitOnR (hbd _ hβ) hsub,
    Measure.map_apply (measurable_div_const _) measurableSet_Ioo]
  congr 1
  ext t
  rw [mem_preimage, mem_Ioo, mem_Ioo, lt_div_iff₀ hβ, div_lt_iff₀ hβ, mul_comm a, mul_comm c]

end MoT.N23.Zip
