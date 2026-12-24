import MoT.S02CLK
import MoT.S02CLJ

/-!
# 2.coneLim, part L: the law with a fixed end point

`exists_fibre`: for some `r ∈ (1,2)` there is a law on paths from the vertex to the end point `r e^{iθ}` with the right marginals from the ages `ag n`
on, for the lengths in a dense sequence. It is a fibre of the law of `exists_start` over the end distance.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev InteractingSLE
open scoped NNReal ENNReal Real

namespace MoT.S02CL

open MoT.S24N5A MoT.S02C10B MoT.Sec2C8b MoT.Pf.S02_C2i MoT.Pf.S02_C8bc

variable {θ : ℝ}

/-- The killed paths up to age `t` from the entrance density. -/
def Qm (θ : ℝ) (s t : ℝ≥0) : Measure PathC :=
  ((((volume.restrict (Lev.sector θ)).withDensity (fe θ s)).prod wienerC).map (stp t)).restrict (alive θ t)

lemma isFinite_Qm (hθ : θ ∈ Ioo 0 π) {s : ℝ≥0} (hs : 0 < s) (t : ℝ≥0) : IsFiniteMeasure (Qm θ s t) := by
  have := isFiniteMeasure_withDensity_ofReal (integrable_entrance hθ (NNReal.coe_pos.2 hs)).2
  unfold Qm
  infer_instance

lemma lint_Qm (hθ : θ ∈ Ioo 0 π) (s t : ℝ≥0) {Φ : PathC → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ x, Φ x ∂Qm θ s t = ∫⁻ y in Lev.sector θ, fe θ s y * killedInt θ t y Φ := by
  have m := hΦ.indicator (measurableSet_alive hθ t)
  have m2 := m.comp (measurable_stp t)
  rw [Qm, ← lintegral_indicator (measurableSet_alive hθ t), lintegral_map m (measurable_stp t)]
  refine (lintegral_prod _ m2.aemeasurable).trans ?_
  refine (lintegral_withDensity_eq_lintegral_mul _ (measurable_fe θ s) m2.lintegral_prod_right').trans ?_
  refine lintegral_congr fun y => ?_
  rw [killedInt_eq]
  rfl

lemma measurable_densAt (θ : ℝ) (t : ℝ≥0) (r : ℝ) : Measurable fun x : PathC => dens θ r (x t) :=
  measurable_dens_comp measurable_const (measurable_evalC t)

lemma cl_eq (hθ : θ ∈ Ioo 0 π) (s t : ℝ≥0) {Φ : PathC → ℝ≥0∞} (hΦ : Measurable Φ) (r : ℝ) :
    cl θ s t Φ r = ∫⁻ x, dens θ r (x t) * Φ x ∂Qm θ s t := by
  have m : Measurable fun x : PathC => dens θ r (x t) * Φ x := (measurable_densAt θ t r).mul hΦ
  rw [lint_Qm hθ s t m, cl]
  simp only [mul_comm]

/-- `1/j` on `(1,2)`. -/
def ij (θ r : ℝ) : ℝ≥0∞ := II.indicator (fun r => (jv θ r)⁻¹) r

lemma measurable_ij (θ : ℝ) : Measurable (ij θ) := (measurable_jv θ).inv.indicator measurableSet_Ioo

lemma jv_ne (hθ : θ ∈ Ioo 0 π) {r : ℝ} (hr : r ∈ II) : jv θ r ≠ 0 := (ENNReal.ofReal_pos.2 (jv_pos hθ (II_pos hr))).ne'

lemma measurable_wf (θ : ℝ) (t : ℝ≥0) : Measurable (Function.uncurry fun (r : ℝ) (x : PathC) => ij θ r * dens θ r (x t)) :=
  ((measurable_ij θ).comp measurable_fst).mul (measurable_dens_comp measurable_fst ((measurable_evalC t).comp measurable_snd))

lemma cl_one_le (hθ : θ ∈ Ioo 0 π) {s : ℝ≥0} (hs : 0 < s) (t : ℝ≥0) {r : ℝ} (hr : 0 < r) : cl θ s t (fun _ => 1) r ≤ jv θ r := by
  refine le_trans (setLIntegral_mono' (isOpen_sec hθ).measurableSet fun y hy => ?_)
    ((lint_ent_dens hθ hs hr).le.trans (mul_le_of_le_one_right' (tail_le hθ s hr)))
  simp only [one_mul]
  exact mul_le_mul_right (kill_dens_le hθ hy t hr) _

/-- The kernel with the wanted marginals. -/
def eta (θ : ℝ) (s t : ℝ≥0) [IsFiniteMeasure (Qm θ s t)] : Kernel ℝ PathC :=
  Kernel.withDensity (Kernel.const ℝ (Qm θ s t)) fun r x => ij θ r * dens θ r (x t)

lemma lint_eta (hθ : θ ∈ Ioo 0 π) (s t : ℝ≥0) [IsFiniteMeasure (Qm θ s t)] {Φ : PathC → ℝ≥0∞} (hΦ : Measurable Φ) (r : ℝ) :
    ∫⁻ x, Φ x ∂eta θ s t r = ij θ r * cl θ s t Φ r := by
  have m : Measurable fun x : PathC => dens θ r (x t) * Φ x := (measurable_densAt θ t r).mul hΦ
  rw [eta, Kernel.lintegral_withDensity _ (measurable_wf θ t) r hΦ, Kernel.const_apply, cl_eq hθ s t hΦ,
    ← lintegral_const_mul _ m]
  simp only [mul_assoc]

lemma finite_eta (hθ : θ ∈ Ioo 0 π) {s : ℝ≥0} (hs : 0 < s) (t : ℝ≥0) [IsFiniteMeasure (Qm θ s t)] : IsFiniteKernel (eta θ s t) := by
  refine ⟨⟨1, ENNReal.one_lt_top, fun r => ?_⟩⟩
  have h := lint_eta hθ s t (Φ := fun _ => 1) measurable_const r
  rw [lintegral_one] at h
  rw [h, ij]
  by_cases hr : r ∈ II
  · rw [indicator_of_mem hr]
    exact (mul_le_mul_right (cl_one_le hθ hs t (II_pos hr)) _).trans (ENNReal.inv_mul_le_one _)
  · rw [indicator_of_notMem hr, zero_mul]; exact zero_le

lemma measurable_window' (s t : ℝ≥0) : Measurable fun q : Run => window (fun u => q.1 u) s t := by
  refine measurable_path _ fun u => ?_
  have e : (fun q : Run => window (fun u => q.1 u) s t u) = fun q : Run => q.1 (s + min u t) :=
    funext fun q => S02CE.window_apply q.1.continuous s t u
  rw [e]
  exact (measurable_evalC _).comp measurable_fst

/-- The end distance. -/
abbrev Rd (q : Run) : ℝ := ‖fin q‖

lemma measurable_Rd : Measurable Rd := measurable_fin.norm

variable {μ : Measure Run} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- The law of the end distance. -/
lemma dist_law (hθ : θ ∈ Ioo 0 π) (hμ : ∀ n, μ.map (shiftRun (ag n)) = nuS θ (ag n)) (h0 : ∀ᵐ q ∂μ, q ∈ Start) :
    μ.map Rd = (mass θ)⁻¹ • (volume.restrict II).withDensity (jv θ) := by
  ext A hA
  have hI : MeasurableSet II := measurableSet_Ioo
  rw [Measure.map_apply measurable_Rd hA, Measure.smul_apply, withDensity_apply _ hA, Measure.restrict_restrict hA, smul_eq_mul,
    ← start_dist hθ hμ h0 (hA.inter hI) inter_subset_right]
  refine measure_congr ?_
  filter_upwards [start_nice hθ hμ h0] with q hq
  exact propext ⟨fun h => ⟨h, hq.2.2.2.2⟩, fun h => h.1⟩

/-- The conditional law given the end distance. -/
def kap (μ : Measure Run) [IsProbabilityMeasure μ] : Kernel ℝ Run := condDistrib id Rd μ

lemma lint_kap {F : ℝ × Run → ℝ≥0∞} (hF : Measurable F) : ∫⁻ r, ∫⁻ q, F (r, q) ∂kap μ r ∂μ.map Rd = ∫⁻ q, F (Rd q, q) ∂μ := by
  have h := compProd_map_condDistrib (μ := μ) (X := Rd) (Y := id) measurable_Rd.aemeasurable measurable_id.aemeasurable
  have : IsMarkovKernel (kap μ) := by unfold kap; infer_instance
  rw [← Measure.lintegral_compProd hF, kap, h, lintegral_map hF (measurable_Rd.prodMk measurable_id)]
  rfl

/-- The clause for almost all end points. -/
theorem fibre_clause (hθ : θ ∈ Ioo 0 π) (hμ : ∀ n, μ.map (shiftRun (ag n)) = nuS θ (ag n)) (h0 : ∀ᵐ q ∂μ, q ∈ Start) (n : ℕ) (t : ℝ≥0) :
    ∀ᵐ r ∂μ.map Rd, ∀ Φ : PathC → ℝ≥0∞, Measurable Φ →
      ∫⁻ q, {q : Run | ag n + t < q.2}.indicator (fun q => Φ (window (fun u => q.1 u) (ag n) t)) q ∂kap μ r = ij θ r * cl θ (ag n) t Φ r := by
  have f1 := isFinite_Qm hθ (ag_pos n) t
  have f2 := finite_eta hθ (ag_pos n) t
  have f3 : IsMarkovKernel (kap μ) := by unfold kap; infer_instance
  have f4 : IsProbabilityMeasure (μ.map Rd) := ⟨by rw [Measure.map_apply measurable_Rd MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have mL := measurableSet_long (ag n + t)
  have mW := measurable_window' (ag n) t
  let κ1 : Kernel ℝ PathC := ((kap μ).restrict mL).map fun q => window (fun u => q.1 u) (ag n) t
  have f5 : IsFiniteKernel κ1 := by infer_instance
  have hκ : ∀ r (Φ : PathC → ℝ≥0∞), Measurable Φ → ∫⁻ x, Φ x ∂κ1 r =
      ∫⁻ q, {q : Run | ag n + t < q.2}.indicator (fun q => Φ (window (fun u => q.1 u) (ag n) t)) q ∂kap μ r := fun r Φ hΦ => by
    rw [Kernel.lintegral_map _ mW r hΦ, Kernel.lintegral_restrict, lintegral_indicator mL]
  have key : κ1 =ᵐ[μ.map Rd] eta θ (ag n) t := by
    refine Kernel.ae_eq_of_compProd_eq (Measure.ext_prod fun {A B} hA hB => ?_)
    have mB : Measurable (B.indicator (1 : PathC → ℝ≥0∞)) := measurable_one.indicator hB
    have hI : MeasurableSet II := measurableSet_Ioo
    rw [Measure.compProd_apply_prod hA hB, Measure.compProd_apply_prod hA hB, ← lintegral_indicator hA]
    -- left side
    have mBW : Measurable ({q : Run | ag n + t < q.2}.indicator (fun q => B.indicator (1 : PathC → ℝ≥0∞) (window (fun u => q.1 u) (ag n) t))) :=
      (mB.comp mW).indicator mL
    have mF : Measurable fun p : ℝ × Run => A.indicator (1 : ℝ → ℝ≥0∞) p.1 *
        {q : Run | ag n + t < q.2}.indicator (fun q => B.indicator (1 : PathC → ℝ≥0∞) (window (fun u => q.1 u) (ag n) t)) p.2 :=
      ((measurable_one.indicator hA).comp measurable_fst).mul (mBW.comp measurable_snd)
    have e1 : ∀ r, A.indicator (fun r => κ1 r B) r = ∫⁻ q, A.indicator (1 : ℝ → ℝ≥0∞) r *
        {q : Run | ag n + t < q.2}.indicator (fun q => B.indicator (1 : PathC → ℝ≥0∞) (window (fun u => q.1 u) (ag n) t)) q ∂kap μ r := fun r => by
      rw [lintegral_const_mul _ mBW, ← hκ r _ mB, lintegral_indicator_one hB]
      by_cases hr : r ∈ A
      · rw [indicator_of_mem hr, indicator_of_mem hr, Pi.one_apply, one_mul]
      · rw [indicator_of_notMem hr, indicator_of_notMem hr, zero_mul]
    rw [lintegral_congr e1, lint_kap mF]
    have e2 : ∀ᵐ q ∂μ, A.indicator (1 : ℝ → ℝ≥0∞) (Rd q) *
        {q : Run | ag n + t < q.2}.indicator (fun q => B.indicator (1 : PathC → ℝ≥0∞) (window (fun u => q.1 u) (ag n) t)) q =
        {q : Run | ag n + t < q.2 ∧ ‖fin q‖ ∈ A ∩ II}.indicator (fun q => B.indicator (1 : PathC → ℝ≥0∞) (window (fun u => q.1 u) (ag n) t)) q := by
      filter_upwards [start_nice hθ hμ h0] with q hq
      by_cases h1 : ag n + t < q.2
      · by_cases h2 : Rd q ∈ A
        · rw [indicator_of_mem h2, Pi.one_apply, one_mul, indicator_of_mem (show q ∈ {q : Run | ag n + t < q.2} from h1),
            indicator_of_mem (show q ∈ {q : Run | ag n + t < q.2 ∧ ‖fin q‖ ∈ A ∩ II} from ⟨h1, h2, hq.2.2.2.2⟩)]
        · rw [indicator_of_notMem h2, zero_mul, indicator_of_notMem fun h : q ∈ {q : Run | ag n + t < q.2 ∧ ‖fin q‖ ∈ A ∩ II} => h2 h.2.1]
      · rw [indicator_of_notMem fun h : q ∈ {q : Run | ag n + t < q.2} => h1 h, mul_zero,
          indicator_of_notMem fun h : q ∈ {q : Run | ag n + t < q.2 ∧ ‖fin q‖ ∈ A ∩ II} => h1 h.1]
    rw [lintegral_congr_ae e2, start_clause hθ hμ h0 n t (hA.inter hI) inter_subset_right mB]
    -- right side
    have e3 : ∀ r, eta θ (ag n) t r B = ij θ r * cl θ (ag n) t (B.indicator 1) r := fun r => by
      rw [← lint_eta hθ _ t mB, lintegral_indicator_one hB]
    have mη : Measurable fun r => eta θ (ag n) t r B := Kernel.measurable_coe _ hB
    rw [dist_law hθ hμ h0, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul, restrict_withDensity hA, Measure.restrict_restrict hA,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_jv θ) mη]
    refine congrArg _ (setLIntegral_congr_fun (hA.inter hI) fun r hr => ?_)
    rw [Pi.mul_apply, e3, ij, indicator_of_mem hr.2, ← mul_assoc, ENNReal.mul_inv_cancel (jv_ne hθ hr.2) ENNReal.ofReal_ne_top, one_mul]
  filter_upwards [key] with r hr Φ hΦ
  rw [← hκ r Φ hΦ, hr, lint_eta hθ _ t hΦ]

/-- **A law with a fixed end point.** -/
theorem exists_fibre (hθ : θ ∈ Ioo 0 π) : ∃ r ∈ II, ∃ κ : Measure Run, IsProbabilityMeasure κ ∧ (∀ᵐ q ∂κ, q ∈ Nice θ {r}) ∧
    ∀ (n k : ℕ) (Φ : PathC → ℝ≥0∞), Measurable Φ →
      ∫⁻ q, {q : Run | ag n + dn k < q.2}.indicator (fun q => Φ (window (fun u => q.1 u) (ag n) (dn k))) q ∂κ =
        (jv θ r)⁻¹ * cl θ (ag n) (dn k) Φ r := by
  obtain ⟨μ, hp, hμ, h0⟩ := exists_start hθ
  have f3 : IsMarkovKernel (kap μ) := by unfold kap; infer_instance
  have f4 : IsProbabilityMeasure (μ.map Rd) := ⟨by rw [Measure.map_apply measurable_Rd MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hN := start_nice hθ hμ h0
  have h1 : ∀ᵐ r ∂μ.map Rd, r ∈ II :=
    (ae_map_iff measurable_Rd.aemeasurable measurableSet_Ioo).2 (hN.mono fun q hq => hq.2.2.2.2)
  have h2 : ∀ᵐ r ∂μ.map Rd, ∀ n k, ∀ Φ : PathC → ℝ≥0∞, Measurable Φ →
      ∫⁻ q, {q : Run | ag n + dn k < q.2}.indicator (fun q => Φ (window (fun u => q.1 u) (ag n) (dn k))) q ∂kap μ r =
        ij θ r * cl θ (ag n) (dn k) Φ r := ae_all_iff.2 fun n => ae_all_iff.2 fun k => fibre_clause hθ hμ h0 n (dn k)
  have h3 : ∀ᵐ r ∂μ.map Rd, ∀ᵐ q ∂kap μ r, q ∈ Nice θ II ∧ Rd q = r := by
    obtain ⟨N, hN1, hN2, hN3⟩ := exists_measurable_superset_of_null hN
    refine Measure.ae_ae_of_ae_compProd (p := fun x : ℝ × Run => x.2 ∈ Nice θ II ∧ Rd x.2 = x.1) ?_
    have m : MeasurableSet {x : ℝ × Run | x.2 ∈ Nᶜ ∧ Rd x.2 = x.1} :=
      (measurable_snd hN2.compl).inter (measurableSet_eq_fun (measurable_Rd.comp measurable_snd) measurable_fst)
    have h4 : ∀ᵐ x ∂(μ.map Rd ⊗ₘ kap μ), x.2 ∈ Nᶜ ∧ Rd x.2 = x.1 := by
      rw [kap, compProd_map_condDistrib measurable_Rd.aemeasurable measurable_id.aemeasurable]
      refine (ae_map_iff (measurable_Rd.prodMk measurable_id).aemeasurable m).2 ?_
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN3] with q hq using ⟨hq, rfl⟩
    exact h4.mono fun x hx => ⟨by_contra fun hc => hx.1 (hN1 hc), hx.2⟩
  obtain ⟨r, hr1, hr2, hr3⟩ := (h1.and (h2.and h3)).exists
  refine ⟨r, hr1, kap μ r, inferInstance, ?_, fun n k Φ hΦ => ?_⟩
  · filter_upwards [hr3] with q hq using ⟨hq.1.1, hq.1.2.1, hq.1.2.2.1, hq.1.2.2.2.1, hq.2⟩
  · rw [hr2 n k Φ hΦ, ij, indicator_of_mem hr1]

end MoT.S02CL
