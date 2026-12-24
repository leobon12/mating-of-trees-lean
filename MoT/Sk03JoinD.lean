import MoT.Anc_3_text2Def
import MoT.S03F3
import MoT.S03F1J

/-!
# The join of Section 3, part D: radial part, modes and symmetries of the free field, from 3.F3
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk03

open MoT.Anc MoT.S03F3

theorem mulChart_eq (a : ℂ) : mulChart a = fun z => a * z := rfl

/-- Symmetries of the lateral fields. -/
theorem text_symm : (∀ a : ℝ, 0 < a → HasLawOn (gaussField hWin latH) (S03F1.comp hWin (mulChart a)) (gaussField hWin latH)) ∧
    HasLawOn (gaussField hWin latH) MoT.Anc.flipFld (gaussField hWin latH) ∧
    HasLawOn (gaussField hWin latH) (S03F1.comp hWin fun z => -1 / z) (gaussField hWin latH) ∧
    (∀ a : ℂ, a ≠ 0 → HasLawOn (gaussField ⊤ latC) (S03F1.comp ⊤ (mulChart a)) (gaussField ⊤ latC)) ∧
    HasLawOn (gaussField ⊤ latC) (S03F1.conjFld ⊤) (gaussField ⊤ latC) ∧
    HasLawOn (gaussField ⊤ latC) (fun Y => S03F1.comp deletedPlane (fun z => 1 / z) (restrictField deletedPlane Y))
      ((gaussField ⊤ latC).map (restrictField deletedPlane)) := by
  obtain ⟨h1, h2, h3⟩ := S03F3.symm_half
  obtain ⟨h4, h5, h6⟩ := S03F3.symm_plane
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-! ## Radial part -/

theorem twoSided_zero : ∀ᵐ b : TwoSided ∂twoSided, b.1 0 = 0 ∧ b.2.1 0 0 = 0 := by
  have h0 : ∀ᵐ w ∂wiener, (w : HalfPath) 0 = 0 := isWiener_wiener.eval_zero_ae_eq_zero
  have h1 : ∀ᵐ p ∂(wiener.prod wiener), p.1 0 = 0 ∧ p.2 0 = 0 :=
    (Measure.quasiMeasurePreserving_fst.ae h0).and (Measure.quasiMeasurePreserving_snd.ae h0)
  exact twoSided_pair.quasiMeasurePreserving.ae h1

theorem twoBM_eq (v : ℝ) : ∀ᵐ b : TwoSided ∂twoSided, ∀ x, twoBM v b x = radPath v b x := by
  filter_upwards [twoSided_zero] with b hb x
  show _ = √v * ((b.1 x.toNNReal - b.1 0) + (b.2.1 0 (-x).toNNReal - b.2.1 0 0))
  unfold twoBM
  rw [hb.1, hb.2]
  split_ifs with hx
  · rw [Real.toNNReal_of_nonpos (by linarith : -x ≤ 0), hb.2]; ring
  · rw [Real.toNNReal_of_nonpos (by linarith : x ≤ 0), hb.1]; ring

theorem radial_aux {U : Window} {L K : ℂ → ℂ → ℝ} {v : ℝ} (hv : 0 ≤ v)
    {R : Fld U → C(ℝ, ℝ)} (hR : Measurable R)
    (H : HasLawOn (gaussField U K) (fun h => (R h, h - radFld U (R h))) ((radLaw v).prod (gaussField U L))) :
    HasLawOn (fieldSample U L) (fun p => p.2 + regular U fun z => twoBM v p.1 (Real.log ‖z‖)) (gaussField U K) := by
  obtain ⟨r, mr, hr⟩ := exists_rad hv U
  have hadd : Measurable fun p : C(ℝ, ℝ) × Fld U => p.2 + r p.1 :=
    Lib.N2_3R.measurable_fld_iff.2 fun φ =>
      ((S03F1.measurable_eval φ).comp measurable_snd).add ((S03F1.measurable_eval φ).comp (mr.comp measurable_fst))
  have hrad : Measurable fun p : TwoSided × Fld U => (radPath v p.1, p.2) :=
    ((measurable_radPath v).comp measurable_fst).prodMk measurable_snd
  have hprod : (fieldSample U L).map (fun p => (radPath v p.1, p.2)) = (radLaw v).prod (gaussField U L) := by
    unfold fieldSample radLaw
    have := Measure.map_prod_map twoSided (gaussField U L) (measurable_radPath v) measurable_id
    rw [Measure.map_id] at this
    exact this.symm
  have he : (fun p : TwoSided × Fld U => p.2 + regular U fun z => twoBM v p.1 (Real.log ‖z‖)) =ᵐ[fieldSample U L]
      fun p => p.2 + r (radPath v p.1) := by
    have h1 : ∀ᵐ p ∂fieldSample U L, ∀ x, twoBM v p.1 x = radPath v p.1 x := Measure.quasiMeasurePreserving_fst.ae (twoBM_eq v)
    have h2 : ∀ᵐ b ∂twoSided, r (radPath v b) = radFld U (radPath v b) :=
      ae_of_ae_map (measurable_radPath v).aemeasurable (hr.mono fun X hX => hX.2.1)
    have h3 : ∀ᵐ p ∂fieldSample U L, r (radPath v p.1) = radFld U (radPath v p.1) := Measure.quasiMeasurePreserving_fst.ae h2
    filter_upwards [h1, h3] with p h4 h5
    rw [h5]; unfold radFld; simp only [h4]
  have hm : Measurable fun p : TwoSided × Fld U => p.2 + r (radPath v p.1) := hadd.comp hrad
  refine ⟨⟨_, hm, he⟩, ?_⟩
  rw [Measure.map_congr he]
  have e1 := Measure.map_map hadd hrad (μ := fieldSample U L)
  refine e1.symm.trans ?_
  rw [hprod, ← H.2]
  refine (AEMeasurable.map_map_of_aemeasurable hadd.aemeasurable H.1).trans ?_
  have hX : (gaussField U K).map R = radLaw v := by
    have h6 := (AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable H.1)
    rw [H.2, Measure.map_fst_prod, measure_univ, one_smul] at h6
    exact h6.symm
  have h7 : ∀ᵐ h ∂gaussField U K, r (R h) = radFld U (R h) := by
    refine ae_of_ae_map (μ := gaussField U K) (p := fun X => r X = radFld U X) hR.aemeasurable ?_
    rw [hX]; exact hr.mono fun X hX => hX.2.1
  have h8 : ((fun p : C(ℝ, ℝ) × Fld U => p.2 + r p.1) ∘ fun h => (R h, h - radFld U (R h))) =ᵐ[gaussField U K] id := by
    filter_upwards [h7] with h h9
    show h - radFld U (R h) + r (R h) = h
    rw [h9, sub_add_cancel]
  rw [Measure.map_congr h8, Measure.map_id]

theorem text_radial : HasLawOn (fieldSample hWin latH) (fun p => p.2 + regular hWin fun z => twoBM 2 p.1 (Real.log ‖z‖))
      (gaussField hWin (S03F1.pinKer S03F1.kerH S03F1.semi)) ∧
    HasLawOn (fieldSample ⊤ latC) (fun p => p.2 + regular ⊤ fun z => twoBM 1 p.1 (Real.log ‖z‖))
      (gaussField ⊤ (S03F1.pinKer S03F1.kerC S03F1.circ)) := by
  obtain ⟨R, mR, h1⟩ := S03F3.radial_half
  obtain ⟨R', mR', h2⟩ := S03F3.radial_plane
  have g1 := S03F1.isGaussField_pin_aux .half (S03F3.semiAt_pin 0)
  have g2 := S03F1.isGaussField_pin_aux .plane (S03F3.circAt_pin 0)
  rw [show semiAt 0 = S03F1.semi by unfold semiAt S03F1.semi; rw [Real.exp_zero]] at g1
  rw [show circAt 0 = S03F1.circ by unfold circAt S03F1.circ; rw [Real.exp_zero]] at g2
  exact ⟨radial_aux (by norm_num) mR (h1 (S03F1.isGauss_id.2 g1)).1,
    radial_aux (by norm_num) mR' (h2 (S03F1.isGauss_id.2 g2)).1⟩

/-! ## The modes: convergence in `L²` -/

/-- Orthogonal terms with summable squares, almost surely summable: the sum converges in `L²`. -/
theorem l2_sum {Ω ι : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : ι → Ω → ℝ} {S : Ω → ℝ} {c : ι → ℝ}
    (hX : ∀ i, MemLp (X i) 2 P) (ho : ∀ i j, i ≠ j → ∫ ω, X i ω * X j ω ∂P = 0) (hc : ∀ i, ∫ ω, X i ω ^ 2 ∂P ≤ c i)
    (hs : Summable c) (hS : ∀ᵐ ω ∂P, HasSum (fun i => X i ω) (S ω)) {s : ℕ → Finset ι} (hsm : Monotone s) (hst : Tendsto s atTop atTop) :
    Tendsto (fun N => eLpNorm (fun ω => S ω - ∑ i ∈ s N, X i ω) 2 P) atTop (𝓝 0) := by
  have hc0 : ∀ i, 0 ≤ c i := fun i => (integral_nonneg fun ω => sq_nonneg _).trans (hc i)
  have h1 : ∀ t : Finset ι, eLpNorm (fun ω => ∑ i ∈ t, X i ω) 2 P ≤ ENNReal.ofReal (√(∑ i ∈ t, c i)) := fun t => by
    have hm : MemLp (fun ω => ∑ i ∈ t, X i ω) 2 P := memLp_finsetSum t fun i _ => hX i
    have h2 : ∫ ω, (∑ i ∈ t, X i ω) ^ 2 ∂P ≤ ∑ i ∈ t, c i := by
      have e : ∀ ω, (∑ i ∈ t, X i ω) ^ 2 = ∑ i ∈ t, ∑ j ∈ t, X i ω * X j ω := fun ω => by rw [sq, Finset.sum_mul_sum]
      have hi : ∀ i j, Integrable (fun ω => X i ω * X j ω) P := fun i j => (hX i).integrable_mul (hX j)
      simp only [e]
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
      refine Finset.sum_le_sum fun i hi' => ?_
      rw [integral_finsetSum _ fun j _ => hi i j, Finset.sum_eq_single i (fun j _ hj => ho i j hj.symm) fun h => absurd hi' h]
      simpa only [sq] using hc i
    rw [hm.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : ∫ ω, ‖∑ i ∈ t, X i ω‖ ^ (2 : ℝ≥0∞).toReal ∂P = ∫ ω, (∑ i ∈ t, X i ω) ^ 2 ∂P := by
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp
    rw [e, Real.sqrt_eq_rpow]
    simp only [ENNReal.toReal_ofNat]
    rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
    exact Real.rpow_le_rpow (integral_nonneg fun ω => sq_nonneg _) h2 (by norm_num)
  have h2 : ∀ N, eLpNorm (fun ω => S ω - ∑ i ∈ s N, X i ω) 2 P ≤ ENNReal.ofReal (√(∑' i, c i - ∑ i ∈ s N, c i)) := fun N => by
    refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (f := fun M ω => ∑ i ∈ s M, X i ω - ∑ i ∈ s N, X i ω) (fun M => ?_) _ ?_).trans ?_
    · exact ((memLp_finsetSum _ fun i _ => hX i).sub (memLp_finsetSum _ fun i _ => hX i)).1
    · filter_upwards [hS] with ω hω
      exact (hω.comp hst).sub_const _
    · refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
      obtain ⟨M, hM, hM'⟩ := (hb.and (eventually_ge_atTop N)).exists
      refine hM.trans ?_
      have e : (fun ω => ∑ i ∈ s M, X i ω - ∑ i ∈ s N, X i ω) = fun ω => ∑ i ∈ s M \ s N, X i ω := by
        funext ω; rw [← Finset.sum_sdiff (hsm hM')]; ring
      rw [e]
      refine (h1 _).trans (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_))
      have h3 := Finset.sum_sdiff (f := c) (hsm hM')
      have h4 := hs.sum_le_tsum (s M) fun i _ => hc0 i
      linarith
  have h3 : Tendsto (fun N => ENNReal.ofReal (√(∑' i, c i - ∑ i ∈ s N, c i))) atTop (𝓝 0) := by
    have h4 : Tendsto (fun N => ∑' i, c i - ∑ i ∈ s N, c i) atTop (𝓝 (∑' i, c i - ∑' i, c i)) :=
      tendsto_const_nhds.sub (hs.hasSum.comp hst)
    rw [sub_self] at h4
    have h5 := ENNReal.tendsto_ofReal ((Real.continuous_sqrt.tendsto 0).comp h4)
    simpa using h5
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => bot_le) h2

variable {ι : Type} [Countable ι] {e : ι → ℕ × Bool} {v : ℝ} {U : Window} {K : ℂ → ℂ → ℝ}

omit [Countable ι] in
theorem ou_family (hv : 0 ≤ v) {P : Measure (Fld U)} [IsProbabilityMeasure P] {Ψ : Fld U → ι → C(ℝ, ℝ)} (hΨ : Measurable Ψ)
    (hl : P.map Ψ = mlaw e v) :
    IsOUFamily P (fun i => v / (((e i).1 : ℝ) + 1)) (fun i => ((e i).1 : ℝ) + 1) fun i Y => Ψ Y i := by
  have hi : ∀ i, Measurable fun Y => Ψ Y i := fun i => (measurable_pi_apply i).comp hΨ
  have hp : ∀ i, MeasurePreserving (fun Y => Ψ Y i) P (modeLaw v ((e i).1 + 1)) := fun i => by
    have h1 := fam_eval (v := v) (fr := fun i => (e i).1) i
    exact h1.comp ⟨hΨ, hl⟩
  have H : ∀ i, GPath (modeLaw v ((e i).1 + 1)) _ := fun i => gpath_mode hv (Nat.succ_pos (e i).1)
  refine ⟨hi, fun i => ?_, fun i t => ?_, fun i s t => ?_, ?_⟩
  · have h2 := (H i).gauss
    refine ⟨fun I => ?_⟩
    have h3 := h2.hasGaussianLaw I
    have hF : Measurable fun X : C(ℝ, ℝ) => I.restrict fun t => X t := measurable_pi_iff.2 fun t => measurable_coord _
    refine ⟨(hF.comp (hi i)).aemeasurable, ?_⟩
    have h4 := h3.isGaussian_map
    rw [← (hp i).map_eq, Measure.map_map hF (hi i)] at h4
    exact h4
  · have h2 := (H i).mean t
    rw [← (hp i).map_eq, integral_map (hi i).aemeasurable (measurable_coord t).aestronglyMeasurable] at h2
    exact h2
  · have h2 := (H i).cov s t
    rw [← (hp i).map_eq, covariance_map (measurable_coord s).aestronglyMeasurable (measurable_coord t).aestronglyMeasurable
      (hi i).aemeasurable] at h2
    refine h2.trans ?_
    unfold covO; push_cast; rw [neg_mul]
  · refine (iIndepFun_iff_map_fun_eq_infinitePi_map fun i => (hi i)).2 ?_
    refine hl.trans ?_
    show Measure.infinitePi _ = _
    congr 1; funext i; exact (hp i).map_eq.symm

omit [Countable ι] in
/-- The series of the modes converges in `L²` on every test. -/
theorem modes_l2 (S : Sys e v U K) {P : Measure (Fld U)} [IsProbabilityMeasure P] {Ψ : Fld U → ι → C(ℝ, ℝ)} (hΨ : Measurable Ψ)
    (hl : P.map Ψ = mlaw e v) (φ : Test U) (hs : ∀ᵐ Y ∂P, HasSum (fun i => cf e φ i (Ψ Y i)) (Y φ))
    {s : ℕ → Finset ι} (hsm : Monotone s) (hst : Tendsto s atTop atTop) :
    Tendsto (fun N => eLpNorm (fun Y => Y φ - ∑ i ∈ s N, cf e φ i (Ψ Y i)) 2 P) atTop (𝓝 0) := by
  obtain ⟨M, R, hf⟩ := test_bdf φ
  have hO := ou_family S.pos.le hΨ hl
  have hp : ∀ i, MeasurePreserving (fun Y => Ψ Y i) P (modeLaw v ((e i).1 + 1)) := fun i => by
    have h1 := fam_eval (v := v) (fr := fun i => (e i).1) i
    exact h1.comp ⟨hΨ, hl⟩
  have H : ∀ i, GPath (modeLaw v ((e i).1 + 1)) _ := fun i => gpath_mode S.pos.le (Nat.succ_pos (e i).1)
  have hi : ∀ i, Measurable (cf e φ i) := fun i => measurable_cf hf i
  have hiΨ : ∀ i, Measurable fun Y => cf e φ i (Ψ Y i) := fun i => (hi i).comp (hp i).measurable
  -- each term is a centered Gaussian variable
  have hG : ∀ i, 0 ≤ ∫ p, den e v φ i p ∂(volume.prod volume) ∧
      (modeLaw v ((e i).1 + 1)).map (cf e φ i) = gaussianReal 0 (∫ p, den e v φ i p ∂(volume.prod volume)).toNNReal := fun i => by
    refine S03F1.law_of_char (hi i).aemeasurable fun t => ?_
    have hq := (hf.ang (e i))
    have h1 := (H i).char_int (ν := (volume : Measure ℂ)) (τ := fun z : ℂ => Real.log ‖z‖)
      (q := fun z => t * (ang (e i) z.arg * φ z)) measurable_logn (hq.meas.const_mul t)
      ((hq.log_int.const_mul |t|).congr (Eventually.of_forall fun z => by simp only [abs_mul]; ring))
    have e1 : ∀ X : C(ℝ, ℝ), ∫ z, X (Real.log ‖z‖) * (t * (ang (e i) z.arg * φ z)) = t * cf e φ i X := fun X => by
      unfold cf; rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun z => by ring)
    simp only [e1] at h1
    refine h1.trans ?_
    congr 1
    rw [integral_prod _ (S.den_int hf i), ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show ∫ w, _ = t ^ 2 * ∫ w, _
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    unfold den; ring
  have hG' : ∀ i, P.map (fun Y => cf e φ i (Ψ Y i)) = gaussianReal 0 (∫ p, den e v φ i p ∂(volume.prod volume)).toNNReal := fun i => by
    rw [← (hG i).2, ← (hp i).map_eq, Measure.map_map (hi i) (hp i).measurable]; rfl
  have hM : ∀ i, MemLp (fun Y => cf e φ i (Ψ Y i)) 2 P ∧ ∫ Y, cf e φ i (Ψ Y i) ∂P = 0 ∧
      ∫ Y, cf e φ i (Ψ Y i) ^ 2 ∂P = ∫ p, den e v φ i p ∂(volume.prod volume) := fun i =>
    S03F1.moments_of_law (hiΨ i).aemeasurable (hG i).1 (hG' i)
  refine l2_sum (c := fun i => v * (4 * π * R ^ 2) * M * (∫ z, |φ z|) * (1 / (((e i).1 : ℝ) + 1) ^ 2)) (fun i => (hM i).1)
    (fun i j hij => ?_) (fun i => ?_) (S.sum_fr.mul_left _) hs hsm hst
  · have h1 := (hO.indep.indepFun hij).comp (hi i) (hi j)
    have h2 := h1.integral_fun_mul_eq_mul_integral (hiΨ i).aestronglyMeasurable (hiΨ j).aestronglyMeasurable
    refine h2.trans ?_
    show (∫ Y, cf e φ i (Ψ Y i) ∂P) * _ = 0
    rw [(hM i).2.1, zero_mul]
  · rw [(hM i).2.2]
    exact ((Real.le_norm_self _).trans (norm_integral_le_integral_norm _)).trans (S.den_norm hf i)

omit [Countable ι] in
theorem modes_int (hv : 0 ≤ v) {P : Measure (Fld U)} {Ψ : Fld U → ι → C(ℝ, ℝ)} (hΨ : Measurable Ψ) (hl : P.map Ψ = mlaw e v)
    (φ : Test U) (i : ι) : ∀ᵐ Y ∂P, Integrable fun z => Ψ Y i (Real.log ‖z‖) * (ang (e i) z.arg * φ z) := by
  obtain ⟨M, R, hf⟩ := test_bdf φ
  have h1 : MeasurePreserving (fun Y => Ψ Y i) P (modeLaw v ((e i).1 + 1)) :=
    (fam_eval (v := v) (fr := fun i => (e i).1) i).comp ⟨hΨ, hl⟩
  have h2 := (gpath_mode hv (Nat.succ_pos (e i).1)).ae_int (ν := (volume : Measure ℂ)) (τ := fun z : ℂ => Real.log ‖z‖)
    (q := fun z => ang (e i) z.arg * φ z) measurable_logn (hf.ang (e i)).meas (hf.ang (e i)).log_int
  exact h1.quasiMeasurePreserving.ae h2

theorem range_prod_top : Tendsto (fun N => Finset.range N ×ˢ (Finset.univ : Finset Bool)) atTop atTop := by
  refine tendsto_atTop_atTop.2 fun s => ?_
  obtain ⟨N, hN⟩ := (s.image Prod.fst).exists_nat_subset_range
  exact ⟨N, fun M hM i hi => Finset.mem_product.2
    ⟨Finset.mem_range.2 ((Finset.mem_range.1 (hN (Finset.mem_image_of_mem _ hi))).trans_le hM), Finset.mem_univ _⟩⟩

/-- **The modes of the lateral field.** -/
theorem text_modes : (∃ a : ℕ → HField → C(ℝ, ℝ), IsOUFamily (gaussField hWin latH) (fun n : ℕ => 2 / ((n : ℝ) + 1)) (fun n : ℕ => (n : ℝ) + 1) a ∧
      ∀ φ : HTest, Tendsto (fun N => eLpNorm (fun Y => Y φ - ∑ n ∈ Finset.range N,
        ∫ z, a n Y (Real.log ‖z‖) * Real.cos (((n : ℝ) + 1) * z.arg) * φ z) 2 (gaussField hWin latH)) atTop (𝓝 0)) ∧
    ∃ a : ℕ × Bool → PlaneField → C(ℝ, ℝ),
      IsOUFamily (gaussField ⊤ latC) (fun i : ℕ × Bool => 1 / ((i.1 : ℝ) + 1)) (fun i : ℕ × Bool => (i.1 : ℝ) + 1) a ∧
      ∀ φ : PlaneTest, Tendsto (fun N => eLpNorm (fun Y => Y φ - ∑ n ∈ Finset.range N,
        ∫ z, (a (n, Bool.true) Y (Real.log ‖z‖) * Real.cos (((n : ℝ) + 1) * z.arg) +
          a (n, Bool.false) Y (Real.log ‖z‖) * Real.sin (((n : ℝ) + 1) * z.arg)) * φ z) 2 (gaussField ⊤ latC)) atTop (𝓝 0) := by
  obtain ⟨Ψ, mΨ, hl, h⟩ := sys_half.modes
  obtain ⟨Ψ', mΨ', hl', h'⟩ := sys_plane.modes
  refine ⟨⟨fun n Y => Ψ Y n, ou_family (e := fun n : ℕ => (n, true)) two_pos.le mΨ hl, fun φ => ?_⟩,
    fun i Y => Ψ' Y i, ou_family (e := fun i : ℕ × Bool => i) one_pos.le mΨ' hl', fun φ => ?_⟩
  · have h1 := modes_l2 sys_half mΨ hl φ (h.mono fun Y hY => hY.1 φ) Finset.range_mono tendsto_finset_range
    refine h1.congr fun N => ?_
    congr 1; funext Y; congr 1
    refine Finset.sum_congr rfl fun n _ => integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [ang, ite_true, mul_assoc]
  · have h1 := modes_l2 sys_plane mΨ' hl' φ (h'.mono fun Y hY => hY.1 φ)
      (s := fun N => Finset.range N ×ˢ (Finset.univ : Finset Bool))
      (fun a b hab => Finset.product_subset_product_left (Finset.range_mono hab)) range_prod_top
    refine h1.congr' (Eventually.of_forall fun N => eLpNorm_congr_ae ?_)
    filter_upwards [ae_all_iff.2 (modes_int (e := fun i : ℕ × Bool => i) one_pos.le mΨ' hl' φ)] with Y hY
    congr 1
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Fintype.sum_bool]
    have hint : ∀ b, Integrable fun z => Ψ' Y (n, b) (Real.log ‖z‖) * (ang (n, b) z.arg * φ z) := fun b => hY (n, b)
    unfold cf
    rw [← integral_add (hint true) (hint false)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [ang, ite_true, Bool.false_eq_true, ite_false]; ring

end MoT.Sk03
