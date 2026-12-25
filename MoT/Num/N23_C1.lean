import MoT.Num.N23_ContDef
import QuantumZipper.Proofs.Complex.BasicsUnivalent

/-! # Change of chart for `d`-contents

The image under a conformal map `f` of a simple arc with contents `m` has contents `|f'|^d m`. The arc is cut into pieces on
which `f'` is almost constant. The overlap of the thickening of the pieces already treated with the thickening of the next one
has vanishing scaled area, since the contents of the two and of their union are given and `m` has no atoms. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace MoT.N23.Piece

/-- The scaled area of the closed `e`-neighbourhood. -/
private def scaled (d : ℝ) (A : Set ℂ) (e : ℝ) : ℝ := (volume (cthickening e A)).toReal * e ^ (d - 2)

private lemma vol_cthickening_ne_top {A : Set ℂ} (hA : IsCompact A) (e : ℝ) : volume (cthickening e A) ≠ ∞ :=
  (hA.cthickening (r := e)).measure_lt_top.ne

private lemma tendsto_scaled {d : ℝ} {A : Set ℂ} {v : ℝ≥0∞} (h : MoT.N23.HasContent d A v) (hv : v ≠ ∞) :
    Tendsto (scaled d A) (𝓝[>] 0) (𝓝 v.toReal) := by
  refine ((ENNReal.tendsto_toReal hv).comp h).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with e (he : 0 < e)
  simp only [Function.comp_apply, scaled, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg he.le _)]

private lemma tendsto_const_mul_nhdsGT {k : ℝ} (hk : 0 < k) :
    Tendsto (fun e : ℝ => k * e) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h : Tendsto (fun e : ℝ => k * e) (𝓝 0) (𝓝 (k * 0)) := tendsto_id.const_mul k
    rw [mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with e (he : 0 < e)
    exact mul_pos hk he

/-- The area of a conformal image, between the bounds of `|f'|`. -/
private lemma area_image {U A : Set ℂ} {f : ℂ → ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hfi : InjOn f U)
    (hA : MeasurableSet A) (hAU : A ⊆ U) (hAfin : volume A ≠ ∞) {l u : ℝ} (hl : 0 ≤ l)
    (h : ∀ z ∈ A, l ≤ ‖deriv f z‖ ∧ ‖deriv f z‖ ≤ u) :
    volume (f '' A) ≠ ∞ ∧ l ^ 2 * (volume A).toReal ≤ (volume (f '' A)).toReal ∧
      (volume (f '' A)).toReal ≤ u ^ 2 * (volume A).toReal := by
  have hd : ∀ x ∈ A, HasFDerivWithinAt f
      ((ContinuousLinearMap.toSpanSingleton ℂ (deriv f x)).restrictScalars ℝ) A x := by
    intro x hx
    have := (hf.differentiableAt (hU.mem_nhds (hAU hx))).hasDerivAt
    exact (this.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have hdet : ∀ w : ℂ, ((ContinuousLinearMap.toSpanSingleton ℂ w).restrictScalars ℝ).det = ‖w‖ ^ 2 := by
    intro w
    change LinearMap.det ((ContinuousLinearMap.toSpanSingleton ℂ w : ℂ →ₗ[ℂ] ℂ).restrictScalars ℝ) = _
    rw [LinearMap.det_restrictScalars]
    have : LinearMap.det (ContinuousLinearMap.toSpanSingleton ℂ w : ℂ →ₗ[ℂ] ℂ) = w :=
      ContinuousLinearMap.det_toSpanSingleton w
    rw [this, Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]
  have hv : volume (f '' A) = ∫⁻ x in A, ENNReal.ofReal (‖deriv f x‖ ^ 2) := by
    have := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hA hd (hfi.mono hAU) (fun _ => 1)
    rw [setLIntegral_one] at this
    rw [this]
    refine setLIntegral_congr_fun hA fun x _ => ?_
    simp only [mul_one, hdet]
    rw [abs_of_nonneg (sq_nonneg _)]
  have hup : volume (f '' A) ≤ ENNReal.ofReal (u ^ 2) * volume A := by
    rw [hv, ← setLIntegral_const]
    exact setLIntegral_mono' hA fun z hz =>
      ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (h z hz).2 2)
  have hlow : ENNReal.ofReal (l ^ 2) * volume A ≤ volume (f '' A) := by
    rw [hv, ← setLIntegral_const]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem hA] with z hz
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hl (h z hz).1 2)
  have hfin : volume (f '' A) ≠ ∞ := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hAfin) hup
  refine ⟨hfin, ?_, ?_⟩
  · have := ENNReal.toReal_mono hfin hlow
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)] at this
  · have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hAfin) hup
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)] at this

/-- Near a point where `f'` is within `η‖w‖` of `w`, thickenings of the image are squeezed between images of thickenings. -/
private lemma thickening_image {U P : Set ℂ} {f : ℂ → ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) {x₀ w : ℂ}
    {ρ η : ℝ} (hη : 0 ≤ η) (hw : w ≠ 0) (hB : closedBall x₀ ρ ⊆ U)
    (hder : ∀ z ∈ closedBall x₀ ρ, ‖deriv f z - w‖ ≤ η * ‖w‖) (hPc : IsCompact P) (hP : P ⊆ closedBall x₀ (ρ / 2))
    {e : ℝ} (he : 0 ≤ e) (heρ : e ≤ ρ / 2) (hη1 : η ≤ 1) :
    cthickening e P ⊆ closedBall x₀ ρ ∧ f '' cthickening e P ⊆ cthickening ((1 + η) * ‖w‖ * e) (f '' P) ∧
      cthickening ((1 - η) * ‖w‖ * e) (f '' P) ⊆ f '' cthickening e P := by
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hsub : ∀ x ∈ P, closedBall x e ⊆ closedBall x₀ ρ := by
    intro x hx
    refine closedBall_subset_closedBall' ?_
    have := mem_closedBall.1 (hP hx)
    linarith
  have hN : cthickening e P ⊆ closedBall x₀ ρ := by
    rw [hPc.cthickening_eq_biUnion_closedBall he]
    exact iUnion₂_subset hsub
  have happ : ∀ x ∈ closedBall x₀ ρ, ∀ y ∈ closedBall x₀ ρ,
      ‖f x - f y - w * (x - y)‖ ≤ η * ‖w‖ * ‖x - y‖ := by
    intro x hx y hy
    have h := (convex_closedBall x₀ ρ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun z => f z - w * z) (f' := fun z => deriv f z - w) (C := η * ‖w‖)
      (fun z hz => by
        have h1 := (hf.differentiableAt (hU.mem_nhds (hB hz))).hasDerivAt
        have h2 : HasDerivAt (fun z => w * z) w z := by simpa using (hasDerivAt_id z).const_mul w
        exact (h1.sub h2).hasDerivWithinAt)
      hder hy hx
    have e1 : f x - w * x - (f y - w * y) = f x - f y - w * (x - y) := by ring
    rwa [e1] at h
  refine ⟨hN, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    have hz' := hz
    rw [hPc.cthickening_eq_biUnion_closedBall he] at hz'
    obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 hz'
    have hxB : x ∈ closedBall x₀ ρ := hsub x hx (mem_closedBall_self he)
    refine mem_cthickening_of_dist_le _ (f x) _ _ (mem_image_of_mem f hx) ?_
    have h := happ z (hN hz) x hxB
    have h2 : ‖f z - f x‖ ≤ ‖w * (z - x)‖ + η * ‖w‖ * ‖z - x‖ := by
      have := norm_le_norm_add_norm_sub' (f z - f x) (w * (z - x))
      linarith
    rw [norm_mul] at h2
    have hzx' : ‖z - x‖ ≤ e := by rw [← dist_eq_norm]; exact mem_closedBall.1 hzx
    rw [dist_eq_norm]
    calc ‖f z - f x‖ ≤ (1 + η) * ‖w‖ * ‖z - x‖ := by linarith
      _ ≤ (1 + η) * ‖w‖ * e := by gcongr
  · have hr : 0 ≤ (1 - η) * ‖w‖ * e := by
      have : 0 ≤ 1 - η := by linarith
      positivity
    have hfP : IsCompact (f '' P) := hPc.image_of_continuousOn
      (hf.continuousOn.mono (hP.trans ((closedBall_subset_closedBall (by linarith)).trans hB)))
    rw [hfP.cthickening_eq_biUnion_closedBall hr]
    refine iUnion₂_subset ?_
    rintro _ ⟨x, hx, rfl⟩ y hy
    set L : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.toSpanSingleton ℂ w).restrictScalars ℝ with hL
    have hLa : ∀ v, L v = w * v := fun v => by simp [hL, mul_comm]
    let R : L.NonlinearRightInverse :=
      { toFun := fun v => w⁻¹ * v
        nnnorm := ‖w‖₊⁻¹
        bound' := fun v => by simp [norm_mul, norm_inv]
        right_inv' := fun v => by rw [hLa, mul_inv_cancel_left₀ hw] }
    have hA : ApproximatesLinearOn f L (closedBall x₀ ρ) (η.toNNReal * ‖w‖₊) := by
      intro a ha b hb
      rw [hLa]
      simpa [Real.coe_toNNReal η hη] using happ a ha b hb
    have hs := hA.surjOn_closedBall_of_nonlinearRightInverse R he (hsub x hx)
    have hR : ((R.nnnorm : ℝ))⁻¹ - ((η.toNNReal * ‖w‖₊ : ℝ≥0) : ℝ) = (1 - η) * ‖w‖ := by
      change (((‖w‖₊⁻¹ : ℝ≥0) : ℝ))⁻¹ - _ = _
      rw [NNReal.coe_inv, inv_inv, NNReal.coe_mul, Real.coe_toNNReal η hη, coe_nnnorm]
      ring
    rw [hR] at hs
    obtain ⟨z, hz, rfl⟩ := hs hy
    exact ⟨z, mem_cthickening_of_dist_le _ x _ _ hx (mem_closedBall.1 hz), rfl⟩

private lemma measure_Icc_split (m : Measure ℝ) [NullSingletonClass m] {s v w : ℝ} (h1 : s ≤ v) (h2 : v ≤ w) :
    m (Icc s w) = m (Icc s v) + m (Icc v w) := by
  rw [← Icc_union_Ioc_eq_Icc h1 h2, measure_union _ measurableSet_Ioc, measure_congr (Ioc_ae_eq_Icc (μ := m))]
  exact Set.disjoint_left.2 fun x hx hx' => absurd hx'.1 (not_lt.2 hx.2)

/-- **Change of chart.** -/
theorem content_change_of_chart {d : ℝ} (hd : d ∈ Ioo 1 2) {a b : ℝ} {c : ℝ → ℂ} (hc : ContinuousOn c (Icc a b))
    (hi : InjOn c (Icc a b)) (m : Measure ℝ) (hm : ∀ t, m {t} = 0) (hfin : m (Icc a b) ≠ ∞)
    (hcont : ∀ s t, a ≤ s → s ≤ t → t ≤ b → MoT.N23.HasContent d (c '' Icc s t) (m (Icc s t)))
    {U : Set ℂ} (hU : IsOpen U) (hcU : MapsTo c (Icc a b) U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (hfi : InjOn f U) :
    ∀ s t, a ≤ s → s ≤ t → t ≤ b →
      MoT.N23.HasContent d ((f ∘ c) '' Icc s t) (∫⁻ u in Icc s t, ENNReal.ofReal (‖deriv f (c u)‖ ^ d) ∂m) := by
  intro s t has hst htb
  have : NullSingletonClass m := ⟨hm⟩
  have hd0 : 0 < d := by linarith [hd.1]
  have hst_ab : Icc s t ⊆ Icc a b := Icc_subset_Icc has htb
  have hmfin : ∀ {p q : ℝ}, a ≤ p → q ≤ b → m (Icc p q) ≠ ∞ := fun hp hq =>
    ne_top_of_le_ne_top hfin (measure_mono (Icc_subset_Icc hp hq))
  have hcomp : ∀ {p q : ℝ}, a ≤ p → q ≤ b → IsCompact (c '' Icc p q) := fun hp hq =>
    isCompact_Icc.image_of_continuousOn (hc.mono (Icc_subset_Icc hp hq))
  set S := c '' Icc s t with hS
  have hSc : IsCompact S := hcomp has htb
  have hSne : S.Nonempty := (nonempty_Icc.2 hst).image c
  have hSU : S ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩
    exact hcU (hst_ab hx)
  obtain ⟨δ, hδ, hδU⟩ := hSc.exists_cthickening_subset_open hU hSU
  set K := cthickening δ S with hK
  have hKc : IsCompact K := hSc.cthickening
  have hKne : K.Nonempty := hSne.mono (self_subset_cthickening S)
  have hdc : ContinuousOn (deriv f) K := ((hf.analyticOnNhd hU).deriv.continuousOn).mono hδU
  obtain ⟨zμ, hzμ, hmin⟩ := hKc.exists_isMinOn hKne hdc.norm
  obtain ⟨zL, hzL, hmax⟩ := hKc.exists_isMaxOn hKne hdc.norm
  set μ := ‖deriv f zμ‖ with hμdef
  set L := ‖deriv f zL‖ with hLdef
  have hμ : 0 < μ := norm_pos_iff.2 (QuantumZipper.CA.deriv_ne_zero_of_injOn hU hf hfi (hδU hzμ))
  have hμK : ∀ z ∈ K, μ ≤ ‖deriv f z‖ := fun z hz => hmin hz
  have hLK : ∀ z ∈ K, ‖deriv f z‖ ≤ L := fun z hz => hmax hz
  have hSK : S ⊆ K := self_subset_cthickening S
  -- the limit value
  set I := ∫⁻ u in Icc s t, ENNReal.ofReal (‖deriv f (c u)‖ ^ d) ∂m with hI
  have hIfin : I ≠ ∞ := by
    have h : I ≤ ENNReal.ofReal (L ^ d) * m (Icc s t) := by
      rw [hI, ← setLIntegral_const]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      exact ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow (norm_nonneg _) (hLK _ (hSK (mem_image_of_mem c hx))) hd0.le)
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hmfin has htb)) h
  set J := I.toReal with hJ
  have hfS : IsCompact (f '' S) := hSc.image_of_continuousOn (hf.continuousOn.mono hSU)
  have himg : (f ∘ c) '' Icc s t = f '' S := by rw [hS, image_comp]
  rw [himg]
  -- it suffices to treat the real scaled areas
  suffices hmain : Tendsto (scaled d (f '' S)) (𝓝[>] 0) (𝓝 J) by
    have h := ENNReal.tendsto_ofReal hmain
    rw [hJ, ENNReal.ofReal_toReal hIfin] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with e (he : 0 < e)
    rw [scaled, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (vol_cthickening_ne_top hfS e)]
  -- it suffices to bound them up to `η`
  suffices hη : ∀ η : ℝ, 0 < η → η < 1 → ∀ ζ : ℝ, 0 < ζ → ∀ᶠ e in 𝓝[>] (0 : ℝ),
      ((1 - η) / (1 + η)) ^ 2 * J - ζ < scaled d (f '' S) e ∧
        scaled d (f '' S) e < ((1 + η) / (1 - η)) ^ 2 * J + ζ by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hup : Tendsto (fun η : ℝ => ((1 + η) / (1 - η)) ^ 2 * J) (𝓝 0) (𝓝 J) := by
      have h : ContinuousAt (fun η : ℝ => ((1 + η) / (1 - η)) ^ 2 * J) 0 :=
        (((continuousAt_const.add continuousAt_id).div (continuousAt_const.sub continuousAt_id)
          (by norm_num)).pow 2).mul continuousAt_const
      simpa using h.tendsto
    have hlo : Tendsto (fun η : ℝ => ((1 - η) / (1 + η)) ^ 2 * J) (𝓝 0) (𝓝 J) := by
      have h : ContinuousAt (fun η : ℝ => ((1 - η) / (1 + η)) ^ 2 * J) 0 :=
        (((continuousAt_const.sub continuousAt_id).div (continuousAt_const.add continuousAt_id)
          (by norm_num)).pow 2).mul continuousAt_const
      simpa using h.tendsto
    have hev : ∀ᶠ η in 𝓝[>] (0 : ℝ), (0 < η ∧ η < 1) ∧
        ((1 + η) / (1 - η)) ^ 2 * J < J + ε / 2 ∧ J - ε / 2 < ((1 - η) / (1 + η)) ^ 2 * J := by
      refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_)
      · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one' ℝ))] with η h1 h2
        exact ⟨h1, h2⟩
      · exact (hup.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by linarith))
      · exact (hlo.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds (by linarith))
    obtain ⟨η, ⟨h0, h1⟩, h2, h3⟩ := hev.exists
    filter_upwards [hη η h0 h1 (ε / 2) (by linarith)] with e he
    rw [Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith [he.1, he.2]
  intro η hη0 hη1 ζ hζ
  have hα : 0 < 1 - η := by linarith
  have hβ : 0 < 1 + η := by linarith
  -- the radius on which `f'` is almost constant
  obtain ⟨ρ₀, hρ₀, hρ₀K⟩ := Metric.uniformContinuousOn_iff.1 (hKc.uniformContinuousOn_of_continuous hdc)
    (η * μ) (mul_pos hη0 hμ)
  set ρ := min (ρ₀ / 2) δ with hρdef
  have hρ : 0 < ρ := lt_min (by linarith) hδ
  -- the partition
  obtain ⟨τ, hτ, hτc⟩ := Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous hc)
    (ρ / 2) (by linarith)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (t - s) / τ < n := exists_nat_gt _
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (div_nonneg (by linarith) hτ.le) hn
  set h := (t - s) / n with hh
  have hh0 : 0 ≤ h := div_nonneg (by linarith) hn0.le
  have hhτ : h < τ := by
    rw [hh, div_lt_iff₀ hn0]
    rw [div_lt_iff₀ hτ] at hn
    linarith [mul_comm (n : ℝ) τ]
  set u : ℕ → ℝ := fun i => s + i * h with hu
  have hu0 : u 0 = s := by simp [hu]
  have hun : u n = t := by
    simp only [hu, hh]
    field_simp
    ring
  have humono : Monotone u := by
    intro i j hij
    simp only [hu]
    gcongr
  have husucc : ∀ i, u (i + 1) = u i + h := by
    intro i
    simp only [hu]
    push_cast
    ring
  have hus : ∀ i, s ≤ u i := fun i => hu0 ▸ humono (Nat.zero_le i)
  have hut : ∀ i, i ≤ n → u i ≤ t := fun i hi => hun ▸ humono hi
  have huab : ∀ i, i ≤ n → u i ∈ Icc a b := fun i hi => ⟨has.trans (hus i), (hut i hi).trans htb⟩
  set P : ℕ → Set ℂ := fun i => c '' Icc (u i) (u (i + 1)) with hP
  set w : ℕ → ℂ := fun i => deriv f (c (u i)) with hw
  set mP : ℕ → ℝ := fun i => (m (Icc (u i) (u (i + 1)))).toReal with hmP
  have hPc : ∀ i, i < n → IsCompact (P i) := fun i hi =>
    hcomp (huab i hi.le).1 (huab (i + 1) hi).2
  have hPS : ∀ i, i < n → P i ⊆ S := fun i hi =>
    image_mono (Icc_subset_Icc (hus i) (hut (i + 1) hi))
  have hcS : ∀ i, i ≤ n → c (u i) ∈ S := fun i hi => mem_image_of_mem c ⟨hus i, hut i hi⟩
  have hBK : ∀ i, i < n → closedBall (c (u i)) ρ ⊆ K := fun i hi =>
    (closedBall_subset_closedBall (min_le_right _ _)).trans (closedBall_subset_cthickening (hcS i hi.le) δ)
  have hBU : ∀ i, i < n → closedBall (c (u i)) ρ ⊆ U := fun i hi => (hBK i hi).trans hδU
  have hPB : ∀ i, i < n → P i ⊆ closedBall (c (u i)) (ρ / 2) := by
    rintro i hi _ ⟨x, hx, rfl⟩
    refine mem_closedBall.2 (hτc x ?_ (u i) (huab i hi.le) ?_).le
    · exact Icc_subset_Icc (huab i hi.le).1 (huab (i + 1) hi).2 hx
    · have h1 := hx.1
      have h2 := hx.2
      rw [husucc] at h2
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith
  have hwμ : ∀ i, i < n → μ ≤ ‖w i‖ := fun i hi => hμK _ (hSK (hcS i hi.le))
  have hw0 : ∀ i, i < n → 0 < ‖w i‖ := fun i hi => hμ.trans_le (hwμ i hi)
  have hder : ∀ i, i < n → ∀ z ∈ closedBall (c (u i)) ρ, ‖deriv f z - w i‖ ≤ η * ‖w i‖ := by
    intro i hi z hz
    have h1 := hρ₀K z (hBK i hi hz) (c (u i)) (hSK (hcS i hi.le))
      (lt_of_le_of_lt (mem_closedBall.1 hz) (lt_of_le_of_lt (min_le_left _ _) (by linarith)))
    rw [dist_eq_norm] at h1
    exact h1.le.trans (mul_le_mul_of_nonneg_left (hwμ i hi) hη0.le)
  have hder2 : ∀ i, i < n → ∀ z ∈ closedBall (c (u i)) ρ,
      (1 - η) * ‖w i‖ ≤ ‖deriv f z‖ ∧ ‖deriv f z‖ ≤ (1 + η) * ‖w i‖ := by
    intro i hi z hz
    have h1 := hder i hi z hz
    have h2 := norm_le_norm_add_norm_sub' (deriv f z) (w i)
    have h3 := norm_le_norm_add_norm_sub (deriv f z) (w i)
    constructor <;> linarith
  -- the limit value, piece by piece
  have hIsum : ∀ k, k ≤ n → ∫⁻ x in Icc s (u k), ENNReal.ofReal (‖deriv f (c x)‖ ^ d) ∂m
      = ∑ i ∈ Finset.range k, ∫⁻ x in Icc (u i) (u (i + 1)), ENNReal.ofReal (‖deriv f (c x)‖ ^ d) ∂m := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [hu0, Icc_self, Measure.restrict_singleton, hm]
      simp
    | succ k ih =>
      intro hk
      rw [Finset.sum_range_succ, ← ih (by omega), ← Icc_union_Ioc_eq_Icc (hus k) (humono (Nat.le_succ k)),
        lintegral_union measurableSet_Ioc, setLIntegral_congr (Ioc_ae_eq_Icc (μ := m))]
      exact Set.disjoint_left.2 fun x hx hx' => absurd hx'.1 (not_lt.2 hx.2)
  have hpiece : ∀ i, i < n →
      ((1 - η) * ‖w i‖) ^ d * mP i ≤
          (∫⁻ x in Icc (u i) (u (i + 1)), ENNReal.ofReal (‖deriv f (c x)‖ ^ d) ∂m).toReal ∧
        (∫⁻ x in Icc (u i) (u (i + 1)), ENNReal.ofReal (‖deriv f (c x)‖ ^ d) ∂m).toReal ≤
          ((1 + η) * ‖w i‖) ^ d * mP i := by
    intro i hi
    have hmi : m (Icc (u i) (u (i + 1))) ≠ ∞ := hmfin (huab i hi.le).1 (huab (i + 1) hi).2
    have hx : ∀ x ∈ Icc (u i) (u (i + 1)), c x ∈ closedBall (c (u i)) ρ := fun x hx =>
      closedBall_subset_closedBall (by linarith) (hPB i hi (mem_image_of_mem c hx))
    set V := ∫⁻ x in Icc (u i) (u (i + 1)), ENNReal.ofReal (‖deriv f (c x)‖ ^ d) ∂m with hV
    have hup : V ≤ ENNReal.ofReal (((1 + η) * ‖w i‖) ^ d) * m (Icc (u i) (u (i + 1))) := by
      rw [hV, ← setLIntegral_const]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x h'
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) (hder2 i hi _ (hx x h')).2 hd0.le)
    have hlo : ENNReal.ofReal (((1 - η) * ‖w i‖) ^ d) * m (Icc (u i) (u (i + 1))) ≤ V := by
      rw [hV, ← setLIntegral_const]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x h'
      exact ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow (mul_nonneg hα.le (norm_nonneg _)) (hder2 i hi _ (hx x h')).1 hd0.le)
    have hVfin : V ≠ ∞ := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hmi) hup
    constructor
    · have := ENNReal.toReal_mono hVfin hlo
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal
        (Real.rpow_nonneg (mul_nonneg hα.le (norm_nonneg _)) _)] at this
    · have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hmi) hup
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal
        (Real.rpow_nonneg (mul_nonneg hβ.le (norm_nonneg _)) _)] at this
  have hJsum : J = ∑ i ∈ Finset.range n,
      (∫⁻ x in Icc (u i) (u (i + 1)), ENNReal.ofReal (‖deriv f (c x)‖ ^ d) ∂m).toReal := by
    have h1 := hIsum n le_rfl
    rw [hun] at h1
    rw [hJ, hI, h1, ENNReal.toReal_sum]
    intro i hi
    refine ne_top_of_le_ne_top hIfin ?_
    have hin := Finset.mem_range.1 hi
    exact lintegral_mono' (Measure.restrict_mono (Icc_subset_Icc (hus i) (hut (i + 1) hin)) le_rfl) le_rfl
  have hJlo : ∑ i ∈ Finset.range n, ((1 - η) * ‖w i‖) ^ d * mP i ≤ J := by
    rw [hJsum]
    exact Finset.sum_le_sum fun i hi => (hpiece i (Finset.mem_range.1 hi)).1
  have hJup : J ≤ ∑ i ∈ Finset.range n, ((1 + η) * ‖w i‖) ^ d * mP i := by
    rw [hJsum]
    exact Finset.sum_le_sum fun i hi => (hpiece i (Finset.mem_range.1 hi)).2
  -- limits of the scaled areas of the pieces
  have hGP : ∀ i, i < n → ∀ k : ℝ, 0 < k →
      Tendsto (fun e => scaled d (P i) (e / k)) (𝓝[>] 0) (𝓝 (mP i)) := by
    intro i hi k hk
    have h1 := tendsto_scaled (hcont (u i) (u (i + 1)) (huab i hi.le).1 (humono (Nat.le_succ i)) (huab (i + 1) hi).2)
      (hmfin (huab i hi.le).1 (huab (i + 1) hi).2)
    refine (h1.comp (tendsto_const_mul_nhdsGT (inv_pos.2 hk))).congr fun e => ?_
    simp [Function.comp_apply, hP, div_eq_inv_mul]
  have hrpow : ∀ (k e : ℝ), 0 < k → 0 < e → e ^ (d - 2) = k ^ (d - 2) * (e / k) ^ (d - 2) := by
    intro k e hk he
    rw [← Real.mul_rpow hk.le (div_pos he hk).le, mul_div_cancel₀ e hk.ne']
  have halg : ∀ (k k' : ℝ), 0 < k → 0 < k' → k' ^ 2 * k ^ (d - 2) = (k' / k) ^ 2 * k ^ d := by
    intro k k' hk _
    rw [Real.rpow_sub hk, Real.rpow_two]
    field_simp
  -- the unions
  set Q : ℕ → Set ℂ := fun k => ⋃ i ∈ Finset.range k, P i with hQ
  have hQsucc : ∀ k, Q (k + 1) = Q k ∪ P k := by
    intro k
    simp only [hQ, Finset.range_add_one, Finset.set_biUnion_insert, union_comm]
  have hQarc : ∀ k, Q (k + 1) = c '' Icc s (u (k + 1)) := by
    intro k
    induction k with
    | zero =>
      rw [hQsucc]
      simp [hQ, hP, hu0]
    | succ k ih =>
      rw [hQsucc, ih]
      simp only [hP]
      rw [← image_union, Icc_union_Icc_eq_Icc (hus _) (humono (Nat.le_succ _))]
  have hQn : Q n = S := by
    obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by
      have : 0 < n := by exact_mod_cast hn0
      omega⟩
    rw [hk, hQarc, ← hk, hun]
  have hQc : ∀ k, k ≤ n → IsCompact (Q k) := fun k hk =>
    (Finset.range k).isCompact_biUnion fun i hi => hPc i (lt_of_lt_of_le (Finset.mem_range.1 hi) hk)
  -- the upper bound
  have hupper : ∀ᶠ e in 𝓝[>] (0 : ℝ), scaled d (f '' S) e ≤ ∑ i ∈ Finset.range n,
      ((1 + η) * ‖w i‖) ^ 2 * ((1 - η) * ‖w i‖) ^ (d - 2) * scaled d (P i) (e / ((1 - η) * ‖w i‖)) := by
    have hsmall : ∀ᶠ e in 𝓝[>] (0 : ℝ), e < (1 - η) * μ * (ρ / 2) :=
      nhdsWithin_le_nhds (Iio_mem_nhds (by positivity))
    filter_upwards [self_mem_nhdsWithin, hsmall] with e (he : 0 < e) he2
    have hk : ∀ i, i < n → 0 < (1 - η) * ‖w i‖ := fun i hi => mul_pos hα (hw0 i hi)
    have hei : ∀ i, i < n → e / ((1 - η) * ‖w i‖) ≤ ρ / 2 := by
      intro i hi
      rw [div_le_iff₀ (hk i hi)]
      have h1 : (1 - η) * μ * (ρ / 2) ≤ (1 - η) * ‖w i‖ * (ρ / 2) := by
        have := hwμ i hi
        gcongr
      linarith [mul_comm (ρ / 2) ((1 - η) * ‖w i‖)]
    have hone : ∀ i, i < n → (volume (cthickening e (f '' P i))).toReal ≤
        ((1 + η) * ‖w i‖) ^ 2 * (volume (cthickening (e / ((1 - η) * ‖w i‖)) (P i))).toReal := by
      intro i hi
      have hei0 : 0 ≤ e / ((1 - η) * ‖w i‖) := (div_pos he (hk i hi)).le
      obtain ⟨hNB, -, hsub⟩ := thickening_image hU hf hη0.le (norm_pos_iff.1 (hw0 i hi)) (hBU i hi) (hder i hi)
        (hPc i hi) (hPB i hi) hei0 (hei i hi) hη1.le
      rw [mul_div_cancel₀ e (hk i hi).ne'] at hsub
      have ha := area_image hU hf hfi (A := cthickening (e / ((1 - η) * ‖w i‖)) (P i))
        isClosed_cthickening.measurableSet (hNB.trans (hBU i hi)) (vol_cthickening_ne_top (hPc i hi) _)
        (mul_nonneg hα.le (norm_nonneg (w i))) (fun z hz => hder2 i hi z (hNB hz))
      exact (ENNReal.toReal_mono ha.1 (measure_mono hsub)).trans ha.2.2
    have hsum : ∀ k, k ≤ n → (volume (cthickening e (f '' Q k))).toReal ≤
        ∑ i ∈ Finset.range k, (volume (cthickening e (f '' P i))).toReal := by
      intro k
      induction k with
      | zero => intro _; simp [hQ]
      | succ k ih =>
        intro hk'
        have hfQ : IsCompact (f '' Q k) := (hQc k (by omega)).image_of_continuousOn
          (hf.continuousOn.mono (iUnion₂_subset fun i hi =>
            (hPS i (lt_of_lt_of_le (Finset.mem_range.1 hi) (by omega))).trans hSU))
        have hfP : IsCompact (f '' P k) := (hPc k (by omega)).image_of_continuousOn
          (hf.continuousOn.mono ((hPS k (by omega)).trans hSU))
        have htop : volume (cthickening e (f '' Q k)) + volume (cthickening e (f '' P k)) ≠ ∞ :=
          ENNReal.add_ne_top.2 ⟨vol_cthickening_ne_top hfQ e, vol_cthickening_ne_top hfP e⟩
        rw [Finset.sum_range_succ, hQsucc, image_union, cthickening_union]
        refine (ENNReal.toReal_mono htop (measure_union_le _ _)).trans ?_
        rw [ENNReal.toReal_add (vol_cthickening_ne_top hfQ e) (vol_cthickening_ne_top hfP e)]
        exact add_le_add (ih (by omega)) le_rfl
    have htot := hsum n le_rfl
    rw [hQn] at htot
    have htot2 := htot.trans (Finset.sum_le_sum fun i hi => hone i (Finset.mem_range.1 hi))
    refine (mul_le_mul_of_nonneg_right htot2 (Real.rpow_nonneg he.le _)).trans_eq ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hrpow _ e (hk i (Finset.mem_range.1 hi)) he, scaled]
    ring
  -- the overlaps
  have hO : ∀ k, k < n → Tendsto (fun r : ℝ =>
      (volume (cthickening r (Q k) ∩ cthickening r (P k))).toReal * r ^ (d - 2)) (𝓝[>] 0) (𝓝 0) := by
    intro k hk
    rcases k with _ | j
    · have : Q 0 = ∅ := by simp [hQ]
      simp [this]
    have hj : j + 1 ≤ n := hk.le
    have h1 := tendsto_scaled (hcont s (u (j + 1)) has (hus _) (huab _ hj).2) (hmfin has (huab _ hj).2)
    have h2 := tendsto_scaled (hcont (u (j + 1)) (u (j + 1 + 1)) (huab _ hj).1 (humono (Nat.le_succ _))
      (huab _ hk).2) (hmfin (huab _ hj).1 (huab _ hk).2)
    have h3 := tendsto_scaled (hcont s (u (j + 1 + 1)) has (hus _) (huab _ hk).2) (hmfin has (huab _ hk).2)
    have h := (h1.add h2).sub h3
    have hz : (m (Icc s (u (j + 1)))).toReal + (m (Icc (u (j + 1)) (u (j + 1 + 1)))).toReal
        - (m (Icc s (u (j + 1 + 1)))).toReal = 0 := by
      rw [measure_Icc_split m (hus (j + 1)) (humono (Nat.le_succ (j + 1))),
        ENNReal.toReal_add (hmfin has (huab _ hj).2) (hmfin (huab _ hj).1 (huab _ hk).2)]
      ring
    rw [hz] at h
    refine h.congr fun r => ?_
    have hQj : Q (j + 1) = c '' Icc s (u (j + 1)) := hQarc j
    have hQj2 : Q (j + 1) ∪ P (j + 1) = c '' Icc s (u (j + 1 + 1)) := by rw [← hQsucc]; exact hQarc (j + 1)
    have hcQ : IsCompact (Q (j + 1)) := hQc _ hj
    have hcP : IsCompact (P (j + 1)) := hPc _ hk
    have hui := measure_union_add_inter (μ := volume) (cthickening r (Q (j + 1)))
      (t := cthickening r (P (j + 1))) isClosed_cthickening.measurableSet
    rw [← cthickening_union] at hui
    have htR := congrArg ENNReal.toReal hui
    rw [ENNReal.toReal_add (vol_cthickening_ne_top (hcQ.union hcP) r)
        (measure_ne_top_of_subset inter_subset_left (vol_cthickening_ne_top hcQ r)),
      ENNReal.toReal_add (vol_cthickening_ne_top hcQ r) (vol_cthickening_ne_top hcP r)] at htR
    have hPj : P (j + 1) = c '' Icc (u (j + 1)) (u (j + 1 + 1)) := rfl
    simp only [scaled, ← hQj, ← hPj, ← hQj2]
    linear_combination (-(r ^ (d - 2))) * htR
  -- the lower bound
  set M := ((1 + η) * μ)⁻¹ with hM
  have hM0 : 0 < M := inv_pos.2 (mul_pos hβ hμ)
  have hlower : ∀ᶠ e in 𝓝[>] (0 : ℝ),
      (∑ i ∈ Finset.range n,
          ((1 - η) * ‖w i‖) ^ 2 * ((1 + η) * ‖w i‖) ^ (d - 2) * scaled d (P i) (e / ((1 + η) * ‖w i‖)))
        - L ^ 2 * ∑ k ∈ Finset.range n,
          (volume (cthickening (M * e) (Q k) ∩ cthickening (M * e) (P k))).toReal * e ^ (d - 2)
        ≤ scaled d (f '' S) e := by
    have hsmall : ∀ᶠ e in 𝓝[>] (0 : ℝ), e < μ * (ρ / 2) :=
      nhdsWithin_le_nhds (Iio_mem_nhds (by positivity))
    filter_upwards [self_mem_nhdsWithin, hsmall] with e (he : 0 < e) he2
    have hk : ∀ i, i < n → 0 < (1 + η) * ‖w i‖ := fun i hi => mul_pos hβ (hw0 i hi)
    set E : ℕ → Set ℂ := fun i => cthickening (e / ((1 + η) * ‖w i‖)) (P i) with hE
    have hei : ∀ i, i < n → e / ((1 + η) * ‖w i‖) ≤ ρ / 2 := by
      intro i hi
      rw [div_le_iff₀ (hk i hi)]
      have h1 : μ * (ρ / 2) ≤ ‖w i‖ * (ρ / 2) := by
        have := hwμ i hi
        gcongr
      have h2 : ‖w i‖ * (ρ / 2) ≤ (1 + η) * ‖w i‖ * (ρ / 2) := by
        have : ‖w i‖ ≤ (1 + η) * ‖w i‖ := le_mul_of_one_le_left (norm_nonneg _) (by linarith)
        gcongr
      linarith [mul_comm (ρ / 2) ((1 + η) * ‖w i‖)]
    have hthick : ∀ i, i < n → E i ⊆ closedBall (c (u i)) ρ ∧ f '' E i ⊆ cthickening e (f '' P i) := by
      intro i hi
      have hei0 : 0 ≤ e / ((1 + η) * ‖w i‖) := (div_pos he (hk i hi)).le
      obtain ⟨hNB, hsub, -⟩ := thickening_image hU hf hη0.le (norm_pos_iff.1 (hw0 i hi)) (hBU i hi) (hder i hi)
        (hPc i hi) (hPB i hi) hei0 (hei i hi) hη1.le
      rw [mul_div_cancel₀ e (hk i hi).ne'] at hsub
      exact ⟨hNB, hsub⟩
    have hEc : ∀ i, i < n → IsCompact (E i) := fun i hi => (hPc i hi).cthickening
    have hEU : ∀ i, i < n → E i ⊆ U := fun i hi => (hthick i hi).1.trans (hBU i hi)
    have ha : ∀ i, i < n → volume (f '' E i) ≠ ∞ ∧
        ((1 - η) * ‖w i‖) ^ 2 * (volume (E i)).toReal ≤ (volume (f '' E i)).toReal := by
      intro i hi
      have := area_image hU hf hfi (hEc i hi).measurableSet (hEU i hi) (hEc i hi).measure_lt_top.ne
        (mul_nonneg hα.le (norm_nonneg (w i))) (fun z hz => hder2 i hi z ((hthick i hi).1 hz))
      exact ⟨this.1, this.2.1⟩
    set F : ℕ → Set ℂ := fun k => ⋃ i ∈ Finset.range k, E i with hF
    have hFsucc : ∀ k, F (k + 1) = F k ∪ E k := by
      intro k
      simp only [hF, Finset.range_add_one, Finset.set_biUnion_insert, union_comm]
    have hFc : ∀ k, k ≤ n → IsCompact (F k) := fun k hk' =>
      (Finset.range k).isCompact_biUnion fun i hi => hEc i (lt_of_lt_of_le (Finset.mem_range.1 hi) hk')
    have hFU : ∀ k, k ≤ n → F k ⊆ U := fun k hk' =>
      iUnion₂_subset fun i hi => hEU i (lt_of_lt_of_le (Finset.mem_range.1 hi) hk')
    have hFfin : ∀ k, k ≤ n → volume (f '' F k) ≠ ∞ := fun k hk' =>
      ((hFc k hk').image_of_continuousOn (hf.continuousOn.mono (hFU k hk'))).measure_lt_top.ne
    have hind : ∀ k, k ≤ n → (∑ i ∈ Finset.range k, (volume (f '' E i)).toReal)
        - L ^ 2 * ∑ i ∈ Finset.range k,
            (volume (cthickening (M * e) (Q i) ∩ cthickening (M * e) (P i))).toReal
        ≤ (volume (f '' F k)).toReal := by
      intro k
      induction k with
      | zero => intro _; simp [hF]
      | succ k ih =>
        intro hk'
        have hkn : k < n := by omega
        have hFk : F k ⊆ cthickening (M * e) (Q k) := by
          refine iUnion₂_subset fun i hi => ?_
          have hin : i < n := lt_trans (Finset.mem_range.1 hi) hkn
          have hle : e / ((1 + η) * ‖w i‖) ≤ M * e := by
            rw [hM, inv_mul_eq_div]
            have := hwμ i hin
            gcongr
          exact (cthickening_mono hle _).trans
            (cthickening_subset_of_subset _ (subset_biUnion_of_mem (u := P) (Finset.mem_coe.2 hi)))
        have hEk : E k ⊆ cthickening (M * e) (P k) := by
          refine cthickening_mono ?_ _
          rw [hM, inv_mul_eq_div]
          have := hwμ k hkn
          gcongr
        have hinterU : F k ∩ E k ⊆ U := inter_subset_right.trans (hEU k hkn)
        have hint := area_image hU hf hfi (A := F k ∩ E k)
          ((hFc k hkn.le).measurableSet.inter (hEc k hkn).measurableSet) hinterU
          (measure_ne_top_of_subset inter_subset_right (hEc k hkn).measure_lt_top.ne) (l := 0) (u := L)
          le_rfl (fun z hz => ⟨norm_nonneg _, hLK z (hBK k hkn ((hthick k hkn).1 hz.2))⟩)
        have hQP : (volume (F k ∩ E k)).toReal ≤
            (volume (cthickening (M * e) (Q k) ∩ cthickening (M * e) (P k))).toReal :=
          ENNReal.toReal_mono
            (measure_ne_top_of_subset inter_subset_right (vol_cthickening_ne_top (hPc k hkn) _))
            (measure_mono (inter_subset_inter hFk hEk))
        have hmeas : MeasurableSet (f '' E k) :=
          ((hEc k hkn).image_of_continuousOn (hf.continuousOn.mono (hEU k hkn))).measurableSet
        have hui := measure_union_add_inter (μ := volume) (f '' F k) (t := f '' E k) hmeas
        rw [← image_union, ← hfi.image_inter (hFU k hkn.le) (hEU k hkn), ← hFsucc] at hui
        have htR := congrArg ENNReal.toReal hui
        rw [ENNReal.toReal_add (hFfin _ hk') hint.1, ENNReal.toReal_add (hFfin k hkn.le) (ha k hkn).1] at htR
        have hb : (volume (f '' (F k ∩ E k))).toReal ≤ L ^ 2 *
            (volume (cthickening (M * e) (Q k) ∩ cthickening (M * e) (P k))).toReal :=
          hint.2.2.trans (mul_le_mul_of_nonneg_left hQP (sq_nonneg _))
        rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add]
        linarith [ih hkn.le]
    have hFS : f '' F n ⊆ cthickening e (f '' S) := by
      simp only [hF, image_iUnion]
      exact iUnion₂_subset fun i hi => (hthick i (Finset.mem_range.1 hi)).2.trans
        (cthickening_subset_of_subset _ (image_mono (hPS i (Finset.mem_range.1 hi))))
    have h1 := (hind n le_rfl).trans
      (ENNReal.toReal_mono (vol_cthickening_ne_top hfS e) (measure_mono hFS))
    have h2 : ∑ i ∈ Finset.range n, ((1 - η) * ‖w i‖) ^ 2 * (volume (E i)).toReal
        ≤ ∑ i ∈ Finset.range n, (volume (f '' E i)).toReal :=
      Finset.sum_le_sum fun i hi => (ha i (Finset.mem_range.1 hi)).2
    have h3 := mul_le_mul_of_nonneg_right ((sub_le_sub_right h2 _).trans h1) (Real.rpow_nonneg he.le (d - 2))
    refine le_trans (le_of_eq ?_) h3
    rw [sub_mul, mul_assoc (L ^ 2), Finset.sum_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hrpow _ e (hk i (Finset.mem_range.1 hi)) he, scaled]
    simp only [hE]
    ring
  -- conclusion
  have hUlim : Tendsto (fun e => ∑ i ∈ Finset.range n,
      ((1 + η) * ‖w i‖) ^ 2 * ((1 - η) * ‖w i‖) ^ (d - 2) * scaled d (P i) (e / ((1 - η) * ‖w i‖))) (𝓝[>] 0)
      (𝓝 (∑ i ∈ Finset.range n, ((1 + η) * ‖w i‖) ^ 2 * ((1 - η) * ‖w i‖) ^ (d - 2) * mP i)) :=
    tendsto_finsetSum _ fun i hi =>
      (hGP i (Finset.mem_range.1 hi) _ (mul_pos hα (hw0 i (Finset.mem_range.1 hi)))).const_mul _
  have hLlim : Tendsto (fun e => (∑ i ∈ Finset.range n,
        ((1 - η) * ‖w i‖) ^ 2 * ((1 + η) * ‖w i‖) ^ (d - 2) * scaled d (P i) (e / ((1 + η) * ‖w i‖)))
        - L ^ 2 * ∑ k ∈ Finset.range n,
          (volume (cthickening (M * e) (Q k) ∩ cthickening (M * e) (P k))).toReal * e ^ (d - 2)) (𝓝[>] 0)
      (𝓝 ((∑ i ∈ Finset.range n, ((1 - η) * ‖w i‖) ^ 2 * ((1 + η) * ‖w i‖) ^ (d - 2) * mP i)
        - L ^ 2 * ∑ k ∈ Finset.range n, (0 : ℝ))) := by
    refine (tendsto_finsetSum _ fun i hi =>
      (hGP i (Finset.mem_range.1 hi) _ (mul_pos hβ (hw0 i (Finset.mem_range.1 hi)))).const_mul _).sub
      ((tendsto_finsetSum _ fun k hk => ?_).const_mul _)
    have h := ((hO k (Finset.mem_range.1 hk)).comp (tendsto_const_mul_nhdsGT hM0)).div_const (M ^ (d - 2))
    rw [zero_div] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with e (he : 0 < e)
    have hMd : M ^ (d - 2) ≠ 0 := (Real.rpow_pos_of_pos hM0 _).ne'
    rw [Function.comp_apply, Real.mul_rpow hM0.le he.le]
    field_simp
  rw [Finset.sum_const_zero, mul_zero, sub_zero] at hLlim
  have hUle : ∑ i ∈ Finset.range n, ((1 + η) * ‖w i‖) ^ 2 * ((1 - η) * ‖w i‖) ^ (d - 2) * mP i
      ≤ ((1 + η) / (1 - η)) ^ 2 * J := by
    have h1 : ∀ i ∈ Finset.range n, ((1 + η) * ‖w i‖) ^ 2 * ((1 - η) * ‖w i‖) ^ (d - 2) * mP i
        = ((1 + η) / (1 - η)) ^ 2 * (((1 - η) * ‖w i‖) ^ d * mP i) := by
      intro i hi
      have hw' := hw0 i (Finset.mem_range.1 hi)
      rw [halg _ _ (mul_pos hα hw') (mul_pos hβ hw'), mul_div_mul_right _ _ hw'.ne', mul_assoc]
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hJlo (sq_nonneg _)
  have hLge : ((1 - η) / (1 + η)) ^ 2 * J
      ≤ ∑ i ∈ Finset.range n, ((1 - η) * ‖w i‖) ^ 2 * ((1 + η) * ‖w i‖) ^ (d - 2) * mP i := by
    have h1 : ∀ i ∈ Finset.range n, ((1 - η) * ‖w i‖) ^ 2 * ((1 + η) * ‖w i‖) ^ (d - 2) * mP i
        = ((1 - η) / (1 + η)) ^ 2 * (((1 + η) * ‖w i‖) ^ d * mP i) := by
      intro i hi
      have hw' := hw0 i (Finset.mem_range.1 hi)
      rw [halg _ _ (mul_pos hβ hw') (mul_pos hα hw'), mul_div_mul_right _ _ hw'.ne', mul_assoc]
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hJup (sq_nonneg _)
  have hA := hUlim.eventually (gt_mem_nhds (show _ < ((1 + η) / (1 - η)) ^ 2 * J + ζ by linarith))
  have hB := hLlim.eventually (lt_mem_nhds (show ((1 - η) / (1 + η)) ^ 2 * J - ζ < _ by linarith))
  filter_upwards [hupper, hlower, hA, hB] with e h1 h2 h3 h4
  exact ⟨lt_of_lt_of_le h4 h2, lt_of_le_of_lt h1 h3⟩

end MoT.N23.Piece
