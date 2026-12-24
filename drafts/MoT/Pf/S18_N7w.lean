import MoT.SfcCone
import IGBlueprint.Lib.N27_1TotalField
import IGBlueprint.Lib.N43_5FinWnd
import IGBlueprint.Lib.N17_2Window
import QuantumZipper.Proofs.LQG.LocalRule

/-!
# 18.N18.7, the Weyl clause

If a walk has a common length of positive mass on every interval, then the length of the field plus a continuous function
`f` is the old one times `exp (γ f / 2)`. No probability is used: in every shore chart the old length charges the times
read, so the vague limit of the approximating densities exists, and adding `f` multiplies the densities by a factor which
converges locally uniformly on the edge.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT.Sfc

namespace MoT.Pf.S18_N7

/-! ### A density on top of an arbitrary density -/

/-- For a positive measurable weight `W`, `(μ.withDensity d).withDensity W = μ.withDensity (W * d)`, whatever the function
`d` is. -/
theorem withDensity_weight {α : Type*} [MeasurableSpace α] (μ : Measure α) (d : α → ℝ≥0∞) {w : α → ℝ}
    (hw : Measurable w) :
    (μ.withDensity d).withDensity (fun x => ENNReal.ofReal (Real.exp (w x)))
      = μ.withDensity (fun x => ENNReal.ofReal (Real.exp (w x)) * d x) := by
  refine Measure.ext fun A hA => ?_
  rw [withDensity_apply _ hA, withDensity_apply _ hA]
  set W := fun x => ENNReal.ofReal (Real.exp (w x)) with hW
  set L := ∫⁻ x in A, W x ∂μ.withDensity d with hL
  set R := ∫⁻ x in A, W x * d x ∂μ with hR
  have key : ∀ η : ℝ, 0 < η → L ≤ ENNReal.ofReal (Real.exp η) * R ∧ R ≤ ENNReal.ofReal (Real.exp η) * L := by
    intro η hη
    set B : ℤ → Set α := fun i => A ∩ (fun x => ⌊w x / η⌋) ⁻¹' {i} with hB
    have hBm : ∀ i, MeasurableSet (B i) := fun i =>
      hA.inter ((Int.measurable_floor.comp (hw.div_const η)) (measurableSet_singleton i))
    have hBd : Pairwise (Function.onFun Disjoint B) := fun i j hij =>
      Set.disjoint_left.2 fun x hx hx' => hij (hx.2.symm.trans hx'.2)
    have hBu : ⋃ i, B i = A := by
      ext x; simp [hB]
    have hb : ∀ i, ∀ x ∈ B i, ENNReal.ofReal (Real.exp (i * η)) ≤ W x ∧
        W x ≤ ENNReal.ofReal (Real.exp η) * ENNReal.ofReal (Real.exp (i * η)) := by
      intro i x hx
      have h1 : (i : ℝ) * η ≤ w x ∧ w x ≤ η + i * η := by
        have h2 := Int.floor_eq_iff.1 (show ⌊w x / η⌋ = i from hx.2)
        rw [le_div_iff₀ hη, div_lt_iff₀ hη] at h2
        exact ⟨h2.1, by nlinarith [h2.2]⟩
      refine ⟨ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 h1.1), ?_⟩
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 h1.2)
    have hL' : L = ∑' i, ∫⁻ x in B i, W x ∂μ.withDensity d := by
      rw [hL, ← lintegral_iUnion hBm hBd, hBu]
    have hR' : R = ∑' i, ∫⁻ x in B i, W x * d x ∂μ := by
      rw [hR, ← lintegral_iUnion hBm hBd, hBu]
    have hd : ∀ i, (μ.withDensity d) (B i) = ∫⁻ x in B i, d x ∂μ := fun i => withDensity_apply _ (hBm i)
    have htop : ∀ i : ℤ, ENNReal.ofReal (Real.exp (i * η)) ≠ ∞ := fun _ => ENNReal.ofReal_ne_top
    have htop' : ENNReal.ofReal (Real.exp η) * ENNReal.ofReal (Real.exp (0 : ℝ)) ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    constructor
    · rw [hL', hR', ← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun i => ?_
      calc ∫⁻ x in B i, W x ∂μ.withDensity d
          ≤ ∫⁻ _ in B i, ENNReal.ofReal (Real.exp η) * ENNReal.ofReal (Real.exp (i * η)) ∂μ.withDensity d :=
            setLIntegral_mono measurable_const fun x hx => (hb i x hx).2
        _ = ENNReal.ofReal (Real.exp η) * (ENNReal.ofReal (Real.exp (i * η)) * ∫⁻ x in B i, d x ∂μ) := by
            rw [setLIntegral_const, hd, mul_assoc]
        _ = ENNReal.ofReal (Real.exp η) * ∫⁻ x in B i, ENNReal.ofReal (Real.exp (i * η)) * d x ∂μ := by
            rw [lintegral_const_mul' _ _ (htop i)]
        _ ≤ ENNReal.ofReal (Real.exp η) * ∫⁻ x in B i, W x * d x ∂μ :=
            mul_le_mul_right (setLIntegral_mono' (hBm i) fun x hx => mul_le_mul_left (hb i x hx).1 _) _
    · rw [hL', hR', ← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun i => ?_
      calc ∫⁻ x in B i, W x * d x ∂μ
          ≤ ∫⁻ x in B i, (ENNReal.ofReal (Real.exp η) * ENNReal.ofReal (Real.exp (i * η))) * d x ∂μ :=
            setLIntegral_mono' (hBm i) fun x hx => mul_le_mul_left (hb i x hx).2 _
        _ = ENNReal.ofReal (Real.exp η) * (ENNReal.ofReal (Real.exp (i * η)) * ∫⁻ x in B i, d x ∂μ) := by
            rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (htop i)), mul_assoc]
        _ = ENNReal.ofReal (Real.exp η) * ∫⁻ _ in B i, ENNReal.ofReal (Real.exp (i * η)) ∂μ.withDensity d := by
            rw [setLIntegral_const, hd]
        _ ≤ ENNReal.ofReal (Real.exp η) * ∫⁻ x in B i, W x ∂μ.withDensity d :=
            mul_le_mul_right (setLIntegral_mono' (hBm i) fun x hx => (hb i x hx).1) _
  have lim : ∀ X Y : ℝ≥0∞, (∀ η : ℝ, 0 < η → X ≤ ENNReal.ofReal (Real.exp η) * Y) → X ≤ Y := by
    intro X Y h
    have h1 : Tendsto (fun η : ℝ => ENNReal.ofReal (Real.exp η) * Y) (𝓝[>] (0 : ℝ))
        (𝓝 (ENNReal.ofReal (Real.exp 0) * Y)) := by
      refine ENNReal.Tendsto.mul_const ?_ (Or.inl (by simp))
      exact (ENNReal.continuous_ofReal.comp Real.continuous_exp).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rw [Real.exp_zero, ENNReal.ofReal_one, one_mul] at h1
    exact ge_of_tendsto h1 (eventually_nhdsWithin_of_forall fun η hη => h η hη)
  exact le_antisymm (lim _ _ fun η hη => (key η hη).1) (lim _ _ fun η hη => (key η hη).2)

/-! ### Vague limits under a factor which converges locally uniformly -/

/-- If `ν` is the vague limit on `J` of the measures with density `a j`, it charges `J`, and the densities `a' j` are
`exp (w + o(1)) a j` locally uniformly on `J`, then `a' j` has the vague limit `exp w · ν`. -/
theorem vague_factor {J : Set ℝ} (hJ : IsOpen J) {a a' : ℕ → ℝ → ℝ} {ν : Measure ℝ}
    (hν : QuantumZipper.IsVagueLimitOnR J
      (fun j => volume.withDensity fun x => ENNReal.ofReal (a j x)) ν) (hν0 : ν J ≠ 0)
    {w : ℝ → ℝ} (hw : Measurable w) (hwc : ContinuousOn w J)
    (hsw : ∀ K, IsCompact K → K ⊆ J → ∀ ε > 0, ∀ᶠ j in atTop, ∀ x ∈ K,
      Real.exp (w x - ε) * a j x ≤ a' j x ∧ a' j x ≤ Real.exp (w x + ε) * a j x) :
    QuantumZipper.IsVagueLimitOnR J (fun j => volume.withDensity fun x => ENNReal.ofReal (a' j x))
      (ν.withDensity fun x => ENNReal.ofReal (Real.exp (w x))) := by
  obtain ⟨h0, hK, ht⟩ := hν
  refine ⟨withDensity_absolutelyContinuous _ _ h0,
    fun K hKc hKJ => QuantumZipper.GoodSample.withDensity_lt_top hKc (hK K hKc hKJ) (hwc.rexp.mono hKJ), ?_⟩
  set E : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (w x)) with hE
  have hEm : Measurable E := ENNReal.measurable_ofReal.comp hw.exp
  -- nonnegative test functions
  have pos : ∀ g : ℝ → ℝ, Continuous g → HasCompactSupport g → tsupport g ⊆ J → (∀ x, 0 ≤ g x) →
      (∀ᶠ j in atTop, Integrable g (volume.withDensity fun x => ENNReal.ofReal (a' j x))) ∧
      Tendsto (fun j => ∫ x, g x ∂(volume.withDensity fun x => ENNReal.ofReal (a' j x))) atTop
        (𝓝 (∫ x, Real.exp (w x) * g x ∂ν)) := by
    intro g hg hgc hgJ hg0
    set K := tsupport g with hKdef
    have hKc : IsCompact K := hgc
    -- a compact of positive mass
    obtain ⟨K₀, hK₀J, hK₀c, hK₀⟩ : ∃ K₀ ⊆ J, IsCompact K₀ ∧ ν K₀ ≠ 0 := by
      by_contra hcon
      push Not at hcon
      refine hν0 (measure_null_of_locally_null J fun x hx => ?_)
      obtain ⟨r, hr, hrJ⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hJ.mem_nhds hx)
      exact ⟨Metric.closedBall x r, mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds x hr),
        hcon _ hrJ (isCompact_closedBall x r)⟩
    obtain ⟨L, hLc, hKL, hLJ⟩ := exists_compact_between (hKc.union hK₀c) hJ (union_subset hgJ hK₀J)
    obtain ⟨ψ, hψ1, hψ0, hψc, hψr⟩ := exists_continuous_one_zero_of_isCompact (hKc.union hK₀c)
      (isOpen_interior (s := L)).isClosed_compl (disjoint_compl_right_iff_subset.2 hKL)
    have hψJ : tsupport ψ ⊆ J := by
      refine (closure_minimal (fun x hx => ?_) hLc.isClosed).trans hLJ
      by_contra h
      exact hx (hψ0 (fun h' => h (interior_subset h')))
    have hψpos : 0 < ∫ x, ψ x ∂ν := by
      have hfin : ν (tsupport ψ) < ⊤ := hK _ hψc hψJ
      have hint : Integrable ψ ν := by
        refine (integrableOn_iff_integrable_of_support_subset (subset_tsupport ψ)).1 ?_
        exact ψ.continuous.continuousOn.integrableOn_of_subset_isCompact hψc (isClosed_tsupport _).measurableSet
          Subset.rfl hfin.ne
      refine (integral_pos_iff_support_of_nonneg (fun x => (hψr x).1) hint).2 ?_
      refine lt_of_lt_of_le (pos_iff_ne_zero.2 hK₀) (measure_mono fun x hx => ?_)
      have : ψ x = 1 := hψ1 (Or.inr hx)
      simp [Function.mem_support, this]
    have hfinK : ∀ᶠ j in atTop, (volume.withDensity fun x => ENNReal.ofReal (a j x)) K < ⊤ := by
      filter_upwards [(ht ψ ψ.continuous hψc hψJ).eventually (eventually_gt_nhds hψpos)] with j hj
      have hint : Integrable ψ (volume.withDensity fun x => ENNReal.ofReal (a j x)) := by
        by_contra h
        rw [integral_undef h] at hj
        exact lt_irrefl _ hj
      refine lt_of_le_of_lt (measure_mono fun x hx => ?_) (hint.measure_norm_ge_lt_top one_pos)
      have : ψ x = 1 := hψ1 (Or.inl hx)
      simp [this]
    -- the three measures, on the support of the test function
    set μ : ℕ → Measure ℝ := fun j => volume.withDensity fun x => ENNReal.ofReal (a j x) with hμ
    set μ' : ℕ → Measure ℝ := fun j => volume.withDensity fun x => ENNReal.ofReal (a' j x) with hμ'
    obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn (hwc.mono hgJ)
    have hG : Continuous fun x => Real.exp (w x) * g x := by
      refine continuous_iff_continuousAt.2 fun x => ?_
      by_cases hx : x ∈ J
      · exact (hwc.rexp.mul hg.continuousOn).continuousAt (hJ.mem_nhds hx)
      · have h0 : g =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 fun h => hx (hgJ h)
        refine (continuousAt_const (y := (0 : ℝ))).congr (h0.mono fun y hy => ?_)
        simp [hy]
    have hGint : ∀ j, ∫ x, g x ∂(μ j).withDensity E = ∫ x, Real.exp (w x) * g x ∂μ j := by
      intro j
      rw [integral_withDensity_eq_integral_toReal_smul hEm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      exact integral_congr_ae (ae_of_all _ fun x => by simp [hE, ENNReal.toReal_ofReal (Real.exp_pos _).le])
    have hlim : Tendsto (fun j => ∫ x, g x ∂(μ j).withDensity E) atTop (𝓝 (∫ x, Real.exp (w x) * g x ∂ν)) := by
      simp only [hGint]
      refine ht _ hG (hgc.mul_left) ((tsupport_mul_subset_right).trans hgJ)
    have hres : ∀ ρ : Measure ℝ, ∫ x, g x ∂ρ = ∫ x in K, g x ∂ρ := fun ρ =>
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => image_eq_zero_of_notMem_tsupport hx).symm
    have sq : ∀ ε > 0, ∀ᶠ j in atTop, Integrable g (μ' j) ∧
        Real.exp (-ε) * ∫ x, g x ∂(μ j).withDensity E ≤ ∫ x, g x ∂μ' j ∧
        ∫ x, g x ∂μ' j ≤ Real.exp ε * ∫ x, g x ∂(μ j).withDensity E := by
      intro ε hε
      filter_upwards [hsw K hKc hgJ ε hε, hfinK] with j hj hf
      set l := (μ j).withDensity E with hl
      have hlK : l K < ⊤ := by
        rw [hl, withDensity_apply _ hKc.measurableSet]
        refine lt_of_le_of_lt (setLIntegral_mono measurable_const
          (g := fun _ => ENNReal.ofReal (Real.exp B)) fun x hx => ?_) ?_
        · exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ((le_abs_self _).trans (hB x hx)))
        · rw [setLIntegral_const]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf
      have hll : l = volume.withDensity fun x => E x * ENNReal.ofReal (a j x) :=
        withDensity_weight _ _ hw
      have cmp : ∀ c : ℝ, (volume.withDensity fun x => ENNReal.ofReal (Real.exp c) * (E x * ENNReal.ofReal (a j x))).restrict K
          = ENNReal.ofReal (Real.exp c) • l.restrict K := by
        intro c
        refine Measure.ext fun A hA => ?_
        rw [Measure.smul_apply, hll, Measure.restrict_apply hA, Measure.restrict_apply hA,
          withDensity_apply _ (hA.inter hKc.measurableSet), withDensity_apply _ (hA.inter hKc.measurableSet),
          smul_eq_mul, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hval : ∀ c : ℝ, ∀ x, ENNReal.ofReal (Real.exp c) * (E x * ENNReal.ofReal (a j x))
          = ENNReal.ofReal (Real.exp (w x + c) * a j x) := by
        intro c x
        simp only [hE]
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_comm c,
          ENNReal.ofReal_mul (Real.exp_pos _).le]
      have up : (μ' j).restrict K ≤ ENNReal.ofReal (Real.exp ε) • l.restrict K := by
        rw [← cmp ε]
        refine Measure.le_iff.2 fun A hA => ?_
        rw [Measure.restrict_apply hA, Measure.restrict_apply hA, hμ',
          withDensity_apply _ (hA.inter hKc.measurableSet), withDensity_apply _ (hA.inter hKc.measurableSet)]
        refine setLIntegral_mono' (hA.inter hKc.measurableSet) fun x hx => ?_
        rw [hval]
        exact ENNReal.ofReal_le_ofReal (hj x hx.2).2
      have low : ENNReal.ofReal (Real.exp (-ε)) • l.restrict K ≤ (μ' j).restrict K := by
        rw [← cmp (-ε)]
        refine Measure.le_iff.2 fun A hA => ?_
        rw [Measure.restrict_apply hA, Measure.restrict_apply hA, hμ',
          withDensity_apply _ (hA.inter hKc.measurableSet), withDensity_apply _ (hA.inter hKc.measurableSet)]
        refine setLIntegral_mono' (hA.inter hKc.measurableSet) fun x hx => ?_
        rw [hval, ← sub_eq_add_neg]
        exact ENNReal.ofReal_le_ofReal (hj x hx.2).1
      have hgl : IntegrableOn g K l :=
        hg.continuousOn.integrableOn_of_subset_isCompact hKc hKc.measurableSet Subset.rfl hlK.ne
      have hgu : IntegrableOn g K (μ' j) :=
        (hgl.smul_measure ENNReal.ofReal_ne_top).mono_measure up
      have hsc : ∀ c : ℝ, ∫ x, g x ∂(ENNReal.ofReal (Real.exp c) • l.restrict K) = Real.exp c * ∫ x in K, g x ∂l := by
        intro c
        rw [integral_smul_measure, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
      refine ⟨(integrableOn_iff_integrable_of_support_subset (subset_tsupport g)).1 hgu, ?_, ?_⟩
      · rw [hres l, hres (μ' j), ← hsc]
        exact integral_mono_measure low (ae_of_all _ hg0) hgu
      · rw [hres l, hres (μ' j), ← hsc]
        exact integral_mono_measure up (ae_of_all _ hg0) (hgl.smul_measure ENNReal.ofReal_ne_top)
    refine ⟨(sq 1 one_pos).mono fun j h => h.1, tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩⟩
    all_goals
      set L := ∫ x, Real.exp (w x) * g x ∂ν with hLdef
    · have h1 : Tendsto (fun ε => Real.exp (-ε) * L) (𝓝[>] 0) (𝓝 L) := by
        have : Continuous fun ε : ℝ => Real.exp (-ε) * L := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      obtain ⟨ε, hε, hε0⟩ := ((h1.eventually (eventually_gt_nhds hc)).and self_mem_nhdsWithin).exists
      filter_upwards [sq ε hε0, (hlim.const_mul (Real.exp (-ε))).eventually (eventually_gt_nhds hε)] with j hj hj'
      exact lt_of_lt_of_le hj' hj.2.1
    · have h1 : Tendsto (fun ε => Real.exp ε * L) (𝓝[>] 0) (𝓝 L) := by
        have : Continuous fun ε : ℝ => Real.exp ε * L := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      obtain ⟨ε, hε, hε0⟩ := ((h1.eventually (eventually_lt_nhds hc)).and self_mem_nhdsWithin).exists
      filter_upwards [sq ε hε0, (hlim.const_mul (Real.exp ε)).eventually (eventually_lt_nhds hε)] with j hj hj'
      exact lt_of_le_of_lt hj.2.2 hj'
  intro f hf hfc hfJ
  have part : ∀ g : ℝ → ℝ, g = (fun x => max (f x) 0) ∨ g = (fun x => max (-f x) 0) →
      Continuous g ∧ HasCompactSupport g ∧ tsupport g ⊆ J ∧ (∀ x, 0 ≤ g x) := by
    intro g hg
    have hs : Function.support g ⊆ Function.support f := by
      intro x hx h0
      rcases hg with rfl | rfl <;> simp [h0] at hx
    refine ⟨?_, hfc.mono hs, (closure_mono hs).trans hfJ, fun x => ?_⟩
    · rcases hg with rfl | rfl
      exacts [hf.max continuous_const, hf.neg.max continuous_const]
    · rcases hg with rfl | rfl <;> exact le_max_right _ _
  obtain ⟨c1, s1, t1, n1⟩ := part _ (Or.inl rfl)
  obtain ⟨c2, s2, t2, n2⟩ := part _ (Or.inr rfl)
  obtain ⟨i1, l1⟩ := pos _ c1 s1 t1 n1
  obtain ⟨i2, l2⟩ := pos _ c2 s2 t2 n2
  have hdec : ∀ x, f x = max (f x) 0 - max (-f x) 0 := fun x => by
    rcases le_total 0 (f x) with h | h <;> simp [h]
  have hint : ∀ g : ℝ → ℝ, Continuous g → HasCompactSupport g → tsupport g ⊆ J →
      Integrable (fun x => Real.exp (w x) * g x) ν := by
    intro g hg hgc hgJ
    have hsupp : Function.support (fun x => Real.exp (w x) * g x) ⊆ tsupport g := fun x hx =>
      subset_tsupport g (right_ne_zero_of_mul hx)
    refine (integrableOn_iff_integrable_of_support_subset hsupp).1 ?_
    exact ((hwc.mono hgJ).rexp.mul hg.continuousOn).integrableOn_of_subset_isCompact hgc
      (isClosed_tsupport _).measurableSet Subset.rfl (hK _ hgc hgJ).ne
  have hlimit : ∫ x, f x ∂ν.withDensity E
      = (∫ x, Real.exp (w x) * max (f x) 0 ∂ν) - ∫ x, Real.exp (w x) * max (-f x) 0 ∂ν := by
    rw [integral_withDensity_eq_integral_toReal_smul hEm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
      ← integral_sub (hint _ c1 s1 t1) (hint _ c2 s2 t2)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [hE, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, ← mul_sub, ← hdec]
  rw [hlimit]
  refine (l1.sub l2).congr' ?_
  filter_upwards [i1, i2] with j h1 h2
  rw [← integral_sub h1 h2]
  exact integral_congr_ae (ae_of_all _ fun x => (hdec x).symm)

/-! ### The smoothed field at a boundary point -/

theorem radialMollifier_eq (z : ℂ) : radialMollifier z = expNegInvGlue (1 - ‖z‖ ^ 2) := by
  unfold radialMollifier expNegInvGlue
  by_cases h : ‖z‖ < 1
  · have h1 : ¬ (1 - ‖z‖ ^ 2 ≤ 0) := by nlinarith [norm_nonneg z]
    rw [ite_eq_left h, ite_eq_right h1]
  · have h1 : 1 - ‖z‖ ^ 2 ≤ 0 := by nlinarith [norm_nonneg z, not_lt.1 h]
    rw [ite_eq_right h, ite_eq_left h1]

theorem radialMollifier_nonneg (z : ℂ) : 0 ≤ radialMollifier z :=
  (radialMollifier_eq z).symm ▸ expNegInvGlue.nonneg _

theorem contDiff_radialMollifier : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) radialMollifier := by
  rw [show radialMollifier = fun z : ℂ => expNegInvGlue (1 - ‖z‖ ^ 2) from funext radialMollifier_eq]
  exact expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))

theorem contDiff_edgeBump : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) edgeBump := by
  refine ContDiff.div_const ?_ _
  exact contDiff_radialMollifier.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))

theorem edgeBump_nonneg (z : ℂ) : 0 ≤ edgeBump z :=
  div_nonneg (radialMollifier_nonneg _) (integral_nonneg fun _ => radialMollifier_nonneg _)

theorem edgeBump_supp {z : ℂ} (hz : edgeBump z ≠ 0) : ‖z - Complex.I / 2‖ < 1 / 4 := by
  by_contra h
  refine hz ?_
  have h4 : ¬ ‖4 * (z - Complex.I / 2)‖ < 1 := by
    rw [norm_mul, show ‖(4 : ℂ)‖ = 4 by simp]
    linarith [not_lt.1 h]
  rw [edgeBump, radialMollifier, ite_eq_right h4, zero_div]

theorem hasCompactSupport_edgeBump : HasCompactSupport edgeBump := by
  refine HasCompactSupport.intro (isCompact_closedBall (Complex.I / 2) (1 / 4)) fun z hz => ?_
  by_contra h
  exact hz (by simpa [dist_eq_norm] using (edgeBump_supp h).le)

theorem integral_edgeBump : ∫ z, edgeBump z = 1 := by
  set g : ℂ → ℝ := fun z => radialMollifier (4 * (z - Complex.I / 2)) with hg
  have hgc : Continuous g := contDiff_radialMollifier.continuous.comp (by fun_prop)
  have hgs : HasCompactSupport g := by
    refine HasCompactSupport.intro (isCompact_closedBall (Complex.I / 2) (1 / 4)) fun z hz => ?_
    have h4 : ¬ ‖4 * (z - Complex.I / 2)‖ < 1 := by
      rw [norm_mul, show ‖(4 : ℂ)‖ = 4 by simp]
      have : 1 / 4 < ‖z - Complex.I / 2‖ := by simpa [dist_eq_norm] using hz
      linarith
    show radialMollifier (4 * (z - Complex.I / 2)) = 0
    rw [radialMollifier, ite_eq_right h4]
  have hpos : 0 < ∫ z, g z :=
    hgc.integral_pos_of_hasCompactSupport_nonneg_nonzero hgs (fun _ => radialMollifier_nonneg _)
      (x := Complex.I / 2) (by simp [hg, radialMollifier, (Real.exp_pos _).ne'])
  show ∫ z, g z / ∫ w, g w = 1
  rw [integral_div, div_self hpos.ne']

/-- A point of the support of the density at scale `e^{-s}` around a real point lies in the half plane, near the point. -/
theorem atScale_supp {x s : ℝ} {w : ℂ} (hw : atScale edgeBump x s w ≠ 0) :
    w ∈ Metric.closedBall ((x : ℂ) + Real.exp (-s) • (Complex.I / 2)) (Real.exp (-s) / 4) := by
  have h1 : edgeBump ((Real.exp s : ℂ) * (w - x)) ≠ 0 := fun h => hw (by rw [atScale, h, mul_zero])
  have h2 := (edgeBump_supp h1).le
  have he : w - ((x : ℂ) + Real.exp (-s) • (Complex.I / 2))
      = (Real.exp (-s) : ℂ) * ((Real.exp s : ℂ) * (w - x) - Complex.I / 2) := by
    have h3 : (Real.exp (-s) : ℂ) * (Real.exp s : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one]
    rw [Complex.real_smul]
    linear_combination (-(w - (x : ℂ))) * h3
  rw [Metric.mem_closedBall, dist_eq_norm, he, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc Real.exp (-s) * ‖(Real.exp s : ℂ) * (w - x) - Complex.I / 2‖
      ≤ Real.exp (-s) * (1 / 4) := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    _ = Real.exp (-s) / 4 := by ring

theorem ball_subset_hWin (x s : ℝ) :
    Metric.closedBall ((x : ℂ) + Real.exp (-s) • (Complex.I / 2)) (Real.exp (-s) / 4) ⊆ points hWin := by
  intro w hw
  show 0 < w.im
  rw [Metric.mem_closedBall, dist_eq_norm] at hw
  have h1 := (abs_le.1 ((Complex.abs_im_le_norm _).trans hw)).1
  have h2 : (w - ((x : ℂ) + Real.exp (-s) • (Complex.I / 2))).im = w.im - Real.exp (-s) / 2 := by
    rw [Complex.real_smul]
    simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.div_ofNat_im, Complex.I_im, Complex.div_ofNat_re, Complex.I_re]
    ring
  rw [h2] at h1
  linarith [Real.exp_pos (-s)]

theorem asTest_atScale (x s : ℝ) (w : ℂ) :
    asTest hWin (atScale edgeBump x s) w = atScale edgeBump x s w := by
  have hsupp : Function.support (atScale edgeBump x s) ⊆
      Metric.closedBall ((x : ℂ) + Real.exp (-s) • (Complex.I / 2)) (Real.exp (-s) / 4) := fun w hw => atScale_supp hw
  have hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (atScale edgeBump x s) :=
    contDiff_const.mul (contDiff_edgeBump.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  have h : ∃ φ : Test hWin, ∀ z, φ z = atScale edgeBump x s z :=
    ⟨⟨atScale edgeBump x s, hc, HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hsupp,
      (closure_minimal hsupp Metric.isClosed_closedBall).trans (ball_subset_hWin x s)⟩, fun _ => rfl⟩
  exact Classical.epsilon_spec h w

/-- The average against the density at scale `e^{-s}` around a real point, as an average against `edgeBump`. -/
theorem integral_atScale (r : ℂ → ℝ) (x s : ℝ) :
    ∫ w, r w * atScale edgeBump x s w = ∫ u, r ((x : ℂ) + Real.exp (-s) • u) * edgeBump u := by
  have he : Real.exp (-s) * Real.exp s = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  set g : ℂ → ℝ := fun u => r ((x : ℂ) + Real.exp (-s) • u) * edgeBump u with hg
  have h1 : ∀ y : ℂ, r (y + x) * atScale edgeBump x s (y + x) = Real.exp s ^ 2 * g (Real.exp s • y) := by
    intro y
    simp only [hg, atScale, smul_smul, he, one_smul, add_comm y]
    rw [Complex.real_smul]
    ring
  rw [← integral_add_right_eq_self (fun w => r w * atScale edgeBump x s w) (x : ℂ)]
  simp only [h1]
  rw [integral_const_mul, Measure.integral_comp_smul volume g (Real.exp s), Complex.finrank_real_complex,
    abs_of_pos (inv_pos.2 (pow_pos (Real.exp_pos _) _)), smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ (Real.exp_pos _).ne'), one_mul]

/-- The smoothed values of a function which is continuous on the half plane and, within the closed half plane, at the
points of `J`: they are continuous in the scale and converge uniformly on compacts of `J`. -/
theorem smooth_values {r : ℂ → ℝ} (hr : ContinuousOn r (points hWin)) {J : Set ℝ}
    (hb : ∀ x ∈ J, ContinuousWithinAt r (closure (points hWin)) (x : ℂ)) :
    (∀ x : ℝ, ∃ m : ℝ → ℝ, Continuous m ∧ ∀ s, m s = ∫ w, r w * atScale edgeBump x s w) ∧
      ∀ K, IsCompact K → K ⊆ J → ∀ ε > 0, ∀ᶠ s : ℝ in atTop, ∀ x ∈ K,
        |(∫ w, r w * atScale edgeBump x s w) - r (x : ℂ)| ≤ ε := by
  have hpt : ∀ (x s : ℝ) (u : ℂ), edgeBump u ≠ 0 → (x : ℂ) + Real.exp (-s) • u ∈ points hWin := by
    intro x s u hu
    show 0 < ((x : ℂ) + Real.exp (-s) • u).im
    have h1 := (abs_le.1 ((Complex.abs_im_le_norm _).trans (edgeBump_supp hu).le)).1
    have h2 : (u - Complex.I / 2).im = u.im - 1 / 2 := by simp
    rw [h2] at h1
    rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.smul_im, smul_eq_mul]
    exact mul_pos (Real.exp_pos _) (by linarith)
  have hnorm : ∀ u : ℂ, edgeBump u ≠ 0 → ‖u‖ ≤ 1 := by
    intro u hu
    have h1 := (edgeBump_supp hu).le
    have h2 : ‖Complex.I / 2‖ = 1 / 2 := by simp
    have h3 := norm_le_norm_add_norm_sub' u (Complex.I / 2)
    linarith
  have hHo : IsOpen (points hWin) := hWin.isOpen
  refine ⟨fun x => ⟨fun s => ∫ w, r w * atScale edgeBump x s w, ?_, fun _ => rfl⟩, fun K hK hKJ ε hε => ?_⟩
  · set r0 : ℂ → ℝ := (points hWin).piecewise r 0 with hr0
    have hr0m : Measurable r0 := hr.measurable_piecewise continuousOn_const hHo.measurableSet
    have h0 : (fun s => ∫ w, r w * atScale edgeBump x s w)
        = fun s => ∫ u, r ((x : ℂ) + Real.exp (-s) • u) * edgeBump u := funext fun s => integral_atScale r x s
    rw [h0]
    refine continuous_iff_continuousAt.2 fun s₀ => ?_
    have hK1 : IsCompact (Metric.closedBall (Complex.I / 2) (1 / 4) ×ˢ Metric.closedBall s₀ 1) :=
      (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
    have hc : ContinuousOn (fun p : ℂ × ℝ => r ((x : ℂ) + Real.exp (-p.2) • p.1))
        (Metric.closedBall (Complex.I / 2) (1 / 4) ×ˢ Metric.closedBall s₀ 1) := by
      refine hr.comp (by fun_prop) fun p hp => ?_
      show 0 < ((x : ℂ) + Real.exp (-p.2) • p.1).im
      have h1 := (abs_le.1 ((Complex.abs_im_le_norm _).trans (mem_closedBall_iff_norm.1 hp.1))).1
      have h2 : (p.1 - Complex.I / 2).im = p.1.im - 1 / 2 := by simp
      rw [h2] at h1
      rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.smul_im, smul_eq_mul]
      exact mul_pos (Real.exp_pos _) (by linarith)
    obtain ⟨B, hB⟩ := hK1.exists_bound_of_continuousOn hc
    have hsm : ∀ s : ℝ, AEStronglyMeasurable (fun u => r ((x : ℂ) + Real.exp (-s) • u) * edgeBump u) volume := by
      intro s
      have : (fun u => r ((x : ℂ) + Real.exp (-s) • u) * edgeBump u)
          = fun u => r0 ((x : ℂ) + Real.exp (-s) • u) * edgeBump u := by
        funext u
        by_cases hu : edgeBump u = 0
        · simp [hu]
        · rw [hr0, Set.piecewise_eq_of_mem _ _ _ (hpt x s u hu)]
      rw [this]
      exact ((hr0m.comp (by fun_prop)).mul contDiff_edgeBump.continuous.measurable).aestronglyMeasurable
    refine continuousAt_of_dominated (bound := fun u => B * edgeBump u) (Eventually.of_forall hsm) ?_
      ((contDiff_edgeBump.continuous.integrable_of_hasCompactSupport hasCompactSupport_edgeBump).const_mul B)
      (ae_of_all _ fun u => ?_)
    · filter_upwards [Metric.closedBall_mem_nhds s₀ one_pos] with s hs
      refine ae_of_all _ fun u => ?_
      by_cases hu : edgeBump u = 0
      · simp [hu]
      rw [norm_mul, Real.norm_of_nonneg (edgeBump_nonneg u)]
      exact mul_le_mul_of_nonneg_right (hB (u, s) ⟨mem_closedBall_iff_norm.2 (edgeBump_supp hu).le, hs⟩)
        (edgeBump_nonneg u)
    · by_cases hu : edgeBump u = 0
      · simpa [hu] using continuousAt_const
      refine ContinuousAt.mul ?_ continuousAt_const
      exact (hr.continuousAt (hHo.mem_nhds (hpt x s₀ u hu))).comp
        (f := fun s : ℝ => (x : ℂ) + Real.exp (-s) • u) (by fun_prop)
  · have unif : ∃ δ > 0, ∀ x ∈ K, ∀ z ∈ points hWin, dist z (x : ℂ) < δ → |r z - r x| ≤ ε := by
      by_contra hcon
      push Not at hcon
      choose x hx z hz hd hbig using fun n : ℕ => hcon (1 / (n + 1)) (by positivity)
      obtain ⟨x₀, hx₀, φ, hφ, hlim⟩ := hK.tendsto_subseq hx
      have hxc : Tendsto (fun n => ((x (φ n) : ℝ) : ℂ)) atTop (𝓝 (x₀ : ℂ)) :=
        (Complex.continuous_ofReal.tendsto x₀).comp hlim
      have hzc : Tendsto (fun n => z (φ n)) atTop (𝓝 (x₀ : ℂ)) := by
        refine hxc.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop))
        rw [dist_comm]
        exact (hd (φ n)).le
      have hxcl : ∀ y : ℝ, (y : ℂ) ∈ closure (points hWin) := by
        intro y
        refine mem_closure_of_tendsto (b := atTop) (f := fun s : ℝ => (y : ℂ) + Real.exp (-s) • (Complex.I / 2)) ?_
          (Eventually.of_forall fun s => ball_subset_hWin y s (Metric.mem_closedBall_self (by positivity)))
        have : Tendsto (fun s : ℝ => Real.exp (-s)) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero
        simpa using tendsto_const_nhds.add (this.smul_const (Complex.I / 2))
      have h1 : Tendsto (fun n => r (z (φ n))) atTop (𝓝 (r x₀)) :=
        (hb x₀ (hKJ hx₀)).tendsto.comp (tendsto_nhdsWithin_iff.2
          ⟨hzc, Eventually.of_forall fun n => subset_closure (hz _)⟩)
      have h2 : Tendsto (fun n => r ((x (φ n) : ℝ) : ℂ)) atTop (𝓝 (r x₀)) := by
        have hb' : ContinuousWithinAt r (closure (points hWin)) (x₀ : ℂ) := hb x₀ (hKJ hx₀)
        exact hb'.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hxc, Eventually.of_forall fun n => hxcl _⟩)
      have h3 := (h1.sub h2).abs
      rw [sub_self, abs_zero] at h3
      obtain ⟨n, hn⟩ := (h3.eventually (eventually_lt_nhds hε)).exists
      exact absurd (hbig (φ n)) (not_lt.2 hn.le)
    obtain ⟨δ, hδ, hu⟩ := unif
    have hsmall : ∀ᶠ s : ℝ in atTop, Real.exp (-s) < δ :=
      Real.tendsto_exp_neg_atTop_nhds_zero.eventually (eventually_lt_nhds hδ)
    filter_upwards [hsmall] with s hs x hx
    have hρ : Integrable edgeBump :=
      contDiff_edgeBump.continuous.integrable_of_hasCompactSupport hasCompactSupport_edgeBump
    have hdiff : ∀ u, ‖(r ((x : ℂ) + Real.exp (-s) • u) - r x) * edgeBump u‖ ≤ ε * edgeBump u := by
      intro u
      by_cases h0 : edgeBump u = 0
      · simp [h0]
      rw [norm_mul, Real.norm_of_nonneg (edgeBump_nonneg u), Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right (hu x hx _ (hpt x s u h0) ?_) (edgeBump_nonneg u)
      rw [dist_self_add_left, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (Real.exp_pos _).le (hnorm u h0)) hs
    have hint : Integrable fun u => r ((x : ℂ) + Real.exp (-s) • u) * edgeBump u := by
      have hcc : Continuous fun u => r ((x : ℂ) + Real.exp (-s) • u) * edgeBump u := by
        refine continuous_iff_continuousAt.2 fun u => ?_
        by_cases h0 : u ∈ tsupport edgeBump
        · have h1 : u ∈ Metric.closedBall (Complex.I / 2) (1 / 4) :=
            closure_minimal (fun v hv => mem_closedBall_iff_norm.2 (edgeBump_supp hv).le) Metric.isClosed_closedBall h0
          have h2 : (x : ℂ) + Real.exp (-s) • u ∈ points hWin := by
            show 0 < ((x : ℂ) + Real.exp (-s) • u).im
            have h3 := (abs_le.1 ((Complex.abs_im_le_norm _).trans (mem_closedBall_iff_norm.1 h1))).1
            have h4 : (u - Complex.I / 2).im = u.im - 1 / 2 := by simp
            rw [h4] at h3
            rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.smul_im, smul_eq_mul]
            exact mul_pos (Real.exp_pos _) (by linarith)
          refine ContinuousAt.mul ?_ contDiff_edgeBump.continuous.continuousAt
          exact (hr.continuousAt (hHo.mem_nhds h2)).comp
            (f := fun v : ℂ => (x : ℂ) + Real.exp (-s) • v) (by fun_prop)
        · have h1 : edgeBump =ᶠ[𝓝 u] 0 := notMem_tsupport_iff_eventuallyEq.1 h0
          refine (continuousAt_const (y := (0 : ℝ))).congr (h1.mono fun v hv => ?_)
          simp [hv]
      exact hcc.integrable_of_hasCompactSupport hasCompactSupport_edgeBump.mul_left
    have hsub : (∫ w, r w * atScale edgeBump x s w) - r x
        = ∫ u, (r ((x : ℂ) + Real.exp (-s) • u) - r x) * edgeBump u := by
      simp only [sub_mul]
      rw [integral_sub hint (hρ.const_mul _), integral_const_mul, integral_edgeBump, mul_one, integral_atScale]
    rw [hsub, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hρ.const_mul ε) (ae_of_all _ hdiff)).trans_eq ?_
    rw [integral_const_mul, integral_edgeBump, mul_one]

/-! ### Adding a smooth function to the field -/

theorem continuousAt_value {p : OnePoint ℂ} (hp : p ≠ pole) : ContinuousAt value p := by
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hp
  exact OnePoint.isOpenEmbedding_coe.continuousAt_iff.1 continuousAt_id

/-- The field `h + f` in a chart is the field `h` in the chart, plus `f` read in the chart. -/
theorem chg_add_regular (γ : ℝ) (h : PlaneField) {G : ℂ → ℂ} (hd : DifferentiableOn ℂ G (points hWin))
    (hi : InjOn G (points hWin)) {f : ℂ → ℝ} (hf : Continuous f) :
    chg γ hWin G (h + regular ⊤ f) = chg γ hWin G h + regular hWin (fun z => f (G z)) := by
  have hHo : IsOpen (points hWin) := hWin.isOpen
  have hm : MapsTo G (points hWin) (points ⊤) := fun _ _ => trivial
  have hGc : ContinuousOn G (points hWin) := hd.continuousOn
  have hr : ContinuousOn (fun z => f (G z)) (points hWin) := hf.comp_continuousOn hGc
  have hcorr : ContinuousOn (corr γ G) (points hWin) := by
    refine continuousOn_const.mul (ContinuousOn.log ((hd.deriv hHo).continuousOn.norm) fun z hz => ?_)
    exact norm_ne_zero_iff.2 (QuantumZipper.CA.deriv_ne_zero_of_injOn hHo hd hi hz)
  unfold chg
  rw [IGBlueprint.Lib.N27_1.TotalField.pullAdd_add_regular hd hi hm hcorr hr (hf.locallyIntegrable.locallyIntegrableOn _)]
  obtain ⟨P, hPs, hP, -, hPd⟩ := IGBlueprint.Lib.N4_6FieldCompose.pullAdd_rule hd hi hm hcorr
  obtain ⟨P', hPs', hP', -, hPd'⟩ := IGBlueprint.Lib.N4_6FieldCompose.pullAdd_rule hd hi hm (hcorr.add hr)
  have hPP : ∀ φ : Test hWin, P' φ = P φ := by
    intro φ
    refine DFunLike.ext _ _ fun y => ?_
    by_cases hy : y ∈ G '' points hWin
    · obtain ⟨z, hz, rfl⟩ := hy
      have h0 : ‖deriv G z‖ ^ 2 ≠ 0 :=
        pow_ne_zero _ (norm_ne_zero_iff.2 (QuantumZipper.CA.deriv_ne_zero_of_injOn hHo hd hi hz))
      exact mul_right_cancel₀ h0 ((hPd' φ z hz).trans (hPd φ z hz).symm)
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hPs' φ h)),
        image_eq_zero_of_notMem_tsupport (fun h => hy (hPs φ h))]
  refine DFunLike.ext _ _ fun φ => ?_
  have hint : ∀ b : ℂ → ℝ, ContinuousOn b (points hWin) → Integrable fun z => b z * φ z := by
    intro b hb
    have hsupp : Function.support (fun z => b z * φ z) ⊆ tsupport φ := fun z hz =>
      subset_tsupport _ (right_ne_zero_of_mul hz)
    refine (integrableOn_iff_integrable_of_support_subset hsupp).1 ?_
    exact ((hb.mono φ.tsupport_subset).mul φ.contDiff.continuous.continuousOn).integrableOn_compact
      φ.hasCompactSupport
  change pullAdd hWin G (fun z => corr γ G z + f (G z)) h φ
    = pullAdd hWin G (corr γ G) h φ + regular hWin (fun z => f (G z)) φ
  rw [show (fun z => corr γ G z + f (G z)) = corr γ G + fun z => f (G z) from rfl, hP' h φ, hP h φ, hPP,
    IGBlueprint.Lib.N25_2.regular_apply (hr.locallyIntegrableOn hHo.measurableSet), add_assoc]
  congr 1
  rw [← integral_add (hint _ hcorr) (hint _ hr)]
  exact integral_congr_ae (ae_of_all _ fun z => add_mul _ _ _)

/-- **The Weyl clause.** If `m` is the common length of `A` for `h` and charges every time interval, then the common length
for `h + f` is `exp (γ f / 2) · m`. -/
theorem weyl_of_common (γ : ℝ) (h : PlaneField) (A : Curve) (f : ℂ → ℝ) (hf : smooth f) (m : Measure ℝ)
    (hm : IsCommonLength γ h A m) (hpos : ∀ a b, 0 ≤ a → a < b → b ≤ 1 → 0 < m (Ioo a b))
    (hfin : A.finish = pole) (htimes : A.times pole = {1}) :
    IsCommonLength γ (h + regular ⊤ f) A
      (m.withDensity fun a => ENNReal.ofReal (Real.exp (γ / 2 * f (value (A.run a))))) := by
  intro i
  refine ⟨withDensity_absolutelyContinuous _ _ (hm i).1, fun F J u hc => ?_⟩
  have hfc : Continuous f := hf.continuous
  have hrun : Continuous A.run := IGBlueprint.Lib.N17_2Window.continuous_run A
  set Φ : ℝ → ℝ≥0∞ := fun a => ENNReal.ofReal (Real.exp (γ / 2 * f (value (A.run a)))) with hΦ
  have hval : Measurable fun a => value (A.run a) := by
    set S := A.run ⁻¹' {pole} with hS
    have hSc : IsClosed S := isClosed_singleton.preimage hrun
    have : (fun a => value (A.run a)) = S.piecewise (fun _ => 0) (fun a => value (A.run a)) := by
      funext a
      by_cases ha : a ∈ S
      · rw [Set.piecewise_eq_of_mem _ _ _ ha, show A.run a = pole from ha]; rfl
      · rw [Set.piecewise_eq_of_notMem _ _ _ ha]
    rw [this]
    refine continuousOn_const.measurable_piecewise (fun a ha => ?_) hSc.measurableSet
    exact ((continuousAt_value ha).comp hrun.continuousAt).continuousWithinAt
  have hΦm : Measurable Φ :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ((hfc.measurable.comp hval).const_mul _))
  rcases J.eq_empty_or_nonempty with hJe | hJne
  · simp [hJe]
  -- the chart is a conformal map of the half plane
  obtain ⟨U, hU, hext⟩ := hc.comp
  have hpole : pole ∈ A.trace := ⟨1, ⟨zero_le_one, le_rfl⟩, hfin⟩
  have hUpole : pole ∉ U := by
    obtain ⟨z, hz, rfl⟩ := hU
    exact fun h => connectedComponentIn_subset _ _ h hpole
  set V : Set ℂ := pt ⁻¹' U with hV
  have hUV : U = pt '' V := by
    refine (Set.image_preimage_eq_of_subset fun p hp => ?_).symm
    exact OnePoint.ne_infty_iff_exists.1 fun h' => hUpole ((show p = pole from h') ▸ hp)
  rw [hUV] at hext
  have hconf := IGBlueprint.Lib.N43_5Fin.conf_of_ext hext
  set G := localCoord F with hG
  have hHo : IsOpen (points hWin) := hWin.isOpen
  have hd : DifferentiableOn ℂ G (points hWin) := hconf.1
  have hi : InjOn G (points hWin) := hconf.2.injOn
  -- the times read
  have hu01 : ∀ x ∈ J, u x ∈ Ioo (0 : ℝ) 1 := fun x hx => hc.maps hx
  have hne : ∀ x ∈ J, A.run (u x) ≠ pole := by
    intro x hx h
    have h1 : u x ∈ A.times pole := ⟨⟨(hu01 x hx).1.le, (hu01 x hx).2.le⟩, h⟩
    rw [htimes] at h1
    exact (hu01 x hx).2.ne h1
  have hRopen : IsOpen (u '' J) := hc.isOpen_image
  have hRpos : m (u '' J) ≠ 0 := by
    obtain ⟨y, hy⟩ := hJne.image u
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hRopen y hy
    have hy01 : y ∈ Ioo (0 : ℝ) 1 := by
      obtain ⟨x, hx, rfl⟩ := hy
      exact hu01 x hx
    set η := min δ (min y (1 - y)) with hη
    have hη0 : 0 < η := lt_min hδ (lt_min hy01.1 (by linarith [hy01.2]))
    have h1 : η ≤ δ := min_le_left _ _
    have h2 : η ≤ y := (min_le_right _ _).trans (min_le_left _ _)
    have h3 : η ≤ 1 - y := (min_le_right _ _).trans (min_le_right _ _)
    have hsub : Ioo (y - η) (y + η) ⊆ u '' J := by
      refine fun t ht => hball ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact ((hpos (y - η) (y + η) (by linarith) (by linarith) (by linarith)).trans_le (measure_mono hsub)).ne'
  -- the length on the line in this chart
  set k := chg γ hWin G h with hk
  have hold : m.restrict (u '' J) = ((qLenOn γ J k).restrict J).map u := (hm i).2 F J u hc
  have hν0 : qLenOn γ J k J ≠ 0 := by
    intro h0
    refine hRpos ?_
    have h1 := congrArg (fun μ : Measure ℝ => μ (u '' J)) hold
    simp only [Measure.restrict_apply_self] at h1
    rw [h1, Measure.restrict_eq_zero.2 h0, Measure.map_zero]
    rfl
  have hex : ∃ ν, QuantumZipper.IsVagueLimitOnR J (lenSeq γ k) ν := by
    by_contra H
    refine hν0 ?_
    rw [qLenOn, dite_eq_right H]
    rfl
  have hν : QuantumZipper.IsVagueLimitOnR J (lenSeq γ k) (qLenOn γ J k) := by
    rw [qLenOn, dite_eq_left hex]
    exact hex.choose_spec
  -- `f` in the chart
  set r : ℂ → ℝ := fun z => f (G z) with hr
  have hrc : ContinuousOn r (points hWin) := hfc.comp_continuousOn hd.continuousOn
  have hFreal : ∀ x ∈ J, F (pt (x : ℂ)) = A.run (u x) := fun x hx => hc.value x hx
  have hcl : ∀ y ∈ J, pt (y : ℂ) ∈ closure half := by
    intro y _
    refine image_closure_subset_closure_image OnePoint.continuous_coe ⟨(y : ℂ), ?_, rfl⟩
    show (y : ℂ) ∈ closure (points hWin)
    refine mem_closure_of_tendsto (b := atTop) (f := fun s : ℝ => (y : ℂ) + Real.exp (-s) • (Complex.I / 2)) ?_
      (Eventually.of_forall fun s => ball_subset_hWin y s (Metric.mem_closedBall_self (by positivity)))
    simpa using tendsto_const_nhds.add (Real.tendsto_exp_neg_atTop_nhds_zero.smul_const (Complex.I / 2))
  have hrb : ∀ x ∈ J, ContinuousWithinAt r (closure (points hWin)) (x : ℂ) := by
    intro x hx
    have h1 : ContinuousWithinAt (fun z : ℂ => F (pt z)) (closure (points hWin)) (x : ℂ) := by
      refine (hext.2 (pt (x : ℂ)) (hcl x hx)).comp (f := pt) OnePoint.continuous_coe.continuousWithinAt fun z hz => ?_
      exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨z, hz, rfl⟩
    have h2 : F (pt (x : ℂ)) ≠ pole := hFreal x hx ▸ hne x hx
    have h3 : ContinuousWithinAt (fun z : ℂ => value (F (pt z))) (closure (points hWin)) (x : ℂ) :=
      (continuousAt_value h2).comp_continuousWithinAt (f := fun z : ℂ => F (pt z)) h1
    exact hfc.continuousAt.comp_continuousWithinAt h3
  set w : ℝ → ℝ := J.piecewise (fun x => γ / 2 * f (value (A.run (u x)))) (fun _ => 0) with hw
  have hwJ : ∀ x ∈ J, w x = γ / 2 * r x := by
    intro x hx
    rw [hw, Set.piecewise_eq_of_mem _ _ _ hx, ← hFreal x hx]
    rfl
  have hwc0 : ContinuousOn (fun x => γ / 2 * f (value (A.run (u x)))) J := by
    refine continuousOn_const.mul (hfc.comp_continuousOn fun x hx => ?_)
    exact ((continuousAt_value (hne x hx)).comp hrun.continuousAt).comp_continuousWithinAt (hc.cont x hx)
  have hwm : Measurable w := hwc0.measurable_piecewise continuousOn_const hc.isOpen.measurableSet
  have hwc : ContinuousOn w J := hwc0.congr fun x hx => Set.piecewise_eq_of_mem _ _ _ hx
  -- the densities
  set k' := chg γ hWin G (h + regular ⊤ f) with hk'
  have hkk : k' = k + regular hWin r := chg_add_regular γ h hd hi hfc
  obtain ⟨hsm, huni⟩ := smooth_values hrc hrb
  have hdens : ∀ x s : ℝ, lenDens γ k' s x
      = lenDens γ k s x * Real.exp (γ / 2 * ∫ z, r z * atScale edgeBump x s z) := by
    intro x s
    have h1 : k' (asTest hWin (atScale edgeBump x s))
        = k (asTest hWin (atScale edgeBump x s)) + ∫ z, r z * atScale edgeBump x s z := by
      rw [hkk]
      change k _ + regular hWin r _ = _
      rw [IGBlueprint.Lib.N25_2.regular_apply (hrc.locallyIntegrableOn hHo.measurableSet)]
      simp only [asTest_atScale]
    unfold lenDens
    rw [h1, mul_add (γ / 2), Real.exp_add]
    ring
  have hsw : ∀ K, IsCompact K → K ⊆ J → ∀ ε > 0, ∀ᶠ j : ℕ in atTop, ∀ x ∈ K,
      Real.exp (w x - ε) * ((((2 ^ j : ℕ)) : ℝ)⁻¹ * ∫ s in (((2 ^ j : ℕ)) : ℝ)..(2 * ((2 ^ j : ℕ)) : ℝ), lenDens γ k s x)
        ≤ (((2 ^ j : ℕ)) : ℝ)⁻¹ * ∫ s in (((2 ^ j : ℕ)) : ℝ)..(2 * ((2 ^ j : ℕ)) : ℝ), lenDens γ k' s x ∧
      (((2 ^ j : ℕ)) : ℝ)⁻¹ * (∫ s in (((2 ^ j : ℕ)) : ℝ)..(2 * ((2 ^ j : ℕ)) : ℝ), lenDens γ k' s x)
        ≤ Real.exp (w x + ε) * ((((2 ^ j : ℕ)) : ℝ)⁻¹ * ∫ s in (((2 ^ j : ℕ)) : ℝ)..(2 * ((2 ^ j : ℕ)) : ℝ), lenDens γ k s x) := by
    intro K hK hKJ ε hε
    have hδ : 0 < ε / (|γ / 2| + 1) := div_pos hε (by positivity)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (huni K hK hKJ _ hδ)
    have h2 : Tendsto (fun j : ℕ => (((2 ^ j : ℕ)) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    filter_upwards [h2.eventually (eventually_ge_atTop N)] with j hj x hx
    set n : ℝ := (((2 ^ j : ℕ)) : ℝ) with hn
    have hn0 : 0 ≤ n := Nat.cast_nonneg _
    have hn2 : n ≤ 2 * n := by linarith
    obtain ⟨M, hMc, hM⟩ := hsm x
    set D : ℝ → ℝ := fun s => lenDens γ k s x with hD
    set e : ℝ → ℝ := fun s => Real.exp (γ / 2 * M s) with he
    have hec : Continuous e := Real.continuous_exp.comp (continuous_const.mul hMc)
    have hD' : (fun s => lenDens γ k' s x) = fun s => D s * e s := by
      funext s
      show _ = lenDens γ k s x * Real.exp (γ / 2 * M s)
      rw [hM]
      exact hdens x s
    have hD0 : ∀ s, 0 ≤ D s := fun s => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    have hbd : ∀ s ∈ Icc n (2 * n), Real.exp (w x - ε) ≤ e s ∧ e s ≤ Real.exp (w x + ε) := by
      intro s hs
      have h3 := hN s (hj.trans hs.1) x hx
      rw [← hM] at h3
      have h4 : |γ / 2 * M s - w x| ≤ ε := by
        rw [hwJ x (hKJ hx), ← mul_sub, abs_mul]
        refine (mul_le_mul_of_nonneg_left h3 (abs_nonneg _)).trans ?_
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        nlinarith [abs_nonneg (γ / 2)]
      rw [abs_le] at h4
      exact ⟨Real.exp_le_exp.2 (by linarith [h4.1]), Real.exp_le_exp.2 (by linarith [h4.2])⟩
    rw [hD']
    by_cases hDi : IntervalIntegrable D volume n (2 * n)
    · have hDe : IntervalIntegrable (fun s => D s * e s) volume n (2 * n) := hDi.mul_continuousOn hec.continuousOn
      have low : Real.exp (w x - ε) * ∫ s in n..(2 * n), D s ≤ ∫ s in n..(2 * n), D s * e s := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on hn2 (hDi.const_mul _) hDe fun s hs => ?_
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (hbd s hs).1 (hD0 s)
      have up : ∫ s in n..(2 * n), D s * e s ≤ Real.exp (w x + ε) * ∫ s in n..(2 * n), D s := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on hn2 hDe (hDi.const_mul _) fun s hs => ?_
        rw [mul_comm (Real.exp _)]
        exact mul_le_mul_of_nonneg_left (hbd s hs).2 (hD0 s)
      refine ⟨?_, ?_⟩
      · rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left low (inv_nonneg.2 hn0)
      · rw [mul_left_comm (Real.exp _)]
        exact mul_le_mul_of_nonneg_left up (inv_nonneg.2 hn0)
    · have hDe : ¬ IntervalIntegrable (fun s => D s * e s) volume n (2 * n) := by
        intro H
        refine hDi ?_
        have h1 := H.mul_continuousOn (g := fun s => (e s)⁻¹)
          (hec.inv₀ fun s => (Real.exp_pos _).ne').continuousOn
        refine h1.congr fun s _ => ?_
        exact mul_inv_cancel_right₀ (Real.exp_pos _).ne' _
      rw [intervalIntegral.integral_undef hDi, intervalIntegral.integral_undef hDe]
      simp
  have hnew := vague_factor (a' := fun j x => (((2 ^ j : ℕ)) : ℝ)⁻¹ *
      ∫ s in (((2 ^ j : ℕ)) : ℝ)..(2 * ((2 ^ j : ℕ)) : ℝ), lenDens γ k' s x)
    hc.isOpen (a := fun j x => (((2 ^ j : ℕ)) : ℝ)⁻¹ *
      ∫ s in (((2 ^ j : ℕ)) : ℝ)..(2 * ((2 ^ j : ℕ)) : ℝ), lenDens γ k s x) hν hν0 hwm hwc hsw
  have hnew' : QuantumZipper.IsVagueLimitOnR J (lenSeq γ k')
      ((qLenOn γ J k).withDensity fun x => ENNReal.ofReal (Real.exp (w x))) := hnew
  have hq : qLenOn γ J k' = (qLenOn γ J k).withDensity fun x => ENNReal.ofReal (Real.exp (w x)) := by
    have hex' : ∃ ν, QuantumZipper.IsVagueLimitOnR J (lenSeq γ k') ν := ⟨_, hnew'⟩
    rw [qLenOn, dite_eq_left hex']
    exact QuantumZipper.LocalRule.isVagueLimitOnR_unique hc.isOpen hex'.choose_spec hnew'
  -- push to the time of the walk
  set μ := (qLenOn γ J k).restrict J with hμ
  set u' : ℝ → ℝ := J.piecewise u (fun _ => 0) with hu'
  have hu'm : Measurable u' := hc.cont.measurable_piecewise continuousOn_const hc.isOpen.measurableSet
  have hae : ∀ᵐ x ∂μ, x ∈ J := ae_restrict_mem hc.isOpen.measurableSet
  have huu : u =ᵐ[μ] u' := hae.mono fun x hx => (Set.piecewise_eq_of_mem _ _ _ hx).symm
  change (m.withDensity Φ).restrict (u '' J) = ((qLenOn γ J k').restrict J).map u
  rw [hq, restrict_withDensity hRopen.measurableSet, hold, restrict_withDensity hc.isOpen.measurableSet, ← hμ,
    Measure.map_congr huu, Measure.map_congr ((withDensity_absolutelyContinuous μ _).ae_le huu)]
  have hE : (μ.withDensity fun x => ENNReal.ofReal (Real.exp (w x))) = μ.withDensity (Φ ∘ u') := by
    refine withDensity_congr_ae (hae.mono fun x hx => ?_)
    have h1 : u' x = u x := Set.piecewise_eq_of_mem _ _ _ hx
    have h2 : w x = γ / 2 * f (value (A.run (u x))) := Set.piecewise_eq_of_mem _ _ _ hx
    show ENNReal.ofReal (Real.exp (w x)) = Φ (u' x)
    rw [h1, h2]
  rw [hE]
  refine Measure.ext fun B hB => ?_
  rw [withDensity_apply _ hB, setLIntegral_map hB hΦm hu'm, Measure.map_apply hu'm hB, withDensity_apply _ (hu'm hB)]
  rfl

end MoT.Pf.S18_N7
