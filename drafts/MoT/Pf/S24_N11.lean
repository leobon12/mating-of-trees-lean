import MoT.Anc3Def
import MoT.SrfGroup
import IGBlueprint.Lib.ExtWangWuLevelAut
import IGBlueprint.Lib.N29_2ChartPullback
import IGBlueprint.Lib.N36_3NullAnalytic

/-! # 24.N11: the field is read from its area, in all charts at once

What is needed of the area rule (`anc_3_1`) and of the recovery for a law of the class (`anc_3_3`) stands here as hypotheses; the file
`S24_N11A` puts the two statements in. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT.Anc
open scoped ENNReal

namespace MoT.Pf.S24_N11

/-! ## Mixtures -/

/-- The law is a mixture of laws of the class of fields. -/
def MixGFF (U : Window) (ν : Measure (Fld U)) : Prop :=
  ∃ (X : Type) (_ : MeasurableSpace X) (κ : Measure X) (μ : X → Measure (Fld U)),
    Measurable μ ∧ (∀ᵐ x ∂κ, LocGFF U (μ x)) ∧ ν = κ.bind μ

theorem mix_of_indep {U : Window} {X W : Type} [MeasurableSpace X] [MeasurableSpace W] (κ : Measure X) (μ : Measure W)
    [SFinite κ] [SFinite μ] (H : X × W → Fld U) (hH : Measurable H) (h : ∀ᵐ x ∂κ, LocGFF U (μ.map fun w => H (x, w))) :
    MixGFF U ((κ.prod μ).map H) := by
  have hx : ∀ x : X, Measurable fun w => H (x, w) := fun x => hH.comp measurable_prodMk_left
  have hm : Measurable fun x => μ.map fun w => H (x, w) := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp_rw [Measure.map_apply (hx _) hs]
    exact measurable_measure_prodMk_left (hH hs)
  refine ⟨X, inferInstance, κ, _, hm, h, ?_⟩
  ext s hs
  rw [Measure.map_apply hH hs, Measure.prod_apply (hH hs), Measure.bind_apply hs hm.aemeasurable]
  exact lintegral_congr fun x => (Measure.map_apply (hx x) hs).symm

/-! ## The automorphisms of the half-plane as a Borel family -/

abbrev Par := Bool × ℝ × ℝ × ℝ

def aut (p : Par) (z : ℂ) : ℂ :=
  if p.1 = true then (Real.exp p.2.1 : ℂ) * z + p.2.2.1 else (Real.exp p.2.1 : ℂ) * (-(z - p.2.2.2)⁻¹) + p.2.2.1

def autInv (p : Par) : Par :=
  if p.1 = true then (true, -p.2.1, -p.2.2.1 * Real.exp (-p.2.1), 0) else (false, p.2.1, p.2.2.2, p.2.2.1)

theorem autInv_autInv_aut (p : Par) : ∀ z ∈ points hWin, aut (autInv p) (aut p z) = z := by
  intro z hz
  have hz' : 0 < z.im := hz
  have he : (Real.exp p.2.1 : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  obtain ⟨b, s, t, x⟩ := p
  cases b
  · have h0 : z - (x : ℂ) ≠ 0 := by
      intro h
      have := congrArg Complex.im h
      simp at this
      linarith
    simp only [aut, autInv, Bool.false_eq_true, if_false] at he ⊢
    rw [add_sub_cancel_right]
    field_simp
    ring
  · simp only [aut, autInv, if_true] at he ⊢
    rw [Real.exp_neg]
    push_cast
    field_simp
    ring

theorem aut_autInv_aut (p : Par) : ∀ z ∈ points hWin, aut p (aut (autInv p) z) = z := by
  intro z hz
  have h2 : autInv (autInv p) = p ∨ p.1 = true := by
    obtain ⟨b, s, t, x⟩ := p
    cases b
    · left; rfl
    · right; rfl
  rcases h2 with h2 | h2
  · have := autInv_autInv_aut (autInv p) z hz
    rwa [h2] at this
  · obtain ⟨b, s, t, x⟩ := p
    simp only at h2
    subst h2
    have he : (Real.exp s : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
    simp only [aut, autInv, if_true]
    rw [Real.exp_neg]
    push_cast
    field_simp
    ring

theorem aut_maps (p : Par) : MapsTo (aut p) (points hWin) (points hWin) := by
  intro z hz
  have hz' : 0 < z.im := hz
  show 0 < (aut p z).im
  unfold aut
  split_ifs
  · rw [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero]
    exact mul_pos (Real.exp_pos _) hz'
  · rw [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero]
    refine mul_pos (Real.exp_pos _) ?_
    have h0 : z - (p.2.2.2 : ℂ) ≠ 0 := by
      intro h
      have := congrArg Complex.im h
      simp at this
      linarith
    rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
    refine div_pos ?_ (Complex.normSq_pos.2 h0)
    simpa using hz'

theorem aut_diff (p : Par) : DifferentiableOn ℂ (aut p) (points hWin) := by
  intro z hz
  have hz' : 0 < z.im := hz
  have h0 : z - (p.2.2.2 : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    linarith
  refine DifferentiableAt.differentiableWithinAt ?_
  unfold aut
  split_ifs
  · fun_prop
  · have h1 : DifferentiableAt ℂ (fun w : ℂ => w - (p.2.2.2 : ℂ)) z := by fun_prop
    exact (((h1.fun_inv h0).fun_neg).const_mul _).add_const _

theorem aut_confOnto (p : Par) : ConfOnto (aut p) hWin hWin := by
  refine ⟨aut_diff p, InvOn.bijOn (f' := aut (autInv p)) ⟨autInv_autInv_aut p, aut_autInv_aut p⟩ (aut_maps p) (aut_maps _)⟩

theorem measurable_aut : Measurable fun q : Par × ℂ => aut q.1 q.2 := by
  unfold aut
  refine Measurable.ite ?_ (by fun_prop) (by fun_prop)
  exact (measurable_fst.comp measurable_fst) (measurableSet_singleton true)

theorem measurable_autInv : Measurable autInv := by
  unfold autInv
  refine Measurable.ite ?_ (by fun_prop) (by fun_prop)
  exact measurable_fst (measurableSet_singleton true)

theorem aut_all {g : ℂ → ℂ} (hg : ConfOnto g hWin hWin) : ∃ p, EqOn g (aut p) (points hWin) := by
  have h : SupercriticalConformalCovariance.IsConformalBijection g QuantumZipper.H QuantumZipper.H := ⟨hg.1, hg.2⟩
  rcases IGBlueprint.Lib.ExtWangWuLevel.aut_cases h with ⟨a, b, ha, e⟩ | ⟨x, a, b, ha, e⟩
  · refine ⟨(true, Real.log a, b, 0), fun z hz => ?_⟩
    rw [e z hz]
    simp [aut, Real.exp_log ha]
  · refine ⟨(false, Real.log a, b, x), fun z hz => ?_⟩
    rw [e z hz]
    simp [aut, Real.exp_log ha, InteractingSLE.WangWu.negInv]

/-! ## Charts of the three domains -/

structure Chart (U : Window) where
  c : ℂ → ℂ
  d : ℂ → ℂ
  hc : ConfOnto c U hWin
  hd : ConfOnto d hWin U
  mc : Measurable c
  md : Measurable d
  dc : ∀ z ∈ points U, d (c z) = z
  cd : ∀ z ∈ points hWin, c (d z) = z

theorem charts {U : Window} (hU : U = hWin ∨ U = dWin ∨ U = stripWin) : Nonempty (Chart U) := by
  rcases hU with rfl | rfl | rfl
  · exact ⟨⟨id, id, ⟨differentiableOn_id, bijOn_id _⟩, ⟨differentiableOn_id, bijOn_id _⟩, measurable_id, measurable_id,
      fun _ _ => rfl, fun _ _ => rfl⟩⟩
  · have hD : points dWin = Metric.ball (0 : ℂ) 1 := by
      show interior D = _
      exact Metric.isOpen_ball.interior_eq
    have h1 : BijOn QuantumZipper.CA.cayleyInv (points dWin) (points hWin) := by
      rw [hD]
      refine InvOn.bijOn (f' := QuantumZipper.CA.cayley) ⟨fun w hw => QuantumZipper.CA.cayley_cayleyInv fun h => ?_,
        fun z hz => QuantumZipper.CA.cayleyInv_cayley
          (QuantumZipper.CA.add_I_ne_zero_of_im_nonneg (le_of_lt (show 0 < z.im from hz)))⟩
        (fun w hw => QuantumZipper.CA.cayleyInv_mem_H hw) (fun z hz => QuantumZipper.CA.cayley_mem_ball hz)
      rw [h, mem_ball_zero_iff, norm_one] at hw; exact lt_irrefl _ hw
    have h2 : BijOn QuantumZipper.CA.cayley (points hWin) (points dWin) := by
      rw [hD]; exact QuantumZipper.CA.bijOn_cayley_H
    have hne : ∀ z ∈ points hWin, z + Complex.I ≠ 0 := fun z hz =>
      QuantumZipper.CA.add_I_ne_zero_of_im_nonneg (le_of_lt (show 0 < z.im from hz))
    have hne1 : ∀ w ∈ points dWin, w ≠ 1 := fun w hw h => by
      rw [hD, h, mem_ball_zero_iff, norm_one] at hw; exact lt_irrefl _ hw
    refine ⟨⟨QuantumZipper.CA.cayleyInv, QuantumZipper.CA.cayley, ⟨?_, h1⟩, ⟨?_, h2⟩, ?_, ?_,
      fun w hw => QuantumZipper.CA.cayley_cayleyInv (hne1 w hw),
      fun z hz => QuantumZipper.CA.cayleyInv_cayley (hne z hz)⟩⟩
    · intro w hw
      have : 1 - w ≠ 0 := sub_ne_zero.2 (hne1 w hw).symm
      refine DifferentiableAt.differentiableWithinAt ?_
      unfold QuantumZipper.CA.cayleyInv
      fun_prop (disch := assumption)
    · intro z hz
      have := hne z hz
      refine DifferentiableAt.differentiableWithinAt ?_
      unfold QuantumZipper.CA.cayley
      fun_prop (disch := assumption)
    · unfold QuantumZipper.CA.cayleyInv; fun_prop
    · unfold QuantumZipper.CA.cayley; fun_prop
  · have hS : points stripWin = {z : ℂ | 0 < z.im ∧ z.im < Real.pi} := by
      show interior stripArea = _
      exact IsOpen.interior_eq ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const))
    have hlog : ∀ z ∈ points hWin, Complex.log z ∈ points stripWin := by
      intro z hz
      have hz' : 0 < z.im := hz
      rw [hS]
      show 0 < (Complex.log z).im ∧ (Complex.log z).im < Real.pi
      rw [Complex.log_im]
      refine ⟨?_, lt_of_le_of_ne (Complex.arg_le_pi z) fun h => ?_⟩
      · refine lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hz'.le) fun h => ?_
        exact hz'.ne' (Complex.arg_eq_zero_iff.1 h.symm).2
      · exact hz'.ne' (Complex.arg_eq_pi_iff.1 h).2
    have hexp : ∀ w ∈ points stripWin, Complex.exp w ∈ points hWin := by
      intro w hw
      rw [hS] at hw
      show 0 < (Complex.exp w).im
      rw [Complex.exp_im]
      exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hw.1 hw.2)
    have dc : ∀ w ∈ points stripWin, Complex.log (Complex.exp w) = w := by
      intro w hw
      rw [hS] at hw
      exact Complex.log_exp (by linarith [Real.pi_pos, hw.1]) hw.2.le
    have cd : ∀ z ∈ points hWin, Complex.exp (Complex.log z) = z := fun z hz =>
      Complex.exp_log fun h => by
        have hz' : 0 < z.im := hz
        rw [h] at hz'; exact lt_irrefl _ hz'
    refine ⟨⟨Complex.exp, Complex.log, ⟨Complex.differentiable_exp.differentiableOn, InvOn.bijOn ⟨dc, cd⟩ hexp hlog⟩,
      ⟨?_, InvOn.bijOn ⟨cd, dc⟩ hlog hexp⟩, Complex.measurable_exp, Complex.measurable_log, dc, cd⟩⟩
    intro z hz
    refine (Complex.differentiableAt_log (Or.inr ?_)).differentiableWithinAt
    exact (show 0 < z.im from hz).ne'

namespace Chart

variable {U : Window} (C : Chart U)

/-- The automorphism of `U` with parameter `p`. -/
def g (p : Par) (z : ℂ) : ℂ := C.d (aut p (C.c z))

theorem g_conf (p : Par) : ConfOnto (C.g p) U U :=
  ⟨C.hd.1.comp ((aut_diff p).comp C.hc.1 C.hc.2.mapsTo) ((aut_maps p).comp C.hc.2.mapsTo),
    C.hd.2.comp ((aut_confOnto p).2.comp C.hc.2)⟩

theorem g_inv (p : Par) : ∀ z ∈ points U, C.g (autInv p) (C.g p z) = z := by
  intro z hz
  have h1 := C.hc.2.mapsTo hz
  simp only [g]
  rw [C.cd _ (aut_maps p h1), autInv_autInv_aut p _ h1, C.dc z hz]

theorem g_inv' (p : Par) : ∀ z ∈ points U, C.g p (C.g (autInv p) z) = z := by
  intro z hz
  have h1 := C.hc.2.mapsTo hz
  simp only [g]
  rw [C.cd _ (aut_maps _ h1), aut_autInv_aut p _ h1, C.dc z hz]

theorem g_all {f : ℂ → ℂ} (hf : ConfOnto f U U) : ∃ p, EqOn f (C.g p) (points U) := by
  have hF : ConfOnto (fun z => C.c (f (C.d z))) hWin hWin :=
    ⟨C.hc.1.comp (hf.1.comp C.hd.1 C.hd.2.mapsTo) (hf.2.mapsTo.comp C.hd.2.mapsTo), C.hc.2.comp (hf.2.comp C.hd.2)⟩
  obtain ⟨p, hp⟩ := aut_all hF
  refine ⟨p, fun z hz => ?_⟩
  have h1 := C.hc.2.mapsTo hz
  have h2 := hp h1
  simp only [C.dc z hz] at h2
  simp only [g, ← h2, C.dc _ (hf.2.mapsTo hz)]

theorem measurable_g : Measurable fun q : Par × ℂ => C.g q.1 q.2 :=
  C.md.comp (measurable_aut.comp (measurable_fst.prodMk (C.mc.comp measurable_snd)))

end Chart

/-! ## The pullback -/

theorem chg_congr (γ : ℝ) {U V : Window} {f f' : ℂ → ℂ} (e : EqOn f f' (points V)) (h : Fld U) :
    chg γ V f h = chg γ V f' h := by
  have hd : ∀ z ∈ points V, deriv f z = deriv f' z := fun z hz =>
    (e.eventuallyEq_of_mem (V.isOpen.mem_nhds hz)).deriv_eq
  have : PullAdd (V := V) f (corr γ f) h = PullAdd f' (corr γ f') h := by
    funext k
    refine propext (forall_congr' fun φ => exists_congr fun ψ => ?_)
    have hi : ∫ z, corr γ f z * φ z = ∫ z, corr γ f' z * φ z := by
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      by_cases hz : z ∈ points V
      · simp only [corr, hd z hz]
      · have : φ z = 0 := φ.zero_on_compl hz
        simp [this]
    rw [e.image_eq, hi]
    refine and_congr_right fun _ => and_congr_left fun _ => forall₂_congr fun z hz => ?_
    rw [e hz, hd z hz]
  show Classical.epsilon (PullAdd (V := V) f (corr γ f) h) = Classical.epsilon (PullAdd f' (corr γ f') h)
  rw [this]

theorem measurable_chg_param (γ : ℝ) {U : Window} (C : Chart U) :
    Measurable fun q : Fld U × Par => chg γ U (C.g q.2) q.1 := by
  have hm : ∀ z, Measurable fun p => C.g p z := fun z => C.measurable_g.comp measurable_prodMk_right
  refine IGBlueprint.Lib.N29_2.measurable_pullAdd_chartFamily C.g (fun p => corr γ (C.g p))
    (fun p => (C.g_conf p).1) (fun p => (C.g_conf p).2.injOn) (fun p => (C.g_conf p).2.mapsTo) (fun z _ => hm z)
    (fun p => (C.g_conf p).conf.corr_cont γ) fun z hz => ?_
  have hd : Measurable fun p => deriv (C.g p) z := by
    set t : ℕ → ℂ := fun n => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) with ht
    have ht0 : Tendsto t atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have := (Complex.continuous_ofReal.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        simpa [ht, Function.comp_def] using this
      · have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        show t n ≠ 0
        simpa only [ht, ne_eq, Complex.ofReal_eq_zero] using this.ne'
    refine measurable_of_tendsto_metrizable (f := fun n p => (t n)⁻¹ • (C.g p (z + t n) - C.g p z))
      (fun n => ?_) (tendsto_pi_nhds.2 fun p => ?_)
    · simp only [smul_eq_mul]
      exact ((hm _).sub (hm _)).const_mul _
    · exact (((C.g_conf p).1.differentiableAt (U.isOpen.mem_nhds hz)).hasDerivAt.tendsto_slope_zero).comp ht0
  exact measurable_const.mul (Real.measurable_log.comp hd.norm)

/-! ## The area -/

theorem qArea_props (γ : ℝ) {U : Window} (h : Fld U) :
    qArea γ h (points U)ᶜ = 0 ∧ ∀ K, IsCompact K → K ⊆ points U → qArea γ h K < ⊤ := by
  unfold qArea
  split_ifs with H
  · exact ⟨H.choose_spec.1, H.choose_spec.2.1⟩
  · simp

/-- The area is an s-finite kernel. -/
theorem sfinite_area (γ : ℝ) {U : Window} (hQ : Measurable (qArea γ : Fld U → Measure ℂ)) :
    IsSFiniteKernel (⟨qArea γ, hQ⟩ : Kernel (Fld U) ℂ) := by
  haveI : LocallyCompactSpace (points U) := U.isOpen.locallyCompactSpace
  let X := CompactExhaustion.choice (points U)
  let K : ℕ → Set ℂ := fun n => Subtype.val '' X n
  have hK : ∀ n, IsCompact (K n) := fun n => (X.isCompact n).image continuous_subtype_val
  have hKU : ∀ n, K n ⊆ points U := fun n => Subtype.coe_image_subset _ _
  have hUK : ⋃ n, K n = points U := by
    simp only [K, ← image_iUnion, X.iUnion_eq, image_univ, Subtype.range_coe_subtype]
    rfl
  let E := disjointed K
  have hE : ∀ n, MeasurableSet (E n) := fun n => MeasurableSet.disjointed (fun m => (hK m).measurableSet) n
  have hfin : ∀ n h, qArea γ h (E n) < ⊤ := fun n h =>
    (measure_mono (disjointed_subset K n)).trans_lt ((qArea_props γ h).2 _ (hK n) (hKU n))
  let S : ℕ → ℕ → Set (Fld U) := fun n m => {h | (m : ℝ≥0∞) ≤ qArea γ h (E n) ∧ qArea γ h (E n) < m + 1}
  have hS : ∀ n m, MeasurableSet (S n m) := fun n m => by
    have h1 : Measurable fun h : Fld U => qArea γ h (E n) := (Measure.measurable_coe (hE n)).comp hQ
    exact (measurableSet_le measurable_const h1).inter (measurableSet_lt h1 measurable_const)
  have hbase : ∀ n, Measurable fun h : Fld U => (qArea γ h).restrict (E n) := fun n => by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp_rw [Measure.restrict_apply hs]
    exact (Measure.measurable_coe (hs.inter (hE n))).comp hQ
  classical
  let κ : ℕ × ℕ → Kernel (Fld U) ℂ := fun q =>
    Kernel.piecewise (hS q.1 q.2) ⟨fun h => (qArea γ h).restrict (E q.1), hbase q.1⟩ 0
  have hκ : ∀ q h, κ q h = if h ∈ S q.1 q.2 then (qArea γ h).restrict (E q.1) else 0 := fun q h => by
    simp only [κ, Kernel.piecewise_apply]
    rfl
  have : ∀ q, IsFiniteKernel (κ q) := fun q => by
    refine ⟨⟨q.2 + 1, ENNReal.add_lt_top.2 ⟨ENNReal.natCast_lt_top _, ENNReal.one_lt_top⟩, fun h => ?_⟩⟩
    rw [hκ]
    split_ifs with hh
    · rw [Measure.restrict_apply_univ]; exact hh.2.le
    · simp
  have e : (⟨qArea γ, hQ⟩ : Kernel (Fld U) ℂ) = Kernel.sum κ := by
    refine Kernel.ext fun h => ?_
    rw [Kernel.sum_apply]
    refine Measure.ext fun s hs => ?_
    rw [Measure.sum_apply _ hs, ENNReal.tsum_prod']
    have h1 : ∀ n, ∑' m, κ (n, m) h s = (qArea γ h).restrict (E n) s := fun n => by
      set a := qArea γ h (E n) with ha
      have hat : a ≠ ⊤ := (hfin n h).ne
      have hmem : ∀ m : ℕ, h ∈ S n m ↔ m = ⌊a.toReal⌋₊ := fun m => by
        show ((m : ℝ≥0∞) ≤ a ∧ a < m + 1) ↔ _
        rw [eq_comm, Nat.floor_eq_iff ENNReal.toReal_nonneg]
        conv_lhs => rw [← ENNReal.ofReal_toReal hat]
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one,
          ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
      rw [tsum_eq_single ⌊a.toReal⌋₊]
      · rw [hκ, if_pos ((hmem _).2 rfl)]
      · intro m hm
        rw [hκ, if_neg (fun hh => hm ((hmem m).1 hh))]
        rfl
    simp_rw [h1]
    rw [← Measure.sum_apply _ hs, ← Measure.restrict_iUnion (disjoint_disjointed K) hE]
    show qArea γ h s = _
    have hae : ∀ᵐ z ∂qArea γ h, z ∈ points U := ae_iff.2 (qArea_props γ h).1
    rw [iUnion_disjointed, hUK, Measure.restrict_eq_self_of_ae_mem hae]
  rw [e]
  have : ∀ q, IsSFiniteKernel (κ q) := fun q => inferInstance
  exact Kernel.isSFiniteKernel_sum

/-! ## All charts at once -/

/-- What is asked of a field. -/
def Good (γ : ℝ) {U : Window} (Rec : Measure ℂ → Fld U) (h : Fld U) : Prop :=
  ∀ g : ℂ → ℂ, ConfOnto g U U →
    (∀ B ⊆ points U, MeasurableSet B → qArea γ (chg γ U g h) B = qArea γ h (g '' B)) ∧
    Rec (qArea γ (chg γ U g h)) = chg γ U g h

/-- The good fields have a co-analytic set, so their full measure passes to mixtures. -/
theorem good_mix (γ : ℝ) {U : Window} (C : Chart U) (hQ : Measurable (qArea γ : Fld U → Measure ℂ))
    (Rec : Measure ℂ → Fld U) (hRec : Measurable Rec)
    (hloc : ∀ μ : Measure (Fld U), LocGFF U μ → ∀ᵐ h ∂μ, Good γ Rec h)
    (ν : Measure (Fld U)) [SFinite ν] (hν : MixGFF U ν) : ∀ᵐ h ∂ν, Good γ Rec h := by
  obtain ⟨X, _, κ, μ, hμ, hL, e⟩ := hν
  -- a countable π-system
  let b : ℕ → Set ℂ := fun n => (TopologicalSpace.exists_countable_basis ℂ).choose_spec.1.insert ∅
    |>.exists_eq_range (insert_nonempty _ _) |>.choose n
  have hb : range b = insert ∅ (TopologicalSpace.exists_countable_basis ℂ).choose := by
    exact ((TopologicalSpace.exists_countable_basis ℂ).choose_spec.1.insert ∅
      |>.exists_eq_range (insert_nonempty _ _) |>.choose_spec).symm
  have hbasis : TopologicalSpace.IsTopologicalBasis (range b) := by
    rw [hb]; exact (TopologicalSpace.exists_countable_basis ℂ).choose_spec.2.2.insert_empty
  have hbm : ∀ n, MeasurableSet (b n) := fun n => (hbasis.isOpen (mem_range_self n)).measurableSet
  let I : Finset ℕ → Set ℂ := fun s => ⋂ j ∈ s, b j
  have hIm : ∀ s, MeasurableSet (I s) := fun s => s.measurableSet_biInter fun j _ => hbm j
  haveI : LocallyCompactSpace (points U) := U.isOpen.locallyCompactSpace
  let E := CompactExhaustion.choice (points U)
  let K : ℕ → Set ℂ := fun n => Subtype.val '' E n
  have hK : ∀ n, IsCompact (K n) := fun n => (E.isCompact n).image continuous_subtype_val
  have hKU : ∀ n, K n ⊆ points U := fun n => Subtype.coe_image_subset _ _
  have hUK : ⋃ n, K n = points U := by
    simp only [K, ← image_iUnion, E.iUnion_eq, image_univ, Subtype.range_coe_subtype]
    rfl
  -- the Borel condition at one chart
  have hchg := measurable_chg_param γ C
  let i : Par → ℂ → ℂ := fun p => C.g (autInv p)
  have hi : ∀ p, Measurable (i p) := fun p => C.measurable_g.comp measurable_prodMk_left
  let ν1 : Fld U × Par → Measure ℂ := fun q => qArea γ (chg γ U (C.g q.2) q.1)
  let ν2 : Fld U × Par → Measure ℂ := fun q => (qArea γ q.1).map (i q.2)
  have m1 : ∀ S, MeasurableSet S → Measurable fun q => ν1 q S := fun S hS =>
    (Measure.measurable_coe hS).comp (hQ.comp hchg)
  have m2 : ∀ S, MeasurableSet S → Measurable fun q => ν2 q S := fun S hS => by
    have := sfinite_area γ hQ
    let k1 : Kernel (Fld U × Par) ℂ := Kernel.comap (⟨qArea γ, hQ⟩ : Kernel (Fld U) ℂ) Prod.fst measurable_fst
    have : IsSFiniteKernel k1 := by simp only [k1]; infer_instance
    have hF : Measurable fun r : (Fld U × Par) × ℂ => S.indicator (1 : ℂ → ℝ≥0∞) (i r.1.2 r.2) :=
      (measurable_one.indicator hS).comp (C.measurable_g.comp
        ((measurable_autInv.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd))
    have h1 : Measurable fun q => ∫⁻ w, S.indicator 1 (i q.2 w) ∂k1 q :=
      Measurable.lintegral_kernel_prod_right' (κ := k1) hF
    have e : (fun q => ν2 q S) = fun q => ∫⁻ w, S.indicator 1 (i q.2 w) ∂k1 q := by
      funext q
      have hk : k1 q = qArea γ q.1 := Kernel.comap_apply _ _ _
      rw [hk, show ν2 q S = ∫⁻ w, S.indicator 1 w ∂ν2 q from (lintegral_indicator_one hS).symm]
      exact lintegral_map (measurable_one.indicator hS) (hi _)
    rw [e]; exact h1
  let Q : Set (Fld U × Par) :=
    {q | (∀ n s, ν1 q (K n ∩ I s) = ν2 q (K n ∩ I s)) ∧ Rec (ν1 q) = chg γ U (C.g q.2) q.1}
  haveI : StandardBorelSpace (Fld U) := inferInstance
  have hQm : MeasurableSet Q := by
    have h1 : MeasurableSet {q | ∀ n s, ν1 q (K n ∩ I s) = ν2 q (K n ∩ I s)} := by
      simp only [setOf_forall]
      exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun s =>
        measurableSet_eq_fun (m1 _ ((hK n).measurableSet.inter (hIm s))) (m2 _ ((hK n).measurableSet.inter (hIm s)))
    exact h1.inter (measurableSet_eq_fun (hRec.comp (hQ.comp hchg)) hchg)
  -- the condition at all charts is the property
  have hrule : ∀ (h : Fld U) (p : Par), (∀ B ⊆ points U, MeasurableSet B →
      ν1 (h, p) B = qArea γ h (C.g p '' B)) ↔ ν1 (h, p) = ν2 (h, p) := fun h p => by
    have h0 : ν1 (h, p) (points U)ᶜ = 0 := (qArea_props γ _).1
    have h2 : ∀ S, MeasurableSet S → ν2 (h, p) S = qArea γ h (C.g p '' (S ∩ points U)) := fun S hS => by
      have himg : C.g p '' (S ∩ points U) = i p ⁻¹' S ∩ points U := by
        ext w
        constructor
        · rintro ⟨z, ⟨hz, hzU⟩, rfl⟩
          refine ⟨?_, (C.g_conf p).2.mapsTo hzU⟩
          show C.g (autInv p) (C.g p z) ∈ S
          rwa [C.g_inv p z hzU]
        · rintro ⟨hw, hwU⟩
          exact ⟨i p w, ⟨hw, (C.g_conf _).2.mapsTo hwU⟩, C.g_inv' p w hwU⟩
      show (qArea γ h).map (i p) S = _
      rw [Measure.map_apply (hi p) hS, himg]
      exact (measure_inter_conull (qArea_props γ h).1).symm
    constructor
    · intro H
      refine Measure.ext fun S hS => ?_
      rw [h2 S hS, ← H _ inter_subset_right (hS.inter U.isOpen.measurableSet),
        measure_inter_conull h0]
    · intro H B hB hBm
      rw [H, h2 B hBm, inter_eq_left.2 hB]
  have hpi : IsPiSystem (range I) := by
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ _
    refine ⟨s ∪ t, ?_⟩
    ext w
    simp only [I, mem_iInter, mem_inter_iff, Finset.mem_union]
    exact ⟨fun h => ⟨fun j hj => h j (Or.inl hj), fun j hj => h j (Or.inr hj)⟩,
      fun h j hj => hj.elim (h.1 j) (h.2 j)⟩
  have hgen : (inferInstance : MeasurableSpace ℂ) = MeasurableSpace.generateFrom (range I) := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · rw [BorelSpace.measurable_eq (α := ℂ), hbasis.borel_eq_generateFrom]
      refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨n, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom ⟨{n}, by simp [I]⟩
    · rintro _ ⟨s, rfl⟩
      exact hIm s
  have hext : ∀ (h : Fld U) (p : Par), (∀ n s, ν1 (h, p) (K n ∩ I s) = ν2 (h, p) (K n ∩ I s)) → ν1 (h, p) = ν2 (h, p) := by
    intro h p H
    have h0 : ν1 (h, p) (points U)ᶜ = 0 := (qArea_props γ _).1
    have h0' : ν2 (h, p) (points U)ᶜ = 0 := by
      show (qArea γ h).map (i p) (points U)ᶜ = 0
      have hUm : MeasurableSet (points U)ᶜ := U.isOpen.measurableSet.compl
      rw [Measure.map_apply (hi p) hUm]
      refine measure_mono_null (fun w hw hwU => hw ((C.g_conf _).2.mapsTo hwU)) (qArea_props γ h).1
    have hr : ∀ n, (ν1 (h, p)).restrict (K n) = (ν2 (h, p)).restrict (K n) := fun n => by
      have hfin : IsFiniteMeasure ((ν1 (h, p)).restrict (K n)) :=
        isFiniteMeasure_restrict.2 ((qArea_props γ _).2 _ (hK n) (hKU n)).ne
      have hun : I ∅ = univ := by simp [I]
      have H' : ∀ s, (ν1 (h, p)).restrict (K n) (I s) = (ν2 (h, p)).restrict (K n) (I s) := fun s => by
        rw [Measure.restrict_apply (hIm s), Measure.restrict_apply (hIm s), inter_comm]
        exact H n s
      refine ext_of_generate_finite (range I) hgen hpi ?_ (hun ▸ H' ∅)
      rintro _ ⟨s, rfl⟩
      exact H' s
    have hU := (Measure.restrict_iUnion_congr (μ := ν1 (h, p)) (ν := ν2 (h, p)) (s := K)).2 hr
    have a1 : ∀ᵐ z ∂ν1 (h, p), z ∈ points U := ae_iff.2 h0
    have a2 : ∀ᵐ z ∂ν2 (h, p), z ∈ points U := ae_iff.2 h0'
    rw [hUK, Measure.restrict_eq_self_of_ae_mem a1, Measure.restrict_eq_self_of_ae_mem a2] at hU
    exact hU
  have hgood : ∀ h : Fld U, Good γ Rec h ↔ ∀ p, (h, p) ∈ Q := fun h => by
    constructor
    · intro H p
      obtain ⟨H1, H2⟩ := H _ (C.g_conf p)
      have := (hrule h p).1 H1
      exact ⟨fun n s => by rw [this], H2⟩
    · intro H g hg
      obtain ⟨p, hp⟩ := C.g_all hg
      obtain ⟨H1, H2⟩ := H p
      have H1' := (hrule h p).2 (hext h p H1)
      rw [chg_congr γ hp h]
      refine ⟨fun B hB hBm => ?_, H2⟩
      rw [(hp.mono hB).image_eq]
      exact H1' B hB hBm
  -- the bad set is analytic
  let bad : Set (Fld U) := {h | ¬ Good γ Rec h}
  have hbad : NullMeasurableSet bad ν.toFinite := by
    obtain ⟨_, _, _⟩ := StandardBorelSpace.polish (α := Fld U)
    have : bad = Prod.fst '' Qᶜ := by
      ext h
      simp only [bad, mem_ofPred_eq, hgood, not_forall, mem_image, mem_compl_iff, Prod.exists, exists_and_right,
        exists_eq_right]
    rw [this]
    exact IGBlueprint.Lib.N36_3.nullMeasurableSet_of_analytic _ (hQm.compl.analyticSet_image measurable_fst)
  obtain ⟨t, htb, htm, hte⟩ := hbad.exists_measurable_subset_ae_eq
  have ht : ν t = 0 := by
    rw [e, Measure.bind_apply htm hμ.aemeasurable]
    have h2 : (fun x => μ x t) =ᵐ[κ] 0 := by
      filter_upwards [hL] with x hx
      exact measure_mono_null htb (ae_iff.1 (hloc _ hx))
    rw [lintegral_congr_ae h2]
    exact lintegral_zero
  have h1 : ν.toFinite bad = 0 := by
    rw [← measure_congr hte]
    exact toFinite_absolutelyContinuous ν ht
  exact ae_iff.2 (absolutelyContinuous_toFinite ν h1)

/-! ## The node, with the two statements it uses as hypotheses -/

theorem field_of_area {γ : ℝ}
    (hA : ∀ (U : Window) (μ : Measure (Fld U)), LocGFF U μ → ∀ᵐ h ∂μ, AreaRule γ U h)
    (hQ : ∀ U : Window, Measurable (qArea γ : Fld U → Measure ℂ))
    {U : Window} (hU : U = hWin ∨ U = dWin ∨ U = stripWin)
    (hR : ∃ Rec : Measure ℂ → Fld U, Measurable Rec ∧ ∀ μ : Measure (Fld U), LocGFF U μ →
      ∀ᵐ h ∂μ, ∀ ψ : ℂ → ℂ, ConfOnto ψ U U → Rec (qArea γ (chg γ U ψ h)) = chg γ U ψ h) :
    ∃ Rec : Measure ℂ → Fld U, Measurable Rec ∧ ∀ ν : Measure (Fld U), LocGFF U ν ∨ (SFinite ν ∧ MixGFF U ν) →
      ∀ᵐ h ∂ν, ∀ g : ℂ → ℂ, ConfOnto g U U →
        qArea γ (chg γ U g h) (points U)ᶜ = 0 ∧
        (∀ B ⊆ points U, MeasurableSet B → qArea γ (chg γ U g h) B = qArea γ h (g '' B)) ∧
        Rec (qArea γ (chg γ U g h)) = chg γ U g h := by
  obtain ⟨Rec, hRec, hR⟩ := hR
  refine ⟨Rec, hRec, fun ν hν => ?_⟩
  have hloc : ∀ μ : Measure (Fld U), LocGFF U μ → ∀ᵐ h ∂μ, Good γ Rec h := fun μ hμ => by
    filter_upwards [hA U μ hμ, hR μ hμ] with h h1 h2 g hg
    refine ⟨fun B hB hBm => ?_, h2 g hg⟩
    have h0 : h + regular U (fun _ => (0 : ℝ)) = h := by
      have : regular U (fun _ => (0 : ℝ)) = 0 := by
        refine IGBlueprint.Lib.N25_2.fld_ext fun φ => ?_
        rw [IGBlueprint.Lib.N25_2.regular_apply ((continuous_const).locallyIntegrable.locallyIntegrableOn _)]
        simp
      rw [this, add_zero]
    have := (h1 (fun _ => (0 : ℝ)) continuousOn_const U g hg.conf).2.2 B hB hBm
    rw [h0] at this
    simpa using this
  have key : ∀ᵐ h ∂ν, Good γ Rec h := by
    rcases hν with hν | ⟨_, hν⟩
    · exact hloc ν hν
    · obtain ⟨C⟩ := charts hU
      exact good_mix γ C (hQ U) Rec hRec hloc ν hν
  filter_upwards [key] with h hh g hg
  exact ⟨(qArea_props γ _).1, hh g hg⟩

/-- Two samples whose areas are related by an automorphism are the same field. -/
theorem pair_of_area {γ : ℝ} {U : Window} {Rec : Measure ℂ → Fld U}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h₁ h₂ : Ω → Fld U} (m₁ : AEMeasurable h₁ P) (m₂ : AEMeasurable h₂ P)
    (c₁ : ∀ᵐ h ∂(P.map h₁), ∀ g : ℂ → ℂ, ConfOnto g U U →
        qArea γ (chg γ U g h) (points U)ᶜ = 0 ∧
        (∀ B ⊆ points U, MeasurableSet B → qArea γ (chg γ U g h) B = qArea γ h (g '' B)) ∧
        Rec (qArea γ (chg γ U g h)) = chg γ U g h)
    (c₂ : ∀ᵐ h ∂(P.map h₂), ∀ g : ℂ → ℂ, ConfOnto g U U →
        qArea γ (chg γ U g h) (points U)ᶜ = 0 ∧
        (∀ B ⊆ points U, MeasurableSet B → qArea γ (chg γ U g h) B = qArea γ h (g '' B)) ∧
        Rec (qArea γ (chg γ U g h)) = chg γ U g h) :
    ∀ᵐ ω ∂P, ∀ g : ℂ → ℂ, ConfOnto g U U → (∀ B ⊆ points U, MeasurableSet B → qArea γ (h₂ ω) B = qArea γ (h₁ ω) (g '' B)) →
      h₂ ω = chg γ U g (h₁ ω) := by
  filter_upwards [ae_of_ae_map m₁ c₁, ae_of_ae_map m₂ c₂] with ω h1 h2 g hg heq
  have hid : ConfOnto id U U := ⟨differentiableOn_id, bijOn_id _⟩
  have r2 := (h2 id hid).2.2
  rw [chg_id] at r2
  obtain ⟨h0, hB, r1⟩ := h1 g hg
  have e : qArea γ (h₂ ω) = qArea γ (chg γ U g (h₁ ω)) := by
    refine Measure.ext fun S hS => ?_
    have hS' := hS.inter U.isOpen.measurableSet
    rw [← measure_inter_conull (s := S) (qArea_props γ (h₂ ω)).1, ← measure_inter_conull (s := S) h0,
      heq (S ∩ points U) inter_subset_right hS', hB (S ∩ points U) inter_subset_right hS']
  rw [← r2, e, r1]

end MoT.Pf.S24_N11
