import MoT.Pf.S24_N14f

/-!
# 24.N14, part (c): almost sure lengths with a boundary singularity, and the area weight
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped NNReal ENNReal Real Classical BoundedContinuousFunction

namespace MoT.Pf.S24_N14

/-- The length of `h` is a vague limit off zero, not the default value. -/
def Len (γ : ℝ) (h : HField) : Prop := ∃ ν, QuantumZipper.IsVagueLimitOnR {0}ᶜ (lenSeq γ h) ν

theorem qLen_of {γ : ℝ} {h : HField} {ν : Measure ℝ}
    (hν : QuantumZipper.IsVagueLimitOnR {0}ᶜ (lenSeq γ h) ν) : qLen γ h = ν := by
  have hex : ∃ μ, QuantumZipper.IsVagueLimitOnR {0}ᶜ (lenSeq γ h) μ := ⟨ν, hν⟩
  unfold qLen qLenOn
  rw [dite_eq_left hex]
  exact QuantumZipper.LocalRule.isVagueLimitOnR_unique isOpen_compl_singleton hex.choose_spec hν

theorem len_of_good {γ : ℝ} {h : HField} (hg : Good γ h) : Len γ h := by
  by_contra hne
  have h0' : qLen γ h = 0 := by
    unfold qLen qLenOn
    exact dite_eq_right hne
  have := hg.2.2.2.2.1 1 2 one_lt_two
  rw [h0'] at this
  simp at this

theorem reg_add {U : Window} {f g : ℂ → ℝ} (hf : ContinuousOn f (points U)) (hg : ContinuousOn g (points U)) :
    regular U f + regular U g = regular U (fun z => f z + g z) := by
  refine IGBlueprint.Lib.N25_2.fld_ext fun φ => ?_
  have hfg : ContinuousOn (fun z => f z + g z) (points U) := hf.add hg
  change regular U f φ + regular U g φ = regular U (fun z => f z + g z) φ
  rw [reg_apply hf, reg_apply hg, reg_apply hfg, ← integral_add (int_mul hf φ) (int_mul hg φ)]
  congr 1
  funext z
  ring

/-! ## Lengths -/

theorem insert_cont_v (γ v : ℝ) : ContinuousOn (insert γ v) (points hWin) := by
  have h1 : ContinuousOn (fun z : ℂ => Real.log ‖z - (Real.exp v : ℂ)‖) (points hWin) := by
    refine ContinuousOn.log (continuousOn_id.sub continuousOn_const).norm fun z hz => norm_ne_zero_iff.2 ?_
    refine sub_ne_zero.2 fun e => ?_
    have hz' : 0 < z.im := hz
    rw [show z = (Real.exp v : ℂ) from e, Complex.ofReal_im] at hz'
    exact lt_irrefl _ hz'
  have h2 : ContinuousOn (fun z : ℂ => Real.log (max ‖z‖ 1)) (points hWin) :=
    ((continuous_norm.max continuous_const).log fun z => (lt_max_of_lt_right one_pos).ne').continuousOn
  exact continuousOn_const.mul (((continuousOn_const.mul h1).neg.add (continuousOn_const.mul h2)).add continuousOn_const)

/-- The rooted field minus the inserted logarithm. -/
def cc (γ v : ℝ) (β : TwoSided) (z : ℂ) : ℝ :=
  (twoBM 2 β (Real.log ‖z‖) - 1 * |Real.log ‖z‖| + 0 - Q γ * Real.log ‖z‖)
    + (γ * Real.log (max ‖z‖ 1) + γ * v)

theorem exp_ne (v : ℝ) : (Real.exp v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos v).ne'

theorem ne_zero_line {z : ℂ} (hz : z ∈ points hWin ∪ onLine {0}ᶜ) : z ≠ 0 := by
  rcases hz with hz | ⟨x, hx, rfl⟩
  · exact ne_zero_of_hWin hz
  · exact Complex.ofReal_ne_zero.2 hx

theorem cc_cont (γ v : ℝ) {β : TwoSided} (h1 : β.1 0 = 0) (h2 : β.2.1 0 0 = 0) {U : Set ℂ} (hU : ∀ z ∈ U, z ≠ 0) :
    ContinuousOn (cc γ v β) U := by
  have hl := log_norm_cont hU
  have hB : ContinuousOn (fun z : ℂ => twoBM 2 β (Real.log ‖z‖)) U := (twoBM_cont h1 h2).comp_continuousOn hl
  have hm : ContinuousOn (fun z : ℂ => Real.log (max ‖z‖ 1)) U :=
    ((continuous_norm.max continuous_const).log fun z => (lt_max_of_lt_right one_pos).ne').continuousOn
  exact (((hB.sub (continuousOn_const.mul hl.abs)).add continuousOn_const).sub (continuousOn_const.mul hl)).add
    ((continuousOn_const.mul hm).add continuousOn_const)

theorem cc_meas (γ v : ℝ) {β : TwoSided} (h1 : β.1 0 = 0) (h2 : β.2.1 0 0 = 0) :
    Measurable fun x : ℝ => cc γ v β x := by
  have hl : Measurable fun x : ℝ => Real.log ‖(x : ℂ)‖ :=
    Real.measurable_log.comp (Complex.continuous_ofReal.norm.measurable)
  have hB : Measurable fun x : ℝ => twoBM 2 β (Real.log ‖(x : ℂ)‖) := (twoBM_cont h1 h2).measurable.comp hl
  have hm : Measurable fun x : ℝ => Real.log (max ‖(x : ℂ)‖ 1) :=
    Real.measurable_log.comp ((Complex.continuous_ofReal.norm.max continuous_const).measurable)
  exact (((hB.sub (measurable_const.mul hl.norm)).add measurable_const).sub (measurable_const.mul hl)).add
    ((measurable_const.mul hm).add measurable_const)

theorem rooted_add (γ v t : ℝ) {p : TwoSided × HField} (h1 : p.1.1 0 = 0) (h2 : p.1.2.1 0 0 = 0)
    {w : ℂ → ℝ} (hw : ContinuousOn w (points hWin)) :
    rooted γ 1 v 0 p + regular hWin (fun z => t * Real.log ‖z - (Real.exp v : ℂ)‖ - cc γ v p.1 z + w z)
      = p.2 + regular hWin (fun z => (t - γ) * Real.log ‖z - (Real.exp v : ℂ)‖ + w z) := by
  have hne : ∀ z ∈ points hWin, z ≠ 0 := fun z hz => ne_zero_of_hWin hz
  have hl := log_norm_cont hne
  have hL : ContinuousOn (fun z : ℂ => Real.log ‖z - (Real.exp v : ℂ)‖) (points hWin) := by
    refine ContinuousOn.log (continuousOn_id.sub continuousOn_const).norm fun z hz => norm_ne_zero_iff.2 ?_
    refine sub_ne_zero.2 fun e => ?_
    have hz' : 0 < z.im := hz
    rw [show z = (Real.exp v : ℂ) from e, Complex.ofReal_im] at hz'
    exact lt_irrefl _ hz'
  have hf1 : ContinuousOn
      (fun z : ℂ => twoBM 2 p.1 (Real.log ‖z‖) - 1 * |Real.log ‖z‖| + 0 - Q γ * Real.log ‖z‖) (points hWin) :=
    ((((twoBM_cont h1 h2).comp_continuousOn hl).sub (continuousOn_const.mul hl.abs)).add continuousOn_const).sub
      (continuousOn_const.mul hl)
  have hcc := cc_cont γ v h1 h2 hne
  have hu' : ContinuousOn (fun z => t * Real.log ‖z - (Real.exp v : ℂ)‖ - cc γ v p.1 z + w z) (points hWin) :=
    ((continuousOn_const.mul hL).sub hcc).add hw
  unfold rooted radField
  rw [add_assoc, add_assoc, reg_add (insert_cont_v γ v) hu', reg_add (g := fun z => insert γ v z +
      (t * Real.log ‖z - (Real.exp v : ℂ)‖ - cc γ v p.1 z + w z)) hf1 ((insert_cont_v γ v).add hu')]
  congr 2
  funext z
  unfold insert cc
  ring

/-- Almost surely the length of the lateral field, with a boundary logarithm at `e^v` and any continuous weight, is a
genuine limit. -/
theorem ae_len (hg : H_good) {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) {v : ℝ} (hv : 0 ≤ v) :
    ∀ᵐ h ∂gaussField hWin latH, ∀ t : ℝ, 0 ≤ t → ∀ w : ℂ → ℝ, ContinuousOn w (points hWin ∪ onLine {0}ᶜ) →
      (Measurable fun x : ℝ => w x) →
      Len γ (h + regular hWin fun z => (t - γ) * Real.log ‖z - (Real.exp v : ℂ)‖ + w z) := by
  have hβ : ∀ᵐ β ∂twoSided, β.1 0 = 0 ∧ β.2.1 0 0 = 0 := by
    have h0 : ∀ᵐ x ∂wiener, x (0 : ℝ≥0) = 0 := isWiener_wiener.toIsPreBrownianReal.eval_zero_ae_eq_zero
    have a1 : ∀ᵐ β ∂twoSided, β.1 (0 : ℝ≥0) = 0 :=
      (Measure.quasiMeasurePreserving_fst (μ := wiener)
        (ν := (Measure.pi fun _ : Fin 3 => wiener).prod (Measure.pi fun _ : Fin 3 => wiener))).ae h0
    have a2 : ∀ᵐ β ∂twoSided, β.2.1 0 (0 : ℝ≥0) = 0 := by
      have q1 : Measure.QuasiMeasurePreserving (fun β : TwoSided => β.2.1 0) twoSided wiener :=
        (Measure.quasiMeasurePreserving_eval (μ := fun _ : Fin 3 => wiener) 0).comp
          (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd)
      exact q1.ae h0
    exact a1.and a2
  have hgood := hg γ hγ 1 one_pos v hv 0
  have hae := Measure.ae_ae_of_ae_prod (μ := twoSided) (ν := gaussField hWin latH) hgood
  obtain ⟨β, hβ0, hβg⟩ := (hβ.and hae).exists
  filter_upwards [hβg] with h hh t ht w hw hwm
  obtain ⟨h1, h2⟩ := hβ0
  have hx0 : Real.exp v ≠ 0 := (Real.exp_pos v).ne'
  obtain ⟨ν, hν⟩ := len_of_good hh
  have hat : ν {Real.exp v} = 0 := by rw [← qLen_of hν]; exact hh.2.2.1 _
  set u : ℂ → ℝ := fun z => t * Real.log ‖z - (Real.exp v : ℂ)‖ - cc γ v β z + w z with hu
  set S : Set ℂ := points hWin ∪ onLine ({0}ᶜ \ {Real.exp v}) with hS
  have hSsub : S ⊆ points hWin ∪ onLine {0}ᶜ :=
    union_subset_union_right _ (image_mono Set.sdiff_subset)
  have hSne : ∀ z ∈ S, z ≠ (Real.exp v : ℂ) := by
    rintro z (hz | ⟨x, hx, rfl⟩) e
    · have hz' : 0 < z.im := hz
      rw [e, Complex.ofReal_im] at hz'
      exact lt_irrefl _ hz'
    · exact hx.2 (Complex.ofReal_injective e)
  have hrest : ContinuousOn (fun z => w z - cc γ v β z) (points hWin ∪ onLine {0}ᶜ) :=
    hw.sub (cc_cont γ v h1 h2 fun z hz => ne_zero_line hz)
  have huS : ContinuousOn u S := by
    have hL : ContinuousOn (fun z : ℂ => Real.log ‖z - (Real.exp v : ℂ)‖) S :=
      ContinuousOn.log (continuousOn_id.sub continuousOn_const).norm fun z hz =>
        norm_ne_zero_iff.2 (sub_ne_zero.2 (hSne z hz))
    have h5 : ContinuousOn (fun z => t * Real.log ‖z - (Real.exp v : ℂ)‖ + (w z - cc γ v β z)) S :=
      (continuousOn_const.mul hL).add (hrest.mono hSsub)
    refine h5.congr fun z _ => ?_
    simp only [hu]
    ring
  have hum : Measurable fun x : ℝ => u x := by
    have hL : Measurable fun x : ℝ => Real.log ‖(x : ℂ) - (Real.exp v : ℂ)‖ :=
      Real.measurable_log.comp ((Complex.continuous_ofReal.sub continuous_const).norm.measurable)
    exact ((measurable_const.mul hL).sub (cc_meas γ v h1 h2)).add hwm
  have hmem : (Real.exp v : ℂ) ∈ points hWin ∪ onLine {0}ᶜ := Or.inr ⟨Real.exp v, hx0, rfl⟩
  obtain ⟨r, hr, hball⟩ := Metric.continuousWithinAt_iff.1 (hrest _ hmem) 1 one_pos
  have hM : ∀ z ∈ S, ‖z - (Real.exp v : ℂ)‖ < min r 1 →
      u z ≤ w (Real.exp v) - cc γ v β (Real.exp v) + 1 := by
    intro z hz hzr
    have h3 := hball (hSsub hz) (by rw [dist_eq_norm]; exact hzr.trans_le (min_le_left _ _))
    rw [Real.dist_eq] at h3
    have h4 := (abs_lt.1 h3).2
    have h5 : t * Real.log ‖z - (Real.exp v : ℂ)‖ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos ht
        (Real.log_nonpos (norm_nonneg _) (hzr.trans_le (min_le_right _ _)).le)
    simp only [hu]
    linarith
  have hlim := len_glue hγ.1.le hν hx0 hat huS hum (lt_min hr one_pos) hM
  refine ⟨ν.withDensity fun x => ENNReal.ofReal (Real.exp (γ / 2 * u x)), ?_⟩
  rw [← rooted_add γ v t (p := (β, h)) h1 h2 (hw.mono subset_union_left)]
  exact hlim

/-! ## The other bank, by reflection -/

theorem mp_rho : MeasurePreserving (fun z : ℂ => -star z) volume volume :=
  (Measure.measurePreserving_neg volume).comp Complex.conjLIE.measurePreserving

theorem refl_refl (h : HField) : refl (refl h) = h := by
  refine IGBlueprint.Lib.N25_2.fld_ext fun φ => ?_
  change h (IGBlueprint.Lib.N28_3.halfPlaneComp rho rho_up (IGBlueprint.Lib.N28_3.halfPlaneComp rho rho_up φ)) = h φ
  congr 1
  refine DFunLike.ext _ _ fun z => ?_
  change φ (rho (rho z)) = φ z
  rw [rho_apply, rho_apply, star_neg, star_star, neg_neg]

theorem rho_cont : Continuous fun z : ℂ => -star z := continuous_star.neg

theorem rho_maps : MapsTo (fun z : ℂ => -star z) (points hWin) (points hWin) :=
  fun z hz => (rho_up z).2 hz

theorem rho_line : MapsTo (fun z : ℂ => -star z) (points hWin ∪ onLine {0}ᶜ) (points hWin ∪ onLine {0}ᶜ) := by
  rintro z (hz | ⟨x, hx, rfl⟩)
  · exact Or.inl (rho_maps hz)
  · refine Or.inr ⟨-x, neg_ne_zero.2 hx, ?_⟩
    simp

theorem refl_reg {u : ℂ → ℝ} (hu : ContinuousOn u (points hWin)) :
    refl (regular hWin u) = regular hWin (fun z => u (-star z)) := by
  have hu' : ContinuousOn (fun z => u (-star z)) (points hWin) := hu.comp rho_cont.continuousOn rho_maps
  refine IGBlueprint.Lib.N25_2.fld_ext fun φ => ?_
  rw [refl_apply, reg_apply hu, reg_apply hu']
  have hemb : MeasurableEmbedding fun z : ℂ => -star z :=
    (Complex.conjLIE.toHomeomorph.trans (Homeomorph.neg ℂ)).measurableEmbedding
  have key := mp_rho.integral_comp hemb fun w => u (-star w) * φ w
  simp only [star_neg, star_star, neg_neg] at key
  rw [← key]
  rfl

theorem refl_add (h : HField) {u : ℂ → ℝ} (hu : ContinuousOn u (points hWin)) :
    refl (h + regular hWin u) = refl h + regular hWin (fun z => u (-star z)) := by
  rw [← refl_reg hu]
  rfl

theorem len_refl {γ : ℝ} {h : HField} (hl : Len γ h) : Len γ (refl h) := by
  obtain ⟨ν, hν⟩ := hl
  exact ⟨_, refl_lim γ hν⟩

/-- The same with the logarithm at `-e^v`. -/
theorem ae_len_neg (hs : type_of% @MoT.Anc.anc_3_text_symm) (hg : H_good) {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) {v : ℝ} (hv : 0 ≤ v) :
    ∀ᵐ h ∂gaussField hWin latH, ∀ t : ℝ, 0 ≤ t → ∀ w : ℂ → ℝ, ContinuousOn w (points hWin ∪ onLine {0}ᶜ) →
      (Measurable fun x : ℝ => w x) →
      Len γ (h + regular hWin fun z => (t - γ) * Real.log ‖z + (Real.exp v : ℂ)‖ + w z) := by
  have hflip : HasLawOn (gaussField hWin latH) flipFld (gaussField hWin latH) := hs.2.1
  have h1 := ae_len hg hγ hv
  rw [← hflip.2] at h1
  filter_upwards [ae_of_ae_map hflip.1 h1] with h hh t ht w hw hwm
  have hw' : ContinuousOn (fun z => w (-star z)) (points hWin ∪ onLine {0}ᶜ) :=
    hw.comp rho_cont.continuousOn rho_line
  have hwm' : Measurable fun x : ℝ => w (-star (x : ℂ)) := by
    have e : (fun x : ℝ => w (-star (x : ℂ))) = fun x : ℝ => w ((-x : ℝ) : ℂ) := by
      funext x
      simp
    rw [e]
    exact hwm.comp measurable_neg
  have h2 := len_refl (hh t ht _ hw' hwm')
  rw [flip_refl] at h2
  have hL : ContinuousOn (fun z : ℂ => Real.log ‖z - (Real.exp v : ℂ)‖) (points hWin) := by
    refine ContinuousOn.log (continuousOn_id.sub continuousOn_const).norm fun z hz => norm_ne_zero_iff.2 ?_
    refine sub_ne_zero.2 fun e => ?_
    have hz' : 0 < z.im := hz
    rw [show z = (Real.exp v : ℂ) from e, Complex.ofReal_im] at hz'
    exact lt_irrefl _ hz'
  have hu : ContinuousOn (fun z => (t - γ) * Real.log ‖z - (Real.exp v : ℂ)‖ + w (-star z)) (points hWin) :=
    (continuousOn_const.mul hL).add (hw'.mono subset_union_left)
  rw [refl_add _ hu, refl_refl] at h2
  have e : (fun z : ℂ => (t - γ) * Real.log ‖-star z - (Real.exp v : ℂ)‖ + w (-star (-star z)))
      = fun z => (t - γ) * Real.log ‖z + (Real.exp v : ℂ)‖ + w z := by
    funext z
    have e1 : -star z - (Real.exp v : ℂ) = -star (z + (Real.exp v : ℂ)) := by
      rw [Complex.star_def, map_add, Complex.conj_ofReal]; ring
    rw [e1, norm_neg, norm_star, star_neg, star_star, neg_neg]
  rwa [e] at h2

/-! ## Area -/

theorem pullAdd_id (γ : ℝ) (h : HField) : chg γ hWin (fun z => z) h = h := by
  have hcorr : corr γ (fun z : ℂ => z) = fun _ => 0 := by
    funext z
    simp [corr]
  obtain ⟨P, hsupp, happ, -, hpt⟩ := IGBlueprint.Lib.N4_6FieldCompose.pullAdd_rule (U := hWin) (V := hWin)
    (f := fun z => z) (b := fun _ => 0) differentiableOn_id (injOn_id _) (mapsTo_id _) continuousOn_const
  refine IGBlueprint.Lib.N25_2.fld_ext fun φ => ?_
  show pullAdd hWin (fun z => z) (corr γ fun z => z) h φ = h φ
  rw [hcorr, happ]
  have e : P φ = φ := by
    refine DFunLike.ext _ _ fun z => ?_
    by_cases hz : z ∈ points hWin
    · simpa using hpt φ z hz
    · have h1 : z ∉ tsupport (P φ : ℂ → ℝ) := fun c => by
        obtain ⟨y, hy, rfl⟩ := hsupp φ c
        exact hz hy
      have h2 : z ∉ tsupport (φ : ℂ → ℝ) := fun c => hz (φ.tsupport_subset c)
      rw [image_eq_zero_of_notMem_tsupport h1, image_eq_zero_of_notMem_tsupport h2]
  simp [e]

/-- From the area rule: a continuous weight multiplies the area. -/
theorem area_add {γ : ℝ} {h : HField} (hr : AreaRule γ hWin h) {u : ℂ → ℝ} (hu : ContinuousOn u (points hWin)) :
    qArea γ (h + regular hWin u) = (qArea γ h).withDensity fun z => ENNReal.ofReal (Real.exp (γ * u z)) := by
  have hc : Conf (fun z : ℂ => z) hWin hWin := ⟨differentiableOn_id, injOn_id _, mapsTo_id _⟩
  obtain ⟨hv, -, hB⟩ := hr u hu hWin _ hc
  rw [pullAdd_id] at hv hB
  have h0 : qArea γ h (points hWin)ᶜ = 0 := by
    obtain ⟨hv0, -, -⟩ := hr (fun _ => 0) continuousOn_const hWin _ hc
    have e : h + regular hWin (fun _ => (0 : ℝ)) = h := by
      have e0 : regular hWin (fun _ => (0 : ℝ)) = 0 := by
        refine IGBlueprint.Lib.N25_2.fld_ext fun φ => ?_
        rw [reg_apply continuousOn_const]
        simp
      rw [e0, add_zero]
    rw [pullAdd_id, e] at hv0
    exact hv0.1
  have hH : MeasurableSet (points hWin) := hWin.isOpen.measurableSet
  refine Measure.ext fun B hBm => ?_
  have h1 : qArea γ (h + regular hWin u) B = qArea γ (h + regular hWin u) (B ∩ points hWin) :=
    (measure_inter_conull hv.1).symm
  have h2 : ((qArea γ h).withDensity fun z => ENNReal.ofReal (Real.exp (γ * u z))) B
      = ((qArea γ h).withDensity fun z => ENNReal.ofReal (Real.exp (γ * u z))) (B ∩ points hWin) :=
    (measure_inter_conull (withDensity_absolutelyContinuous _ _ h0)).symm
  rw [h1, h2, hB _ inter_subset_right (hBm.inter hH), image_id', withDensity_apply _ (hBm.inter hH)]

end MoT.Pf.S24_N14
