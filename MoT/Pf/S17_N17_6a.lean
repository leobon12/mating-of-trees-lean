import MoT.Pf.S17_N17_3
import MoT.Pf.S17_N17_5f

/-!
# The pieces of the stationarity of the quantum curve (N17.6)

* `zoomC z s c`: the space-filling curve seen from its first visit of `z`, magnified by `e^{-s}`, in area time. It has the
  law of the curve, and the curve is its image.
* `quantE γ p`: a Borel version of the curve in quantum time, as a function of the pair (field, curve).
* `clocked_sim`: the parametrization by a measure under a similarity of the plane.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Sfc
open MoT.Pf.S17_N17_5f MoT.Pf.S17_N17_3a
open IGBlueprint.Lib.N32_3Fin (Gd meas_gd cur meas_cur)
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S17_N17_6a

/-! ## The first visit, jointly in the point and the curve -/

def thr (p : ℂ × Contour) : ℝ := if p.2 ∈ Gd then p.2.through p.1 else 0

lemma through_le {c : Contour} (hc : c ∈ Gd) (z : ℂ) (a : ℝ) : c.through z ≤ a ↔ z ∈ c.η '' Iic a := by
  obtain ⟨⟨hη, h1, -⟩, h3⟩ := hc
  have hbd : BddBelow (c.η ⁻¹' {z}) := by
    have hev : ∀ᶠ t in atBot, c.η t ∈ ({z} : Set ℂ)ᶜ :=
      (IGBlueprint.Lib.N32_2Fin.pole_iff.1 h1) isCompact_singleton.compl_mem_cocompact
    obtain ⟨a, ha⟩ := hev.exists_forall_of_atBot
    exact ⟨a, fun t ht => le_of_not_ge fun hta => ha t hta ht⟩
  constructor
  · intro h
    have hmem : c.through z ∈ c.η ⁻¹' {z} := (isClosed_singleton.preimage hη).csInf_mem (h3 z) hbd
    exact ⟨_, h, hmem⟩
  · rintro ⟨t, ht, h0⟩
    exact (csInf_le hbd h0).trans ht

lemma meas_thr : Measurable thr := by
  refine measurable_of_Iic fun a => ?_
  have e : thr ⁻¹' Iic a = {p | p.2 ∈ Gd ∧ p.1 ∈ MoT.Pf.S17_N17_3b.Hs p.2 (Iic a)} ∪
      {p | p.2 ∉ Gd ∧ (0 : ℝ) ≤ a} := by
    ext p
    by_cases hc : p.2 ∈ Gd
    · have h := MoT.Pf.S17_N17_3b.Hs_eq hc.1 isClosed_Iic (MoT.Pf.S17_N17_3b.sub_Iic a)
      simp [thr, hc, h, through_le hc]
    · simp [thr, hc]
  rw [e]
  have h1 : MeasurableSet {p : ℂ × Contour | p.2 ∈ Gd} := measurable_snd meas_gd
  have h2 : MeasurableSet {p : ℂ × Contour | p.1 ∈ MoT.Pf.S17_N17_3b.Hs p.2 (Iic a)} :=
    measurable_swap (MoT.Pf.S17_N17_3b.meas_Hs (Iic a))
  exact (h1.inter h2).union (h1.compl.inter (MeasurableSet.const _))

/-! ## The curve seen from a point -/

def zoomC (z : ℂ) (s : ℝ) (c : Contour) : Contour :=
  ⟨fun v => (Real.exp (-s) : ℂ) * (cur (thr (z, c) + Real.exp (2 * s) * v) c - z)⟩

lemma cont_cur (c : Contour) : Continuous fun t => cur t c := by
  by_cases hc : c ∈ Gd
  · simpa only [cur, ite_eq_left hc] using hc.1.1
  · simpa only [cur, ite_eq_right hc] using continuous_const

lemma cont_zoomC (z : ℂ) (s : ℝ) (c : Contour) : Continuous (zoomC z s c).η :=
  continuous_const.mul (((cont_cur c).comp (continuous_const.add (continuous_const.mul continuous_id))).sub
    continuous_const)

lemma meas_zoomC : Measurable fun p : (ℂ × ℝ) × Contour => zoomC p.1.1 p.1.2 p.2 := by
  refine MoT.Pf.S17_N17_2.meas_contour _ (fun v => ?_) ?_
  · have ht : Measurable fun p : (ℂ × ℝ) × Contour => thr (p.1.1, p.2) + Real.exp (2 * p.1.2) * v :=
      (meas_thr.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).add
        ((Real.measurable_exp.comp ((measurable_snd.comp measurable_fst).const_mul 2)).mul_const v)
    have hc : Measurable fun p : (ℂ × ℝ) × Contour => cur (thr (p.1.1, p.2) + Real.exp (2 * p.1.2) * v) p.2 :=
      meas_cur.comp (ht.prodMk measurable_snd)
    have he : Measurable fun p : (ℂ × ℝ) × Contour => (Real.exp (-p.1.2) : ℂ) :=
      Complex.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_snd.comp measurable_fst).neg)
    exact he.mul (hc.sub (measurable_fst.comp measurable_fst))
  · have e : (fun p : (ℂ × ℝ) × Contour => decide (Continuous (zoomC p.1.1 p.1.2 p.2).η)) = fun _ => true :=
      funext fun p => decide_eq_true (cont_zoomC _ _ _)
    rw [e]
    exact measurable_const

/-- The curve is the image of the zoomed one. -/
lemma eq_zoomC {c : Contour} (hc : c ∈ Gd) (z : ℂ) (s t : ℝ) :
    c.η t = sim s z ((zoomC z s c).η (Real.exp (-(2 * s)) * (t - thr (z, c)))) := by
  have h1 : Real.exp (2 * s) * (Real.exp (-(2 * s)) * (t - thr (z, c))) = t - thr (z, c) := by
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have h2 : (Real.exp s : ℂ) * (Real.exp (-s) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
  show _ = (Real.exp s : ℂ) * ((Real.exp (-s) : ℂ) * (cur _ c - z)) + z
  rw [h1, add_sub_cancel, ← mul_assoc, h2, one_mul, sub_add_cancel]
  exact (ite_eq_left hc).symm

lemma law_zoomC {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (z : ℂ) (s : ℝ) : HasLawOn (curveLaw γ) (zoomC z s) (curveLaw γ) := by
  have hk : flowing (γ ^ 2) := MoT.Sfc.flowing_sq hγ
  have ha : (Real.exp (-s) : ℂ) ≠ 0 := exp_ne _
  have h1 := MoT.Pf.S17_N17_2.curveLaw_mark γ hγ z
  have h2 := MoT.Pf.S17_N17_2.curveLaw_dilate γ hγ _ ha
  have hmd : ∀ᵐ c ∂curveLaw γ, c ∈ MoT.Pf.S17_N17_2.Md := MoT.Pf.S17_N17_2.ae_md hk
  have hmd' : ∀ᵐ c ∂curveLaw γ, reroot c (c.through z) ∈ MoT.Pf.S17_N17_2.Md := by
    refine ae_of_ae_map (p := fun c => c ∈ MoT.Pf.S17_N17_2.Md) h1.1 ?_
    rw [h1.2]
    exact hmd
  have hae : (fun c => clocked volume (dilate (Real.exp (-s) : ℂ) (reroot c (c.through z)))) =ᵐ[curveLaw γ]
      zoomC z s := by
    filter_upwards [hmd, hmd'] with c hc hc'
    have hG : c ∈ Gd := hc.1.1
    have hz : c.η (c.through z) = z := by
      have h := (through_le hG z (c.through z)).1 le_rfl
      obtain ⟨⟨hη, h3, -⟩, h4⟩ := hG
      have hbd : BddBelow (c.η ⁻¹' {z}) := by
        have hev : ∀ᶠ t in atBot, c.η t ∈ ({z} : Set ℂ)ᶜ :=
          (IGBlueprint.Lib.N32_2Fin.pole_iff.1 h3) isCompact_singleton.compl_mem_cocompact
        obtain ⟨a, ha⟩ := hev.exists_forall_of_atBot
        exact ⟨a, fun t ht => le_of_not_ge fun hta => ha t hta ht⟩
      exact (isClosed_singleton.preimage hη).csInf_mem (h4 z) hbd
    rw [MoT.Pf.S17_N17_2.clocked_dilate hc' ha]
    refine congrArg Contour.mk (funext fun v => ?_)
    have hn : (‖(Real.exp (-s) : ℂ)‖ ^ 2)⁻¹ = Real.exp (2 * s) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, sq, ← Real.exp_add, ← Real.exp_neg]
      congr 1; ring
    show (Real.exp (-s) : ℂ) * (c.η (c.through z + (‖(Real.exp (-s) : ℂ)‖ ^ 2)⁻¹ * v) - c.η (c.through z)) = _
    have ht : thr (z, c) = c.through z := ite_eq_left hG
    have hcur : ∀ t, cur t c = c.η t := fun t => ite_eq_left hG
    rw [hn, hz, ht, hcur]
  have hm : AEMeasurable (fun c => clocked volume (dilate (Real.exp (-s) : ℂ) c))
      ((curveLaw γ).map fun c => reroot c (c.through z)) := by rw [h1.2]; exact h2.1
  have hzm : Measurable fun c : Contour => (((z, s), c) : (ℂ × ℝ) × Contour) := measurable_const.prodMk measurable_id
  have hzc : Measurable fun c => zoomC z s c := meas_zoomC.comp hzm
  refine ⟨hzc.aemeasurable, ?_⟩
  rw [← Measure.map_congr hae]
  change (curveLaw γ).map ((fun c => clocked volume (dilate (Real.exp (-s) : ℂ) c)) ∘
    fun c => reroot c (c.through z)) = _
  rw [← AEMeasurable.map_map_of_aemeasurable hm h1.1, h1.2, h2.2]

/-! ## A Borel version of the curve in quantum time -/

lemma inf_rat (u : ℝ) : (⨅ q : ℚ, if u ≤ q then ((q : ℝ) : EReal) else ⊤) = (u : EReal) := by
  refine le_antisymm ?_ (le_iInf fun q => ?_)
  · refine EReal.le_of_forall_lt_iff_le.1 fun w hw => ?_
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (EReal.coe_lt_coe_iff.1 hw)
    refine (iInf_le _ q).trans ?_
    rw [ite_eq_left hq1.le]
    exact_mod_cast hq2.le
  · split_ifs with h
    · exact_mod_cast h
    · exact le_top

lemma sub_Icc (a b : ℚ) : Icc (a : ℝ) b ⊆ closure (Icc (a : ℝ) b ∩ range ((↑) : ℚ → ℝ)) := by
  intro x hx
  rcases (hx.1.trans hx.2).eq_or_lt with h | h
  · have e : x = a := le_antisymm (h ▸ hx.2) hx.1
    exact subset_closure ⟨hx, a, e.symm⟩
  · have h1 := Rat.denseRange_cast.open_subset_closure_inter (isOpen_Ioo (a := (a : ℝ)) (b := b))
    have h2 : Ioo (a : ℝ) b ⊆ closure (Icc (a : ℝ) b ∩ range ((↑) : ℚ → ℝ)) :=
      h1.trans (closure_mono (inter_subset_inter_left _ Ioo_subset_Icc_self))
    have h3 := closure_minimal h2 isClosed_closure
    rw [closure_Ioo h.ne] at h3
    exact h3 hx

/-- The clock read from the rational times. -/
def ck (γ : ℝ) (p : PlaneField × Contour) (q : ℚ) : ℝ :=
  if 0 ≤ q then (planeArea γ p.1 (MoT.Pf.S17_N17_3b.Hs p.2 (Icc ((0 : ℚ) : ℝ) q))).toReal
  else -(planeArea γ p.1 (MoT.Pf.S17_N17_3b.Hs p.2 (Icc (q : ℝ) ((0 : ℚ) : ℝ)))).toReal

lemma meas_ck {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (q : ℚ) : Measurable fun p => ck γ p q := by
  obtain ⟨κ, hκ, he⟩ := MoT.Pf.S17_N17_3b.sfinite (MoT.Pf.S17_N17_3c.inputs hγ).meas
  have h : ∀ I : Set ℝ, Measurable fun p : PlaneField × Contour =>
      planeArea γ p.1 (MoT.Pf.S17_N17_3b.Hs p.2 I) := fun I => by
    have hs : MeasurableSet {x : (PlaneField × Contour) × ℂ | x.2 ∈ MoT.Pf.S17_N17_3b.Hs x.1.2 I} :=
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd) (MoT.Pf.S17_N17_3b.meas_Hs I)
    have := hκ
    have hA : ∀ h, planeArea γ h = κ h := fun h => (he h).symm
    have e : (fun p : PlaneField × Contour => planeArea γ p.1 (MoT.Pf.S17_N17_3b.Hs p.2 I)) =
        fun p => (κ.comap (Prod.fst : PlaneField × Contour → PlaneField)
          (measurable_fst : Measurable (Prod.fst : PlaneField × Contour → PlaneField))) p
          (Prod.mk p ⁻¹' {x : (PlaneField × Contour) × ℂ | x.2 ∈ MoT.Pf.S17_N17_3b.Hs x.1.2 I}) :=
      funext fun p => by rw [Kernel.comap_apply, hA]; rfl
    rw [e]
    exact Kernel.measurable_kernel_prodMk_left hs
  unfold ck
  split_ifs
  · exact (h _).ennreal_toReal
  · exact (h _).ennreal_toReal.neg

/-- The inverse of the clock. -/
def tau (γ : ℝ) (p : PlaneField × Contour) (v : ℝ) : ℝ :=
  (⨅ q : ℚ, if v ≤ ck γ p q then ((q : ℝ) : EReal) else ⊤).toReal

lemma meas_tau {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (v : ℝ) : Measurable fun p => tau γ p v :=
  measurable_ereal_toReal.comp (Measurable.iInf fun q =>
    Measurable.ite (measurableSet_le measurable_const (meas_ck hγ q)) measurable_const measurable_const)

/-- What is used of a pair (field, curve). -/
def GoodC (γ : ℝ) (p : PlaneField × Contour) : Prop :=
  GoodArea p.2 (planeArea γ p.1) ∧ p.2.atArea ∧ p.2.centered ∧ ContourFacts p.2 ∧ p.2.atMark 0

/-- The law of the pair. -/
def pairLaw (γ : ℝ) : Measure (PlaneField × Contour) := (coneField γ (4 - γ ^ 2)).prod (curveLaw γ)

def VS (γ : ℝ) : Set (PlaneField × Contour) := (toMeasurable (pairLaw γ) {p | ¬GoodC γ p})ᶜ

lemma meas_VS (γ : ℝ) : MeasurableSet (VS γ) := (measurableSet_toMeasurable _ _).compl

lemma good_of_VS {γ : ℝ} {p : PlaneField × Contour} (hp : p ∈ VS γ) : GoodC γ p := by
  by_contra h
  exact hp (subset_toMeasurable _ _ h)

def quantE (γ : ℝ) (p : PlaneField × Contour) : Contour :=
  ⟨fun v => if p ∈ VS γ then cur (tau γ p v) p.2 else 0⟩

lemma quantE_eq {γ : ℝ} {p : PlaneField × Contour} (hp : p ∈ VS γ) :
    quantE γ p = clocked (planeArea γ p.1) p.2 := by
  obtain ⟨hμ, hc, -, hf, -⟩ := good_of_VS hp
  have hG : p.2 ∈ Gd := ⟨hc.1, hc.2.1⟩
  have hmono := clock_strictMono hμ hc hf
  have hsurj := clock_surj hμ hc hf
  have hck : ∀ q : ℚ, ck γ p q = clock (planeArea γ p.1) p.2 q := fun q => by
    have h : ∀ a b : ℚ, MoT.Pf.S17_N17_3b.Hs p.2 (Icc (a : ℝ) b) = p.2.interval a b := fun a b =>
      MoT.Pf.S17_N17_3b.Hs_eq hc.1 isClosed_Icc (sub_Icc a b)
    unfold ck clock
    rw [h, h, Rat.cast_zero]
    by_cases hq : 0 ≤ q
    · rw [ite_eq_left hq, ite_eq_left (show (0 : ℝ) ≤ q by exact_mod_cast hq)]
    · rw [ite_eq_right hq, ite_eq_right (show ¬(0 : ℝ) ≤ q by exact_mod_cast hq)]
  refine congrArg Contour.mk (funext fun v => ?_)
  set u := Function.invFun (clock (planeArea γ p.1) p.2) v with hu
  have huv : clock (planeArea γ p.1) p.2 u = v := Function.invFun_eq (hsurj v)
  have htau : tau γ p v = u := by
    have e : ∀ q : ℚ, v ≤ ck γ p q ↔ u ≤ q := fun q => by
      rw [hck, ← huv, hmono.le_iff_le]
    unfold tau
    simp only [e]
    rw [inf_rat, EReal.toReal_coe]
  show (if p ∈ VS γ then cur (tau γ p v) p.2 else 0) = p.2.η u
  rw [ite_eq_left hp, htau]
  exact ite_eq_left hG

lemma quantE_main {γ : ℝ} {p : PlaneField × Contour} (hp : p ∈ VS γ) :
    let η := quantE γ p
    η.proper ∧ Function.Surjective η.η ∧ η.atMark 0 ∧ η.η 0 = 0 ∧ planeArea γ p.1 = volume.map η.η := by
  intro η
  obtain ⟨hμ, hc, hc0, hf, h0⟩ := good_of_VS hp
  have H := clock_main hc hf h0 hc0 hμ
  have e : η = clocked (planeArea γ p.1) p.2 := quantE_eq hp
  rw [e]
  exact ⟨H.2.1, H.2.2.1, H.2.2.2.1, H.2.2.2.2.1, H.2.2.2.2.2.2.1⟩

lemma cont_quantE (γ : ℝ) (p : PlaneField × Contour) : Continuous (quantE γ p).η := by
  by_cases hp : p ∈ VS γ
  · exact (quantE_main hp).1.1
  · have e : (quantE γ p).η = fun _ => 0 := funext fun v => ite_eq_right hp
    rw [e]
    exact continuous_const

lemma meas_quantE {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : Measurable (quantE γ) := by
  refine MoT.Pf.S17_N17_2.meas_contour _ (fun v => ?_) ?_
  · exact Measurable.ite (meas_VS γ) (meas_cur.comp ((meas_tau hγ v).prodMk measurable_snd)) measurable_const
  · have e : (fun p => decide (Continuous (quantE γ p).η)) = fun _ => true :=
      funext fun p => decide_eq_true (cont_quantE _ _)
    rw [e]
    exact measurable_const

/-! ## The pair of a coupled field and curve -/

variable {Ω : Type} [MeasurableSpace Ω] {γ : ℝ} {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour}

lemma probs (hC : Coupled γ P h ξ) :
    IsProbabilityMeasure (coneField γ (4 - γ ^ 2)) ∧ IsProbabilityMeasure (curveLaw γ) := by
  have := hC.prob
  exact ⟨hC.field.2 ▸ (Measure.isProbabilityMeasure_map_iff (μ := P) hC.field.1).2 inferInstance,
    hC.curve.2 ▸ (Measure.isProbabilityMeasure_map_iff (μ := P) hC.curve.1).2 inferInstance⟩

lemma law_pair (hC : Coupled γ P h ξ) : HasLawOn P (fun x => (h x, ξ x)) (pairLaw γ) := by
  have := hC.prob
  refine ⟨hC.field.1.prodMk hC.curve.1, ?_⟩
  rw [(indepFun_iff_map_prod_eq_prod_map_map hC.field.1 hC.curve.1).1 hC.indep, hC.field.2, hC.curve.2]
  rfl

lemma canon (hC : Coupled γ P h ξ) : Coupled γ (pairLaw γ) Prod.fst Prod.snd := by
  obtain ⟨h1, h2⟩ := probs hC
  have e1 : (pairLaw γ).map Prod.fst = coneField γ (4 - γ ^ 2) := by
    unfold pairLaw; rw [Measure.map_fst_prod, measure_univ, one_smul]
  have e2 : (pairLaw γ).map Prod.snd = curveLaw γ := by
    unfold pairLaw; rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hp : IsProbabilityMeasure (pairLaw γ) := by unfold pairLaw; infer_instance
  refine ⟨hp, ⟨measurable_fst.aemeasurable, e1⟩, ⟨measurable_snd.aemeasurable, e2⟩, ?_⟩
  refine (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable measurable_snd.aemeasurable).2 ?_
  rw [e1, e2]
  exact Measure.map_id

lemma ae_VS (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) : ∀ᵐ p ∂pairLaw γ, p ∈ VS γ := by
  have hg : ∀ᵐ p ∂pairLaw γ, GoodC γ p := MoT.Pf.S17_N17_3.ae_coupled hγ (canon hC)
  rw [ae_iff] at hg ⊢
  have e : {a | a ∉ VS γ} = toMeasurable (pairLaw γ) {p | ¬GoodC γ p} := by
    ext p; simp [VS]
  rw [e, measure_toMeasurable]
  exact hg

/-! ## The parametrization by a measure under a similarity -/

lemma clocked_sim {c c' : Contour} {μ : Measure ℂ} (hμ : GoodArea c μ) (hc : c.atArea) (hf : ContourFacts c)
    (r : ℝ) (b : ℂ) (ρ : ℝ ≃o ℝ) (hc' : ∀ t, c'.η t = sim r b (c.η (ρ t))) :
    clocked (μ.map (sim r b)) c' = ⟨fun v => sim r b ((clocked μ c).η (v + clock μ c (ρ 0)))⟩ := by
  set e : ℂ ≃ᵐ ℂ := ((Homeomorph.mulLeft₀ (Real.exp r : ℂ) (exp_ne r)).trans
    (Homeomorph.addRight b)).toMeasurableEquiv with he
  have hes : (e : ℂ → ℂ) = sim r b := rfl
  have himg : ∀ A : Set ℂ, μ.map (sim r b) (sim r b '' A) = μ A := fun A => by
    rw [← hes, e.map_apply, preimage_image_eq _ e.injective]
  have hint : ∀ s t, c'.interval s t = sim r b '' c.interval (ρ s) (ρ t) := fun s t => by
    have h1 : c'.η = sim r b ∘ c.η ∘ ρ := funext hc'
    unfold Contour.interval
    rw [h1, image_comp, image_comp, ρ.image_Icc]
  have hsub : ∀ t, clock (μ.map (sim r b)) c' t = clock μ c (ρ t) - clock μ c (ρ 0) := fun t => by
    rw [clock]
    split_ifs with ht
    · rw [hint, himg, clock_sub hμ hc (ρ.monotone ht)]
    · rw [hint, himg, ← clock_sub hμ hc (ρ.monotone (le_of_not_ge ht))]
      ring
  have hmono := clock_strictMono hμ hc hf
  have hinj : Function.Injective (clock (μ.map (sim r b)) c') := fun s t h => by
    rw [hsub, hsub] at h
    exact ρ.injective (hmono.injective (by linarith))
  refine congrArg Contour.mk (funext fun v => ?_)
  set u := Function.invFun (clock μ c) (v + clock μ c (ρ 0)) with hu
  have huv : clock μ c u = v + clock μ c (ρ 0) := Function.invFun_eq (clock_surj hμ hc hf _)
  have h1 : clock (μ.map (sim r b)) c' (ρ.symm u) = v := by
    rw [hsub, ρ.apply_symm_apply, huv]; ring
  have h2 : Function.invFun (clock (μ.map (sim r b)) c') v = ρ.symm u := by
    conv_lhs => rw [← h1]
    exact Function.leftInverse_invFun hinj _
  show c'.η (Function.invFun (clock (μ.map (sim r b)) c') v) = sim r b (c.η u)
  rw [h2, hc', ρ.apply_symm_apply]

end MoT.Pf.S17_N17_6a
