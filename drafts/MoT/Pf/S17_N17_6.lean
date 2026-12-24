import MoT.SfcSides
import MoT.Pf.S17_N4
import MoT.Pf.S17_N17_5
import MoT.Pf.S17_N17_6a
import MoT.Pf.S17_N17_6b

/-!
# N17.6: stationarity of the field and the curve in quantum time

The pair (field, curve in quantum time) is preserved by re-rooting at the curve at time `u`, followed by the dilation which
puts the field back into its normalized coordinates. Proof: the rooting identity (N17.4) and the Lebesgue start (N17.5)
give the law of the pair seen from a point of the plane; seen from the order of the curve, the points form a line in time,
and Lebesgue measure on this line is invariant under translation.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Sfc MoT.Anc
open MoT.Pf.S17_N17_5f MoT.Pf.S17_N17_6a MoT.Pf.S17_N17_6b
open IGBlueprint.Lib.N32_3Fin (Gd meas_gd cur meas_cur)
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S17_N17_6

attribute [local irreducible] act T quantE

/-! ## The Lebesgue start in the words of this proof -/

abbrev leb (γ : ℝ) : Measure PlaneField := MoT.Pf.S17_N17_5.lebesgueStart γ

abbrev gauss : Measure PlaneField := gaussField ⊤ (S03F1.pinKer S03F1.kerC S03F1.circ)

lemma prob_gauss : IsProbabilityMeasure gauss := MoT.Pf.S17_N4.isGauss_K.1

lemma sfinite_modelC (γ : ℝ) : SFinite (modelC γ) := by
  have := prob_gauss
  unfold modelC
  infer_instance

def IsGood (γ : ℝ) (k : PlaneField) : Prop := ∃ f : C(ℝ, ℝ), Good γ k f

lemma start_facts {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    (∀ᵐ k ∂leb γ, IsGood γ k) ∧
      (leb γ).map (fun k => (T γ k, act γ (T γ k) 0 k)) =
        (ENNReal.ofReal (Q γ - γ) • (volume : Measure ℝ)).prod (coneField γ (4 - γ ^ 2)) := by
  obtain ⟨h1, h2⟩ := MoT.Pf.S17_N17_5.n17_5 γ hγ
  have hg : ∀ᵐ k ∂leb γ, Good γ k (MoT.Pf.S17_N17_5.radialPart γ k) := by
    filter_upwards [h1] with k hk
    exact ⟨fun φ hφ _ => hk.1 φ hφ, hk.2⟩
  refine ⟨hg.mono fun k hk => ⟨_, hk⟩, ?_⟩
  rw [← h2]
  refine Measure.map_congr ?_
  filter_upwards [hg] with k hk
  have e : T γ k = MoT.Pf.S17_N17_5.frameTime γ k := T_eq hk
  refine Prod.ext e ?_
  show act γ (T γ k) 0 k = MoT.Pf.S17_N17_5.frameField γ k
  unfold MoT.Pf.S17_N17_5.frameField
  rw [← e]
  show act γ (T γ k) 0 k = chg γ ⊤ (fun z => (Real.exp (T γ k) : ℂ) * z) k
  unfold act
  refine congrArg (fun f => chg γ ⊤ f k) (funext fun z => ?_)
  rw [sim, add_zero]

def MS (γ : ℝ) : Set PlaneField := (toMeasurable (leb γ) {k | ¬IsGood γ k})ᶜ

lemma meas_MS (γ : ℝ) : MeasurableSet (MS γ) := (measurableSet_toMeasurable _ _).compl

lemma good_of_MS {γ : ℝ} {k : PlaneField} (hk : k ∈ MS γ) : IsGood γ k := by
  by_contra h
  exact hk (subset_toMeasurable _ _ h)

lemma ae_MS {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : ∀ᵐ k ∂leb γ, k ∈ MS γ := by
  have h := (start_facts hγ).1
  rw [ae_iff] at h ⊢
  have e : {a | a ∉ MS γ} = toMeasurable (leb γ) {k | ¬IsGood γ k} := by
    ext k; simp [MS]
  rw [e, measure_toMeasurable]
  exact h

lemma d_pos {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : 0 < Q γ - γ := by
  have h0 := hγ.1
  have e : Q γ - γ = (2 - γ) * (2 + γ) / (2 * γ) := by
    unfold Q QuantumZipper.Qc
    field_simp
    ring
  rw [e]
  have h1 : (0 : ℝ) < 2 - γ := by linarith [hγ.2]
  exact div_pos (mul_pos h1 (by linarith)) (by linarith)

/-! ## The bad points -/

def Bad (γ : ℝ) : Set (ℂ × ℝ × PlaneField × Contour) :=
  {w | w.2.2 ∉ VS γ ∨ act γ (-w.2.1) 0 w.2.2.1 ∉ MS γ ∨ T γ (act γ (-w.2.1) 0 w.2.2.1) ≠ w.2.1}

lemma meas_actn (γ : ℝ) {α : Type*} [MeasurableSpace α] {r : α → ℝ} {b : α → ℂ} {k : α → PlaneField}
    (hr : Measurable r) (hb : Measurable b) (hk : Measurable k) : Measurable fun a => act γ (r a) (b a) (k a) := by
  have h : Measurable fun a => (((r a, b a), k a) : (ℝ × ℂ) × PlaneField) := (hr.prodMk hb).prodMk hk
  exact Measurable.comp (g := fun p : (ℝ × ℂ) × PlaneField => act γ p.1.1 p.1.2 p.2) (measurable_act γ) h

lemma meas_Bad (γ : ℝ) : MeasurableSet (Bad γ) := by
  have h1 : Measurable fun w : ℂ × ℝ × PlaneField × Contour => act γ (-w.2.1) 0 w.2.2.1 :=
    meas_actn γ (measurable_fst.comp measurable_snd).neg measurable_const
      (measurable_fst.comp (measurable_snd.comp measurable_snd))
  refine (((measurable_snd.comp measurable_snd) (meas_VS γ)).compl.union ((h1 (meas_MS γ)).compl.union ?_))
  exact (measurableSet_eq_fun ((measurable_T γ).comp h1) (measurable_fst.comp measurable_snd)).compl

/-! ## The master formula -/

def Sg (γ : ℝ) (g : PlaneField) (z : ℂ) : ℝ := T γ (act γ 0 z g)

def Xg (γ : ℝ) (g : PlaneField) (z : ℂ) : PlaneField := act γ (Sg γ g z) z g

def args (γ : ℝ) (g : PlaneField) (z : ℂ) (ξ0 : Contour) : ℂ × ℝ × PlaneField × Contour :=
  (z, Sg γ g z, Xg γ g z, zoomC z (Sg γ g z) ξ0)

lemma meas_args (γ : ℝ) : Measurable fun q : (PlaneField × ℂ) × Contour => args γ q.1.1 q.1.2 q.2 := by
  have hz : Measurable fun q : (PlaneField × ℂ) × Contour => q.1.2 := measurable_snd.comp measurable_fst
  have hg : Measurable fun q : (PlaneField × ℂ) × Contour => q.1.1 := measurable_fst.comp measurable_fst
  have hS : Measurable fun q : (PlaneField × ℂ) × Contour => Sg γ q.1.1 q.1.2 :=
    (measurable_T γ).comp (meas_actn γ measurable_const hz hg)
  exact hz.prodMk (hS.prodMk ((meas_actn γ hS hz hg).prodMk
    (meas_zoomC.comp ((hz.prodMk hS).prodMk measurable_snd))))

def Fk (γ : ℝ) (k : ℂ × ℝ × PlaneField × Contour → ℝ≥0∞) (q : PlaneField × ℂ) : ℝ≥0∞ :=
  ∫⁻ ξ0, k (args γ q.1 q.2 ξ0) ∂curveLaw γ

lemma meas_Fk {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {k : ℂ × ℝ × PlaneField × Contour → ℝ≥0∞} (hk : Measurable k) :
    Measurable (Fk γ k) := by
  have := MoT.Pf.S17_N17_3b.curve_prob hγ
  exact (hk.comp (meas_args γ)).lintegral_prod_right'

/-- The point-rooted pinned field with level `c`. -/
def gc (γ c : ℝ) (G : PlaneField) : PlaneField := G + regular ⊤ (fun w => c - γ * Real.log (max ‖w‖ 1))

def Lk (γ : ℝ) (k : ℂ × ℝ × PlaneField × Contour → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ c : ℝ, ENNReal.ofReal (Real.exp (-γ * c)) *
    ∫⁻ G, ∫⁻ z, Fk γ k (gc γ c G, z) ∂qArea γ (gc γ c G) ∂gauss

def Rk (γ : ℝ) (k : ℂ × ℝ × PlaneField × Contour → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ z : ℂ, ∫⁻ s : ℝ, ∫⁻ p, k (z, s, p.1, p.2) ∂pairLaw γ

lemma master {γ : ℝ} (hγ : γ ∈ Ioo 0 2) [IsProbabilityMeasure (coneField γ (4 - γ ^ 2))]
    {k : ℂ × ℝ × PlaneField × Contour → ℝ≥0∞} (hk : Measurable k) :
    Lk γ k = ENNReal.ofReal (Q γ - γ) * Rk γ k := by
  have := MoT.Pf.S17_N17_3b.curve_prob hγ
  have := sfinite_modelC γ
  have h4 := MoT.S17.n17_4 γ hγ (Fk γ k) (meas_Fk hγ hk)
  refine h4.trans ?_
  unfold Rk
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun z => ?_
  set G : ℝ × PlaneField → ℝ≥0∞ := fun q => ∫⁻ ξ0, k (z, q.1, q.2, zoomC z q.1 ξ0) ∂curveLaw γ with hG
  have hGm : Measurable G := by
    have h : Measurable fun w : (ℝ × PlaneField) × Contour => k (z, w.1.1, w.1.2, zoomC z w.1.1 w.2) :=
      hk.comp (measurable_const.prodMk ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk (meas_zoomC.comp
          ((measurable_const.prodMk (measurable_fst.comp measurable_fst)).prodMk measurable_snd)))))
    exact h.lintegral_prod_right'
  have hchg : ∀ h : PlaneField, chg γ ⊤ (fun w => w - z) h = act γ 0 (-z) h := fun h => by
    unfold act
    refine congrArg (fun f => chg γ ⊤ f h) (funext fun w => ?_)
    simp [sim, sub_eq_add_neg]
  have hF : ∀ h : PlaneField, Fk γ k (act γ 0 (-z) h, z) = G (T γ h, act γ (T γ h) 0 h) := fun h => by
    have e1 : act γ 0 z (act γ 0 (-z) h) = h := by
      rw [act_act]; simp [act_zero]
    have e2 : ∀ s : ℝ, act γ s z (act γ 0 (-z) h) = act γ s 0 h := fun s => by
      rw [act_act]; simp
    refine lintegral_congr fun ξ0 => ?_
    have hS : Sg γ (act γ 0 (-z) h) z = T γ h := by unfold Sg; rw [e1]
    show k (z, Sg γ (act γ 0 (-z) h) z, act γ (Sg γ (act γ 0 (-z) h) z) z (act γ 0 (-z) h),
      zoomC z (Sg γ (act γ 0 (-z) h) z) ξ0) = _
    rw [hS, e2]
  have hFm : Measurable fun h : PlaneField => Fk γ k (act γ 0 (-z) h, z) :=
    (meas_Fk hγ hk).comp ((meas_actn γ measurable_const measurable_const measurable_id).prodMk measurable_const)
  have hsh : Measurable fun p : ℝ × PlaneField => shift p.2 p.1 :=
    MoT.Pf.S17_N4.measurable_shift.comp measurable_swap
  calc ∫⁻ c : ℝ, ∫⁻ h, Fk γ k (chg γ ⊤ (fun w => w - z) (shift h c), z) ∂modelC γ
      = ∫⁻ p, Fk γ k (act γ 0 (-z) (shift p.2 p.1), z) ∂(volume : Measure ℝ).prod (modelC γ) := by
        simp only [hchg]
        exact (lintegral_prod _ (hFm.comp hsh).aemeasurable).symm
    _ = ∫⁻ h, Fk γ k (act γ 0 (-z) h, z) ∂leb γ := (lintegral_map hFm hsh).symm
    _ = ∫⁻ h, G (T γ h, act γ (T γ h) 0 h) ∂leb γ := lintegral_congr hF
    _ = ∫⁻ q, G q ∂(leb γ).map (fun h => (T γ h, act γ (T γ h) 0 h)) :=
        (lintegral_map hGm ((measurable_T γ).prodMk
          (meas_actn γ (measurable_T γ) measurable_const measurable_id))).symm
    _ = ENNReal.ofReal (Q γ - γ) * ∫⁻ q, G q ∂(volume : Measure ℝ).prod (coneField γ (4 - γ ^ 2)) := by
        rw [(start_facts hγ).2, Measure.prod_smul_left, lintegral_smul_measure, smul_eq_mul]
    _ = ENNReal.ofReal (Q γ - γ) * ∫⁻ s : ℝ, ∫⁻ p, k (z, s, p.1, p.2) ∂pairLaw γ := by
        rw [lintegral_prod _ hGm.aemeasurable]
        congr 1
        refine lintegral_congr fun s => ?_
        have hkm : Measurable fun p : PlaneField × Contour => k (z, s, p.1, p.2) :=
          hk.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
        unfold pairLaw
        rw [lintegral_prod _ hkm.aemeasurable]
        refine lintegral_congr fun X => ?_
        have hY : Measurable fun Y : Contour => k (z, s, X, Y) := hkm.comp (measurable_const.prodMk measurable_id)
        have hlaw := law_zoomC hγ z s
        show ∫⁻ ξ0, k (z, s, X, zoomC z s ξ0) ∂curveLaw γ = ∫⁻ Y, k (z, s, X, Y) ∂curveLaw γ
        conv_rhs => rw [← hlaw.2]
        exact (lintegral_map' hY.aemeasurable hlaw.1).symm

/-! ## Null sets of bad points -/

lemma Rk_bad {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField}
    {ξ : Ω → Contour} (hC : Coupled γ P h ξ) : Rk γ ((Bad γ).indicator 1) = 0 := by
  obtain ⟨hcone, hcur⟩ := probs hC
  have hd : ENNReal.ofReal (Q γ - γ) ≠ 0 := (ENNReal.ofReal_pos.2 (d_pos hγ)).ne'
  set Qs : Set (ℝ × PlaneField) := {q | act γ (-q.1) 0 q.2 ∈ MS γ ∧ T γ (act γ (-q.1) 0 q.2) = q.1} with hQs
  have hact : Measurable fun q : ℝ × PlaneField => act γ (-q.1) 0 q.2 :=
    meas_actn γ measurable_fst.neg measurable_const measurable_snd
  have hQm : MeasurableSet Qs :=
    (hact (meas_MS γ)).inter (measurableSet_eq_fun ((measurable_T γ).comp hact) measurable_fst)
  have hm : Measurable fun k : PlaneField => (T γ k, act γ (T γ k) 0 k) :=
    (measurable_T γ).prodMk (meas_actn γ (measurable_T γ) measurable_const measurable_id)
  have h1 : ∀ᵐ q ∂(leb γ).map (fun k => (T γ k, act γ (T γ k) 0 k)), q ∈ Qs := by
    refine (ae_map_iff hm.aemeasurable hQm).2 ?_
    filter_upwards [ae_MS hγ] with k hk
    have e : act γ (-T γ k) 0 (act γ (T γ k) 0 k) = k := by
      rw [act_act]; simp [act_zero]
    show act γ (-T γ k) 0 (act γ (T γ k) 0 k) ∈ MS γ ∧ T γ (act γ (-T γ k) 0 (act γ (T γ k) 0 k)) = T γ k
    rw [e]
    exact ⟨hk, rfl⟩
  rw [(start_facts hγ).2, Measure.prod_smul_left, Measure.ae_ennreal_smul_measure_iff hd] at h1
  have h2 := Measure.ae_ae_of_ae_prod h1
  have h3 : ∀ᵐ s : ℝ, ∀ᵐ p ∂pairLaw γ, (s, p.1) ∈ Qs := by
    filter_upwards [h2] with s hs
    exact (Measure.quasiMeasurePreserving_fst (ν := curveLaw γ)).ae hs
  unfold Rk
  have h0 : ∀ z : ℂ, (∫⁻ s : ℝ, ∫⁻ p, (Bad γ).indicator 1 (z, s, p.1, p.2) ∂pairLaw γ) = 0 := fun z => by
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [h3] with s hs
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [hs, ae_VS hγ hC] with p hp hv
    refine indicator_of_notMem (fun hb => ?_) _
    rcases hb with hb | hb | hb
    · exact hb hv
    · exact hb hp.1
    · exact hb hp.2
  simp only [h0, lintegral_zero]

/-! ## The area of the rooted field -/

/-- What is used of the pinned field with a level. -/
structure AreaOK (γ : ℝ) (g : PlaneField) : Prop where
  noAtom : ∀ z, qArea γ g {z} = 0
  area : ∀ (r : ℝ) (b : ℂ), (planeArea γ (act γ r b g)).map (sim r b) = qArea γ g

lemma area_ok {γ : ℝ} {G : PlaneField} (hG : AreaRule γ ⊤ G) (c : ℝ) : AreaOK γ (gc γ c G) := by
  set u : ℂ → ℝ := fun w => c - γ * Real.log (max ‖w‖ 1) with hu
  have huc : Continuous u := by
    have h : Continuous fun w : ℂ => Real.log (max ‖w‖ 1) :=
      (continuous_norm.max continuous_const).log fun w => (lt_max_of_lt_right one_pos).ne'
    exact continuous_const.sub (h.const_mul γ)
  have hg : gc γ c G = G + regular ⊤ u := rfl
  have hna : ∀ z, qArea γ (gc γ c G) {z} = 0 := fun z => by
    have hid : Conf (id : ℂ → ℂ) ⊤ ⊤ := ⟨differentiableOn_id, injOn_id _, mapsTo_id _⟩
    have h := (hG u huc.continuousOn ⊤ id hid).2.1.1 z
    rwa [chg_id] at h
  refine ⟨hna, fun r b => ?_⟩
  have hsub : (deletedPlane : Window) ≤ ⊤ := le_top
  have hconf : Conf (sim r b) deletedPlane ⊤ :=
    { diff := (conf_sim r b).diff.mono (subset_univ _), inj := (conf_sim r b).inj.mono (subset_univ _),
      maps := fun _ _ => trivial }
  have hid : Conf (id : ℂ → ℂ) deletedPlane ⊤ := ⟨differentiableOn_id, injOn_id _, fun _ _ => trivial⟩
  have hres : restrictField deletedPlane (act γ r b (gc γ c G)) = chg γ deletedPlane (sim r b) (gc γ c G) := by
    have e1 : ∀ k : PlaneField, chg γ deletedPlane id k = restrictField deletedPlane k := fun k => by
      have e : corr γ id = fun _ => 0 := by
        funext z; simp [corr]
      rw [chg, e]
      exact IGBlueprint.Lib.N21_2.pullAdd_id_restrict hsub k
    rw [← e1]
    unfold act
    rw [chg_comp γ (conf_sim r b) hid, Function.comp_id]
  have himg : ∀ B ⊆ points deletedPlane, MeasurableSet B →
      planeArea γ (act γ r b (gc γ c G)) B = qArea γ (gc γ c G) (sim r b '' B) := fun B hB hBm => by
    unfold planeArea
    rw [hres, hg, (hG u huc.continuousOn deletedPlane (sim r b) hconf).2.2 B hB hBm,
      MoT.Pf.S17_N4.qArea_add hG huc]
    refine (withDensity_apply _ ?_).symm
    exact ((Homeomorph.mulLeft₀ (Real.exp r : ℂ) (exp_ne r)).trans
      (Homeomorph.addRight b)).toMeasurableEquiv.measurableSet_image.2 hBm
  refine Measure.ext fun A hA => ?_
  have hsm : Measurable (sim r b) := by unfold sim; fun_prop
  rw [Measure.map_apply hsm hA]
  set D : Set ℂ := points deletedPlane with hD
  have hDm : MeasurableSet D := (deletedPlane : Window).isOpen.measurableSet
  have h0 : planeArea γ (act γ r b (gc γ c G)) Dᶜ = 0 := MoT.Pf.S17_N17_3b.qArea_compl γ _
  have h1 : planeArea γ (act γ r b (gc γ c G)) (sim r b ⁻¹' A) =
      planeArea γ (act γ r b (gc γ c G)) (sim r b ⁻¹' A ∩ D) := by
    refine le_antisymm ?_ (measure_mono inter_subset_left)
    calc planeArea γ (act γ r b (gc γ c G)) (sim r b ⁻¹' A)
        ≤ planeArea γ (act γ r b (gc γ c G)) (sim r b ⁻¹' A ∩ D ∪ Dᶜ) := by
          refine measure_mono fun x hx => ?_
          by_cases h : x ∈ D
          · exact Or.inl ⟨hx, h⟩
          · exact Or.inr h
      _ ≤ _ := (measure_union_le _ _).trans (by rw [h0, add_zero])
  rw [h1, himg _ inter_subset_right ((hsm hA).inter hDm)]
  have himage : sim r b '' (sim r b ⁻¹' A ∩ D) = A \ {b} := by
    have hDe : D = {0}ᶜ := isClosed_singleton.isOpen_compl.interior_eq
    ext y
    constructor
    · rintro ⟨x, ⟨hx, hxD⟩, rfl⟩
      rw [hDe] at hxD
      refine ⟨hx, fun h => hxD ?_⟩
      have h' : (Real.exp r : ℂ) * x + b = b := h
      rw [add_eq_right, mul_eq_zero] at h'
      exact h'.resolve_left (exp_ne r)
    · rintro ⟨hy, hyb⟩
      refine ⟨sim (-r) (-((Real.exp (-r) : ℂ) * b)) y, ⟨?_, ?_⟩, sim_inv r b y⟩
      · show sim r b _ ∈ A
        rw [sim_inv]; exact hy
      · rw [hDe]
        intro h
        have h2 := congrArg (sim r b) h
        rw [sim_inv] at h2
        exact hyb (by rw [h2]; simp [sim])
  rw [himage]
  exact measure_sdiff_null (hna b)

/-! ## One rooted field and one curve -/

/-- The field and the curve in quantum time. -/
def qp (γ : ℝ) (p : PlaneField × Contour) : PlaneField × Contour := (p.1, quantE γ p)

lemma meas_qp {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : Measurable (qp γ) := measurable_fst.prodMk (meas_quantE hγ)

def sig (γ u : ℝ) (p : PlaneField × Contour) : ℝ := T γ (act γ 0 (p.2.η u) p.1)

/-- Re-rooting at time `u`. -/
def Phi (γ u : ℝ) (p : PlaneField × Contour) : PlaneField × Contour :=
  (act γ (sig γ u p) (p.2.η u) p.1, dilate (Real.exp (-sig γ u p) : ℂ) (reroot p.2 u))

lemma meas_sig (γ u : ℝ) : Measurable (sig γ u) :=
  (measurable_T γ).comp (meas_actn γ measurable_const
    ((IGBlueprint.Lib.N32_2Fin.meas_eval u).comp measurable_snd) measurable_fst)

lemma meas_Phi (γ u : ℝ) : Measurable (Phi γ u) := by
  have hev : ∀ t : ℝ, Measurable fun p : PlaneField × Contour => p.2.η t := fun t =>
    (IGBlueprint.Lib.N32_2Fin.meas_eval t).comp measurable_snd
  refine (meas_actn γ (meas_sig γ u) (hev u) measurable_fst).prodMk ?_
  have he : Measurable fun p : PlaneField × Contour => (Real.exp (-sig γ u p) : ℂ) :=
    Complex.measurable_ofReal.comp (Real.measurable_exp.comp (meas_sig γ u).neg)
  refine MoT.Pf.S17_N17_2.meas_contour _ (fun s => he.mul ((hev (u + s)).sub (hev u))) ?_
  have e : ∀ p : PlaneField × Contour,
      Continuous (dilate (Real.exp (-sig γ u p) : ℂ) (reroot p.2 u)).η ↔ Continuous p.2.η := fun p => by
    have ha : (Real.exp (-sig γ u p) : ℂ) ≠ 0 := exp_ne _
    constructor
    · intro h
      have h1 : Continuous fun s => (Real.exp (-sig γ u p) : ℂ)⁻¹ *
          ((Real.exp (-sig γ u p) : ℂ) * (p.2.η (u + (s - u)) - p.2.η u)) + p.2.η u :=
        (continuous_const.mul (h.comp (continuous_id.sub continuous_const))).add continuous_const
      simpa only [inv_mul_cancel_left₀ ha, add_sub_cancel, sub_add_cancel] using h1
    · intro h
      exact continuous_const.mul ((h.comp (continuous_const.add continuous_id)).sub continuous_const)
  have h2 : Measurable fun c : Contour => (c.η, decide (Continuous c.η)) := comap_measurable _
  have h3 : (fun p : PlaneField × Contour =>
      decide (Continuous (dilate (Real.exp (-sig γ u p) : ℂ) (reroot p.2 u)).η)) =
      fun p => decide (Continuous p.2.η) := funext fun p => decide_eq_decide.2 (e p)
  rw [h3]
  exact h2.snd.comp measurable_snd

def K1 (γ : ℝ) (φ : ℂ × ℝ → ℝ≥0∞) (A : Set (PlaneField × Contour)) (w : ℂ × ℝ × PlaneField × Contour) : ℝ≥0∞ :=
  φ (w.1, w.2.1) * A.indicator 1 (qp γ w.2.2)

def K2 (γ u : ℝ) (φ : ℂ × ℝ → ℝ≥0∞) (A : Set (PlaneField × Contour)) (w : ℂ × ℝ × PlaneField × Contour) : ℝ≥0∞ :=
  φ (w.1 + (Real.exp w.2.1 : ℂ) * (quantE γ w.2.2).η u, w.2.1 + sig γ u (qp γ w.2.2)) *
    A.indicator 1 (Phi γ u (qp γ w.2.2))

lemma meas_K1 {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {φ : ℂ × ℝ → ℝ≥0∞} (hφ : Measurable φ)
    {A : Set (PlaneField × Contour)} (hA : MeasurableSet A) : Measurable (K1 γ φ A) :=
  (hφ.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
    ((measurable_one.indicator hA).comp ((meas_qp hγ).comp (measurable_snd.comp measurable_snd)))

lemma meas_K2 {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (u : ℝ) {φ : ℂ × ℝ → ℝ≥0∞} (hφ : Measurable φ)
    {A : Set (PlaneField × Contour)} (hA : MeasurableSet A) : Measurable (K2 γ u φ A) := by
  have hp : Measurable fun w : ℂ × ℝ × PlaneField × Contour => qp γ w.2.2 :=
    (meas_qp hγ).comp (measurable_snd.comp measurable_snd)
  have hs : Measurable fun w : ℂ × ℝ × PlaneField × Contour => w.2.1 := measurable_fst.comp measurable_snd
  have hb : Measurable fun w : ℂ × ℝ × PlaneField × Contour => (quantE γ w.2.2).η u :=
    (IGBlueprint.Lib.N32_2Fin.meas_eval u).comp ((meas_quantE hγ).comp (measurable_snd.comp measurable_snd))
  have he : Measurable fun w : ℂ × ℝ × PlaneField × Contour => (Real.exp w.2.1 : ℂ) :=
    Complex.measurable_ofReal.comp (Real.measurable_exp.comp hs)
  exact (hφ.comp ((measurable_fst.add (he.mul hb)).prodMk (hs.add ((meas_sig γ u).comp hp)))).mul
    ((measurable_one.indicator hA).comp ((meas_Phi γ u).comp hp))

/-- Along the curve, re-rooting is a translation of time. -/
lemma core {γ : ℝ} {g : PlaneField} (hg : AreaOK γ g) {ξ0 : Contour} (hξ : ξ0 ∈ Gd) (u : ℝ)
    (hae : ∀ᵐ z ∂qArea γ g, args γ g z ξ0 ∉ Bad γ) {φ : ℂ × ℝ → ℝ≥0∞} (hφ : Measurable φ)
    {A : Set (PlaneField × Contour)} (hA : MeasurableSet A) (hγ : γ ∈ Ioo 0 2) :
    ∫⁻ z, K1 γ φ A (args γ g z ξ0) ∂qArea γ g = ∫⁻ z, K2 γ u φ A (args γ g z ξ0) ∂qArea γ g := by
  set μ := qArea γ g with hμ
  by_cases hμ0 : μ = 0
  · simp [hμ0]
  have : NeBot (ae μ) := ae_neBot.2 hμ0
  obtain ⟨z0, hz0⟩ := hae.exists
  -- the curve of the rooted field, seen from a point which is not bad
  set η : ℂ → Contour := fun z => quantE γ (Xg γ g z, zoomC z (Sg γ g z) ξ0) with hη
  have hV : ∀ z, args γ g z ξ0 ∉ Bad γ → (Xg γ g z, zoomC z (Sg γ g z) ξ0) ∈ VS γ := fun z hz => by
    by_contra h
    exact hz (Or.inl h)
  have hM : ∀ z, args γ g z ξ0 ∉ Bad γ → act γ (-Sg γ g z) 0 (Xg γ g z) ∈ MS γ := fun z hz => by
    by_contra h
    exact hz (Or.inr (Or.inl h))
  have hback : ∀ z, act γ (-Sg γ g z) 0 (Xg γ g z) = act γ 0 z g := fun z => by
    unfold Xg; rw [act_act]; simp
  set ηg : Contour := clocked μ ξ0 with hηg
  have hrep : ∀ z, args γ g z ξ0 ∉ Bad γ → ∃ κ : ℝ,
      (∀ v, ηg.η v = sim (Sg γ g z) z ((η z).η (v + κ))) ∧ μ = volume.map ηg.η ∧ Measurable ηg.η := by
    intro z hz
    set X0 := Xg γ g z with hX0
    set Y0 := zoomC z (Sg γ g z) ξ0 with hY0
    have hp := hV z hz
    obtain ⟨hμ0, hc, hc0, hf, h0⟩ := good_of_VS hp
    set ρ : ℝ ≃o ℝ := (OrderIso.addRight (-thr (z, ξ0))).trans
      (OrderIso.mulLeft₀ (Real.exp (-(2 * Sg γ g z))) (Real.exp_pos _)) with hρ
    have hρv : ∀ t, ρ t = Real.exp (-(2 * Sg γ g z)) * (t - thr (z, ξ0)) := fun t => by
      show Real.exp _ * (t + -thr (z, ξ0)) = _
      rw [← sub_eq_add_neg]
    have hξ0 : ∀ t, ξ0.η t = sim (Sg γ g z) z (Y0.η (ρ t)) := fun t => by
      rw [hρv]; exact eq_zoomC hξ z _ t
    have hmap : (planeArea γ X0).map (sim (Sg γ g z) z) = μ := hg.area _ _
    have hcl := clocked_sim hμ0 hc hf (Sg γ g z) z ρ hξ0
    rw [hmap] at hcl
    have he : η z = clocked (planeArea γ X0) Y0 := quantE_eq hp
    refine ⟨clock (planeArea γ X0) Y0 (ρ 0), fun v => ?_, ?_⟩
    · rw [hηg, hcl, he]
    have hmain := quantE_main hp
    have hηm : Measurable (η z).η := hmain.1.1.measurable
    have hsm : Measurable (sim (Sg γ g z) z) := by unfold sim; fun_prop
    have hfun : ηg.η = (sim (Sg γ g z) z ∘ (η z).η) ∘ fun v => v + clock (planeArea γ X0) Y0 (ρ 0) := by
      funext v
      rw [hηg, hcl, he]; rfl
    have hsh := measurePreserving_add_right (volume : Measure ℝ) (clock (planeArea γ X0) Y0 (ρ 0))
    refine ⟨?_, by rw [hfun]; exact (hsm.comp hηm).comp hsh.measurable⟩
    rw [hfun, ← Measure.map_map (hsm.comp hηm) hsh.measurable, hsh.map_eq, ← Measure.map_map hsm hηm,
      ← hmain.2.2.2.2, hmap]
  obtain ⟨-, -, hvol, hηgm⟩ := hrep z0 hz0
  -- every time is, almost surely, the time of a point which is not bad
  have hτ : ∀ᵐ τ : ℝ, args γ g (ηg.η τ) ξ0 ∉ Bad γ := by
    rw [hvol] at hae
    exact ae_of_ae_map hηgm.aemeasurable hae
  have hτu : ∀ᵐ τ : ℝ, args γ g (ηg.η (τ + u)) ξ0 ∉ Bad γ :=
    (measurePreserving_add_right (volume : Measure ℝ) u).quasiMeasurePreserving.ae hτ
  have hkey : ∀ᵐ τ : ℝ, K1 γ φ A (args γ g (ηg.η (τ + u)) ξ0) = K2 γ u φ A (args γ g (ηg.η τ) ξ0) := by
    filter_upwards [hτ, hτu] with τ h1 h2
    set z := ηg.η τ with hz
    set z' := ηg.η (τ + u) with hz'
    set S := Sg γ g z with hS
    obtain ⟨κ, hr, -, -⟩ := hrep z h1
    obtain ⟨κ', hr', -, -⟩ := hrep z' h2
    obtain ⟨-, -, hat, h00, -⟩ := quantE_main (hV z h1)
    have hzero : ∀ w, (η z).η w = 0 ↔ w = 0 := fun w => by
      have h3 : (η z).η ⁻¹' {0} = {(η z).through 0} := hat
      have h4 : (0 : ℝ) ∈ (η z).η ⁻¹' {0} := h00
      rw [h3, mem_singleton_iff] at h4
      have h5 : w ∈ (η z).η ⁻¹' {0} ↔ w = (η z).through 0 := by rw [h3, mem_singleton_iff]
      rw [← h4] at h5
      exact h5
    have hκ : τ = -κ := by
      have h3 : sim S z ((η z).η (τ + κ)) = z := (hr τ).symm
      have h4 : (η z).η (τ + κ) = 0 := by
        have h5 : (Real.exp S : ℂ) * (η z).η (τ + κ) + z = z := h3
        rw [add_eq_right, mul_eq_zero] at h5
        exact h5.resolve_left (exp_ne S)
      have := (hzero _).1 h4
      linarith
    have hshift : ∀ w, ηg.η (τ + w) = sim S z ((η z).η w) := fun w => by
      rw [hr, hκ]; congr 2; ring
    set b := (η z).η u with hb
    have hzz : z' = sim S z b := hshift u
    set X := Xg γ g z with hX
    have hXb : act γ 0 b X = act γ S z' g := by
      rw [hX]; unfold Xg; rw [act_act, add_zero, hzz]; rfl
    set k := act γ 0 z' g with hk
    have hkM : k ∈ MS γ := by
      have h3 := hM z' h2
      rwa [hback] at h3
    obtain ⟨f, hf⟩ := good_of_MS hkM
    have hXk : act γ S z' g = act γ S 0 k := by
      rw [hk, act_act]; simp
    have hσ : Sg γ g z' = S + T γ (act γ 0 b X) := by
      rw [hXb, hXk, (good_act hf).2]
      show T γ k = _
      ring
    set σ := T γ (act γ 0 b X) with hσd
    have hXz : Xg γ g z' = act γ σ b X := by
      have e1 : act γ σ b X = act γ σ 0 (act γ 0 b X) := by
        rw [act_act]; simp
      rw [e1, hXb, act_act]
      unfold Xg
      rw [hσ]; simp
    have hηz : η z' = dilate (Real.exp (-σ) : ℂ) (reroot (η z) u) := by
      refine congrArg Contour.mk (funext fun w => ?_)
      have h3 : sim (Sg γ g z') z' ((η z').η w) = sim S z ((η z).η (u + w)) := by
        have hκ' : τ + u = -κ' := by
          have h6 := hr' (τ + u)
          rw [← hz'] at h6
          have h7 : (η z').η (τ + u + κ') = 0 := by
            have h5 : (Real.exp (Sg γ g z') : ℂ) * (η z').η (τ + u + κ') + z' = z' := h6.symm
            rw [add_eq_right, mul_eq_zero] at h5
            exact h5.resolve_left (exp_ne _)
          obtain ⟨-, -, hat', h00', -⟩ := quantE_main (hV z' h2)
          have h8 : (η z').η ⁻¹' {0} = {(η z').through 0} := hat'
          have h9 : (0 : ℝ) ∈ (η z').η ⁻¹' {0} := h00'
          have h10 : τ + u + κ' ∈ (η z').η ⁻¹' {0} := h7
          rw [h8, mem_singleton_iff] at h9 h10
          linarith
        have h4 := hr' (τ + u + w)
        rw [show τ + u + w + κ' = w by linarith, add_assoc, hshift] at h4
        exact h4.symm
      have h4 : (Real.exp S : ℂ) * ((Real.exp σ : ℂ) * (η z').η w) =
          (Real.exp S : ℂ) * ((η z).η (u + w) - b) := by
        have h5 : (Real.exp (Sg γ g z') : ℂ) * (η z').η w + z' = (Real.exp S : ℂ) * (η z).η (u + w) + z := h3
        have h6 : z' = (Real.exp S : ℂ) * b + z := hzz
        rw [hσ, Real.exp_add, Complex.ofReal_mul] at h5
        linear_combination h5 - h6
      have h7 : (Real.exp σ : ℂ) * (η z').η w = (η z).η (u + w) - b := mul_left_cancel₀ (exp_ne S) h4
      show (η z').η w = (Real.exp (-σ) : ℂ) * ((η z).η (u + w) - b)
      have h8 : (Real.exp (-σ) : ℂ) * (Real.exp σ : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one]
      rw [← h7, ← mul_assoc, h8, one_mul]
    have hzz' : z' = z + (Real.exp S : ℂ) * b := by rw [hzz, sim, add_comm]
    show φ (z', Sg γ g z') * A.indicator 1 (Xg γ g z', η z') =
      φ (z + (Real.exp S : ℂ) * b, S + σ) * A.indicator 1 (act γ σ b X, dilate (Real.exp (-σ) : ℂ) (reroot (η z) u))
    rw [hXz, hηz, hσ, ← hzz']
  -- translation invariance of the time
  have hm : ∀ {k : ℂ × ℝ × PlaneField × Contour → ℝ≥0∞}, Measurable k → Measurable fun z => k (args γ g z ξ0) :=
    fun hk => hk.comp ((meas_args γ).comp ((measurable_const.prodMk measurable_id).prodMk measurable_const))
  have h1 := hm (meas_K1 hγ hφ hA)
  have h2 := hm (meas_K2 hγ u hφ hA)
  rw [hvol, lintegral_map h1 hηgm, lintegral_map h2 hηgm,
    ← lintegral_add_right_eq_self (fun τ => K1 γ φ A (args γ g (ηg.η τ) ξ0)) u]
  exact lintegral_congr_ae hkey

/-! ## Invariance -/

/-- The normalized weight in the point and the logarithmic scale. -/
def wt (q : ℂ × ℝ) : ℝ≥0∞ :=
  (volume (Metric.ball (0 : ℂ) 1))⁻¹ * (Metric.ball (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1).indicator 1 q

lemma meas_wt : Measurable wt :=
  (measurable_one.indicator (Metric.isOpen_ball.measurableSet.prod measurableSet_Icc)).const_mul _

lemma int_wt : ∫⁻ z : ℂ, ∫⁻ s : ℝ, wt (z, s) = 1 := by
  set B := Metric.ball (0 : ℂ) 1 with hB
  have h0 : volume B ≠ 0 := (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.2 one_pos)).ne'
  have h1 : volume B ≠ ∞ := measure_ball_lt_top.ne
  have h2 : ∀ z : ℂ, (∫⁻ s : ℝ, wt (z, s)) = (volume B)⁻¹ * B.indicator 1 z := fun z => by
    have e : ∀ s : ℝ, wt (z, s) = ((volume B)⁻¹ * B.indicator 1 z) * (Icc (0 : ℝ) 1).indicator 1 s := fun s => by
      unfold wt
      rw [mul_assoc, ← hB]
      congr 1
      by_cases hz : z ∈ B <;> by_cases hs : s ∈ Icc (0 : ℝ) 1 <;> simp [hz, hs, mem_prod]
    rw [lintegral_congr e, lintegral_const_mul _ (measurable_one.indicator measurableSet_Icc),
      lintegral_indicator_one measurableSet_Icc, Real.volume_Icc]
    simp
  rw [lintegral_congr h2, lintegral_const_mul _ (measurable_one.indicator Metric.isOpen_ball.measurableSet),
    lintegral_indicator_one Metric.isOpen_ball.measurableSet, ENNReal.inv_mul_cancel h0 h1]

lemma Lk_eq {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField}
    {ξ : Ω → Contour} (hC : Coupled γ P h ξ) (u : ℝ) {A : Set (PlaneField × Contour)} (hA : MeasurableSet A) :
    Lk γ (K1 γ wt A) = Lk γ (K2 γ u wt A) := by
  obtain ⟨hcone, hcur⟩ := probs hC
  have h1 := meas_K1 hγ meas_wt hA
  have h2 := meas_K2 hγ u meas_wt hA
  have := prob_gauss
  have hrule : ∀ᵐ G ∂gauss, AreaRule γ ⊤ G := by
    have hloc : LocGFF ⊤ gauss :=
      (anc_3_text_fields hγ).1 ⊤ S03F1.kerC S03F1.circ S03F1.Flat.plane MoT.Pf.S17_N4.isPin_circ
    exact (anc_3_1 hγ).1 ⊤ gauss hloc
  have hqm : Measurable (qArea γ : Fld (⊤ : Window) → Measure ℂ) := (anc_3_1 hγ).2.2.1 ⊤
  let qK : Kernel PlaneField ℂ := ⟨qArea γ, hqm⟩
  have : IsSFiniteKernel qK :=
    MoT.Pf.S17_N4.sfinite_of_balls qK fun g n => MoT.Pf.S17_N4.qArea_compact γ g (isCompact_closedBall _ _)
  have hbad : Lk γ ((Bad γ).indicator 1) = 0 := by
    rw [master hγ (measurable_one.indicator (meas_Bad γ)), Rk_bad hγ hC, mul_zero]
  have hbm : Measurable ((Bad γ).indicator (1 : ℂ × ℝ × PlaneField × Contour → ℝ≥0∞)) :=
    measurable_one.indicator (meas_Bad γ)
  have hgc : ∀ c : ℝ, Measurable fun G : PlaneField => gc γ c G := fun c =>
    IGBlueprint.Lib.N25_2.measurable_add_fld _
  have hJ : ∀ k : ℂ × ℝ × PlaneField × Contour → ℝ≥0∞, Measurable k →
      Measurable fun g => ∫⁻ z, Fk γ k (g, z) ∂qArea γ g := fun k hk =>
    Measurable.lintegral_kernel_prod_right (κ := qK) (f := fun g z => Fk γ k (g, z)) (meas_Fk hγ hk)
  -- for almost every level and pinned field, the bad points are null
  have hgood : ∀ᵐ c : ℝ, ∀ᵐ G ∂gauss, ∀ᵐ ξ0 ∂curveLaw γ,
      ξ0 ∈ Gd ∧ ∀ᵐ z ∂qArea γ (gc γ c G), args γ (gc γ c G) z ξ0 ∉ Bad γ := by
    have hm2 : Measurable fun w : ℝ × PlaneField => gc γ w.1 w.2 := by
      have e : (fun w : ℝ × PlaneField => gc γ w.1 w.2) =
          fun w => shift (w.2 + regular ⊤ (fun x => -(γ * Real.log (max ‖x‖ 1)))) w.1 := by
        funext w
        have hmc : Continuous fun x : ℂ => -(γ * Real.log (max ‖x‖ 1)) :=
          (((continuous_norm.max continuous_const).log fun x => (lt_max_of_lt_right one_pos).ne').const_mul γ).neg
        unfold gc shift
        rw [add_assoc, ← MoT.Pf.S17_N4.regular_add hmc.locallyIntegrable (MoT.Pf.S17_N4.locInt_const w.1)]
        congr 2
        funext x
        show w.1 - γ * Real.log (max ‖x‖ 1) = -(γ * Real.log (max ‖x‖ 1)) + w.1
        ring
      rw [e]
      exact MoT.Pf.S17_N4.measurable_shift.comp
        (((IGBlueprint.Lib.N25_2.measurable_add_fld _).comp measurable_snd).prodMk measurable_fst)
    have hHm : Measurable fun c : ℝ => ∫⁻ G, ∫⁻ z, Fk γ ((Bad γ).indicator 1) (gc γ c G, z) ∂qArea γ (gc γ c G)
        ∂gauss := ((hJ _ hbm).comp hm2).lintegral_prod_right'
    have h0 := (lintegral_eq_zero_iff
      ((Real.measurable_exp.comp (measurable_id.const_mul (-γ))).ennreal_ofReal.mul hHm)).1 hbad
    filter_upwards [h0] with c hc
    have hc' := (mul_eq_zero.1 hc).resolve_left (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
    have h3 := (lintegral_eq_zero_iff ((hJ _ hbm).comp (hgc c))).1 hc'
    filter_upwards [h3] with G hG
    have h4 := (lintegral_eq_zero_iff ((meas_Fk hγ hbm).comp (measurable_const.prodMk measurable_id) :
      Measurable fun z => Fk γ ((Bad γ).indicator 1) (gc γ c G, z))).1 hG
    have hmz : Measurable fun w : ℂ × Contour => args γ (gc γ c G) w.1 w.2 :=
      (meas_args γ).comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    have h5 : ∀ᵐ z ∂qK (gc γ c G), ∀ᵐ ξ0 ∂curveLaw γ, args γ (gc γ c G) z ξ0 ∉ Bad γ := by
      filter_upwards [h4] with z hz
      have h6 := (lintegral_eq_zero_iff (hbm.comp (hmz.comp (measurable_const.prodMk measurable_id)) :
        Measurable fun ξ0 => (Bad γ).indicator 1 (args γ (gc γ c G) z ξ0))).1 hz
      filter_upwards [h6] with ξ0 h7 h8
      rw [Pi.zero_apply, Function.comp_apply, indicator_of_mem h8] at h7
      exact one_ne_zero h7
    have h9 : MeasurableSet {w : ℂ × Contour | args γ (gc γ c G) w.1 w.2 ∉ Bad γ} := (hmz (meas_Bad γ)).compl
    have h10 := (Measure.ae_ae_comm h9).1 h5
    have h11 : ∀ᵐ ξ0 ∂curveLaw γ, ξ0 ∈ Gd := by
      filter_upwards [MoT.Pf.S17_N17_2.ae_md (MoT.Sfc.flowing_sq hγ)] with ξ0 h12
      exact h12.1.1
    filter_upwards [h10, h11] with ξ0 h12 h13
    exact ⟨h13, h12⟩
  have hswap : ∀ k : ℂ × ℝ × PlaneField × Contour → ℝ≥0∞, Measurable k → ∀ g : PlaneField,
      (∫⁻ z, Fk γ k (g, z) ∂qArea γ g) = ∫⁻ ξ0, ∫⁻ z, k (args γ g z ξ0) ∂qArea γ g ∂curveLaw γ :=
    fun k hk g => by
    have hmz : Measurable fun w : ℂ × Contour => k (args γ g w.1 w.2) :=
      hk.comp ((meas_args γ).comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
    exact lintegral_lintegral_swap (μ := qK g) (ν := curveLaw γ) (f := fun z ξ0 => k (args γ g z ξ0))
      hmz.aemeasurable
  refine lintegral_congr_ae ?_
  filter_upwards [hgood] with c hc
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [hc, hrule] with G hG hr
  rw [hswap _ h1, hswap _ h2]
  refine lintegral_congr_ae ?_
  filter_upwards [hG] with ξ0 h3
  exact core (area_ok hr c) h3.1 u h3.2 meas_wt hA hγ

lemma lint_ind {γ : ℝ} {B : Set (PlaneField × Contour)} (hB : MeasurableSet B)
    {f : PlaneField × Contour → PlaneField × Contour} (hf : Measurable f) :
    ∫⁻ p, B.indicator (1 : PlaneField × Contour → ℝ≥0∞) (f p) ∂pairLaw γ = pairLaw γ (f ⁻¹' B) := by
  rw [← lintegral_indicator_one (hf hB)]
  rfl

lemma Rk_K1 {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {A : Set (PlaneField × Contour)} (hA : MeasurableSet A) :
    Rk γ (K1 γ wt A) = pairLaw γ (qp γ ⁻¹' A) := by
  have hq := meas_qp hγ
  have e : ∀ (z : ℂ) (s : ℝ), (∫⁻ p, K1 γ wt A (z, s, p.1, p.2) ∂pairLaw γ) = wt (z, s) * pairLaw γ (qp γ ⁻¹' A) :=
    fun z s => by
      show ∫⁻ p, wt (z, s) * A.indicator 1 (qp γ p) ∂pairLaw γ = _
      rw [lintegral_const_mul (f := fun p => A.indicator 1 (qp γ p)) _ ((measurable_one.indicator hA).comp hq),
        lint_ind hA hq]
  have hws : ∀ z : ℂ, Measurable fun s : ℝ => wt (z, s) := fun z => meas_wt.comp (measurable_const.prodMk measurable_id)
  refine (lintegral_congr fun z => lintegral_congr fun s => e z s).trans ?_
  rw [lintegral_congr fun z => lintegral_mul_const (pairLaw γ (qp γ ⁻¹' A)) (hws z)]
  rw [lintegral_mul_const (f := fun z => ∫⁻ s, wt (z, s)) _ meas_wt.lintegral_prod_right', int_wt, one_mul]

lemma Rk_swap {γ : ℝ} [SFinite (pairLaw γ)] {k : ℂ × ℝ × PlaneField × Contour → ℝ≥0∞} (hk : Measurable k) :
    Rk γ k = ∫⁻ p, ∫⁻ z, ∫⁻ s, k (z, s, p.1, p.2) ∂volume ∂volume ∂pairLaw γ := by
  have h3 : Measurable fun w : (ℂ × ℝ) × PlaneField × Contour => k (w.1.1, w.1.2, w.2.1, w.2.2) :=
    hk.comp ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk
      measurable_snd))
  have e : Rk γ k = ∫⁻ z, ∫⁻ p, ∫⁻ s, k (z, s, p.1, p.2) ∂volume ∂pairLaw γ := by
    refine lintegral_congr fun z => ?_
    have hm : Measurable fun w : ℝ × PlaneField × Contour => k (z, w.1, w.2.1, w.2.2) :=
      h3.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    exact lintegral_lintegral_swap (f := fun (s : ℝ) (p : PlaneField × Contour) => k (z, s, p.1, p.2))
      hm.aemeasurable
  rw [e]
  have hm : Measurable fun w : (ℂ × PlaneField × Contour) × ℝ => k (w.1.1, w.2, w.1.2.1, w.1.2.2) :=
    h3.comp (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
      (measurable_snd.comp measurable_fst))
  have hm' : Measurable fun w : ℂ × PlaneField × Contour => ∫⁻ s : ℝ, k (w.1, s, w.2.1, w.2.2) :=
    hm.lintegral_prod_right'
  exact lintegral_lintegral_swap (f := fun (z : ℂ) (p : PlaneField × Contour) => ∫⁻ s : ℝ, k (z, s, p.1, p.2))
    hm'.aemeasurable

attribute [local irreducible] wt

/-- The weight integrates out also after the point and the scale are moved. -/
lemma int_wt_shift (b : ℂ) (σ : ℝ) (I : ℝ≥0∞) :
    ∫⁻ z : ℂ, ∫⁻ s : ℝ, wt (z + (Real.exp s : ℂ) * b, s + σ) * I = I := by
  have hm : Measurable fun w : ℂ × ℝ => wt (w.1 + (Real.exp w.2 : ℂ) * b, w.2 + σ) :=
    meas_wt.comp ((measurable_fst.add ((Complex.measurable_ofReal.comp
      (Real.measurable_exp.comp measurable_snd)).mul_const b)).prodMk (measurable_snd.add_const σ))
  have h3 : (∫⁻ z : ℂ, ∫⁻ s : ℝ, wt (z + (Real.exp s : ℂ) * b, s + σ)) = 1 := by
    rw [lintegral_lintegral_swap (f := fun (z : ℂ) (s : ℝ) => wt (z + (Real.exp s : ℂ) * b, s + σ))
      hm.aemeasurable]
    have e1 : ∀ s : ℝ, (∫⁻ z : ℂ, wt (z + (Real.exp s : ℂ) * b, s + σ)) = ∫⁻ z : ℂ, wt (z, s + σ) := fun s =>
      lintegral_add_right_eq_self (fun z => wt (z, s + σ)) _
    have hm2 : Measurable fun w : ℝ × ℂ => wt (w.2, w.1 + σ) :=
      meas_wt.comp (measurable_snd.prodMk (measurable_fst.add_const σ))
    rw [lintegral_congr e1, lintegral_lintegral_swap (f := fun (s : ℝ) (z : ℂ) => wt (z, s + σ)) hm2.aemeasurable]
    have e2 : ∀ z : ℂ, (∫⁻ s : ℝ, wt (z, s + σ)) = ∫⁻ s : ℝ, wt (z, s) := fun z =>
      lintegral_add_right_eq_self (fun s => wt (z, s)) σ
    rw [lintegral_congr e2, int_wt]
  have h4 : ∀ z : ℂ, (∫⁻ s : ℝ, wt (z + (Real.exp s : ℂ) * b, s + σ) * I) =
      (∫⁻ s : ℝ, wt (z + (Real.exp s : ℂ) * b, s + σ)) * I := fun z =>
    lintegral_mul_const _ (hm.comp (measurable_const.prodMk measurable_id))
  rw [lintegral_congr h4, lintegral_mul_const (f := fun z => ∫⁻ s : ℝ, wt (z + (Real.exp s : ℂ) * b, s + σ)) _
    hm.lintegral_prod_right', h3, one_mul]

lemma Rk_K2 {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (u : ℝ) {A : Set (PlaneField × Contour)} (hA : MeasurableSet A)
    [SFinite (pairLaw γ)] : Rk γ (K2 γ u wt A) = pairLaw γ (qp γ ⁻¹' (Phi γ u ⁻¹' A)) := by
  rw [Rk_swap (meas_K2 hγ u meas_wt hA)]
  have hin : ∀ p : PlaneField × Contour, (∫⁻ z : ℂ, ∫⁻ s : ℝ, K2 γ u wt A (z, s, p.1, p.2)) =
      A.indicator 1 (Phi γ u (qp γ p)) := fun p =>
    int_wt_shift ((quantE γ p).η u) (sig γ u (qp γ p)) (A.indicator 1 (Phi γ u (qp γ p)))
  rw [lintegral_congr hin]
  exact lint_ind hA ((meas_Phi γ u).comp (meas_qp hγ))

theorem invariance {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField}
    {ξ : Ω → Contour} (hC : Coupled γ P h ξ) (u : ℝ) :
    MeasurePreserving (Phi γ u) ((pairLaw γ).map (qp γ)) ((pairLaw γ).map (qp γ)) := by
  obtain ⟨hcone, hcur⟩ := probs hC
  have hpair : IsProbabilityMeasure (pairLaw γ) := by unfold pairLaw; infer_instance
  have hΦ := meas_Phi γ u
  have hq := meas_qp hγ
  refine ⟨hΦ, Measure.ext fun A hA => ?_⟩
  rw [Measure.map_apply hΦ hA, Measure.map_apply hq (hΦ hA), Measure.map_apply hq hA]
  have hL := Lk_eq hγ hC u hA
  have hd0 : ENNReal.ofReal (Q γ - γ) ≠ 0 := (ENNReal.ofReal_pos.2 (d_pos hγ)).ne'
  rw [master hγ (meas_K1 hγ meas_wt hA), master hγ (meas_K2 hγ u meas_wt hA),
    ENNReal.mul_right_inj hd0 ENNReal.ofReal_ne_top, Rk_K1 hγ hA, Rk_K2 hγ u hA] at hL
  exact hL.symm

/-! ## The theorems -/

section

variable {Ω : Type} [MeasurableSpace Ω] {γ : ℝ} {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour}

lemma Z_ae (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) :
    (fun x => (h x, quantumCurve γ (h x) (ξ x))) =ᵐ[P] qp γ ∘ fun x => (h x, ξ x) := by
  have hl := law_pair hC
  have h1 : ∀ᵐ x ∂P, (h x, ξ x) ∈ VS γ := by
    refine ae_of_ae_map (p := fun p => p ∈ VS γ) hl.1 ?_
    rw [hl.2]
    exact ae_VS hγ hC
  filter_upwards [h1] with x hx
  exact Prod.ext rfl (quantE_eq hx).symm

lemma Z_law (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) :
    AEMeasurable (fun x => (h x, quantumCurve γ (h x) (ξ x))) P ∧
      P.map (fun x => (h x, quantumCurve γ (h x) (ξ x))) = (pairLaw γ).map (qp γ) := by
  have hl := law_pair hC
  have hq : AEMeasurable (qp γ) (P.map fun x => (h x, ξ x)) := (meas_qp hγ).aemeasurable
  refine ⟨(hq.comp_aemeasurable hl.1).congr (Z_ae hγ hC).symm, ?_⟩
  rw [Measure.map_congr (Z_ae hγ hC), ← AEMeasurable.map_map_of_aemeasurable hq hl.1, hl.2]

end

lemma reroot_eq (γ u : ℝ) (p : PlaneField × Contour) :
    (chg γ ⊤ (fun z => (Real.exp (sig γ u p) : ℂ) * z) (rerootField γ p.1 p.2 u),
      dilate ((Real.exp (sig γ u p) : ℂ))⁻¹ (reroot p.2 u)) = Phi γ u p := by
  have h1 : rerootField γ p.1 p.2 u = act γ 0 (p.2.η u) p.1 := by
    unfold rerootField act
    refine congrArg (fun f => chg γ ⊤ f p.1) (funext fun z => ?_)
    simp [sim]
  have h2 : ∀ (s : ℝ) (k : PlaneField), chg γ ⊤ (fun z => (Real.exp s : ℂ) * z) k = act γ s 0 k := fun s k => by
    unfold act
    refine congrArg (fun f => chg γ ⊤ f k) (funext fun z => ?_)
    rw [sim, add_zero]
  refine Prod.ext ?_ ?_
  · show chg γ ⊤ (fun z => (Real.exp (sig γ u p) : ℂ) * z) (rerootField γ p.1 p.2 u) = _
    rw [h1, h2, act_act]
    simp [Phi]
  · show dilate ((Real.exp (sig γ u p) : ℂ))⁻¹ (reroot p.2 u) = _
    rw [← Complex.ofReal_inv, ← Real.exp_neg]
    rfl

lemma ae_Gd {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField}
    {ξ : Ω → Contour} (hC : Coupled γ P h ξ) : ∀ᵐ p ∂(pairLaw γ).map (qp γ), p.2 ∈ Gd := by
  refine (ae_map_iff (meas_qp hγ).aemeasurable (measurable_snd meas_gd)).2 ?_
  filter_upwards [ae_VS hγ hC] with p hp
  have h1 := quantE_main hp
  exact ⟨h1.1, h1.2.1⟩

section

variable {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
  (ξ : Ω → Contour) (hC : Coupled γ P h ξ)

include hγ hC

theorem n17_6 (t : ℝ) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    let X := fun x => onSphere₁ γ (h x) (η x)
    let Y := fun x => onSphere₁ γ (rerootField γ (h x) (η x) t) (reroot (η x) t)
    AEMeasurable X P ∧ AEMeasurable Y P ∧ P.map X = P.map Y := by
  intro η X Y
  set Z := fun x => (h x, η x) with hZd
  have hZ : AEMeasurable Z P ∧ P.map Z = (pairLaw γ).map (qp γ) := Z_law hγ hC
  set ν := (pairLaw γ).map (qp γ) with hν
  set f : PlaneField × Contour → DSphere γ 1 := fun p => DSphere.mk γ (p.1, fun _ => loopG p.2) with hfd
  have hf : Measurable f := by
    have h1 : Measurable fun p : PlaneField × Contour =>
        ((p.1, fun _ : Fin 1 => loopG p.2) : Fld (⊤ : Window) × (Fin 1 → Curve)) :=
      measurable_fst.prodMk (measurable_pi_iff.2 fun _ => meas_loopG.comp measurable_snd)
    exact Measurable.comp (g := DSphere.mk γ) (DSphere.measurable_mk γ 1) h1
  have hinv := invariance hγ hC t
  have hG := ae_Gd hγ hC
  have hGΦ : ∀ᵐ p ∂ν, (Phi γ t p).2 ∈ Gd := by
    have h1 : ∀ᵐ p ∂ν.map (Phi γ t), p.2 ∈ Gd := by rw [hinv.map_eq]; exact hG
    exact ae_of_ae_map hinv.measurable.aemeasurable h1
  have hX1 : ∀ᵐ p ∂ν, onSphere₁ γ p.1 p.2 = f p := by
    filter_upwards [hG] with p hp
    unfold onSphere₁
    rw [loop_eq hp]
  have hY1 : ∀ᵐ p ∂ν, onSphere₁ γ (rerootField γ p.1 p.2 t) (reroot p.2 t) = f (Phi γ t p) := by
    filter_upwards [hGΦ] with p hp
    set a : ℂ := (Real.exp (sig γ t p) : ℂ) with ha
    have ha0 : a ≠ 0 := exp_ne _
    have he := reroot_eq γ t p
    set c'' := (Phi γ t p).2 with hc''
    have h2 : dilate a c'' = reroot p.2 t := by
      rw [← he] at hc''
      rw [hc'']
      refine congrArg Contour.mk (funext fun s => ?_)
      show a * (a⁻¹ * (reroot p.2 t).η s) = (reroot p.2 t).η s
      rw [mul_inv_cancel_left₀ ha0]
    have h3 : (Phi γ t p).1 = chg γ ⊤ (fun z => a * z) (rerootField γ p.1 p.2 t) := by
      rw [← he]
    have h4 : chg γ ⊤ (mulChart a⁻¹) (Phi γ t p).1 = rerootField γ p.1 p.2 t := by
      have e1 : ∀ (s : ℝ) (k : PlaneField), chg γ ⊤ (mulChart (Real.exp s : ℂ)) k = act γ s 0 k := fun s k => by
        unfold act
        refine congrArg (fun g => chg γ ⊤ g k) (funext fun z => ?_)
        rw [sim, add_zero]
        rfl
      have e2 : a⁻¹ = (Real.exp (-sig γ t p) : ℂ) := by rw [ha, Real.exp_neg, Complex.ofReal_inv]
      have e3 : (fun z => a * z) = mulChart (Real.exp (sig γ t p) : ℂ) := rfl
      rw [h3, e2, e3, e1, e1, act_act]
      simp [act_zero]
    unfold onSphere₁
    refine ((DSphere.mk_eq_iff γ _ _).2 ⟨a⁻¹, inv_ne_zero ha0, ?_⟩).symm
    show (rerootField γ p.1 p.2 t, fun _ : Fin 1 => loop (reroot p.2 t)) =
      (chg γ ⊤ (mulChart a⁻¹) (Phi γ t p).1,
        fun _ : Fin 1 => (loopG c'').map (atInfinity (mulChart a⁻¹⁻¹)))
    rw [h4, inv_inv, ← loop_eq hp, ← loop_dilate hp ha0, h2]
  have hXa : X =ᵐ[P] f ∘ Z := by
    have h1 : ∀ᵐ x ∂P, onSphere₁ γ (Z x).1 (Z x).2 = f (Z x) := by
      refine ae_of_ae_map (p := fun p => onSphere₁ γ p.1 p.2 = f p) hZ.1 ?_
      rw [hZ.2]; exact hX1
    exact h1
  have hYa : Y =ᵐ[P] (f ∘ Phi γ t) ∘ Z := by
    have h1 : ∀ᵐ x ∂P, onSphere₁ γ (rerootField γ (Z x).1 (Z x).2 t) (reroot (Z x).2 t) = f (Phi γ t (Z x)) := by
      refine ae_of_ae_map (p := fun p => onSphere₁ γ (rerootField γ p.1 p.2 t) (reroot p.2 t) = f (Phi γ t p))
        hZ.1 ?_
      rw [hZ.2]; exact hY1
    exact h1
  have hfZ : AEMeasurable f (P.map Z) := hf.aemeasurable
  have hfΦ : Measurable (f ∘ Phi γ t) := hf.comp hinv.measurable
  refine ⟨(hfZ.comp_aemeasurable hZ.1).congr hXa.symm,
    (hfΦ.aemeasurable.comp_aemeasurable hZ.1).congr hYa.symm, ?_⟩
  rw [Measure.map_congr hXa, Measure.map_congr hYa,
    ← AEMeasurable.map_map_of_aemeasurable hfZ hZ.1,
    ← AEMeasurable.map_map_of_aemeasurable hfΦ.aemeasurable hZ.1, hZ.2,
    ← Measure.map_map hf hinv.measurable, hinv.map_eq]

theorem n17_6_pair (t : ℝ) :
    let Z := fun x => (h x, quantumCurve γ (h x) (ξ x))
    AEMeasurable Z P ∧ ∃ a : PlaneField × Contour → ℝ, Measurable a ∧ (∀ p, 0 < a p) ∧
      MeasurePreserving
        (fun p => (chg γ ⊤ (fun z => (a p : ℂ) * z) (rerootField γ p.1 p.2 t), dilate ((a p : ℂ)⁻¹) (reroot p.2 t)))
        (P.map Z) (P.map Z) := by
  intro Z
  have hZ : AEMeasurable Z P ∧ P.map Z = (pairLaw γ).map (qp γ) := Z_law hγ hC
  refine ⟨hZ.1, fun p => Real.exp (sig γ t p), Real.measurable_exp.comp (meas_sig γ t), fun p => Real.exp_pos _, ?_⟩
  have e : (fun p : PlaneField × Contour => (chg γ ⊤ (fun z => (Real.exp (sig γ t p) : ℂ) * z)
      (rerootField γ p.1 p.2 t), dilate ((Real.exp (sig γ t p) : ℂ)⁻¹) (reroot p.2 t))) = Phi γ t :=
    funext (reroot_eq γ t)
  rw [e, hZ.2]
  exact invariance hγ hC t

theorem n17_6_flow :
    let Z := fun x => (h x, quantumCurve γ (h x) (ξ x))
    AEMeasurable Z P ∧ ∃ a : ℝ → PlaneField × Contour → ℝ, (∀ t p, 0 < a t p) ∧
      let T := fun (t : ℝ) (p : PlaneField × Contour) =>
        (chg γ ⊤ (fun z => (a t p : ℂ) * z) (rerootField γ p.1 p.2 t), dilate ((a t p : ℂ)⁻¹) (reroot p.2 t))
      (∀ t, Measurable (a t) ∧ MeasurePreserving (T t) (P.map Z) (P.map Z)) ∧
        AEMeasurable (fun w : ℝ × (PlaneField × Contour) => T w.1 w.2) (volume.prod (P.map Z)) := by
  intro Z
  have hZ : AEMeasurable Z P ∧ P.map Z = (pairLaw γ).map (qp γ) := Z_law hγ hC
  refine ⟨hZ.1, fun t p => Real.exp (sig γ t p), fun _ _ => Real.exp_pos _, ?_⟩
  intro T
  have e : ∀ t, T t = Phi γ t := fun t => funext (reroot_eq γ t)
  refine ⟨fun t => ⟨Real.measurable_exp.comp (meas_sig γ t), ?_⟩, ?_⟩
  · rw [e, hZ.2]
    exact invariance hγ hC t
  -- a version which is measurable in the time and the pair together
  have hc : Measurable fun w : ℝ × (PlaneField × Contour) => cur w.1 w.2.2 :=
    meas_cur.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hcs : ∀ s : ℝ, Measurable fun w : ℝ × (PlaneField × Contour) => cur (w.1 + s) w.2.2 := fun s =>
    meas_cur.comp ((measurable_fst.add_const s).prodMk (measurable_snd.comp measurable_snd))
  set σ : ℝ × (PlaneField × Contour) → ℝ := fun w => MoT.Pf.S17_N17_5f.T γ (act γ 0 (cur w.1 w.2.2) w.2.1) with hσ
  have hσm : Measurable σ :=
    (measurable_T γ).comp (meas_actn γ measurable_const hc (measurable_fst.comp measurable_snd))
  set c0 : ℝ × (PlaneField × Contour) → Contour := fun w =>
    ⟨fun s => (Real.exp (-σ w) : ℂ) * (cur (w.1 + s) w.2.2 - cur w.1 w.2.2)⟩ with hc0
  have hc0m : Measurable c0 := by
    have he : Measurable fun w => (Real.exp (-σ w) : ℂ) :=
      Complex.measurable_ofReal.comp (Real.measurable_exp.comp hσm.neg)
    refine MoT.Pf.S17_N17_2.meas_contour c0 (fun s => he.mul ((hcs s).sub hc)) ?_
    have h1 : ∀ w, Continuous (c0 w).η := fun w =>
      continuous_const.mul (((cont_cur w.2.2).comp (continuous_const.add continuous_id)).sub continuous_const)
    have h2 : (fun w => decide (Continuous (c0 w).η)) = fun _ => true := funext fun w => decide_eq_true (h1 w)
    rw [h2]
    exact measurable_const
  set Ψ : ℝ × (PlaneField × Contour) → PlaneField × Contour := fun w =>
    (act γ (σ w) (cur w.1 w.2.2) w.2.1, c0 w) with hΨ
  have hΨm : Measurable Ψ := (meas_actn γ hσm hc (measurable_fst.comp measurable_snd)).prodMk hc0m
  have hPr : IsProbabilityMeasure (pairLaw γ) := by
    obtain ⟨_, _⟩ := probs hC
    unfold pairLaw; infer_instance
  have hGd : ∀ᵐ w ∂(volume : Measure ℝ).prod (P.map Z), w.2.2 ∈ Gd := by
    have h1 : ∀ᵐ p ∂P.map Z, p.2 ∈ Gd := by rw [hZ.2]; exact ae_Gd hγ hC
    have : SFinite (P.map Z) := by rw [hZ.2]; infer_instance
    exact Measure.quasiMeasurePreserving_snd.ae h1
  refine hΨm.aemeasurable.congr ?_
  filter_upwards [hGd] with w hw
  show Ψ w = T w.1 w.2
  rw [e]
  have hcur : ∀ t, cur t w.2.2 = w.2.2.η t := fun t => ite_eq_left hw
  have hs : σ w = sig γ w.1 w.2 := by
    show MoT.Pf.S17_N17_5f.T γ (act γ 0 (cur w.1 w.2.2) w.2.1) = _
    rw [hcur]; rfl
  refine Prod.ext ?_ (congrArg Contour.mk (funext fun s => ?_))
  · show act γ (σ w) (cur w.1 w.2.2) w.2.1 = act γ (sig γ w.1 w.2) (w.2.2.η w.1) w.2.1
    rw [hs, hcur]
  · show (Real.exp (-σ w) : ℂ) * (cur (w.1 + s) w.2.2 - cur w.1 w.2.2) =
      (Real.exp (-sig γ w.1 w.2) : ℂ) * (w.2.2.η (w.1 + s) - w.2.2.η w.1)
    rw [hs, hcur, hcur]

end

end MoT.Pf.S17_N17_6
