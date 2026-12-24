import MoT.Pf.S23_T9a
import MoT.Pf.S23_I3
import MoT.Pf.S23_I1d
import MoT.Pf.S21_F4
import MoT.Pf.S23_T9c
import MoT.Pf.S23_T8
import MoT.Pf.S23_C4
import MoT.Pf.S23_I1
import MoT.Pf.S23_I1v
import MoT.Pf.S23_T2
import MoT.Pf.S17_N7c
import MoT.SrfGroup
import MoT.SfcInverse
import MoT.Anc_3_3
import MoT.Anc_3_text
import MoT.Anc_12_1
import MoT.Pf.S19_N7
import MoT.Pf.S18_main
import MoT.Pf.S19_mainA
import MoT.Pf.S17_main

/-!
# 23.T9: the pair of boundary lengths determines the field and the curve

`t23_9` and `t23_9_cap`, as typed in the statement of node 23.T9. The proof rests on open statements (see the files it
imports): the inputs of Sections 17 to 19 in `MoT.SfcCone`, `MoT.Anc.anc_3_1`, `anc_3_3`, `anc_3_text_fields`, `anc_12_1`, and
what lies under 23.I1, 23.I3 and 21.F4.

The construction is made once, on the product of the law of the field and the law of the curve, and then carried to every
coupling. The curve divided by its value at time `1` is a function of the pair by 23.T5b and 23.T8. Its pushed Lebesgue measure
gives the field by node 3.3. The modulus of the value at time `1` is then a function of the pair because a field of the cone
remains in the first-hit chart only under rotations.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint TopologicalSpace
open scoped NNReal ENNReal Real ComplexConjugate

namespace MoT.Pf.S23_T9

open MoT MoT.Sfc MoT.Anc MoT.Sec23 MoT.Pf.S21_H4
open MoT.Pf.S17_N7 (Moves)

/-! ## The canonical sample -/

def toC (f : C(ℝ, ℂ)) : Contour := ⟨⇑f⟩

def toM (c : Contour) : C(ℝ, ℂ) := open Classical in if h : Continuous c.η then ⟨c.η, h⟩ else 0

open Classical in
theorem meas_obs : Measurable fun c : Contour => (c.η, decide (Continuous c.η)) := comap_measurable _

theorem meas_eta (t : ℝ) : Measurable fun c : Contour => c.η t :=
  (measurable_pi_apply t).comp (measurable_fst.comp meas_obs)

theorem meas_contSet : MeasurableSet {c : Contour | Continuous c.η} := by
  classical
  have := (measurable_snd.comp meas_obs) (measurableSet_singleton true)
  simpa [preimage] using this

theorem meas_toC : Measurable toC := by
  classical
  refine measurable_comap_iff.2 ?_
  have : (fun c : Contour => (c.η, decide (Continuous c.η))) ∘ toC = fun f : C(ℝ, ℂ) => (⇑f, true) := by
    funext f
    exact Prod.ext rfl (decide_eq_true f.continuous)
  rw [this]
  exact (measurable_pi_iff.2 fun t => (continuous_eval_const t).measurable).prodMk measurable_const

theorem meas_toM : Measurable toM := by
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  classical
  have : (fun c => toM c t) = fun c => if Continuous c.η then c.η t else 0 := by
    funext c
    unfold toM
    split_ifs <;> rfl
  rw [this]
  exact Measurable.ite meas_contSet (meas_eta t) measurable_const

theorem toC_toM {c : Contour} (hc : Continuous c.η) : toC (toM c) = c := by
  unfold toM
  rw [dif_pos hc]
  rfl

def mu (γ : ℝ) : Measure (PlaneField × C(ℝ, ℂ)) :=
  (coneField γ (4 - γ ^ 2)).prod ((curveLaw γ).map toM)

theorem prob_field (γ : ℝ) : IsProbabilityMeasure (coneField γ (4 - γ ^ 2)) := by
  obtain ⟨F, hF, he⟩ := MoT.Pf.S17_N17_3.aemeas_coneF γ
  rw [MoT.Pf.S17_N17_3b.coneField_eq, Measure.map_congr he]
  exact (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance

theorem curve_ae {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) : ∀ᵐ c ∂curveLaw γ, c.atArea ∧ Solid c.η :=
  t23_2 (γ ^ 2) (MoT.Sfc.flowing_sq hγ)

theorem coupled {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) : Coupled γ (mu γ) Prod.fst (fun e => toC e.2) := by
  have := prob_field γ
  have := MoT.Pf.S17_N17_3b.curve_prob hγ
  have : IsProbabilityMeasure ((curveLaw γ).map toM) :=
    (Measure.isProbabilityMeasure_map_iff meas_toM.aemeasurable).2 inferInstance
  have hsnd : (mu γ).map Prod.snd = (curveLaw γ).map toM := by
    unfold mu
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hfst : (mu γ).map Prod.fst = coneField γ (4 - γ ^ 2) := by
    unfold mu
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  refine ⟨by unfold mu; infer_instance, ⟨measurable_fst.aemeasurable, hfst⟩,
    ⟨(meas_toC.comp measurable_snd).aemeasurable, ?_⟩, ?_⟩
  · rw [show (fun e : PlaneField × C(ℝ, ℂ) => toC e.2) = toC ∘ Prod.snd from rfl,
      ← Measure.map_map meas_toC measurable_snd, hsnd, Measure.map_map meas_toC meas_toM]
    refine (Measure.map_congr ?_).trans Measure.map_id
    filter_upwards [curve_ae hγ] with c hc
    exact toC_toM hc.1.1.1
  · unfold mu
    exact indepFun_prod measurable_id meas_toC

/-- What holds on the canonical sample holds for every coupling. -/
theorem transfer {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) {G : PlaneField → Contour → Prop}
    (H : ∀ᵐ e ∂mu γ, G e.1 (toC e.2)) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField}
    {ξ : Ω → Contour} (hC : Coupled γ P h ξ) : ∀ᵐ x ∂P, G (h x) (ξ x) := by
  have := prob_field γ
  have := MoT.Pf.S17_N17_3b.curve_prob hγ
  have h1 : ∀ᵐ p ∂(coneField γ (4 - γ ^ 2)).prod (curveLaw γ), G p.1 p.2 := by
    have e : (coneField γ (4 - γ ^ 2)).prod ((curveLaw γ).map toM) =
        ((coneField γ (4 - γ ^ 2)).prod (curveLaw γ)).map (Prod.map id toM) := by
      rw [← Measure.map_prod_map _ _ measurable_id meas_toM, Measure.map_id]
    unfold mu at H
    rw [e] at H
    have H' := ae_of_ae_map (measurable_id.prodMap meas_toM).aemeasurable H
    have hc : ∀ᵐ p ∂(coneField γ (4 - γ ^ 2)).prod (curveLaw γ), Continuous p.2.η :=
      Measure.quasiMeasurePreserving_snd.ae ((curve_ae hγ).mono fun c hc => hc.1.1.1)
    filter_upwards [H', hc] with p hp hpc
    have e2 := toC_toM hpc
    simp only [Prod.map_fst, Prod.map_snd, id_eq, e2] at hp
    exact hp
  have := hC.prob
  have hmap : P.map (fun x => (h x, ξ x)) = (coneField γ (4 - γ ^ 2)).prod (curveLaw γ) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hC.field.1 hC.curve.1).1 hC.indep, hC.field.2, hC.curve.2]
  rw [← hmap] at h1
  exact ae_of_ae_map (hC.field.1.prodMk hC.curve.1) h1

/-! ## Facts on one sample -/

theorem curve_facts {ξ η : Contour} {τ : ℝ ≃o ℝ} (hr : ξ = retime η τ) (hA : ξ.atArea) (hS : Solid ξ.η) :
    Tendsto η.η (cocompact ℝ) (cocompact ℂ) ∧
      (∀ u v : ℝ, u < v → η.η '' Icc u v = closure (interior (η.η '' Icc u v))) ∧
      (∀ u v : ℝ, u < v → volume (η.η '' Iic u ∩ η.η '' Ici v) = 0) ∧
      ∀ u v : ℝ, ∀ x ∈ interior (η.η '' Icc u v),
        IsSimplyConnected (connectedComponentIn (interior (η.η '' Icc u v)) x) := by
  have he : η.η = ξ.η ∘ τ.symm := by
    funext t
    rw [hr]
    simp [retime]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hp : IsProperMap (ξ.η ∘ τ.symm) := (isProperMap_of_atArea hA).comp τ.symm.toHomeomorph.isProperMap
    rw [he]
    exact (isProperMap_iff_tendsto_cocompact.1 hp).2
  · rw [he]
    exact fun u v huv => hS.comp τ.symm u v huv
  · intro u v huv
    rw [he, image_comp, image_comp, OrderIso.image_Iic, OrderIso.image_Ici]
    exact volume_past_inter_future hA (τ.symm.monotone huv.le)
  · intro u v x hx
    rw [he, image_comp, OrderIso.image_Icc] at hx ⊢
    exact (t23_2_component hA hx).1

theorem goodWalks_mono {γ : ℝ} {h : PlaneField} {c : Contour} {S T : Set ℝ} (H : GoodWalks γ h c S) (hT : T ⊆ S) :
    GoodWalks γ h c T :=
  { single := fun t ht => H.single t (hT ht)
    ends := fun t ht => H.ends t (hT ht)
    frontier := fun t ht => H.frontier t (hT ht)
    merge := fun s hs t ht => H.merge s (hT hs) t (hT ht)
    between := fun s hs t ht => H.between s (hT hs) t (hT ht)
    common := fun t ht => H.common t (hT ht)
    simple := fun t ht => H.simple t (hT ht)
    other := fun s hs t ht => H.other s (hT hs) t (hT ht)
    same := fun s hs t ht => H.same s (hT hs) t (hT ht)
    tails := fun s hs t ht => H.tails s (hT hs) t (hT ht)
    low := fun hk s hs t ht => H.low hk s (hT hs) t (hT ht)
    lowMerge := fun hk s hs t ht => H.lowMerge hk s (hT hs) t (hT ht)
    weyl := fun f hf t ht => H.weyl f hf t (hT ht) }

theorem goodAt {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField}
    {ξ : Ω → Contour} (hC : Coupled γ P h ξ) (t : ℝ) :
    ∀ᵐ x ∂P, GoodWalks γ (h x) (quantumCurve γ (h x) (ξ x)) {t} := by
  have : NeZero (volume : Measure (Fin 0 → ℝ)) :=
    ⟨by rw [volume_pi, Measure.pi_of_empty]; exact Measure.dirac_ne_zero⟩
  filter_upwards [(MoT.Pf.S18_main.lemma18_1 γ hγ P h ξ hC (fun _ => 0) (fun _ => t) 0).1] with x hx
  obtain ⟨s, hs⟩ := hx.exists
  refine goodWalks_mono hs (singleton_subset_iff.2 ?_)
  exact Or.inl (Or.inr ⟨0, rfl⟩)

theorem ae_one_ne {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField}
    {ξ : Ω → Contour} (hC : Coupled γ P h ξ) :
    ∀ᵐ x ∂P, (quantumCurve γ (h x) (ξ x)).η 0 = 0 ∧ (quantumCurve γ (h x) (ξ x)).η 1 ≠ 0 := by
  filter_upwards [goodAt hγ hC 0, MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC] with x hx hq
  have h0 := hq.2.2.2.2.1
  refine ⟨h0, fun h1 => ?_⟩
  have hs := hx.single 0 rfl
  have : (1 : ℝ) ∈ (quantumCurve γ (h x) (ξ x)).η ⁻¹' {(quantumCurve γ (h x) (ξ x)).η 0} := by
    rw [mem_preimage, mem_singleton_iff, h1, h0]
  rw [hs] at this
  exact one_ne_zero (mem_singleton_iff.1 this)

theorem offMarks0 : offMarks ![(0 : ℂ)] = deletedPlane := by
  unfold offMarks deletedPlane
  congr 2
  simp

/-- What node 3.3 says of one field. -/
def Recovers (γ : ℝ) (Rec : (Fin 1 → ℂ) × Measure ℂ → PlaneField) (h : PlaneField) : Prop :=
  ∀ a b : ℂ, a ≠ 0 →
    let h' := chg γ ⊤ (fun z => a * z + b) h
    let p' := fun i => (![(0 : ℂ)] i - b) / a
    Rec (p', qArea γ (restrictField (offMarks p') h')) = h'

theorem exists_rec {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) :
    ∃ Rec : (Fin 1 → ℂ) × Measure ℂ → PlaneField, Measurable Rec ∧
      ∀ᵐ h ∂coneField γ (4 - γ ^ 2), Recovers γ Rec h := by
  obtain ⟨Rec, hm, hR⟩ := (anc_3_3 hγ).2 1
  have hW : (0 : ℝ) < 4 - γ ^ 2 := by nlinarith [hγ.1, hγ.2]
  have hM := ((anc_3_text_fields hγ).2.2.2.2.2.2.2 _ hW).1
  exact ⟨Rec, hm, hR ![0] _ hM⟩

theorem rec_eq {γ : ℝ} {h : PlaneField} {η : ℝ → ℂ} {Rec : (Fin 1 → ℂ) × Measure ℂ → PlaneField}
    (hR : Recovers γ Rec h) (hmov : Moves γ h) (harea : planeArea γ h = volume.map η) (hc : Continuous η)
    {c : ℂ} (hc0 : c ≠ 0) :
    Rec (![0], volume.map fun t => c⁻¹ * η t) = chg γ ⊤ (mulChart c) h := by
  have h1 := hR c 0 hc0
  have e1 : (fun z : ℂ => c * z + 0) = mulChart c := by
    funext z
    rw [add_zero]
    rfl
  have e2 : (fun i : Fin 1 => (![(0 : ℂ)] i - 0) / c) = ![0] := by
    funext i
    fin_cases i
    simp
  simp only [e1, e2] at h1
  have e3 : ∀ p : Fin 1 → ℂ, p = ![0] →
      qArea γ (restrictField (offMarks p) (chg γ ⊤ (mulChart c) h)) = planeArea γ (chg γ ⊤ (mulChart c) h) := by
    rintro p rfl
    have : ∀ U : Window, U = deletedPlane →
        qArea γ (restrictField U (chg γ ⊤ (mulChart c) h)) = planeArea γ (chg γ ⊤ (mulChart c) h) := by
      rintro U rfl
      rfl
    exact this _ offMarks0
  rw [e3 _ e2] at h1
  have e4 : planeArea γ (chg γ ⊤ (mulChart c) h) = volume.map fun t => c⁻¹ * η t := by
    refine Measure.ext fun B hB => ?_
    have hm : MeasurableSet (mulChart c '' B) :=
      (MeasurableEquiv.mulLeft₀ c hc0).measurableEmbedding.measurableSet_image.2 hB
    rw [Moves.area_chg hmov hc0 hB, harea, Measure.map_apply hc.measurable hm,
      Measure.map_apply (hc.measurable.const_mul _) hB]
    congr 1
    ext t
    constructor
    · rintro ⟨y, hy, e⟩
      show c⁻¹ * η t ∈ B
      rw [← e]
      show c⁻¹ * (c * y) ∈ B
      rwa [inv_mul_cancel_left₀ hc0]
    · intro ht
      exact ⟨_, ht, mul_inv_cancel_left₀ hc0 _⟩
  rwa [e4] at h1

theorem conf_top {c : ℂ} (hc : c ≠ 0) : Conf (mulChart c) ⊤ ⊤ :=
  ⟨(differentiable_id.const_mul c).differentiableOn, (mul_right_injective₀ hc).injOn, fun _ _ => trivial⟩

/-- Two charts of one field, both in the first-hit chart, differ by a rotation. -/
theorem norm_eq_of_chg {γ : ℝ} {h k : PlaneField} {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0)
    (he : chg γ ⊤ (mulChart u) h = chg γ ⊤ (mulChart v) k) (Hh : Rad γ h) (Hk : Rad γ k) : ‖u‖ = ‖v‖ := by
  have hv' : v⁻¹ ≠ 0 := inv_ne_zero hv
  have h1 : chg γ ⊤ (mulChart v⁻¹) (chg γ ⊤ (mulChart v) k) = k := by
    rw [chg_comp γ (conf_top hv) (conf_top hv')]
    have : mulChart v ∘ mulChart v⁻¹ = id := by
      funext z
      show v * (v⁻¹ * z) = z
      rw [mul_inv_cancel_left₀ hv]
    rw [this]
    exact chg_id γ k
  have h2 : k = chg γ ⊤ (mulChart (u * v⁻¹)) h := by
    rw [← h1, ← he, chg_comp γ (conf_top hu) (conf_top hv')]
    have : mulChart u ∘ mulChart v⁻¹ = mulChart (u * v⁻¹) := by
      funext z
      show u * (v⁻¹ * z) = u * v⁻¹ * z
      rw [mul_assoc]
    rw [this]
  rw [h2] at Hk
  have := rad_unique (mul_ne_zero hu hv') Hh Hk
  rw [norm_mul, norm_inv, ← div_eq_mul_inv] at this
  exact (div_eq_one_iff_eq (norm_ne_zero_iff.2 hv)).1 this

theorem loc_interval {η : ℝ → ℂ} (hc : Continuous η) : LocallyConnectedSpace (η '' Icc (-1 : ℝ) 1) := by
  have : LocallyConnectedSpace (Icc (-1 : ℝ) 1) := by
    have := (convex_Icc (-1 : ℝ) 1).locPathConnectedSpace
    infer_instance
  let g : Icc (-1 : ℝ) 1 → η '' Icc (-1 : ℝ) 1 := fun t => ⟨η t, mem_image_of_mem η t.2⟩
  have hg : Continuous g := (hc.comp continuous_subtype_val).subtype_mk _
  have hs : Function.Surjective g := by
    rintro ⟨_, t, ht, rfl⟩
    exact ⟨⟨t, ht⟩, rfl⟩
  exact (hg.isClosedMap.isQuotientMap hg hs).isCoinducing.locallyConnectedSpace

theorem meas_incr (a b : ℝ) : Measurable (incr a b) := by
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  exact ((continuous_eval_const (max a (min t b))).measurable).sub (continuous_eval_const a).measurable

/-! ## The functions of the pair, on the canonical sample -/

theorem canonical {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) {Rec : (Fin 1 → ℂ) × Measure ℂ → PlaneField}
    (hRec : ∀ᵐ h ∂coneField γ (4 - γ ^ 2), Recovers γ Rec h)
    {L : (ℚ → ℝ × ℝ) → C(ℝ, ℝ × ℝ)} (hL : ∀ z : C(ℝ, ℝ × ℝ), L (fun s : ℚ => z s) = z) :
    ∃ (G : C(ℝ, ℝ × ℝ) → C(ℝ, ℂ)) (N M : C(ℝ, ℝ × ℝ) → ℝ), Measurable G ∧ Measurable N ∧ Measurable M ∧
      ∀ᵐ e ∂mu γ,
        let η := quantumCurve γ e.1 (toC e.2)
        let z := L fun s : ℚ => lengthPair γ e.1 η s
        ⇑(G z) = (fun t => η.η t / η.η 1) ∧ N z = ‖η.η 1‖ ∧
          M z = ‖η.η 1‖ / ‖(normPair (denseSeq ℝ) 1 η.η).1‖ := by
  classical
  have hC := coupled hγ
  have := hC.prob
  obtain ⟨η, Z, hm, hc, hZ, hη, hZp⟩ := i23_1_versions γ hγ (mu γ) Prod.fst (fun e => toC e.2) hC
  have hq := MoT.Pf.S17_N17_3.quantum_clock γ hγ (mu γ) Prod.fst (fun e => toC e.2) hC
  have har := MoT.Pf.S17_N17_3.n17_3_area γ hγ (mu γ) Prod.fst (fun e => toC e.2) hC
  have hone := ae_one_ne hγ hC
  have hcur : ∀ᵐ e ∂mu γ, (toC e.2).atArea ∧ Solid (toC e.2).η := by
    refine ae_of_ae_map (p := fun c : Contour => c.atArea ∧ Solid c.η) hC.curve.1 ?_
    rw [hC.curve.2]
    exact curve_ae hγ
  have hfield : ∀ᵐ e ∂mu γ, Recovers γ Rec e.1 ∧ Moves γ e.1 ∧ Rad γ e.1 := by
    refine ae_of_ae_map (p := fun h : PlaneField => Recovers γ Rec h ∧ Moves γ h ∧ Rad γ h) hC.field.1 ?_
    rw [hC.field.2]
    filter_upwards [hRec, MoT.Pf.S17_N7.ae_moves hγ, ae_rad γ] with h h1 h2 h3 using ⟨h1, h2, h3⟩
  obtain ⟨σ, r, -, -, H⟩ := MoT.Pf.S19_N7.thm19_3 γ hγ
  have H' := H (mu γ) Prod.fst (fun e => toC e.2) hC
  have hlen : ∀ᵐ e ∂mu γ, lengthPair γ e.1 (quantumCurve γ e.1 (toC e.2)) = ⇑(Z e) := by
    filter_upwards [hZp] with e he
    exact lengthPair_eq he
  have h0 : ∀ᵐ e ∂mu γ, Z e 0 = 0 := by
    filter_upwards [H'.2.2.1 0, hlen] with e he hl
    refine coord_ext fun i => ?_
    have := he i
    rw [increment_self, hl] at this
    rw [this]
    cases i <;> rfl
  have hF : ∀ᵐ e ∂mu γ, ∀ s s', η e s = η e s' ↔ (s, s') ∈ (fun z : C(ℝ, ℝ × ℝ) => linkRel z univ) (Z e) := by
    filter_upwards [MoT.Pf.S21_F4.n21_F4 γ hγ (mu γ) Prod.fst (fun e => toC e.2) hC, hlen, hη] with e he hl h1 s s'
    obtain ⟨z, hz, hz', -⟩ := he
    have : z = Z e := DFunLike.coe_injective (hz.trans hl)
    rw [h1, ← this]
    exact hz' s s'
  have hfacts : ∀ᵐ e ∂mu γ, Tendsto (η e) (cocompact ℝ) (cocompact ℂ) ∧ Function.Surjective (η e) ∧
      (∀ u v : ℝ, u < v → η e '' Icc u v = closure (interior (η e '' Icc u v))) ∧
      (∀ u v : ℝ, u < v → volume (η e '' Iic u ∩ η e '' Ici v) = 0) ∧
      (∀ u v : ℝ, ∀ x ∈ interior (η e '' Icc u v),
        IsSimplyConnected (connectedComponentIn (interior (η e '' Icc u v)) x)) ∧
      (η e '' Icc (-1 : ℝ) 1).Nontrivial := by
    filter_upwards [hq, hcur, hη, hone] with e he hce h1 h01
    obtain ⟨-, -, hsurj, -, -, τ, -, -, hr⟩ := he
    obtain ⟨a, b, c, d⟩ := curve_facts hr hce.1 hce.2
    rw [h1]
    refine ⟨a, hsurj, b, c, d, _, ⟨0, by norm_num, rfl⟩, _, ⟨1, by norm_num, rfl⟩, ?_⟩
    rw [h01.1]
    exact h01.2.symm
  have hrem : ∀ t : ℝ, ∀ᵐ e ∂mu γ, LocRemHomeo {η e t}ᶜ (η e '' Iic t ∩ η e '' Ici t) := by
    intro t
    have h121 := (anc_12_1 (MoT.Sfc.flowing_sq hγ)).2 (2 - γ ^ 2) (by nlinarith [hγ.1, hγ.2])
    filter_upwards [MoT.Pf.S23_I3.i23_3 γ hγ (mu γ) Prod.fst (fun e => toC e.2) hC h121 hq
      (goodAt hγ hC) (fun t => MoT.Pf.S17_main.thm17_1 γ hγ (mu γ) Prod.fst (fun e => toC e.2) hC t) t, hη] with e he h1
    rw [h1]
    exact LocRem.homeo he.2.1
  have hI1 : ∀ (c : ℝ) (A B : ℕ → ℝ × ℝ), (∀ m, (A m).1 < (A m).2 ∧ (A m).2 ≤ c) →
      (∀ m, c ≤ (B m).1 ∧ (B m).1 < (B m).2) →
      IndepFun (fun e m => xRec ((↑) : ℚ → ℝ) (A m).1 (A m).2 (η e) (Z e))
        (fun e m => xRec ((↑) : ℚ → ℝ) (B m).1 (B m).2 (η e) (Z e)) (mu γ) := by
    intro c A B hA hB
    exact i23_1 ((↑) : ℚ → ℝ) γ hγ (mu γ) Prod.fst (fun e => toC e.2) hC
      (fun c => MoT.Pf.S19_mainA.prop19_1 γ hγ (mu γ) Prod.fst (fun e => toC e.2) hC c)
      (fun a s => H'.2.2.2 a s)
      (fun a b c s hab hs => _root_.i23_1_read ((↑) : ℚ → ℝ) γ hγ (mu γ) Prod.fst (fun e => toC e.2) hC
        a b c s hab hs ((MoT.Anc.anc_3_1 hγ).2.2.1 hWin))
      η hη Z hZp c A B hA hB
  have hC4 : ∀ T : ℝ, 0 < T → ∀ (N : ℕ → ℕ) (t : (n : ℕ) → Fin (N n + 1) → ℝ),
      (∀ n, Monotone (t n)) → (∀ n, t n 0 = -T) → (∀ n, t n (Fin.last (N n)) = T) →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i : Fin (N n), t n i.succ - t n i.castSucc ≤ ε) →
      let S : ℕ → PlaneField × C(ℝ, ℂ) → ℝ := fun n e => ∑ i : Fin (N n),
        (Metric.diam (η e '' Icc (t n i.castSucc) (t n i.succ)) / capacity (denseSeq ℝ) T (η e)) ^ 3
      (∀ n, AEMeasurable (S n) (mu γ)) ∧ Tendsto (fun n => ∫⁻ e, ENNReal.ofReal (S n e) ∂mu γ) atTop (𝓝 0) := by
    intro T hT N t hmono ht0 ht1 hmesh S
    have h4 := MoT.Pf.S23_C4.c4_sum_cubes γ hγ (mu γ) Prod.fst (fun e => toC e.2) hC T hT (denseSeq ℝ)
      (denseRange_denseSeq ℝ) N t hmono ht0 ht1 hmesh
    have hS : ∀ n, S n =ᵐ[mu γ] fun e => ∑ i : Fin (N n),
        (Metric.diam ((quantumCurve γ e.1 (toC e.2)).η '' Icc (t n i.castSucc) (t n i.succ)) /
          capacity (denseSeq ℝ) T (quantumCurve γ e.1 (toC e.2)).η) ^ 3 := by
      intro n
      filter_upwards [hη] with e h1
      simp only [S, h1]
    refine ⟨fun n => (h4.1 n).congr (hS n).symm, h4.2.congr fun n => ?_⟩
    refine lintegral_congr_ae ?_
    filter_upwards [hS n] with e he
    rw [he]
  -- the records of the intervals are functions of the increments
  have hrec : ∀ a b : ℝ, ∃ Φ : C(ℝ, ℝ × ℝ) → (ℚ × ℚ × ℚ → OnePoint ℂ), Measurable Φ ∧
      (a < b → ∀ᵐ e ∂mu γ, intervalRec ((↑) : ℚ → ℝ) a b (η e) = Φ (incr a b (Z e))) := by
    intro a b
    by_cases hab : a < b
    · obtain ⟨Φ, hΦ, h1⟩ := MoT.Pf.S23_T8.t23_8 (mu γ) ((↑) : ℚ → ℝ) Rat.denseRange_cast (denseSeq ℝ)
        (denseRange_denseSeq ℝ) η hm hc Z hZ h0 (hfacts.mono fun e he => he.1) (hfacts.mono fun e he => he.2.1)
        (hfacts.mono fun e he => he.2.2.1) (hfacts.mono fun e he => he.2.2.2.1)
        (hfacts.mono fun e he => he.2.2.2.2.1) (fun z => linkRel z univ) hF hI1 hrem hC4 a b hab
      exact ⟨Φ, hΦ, fun _ => h1⟩
    · exact ⟨fun _ _ => OnePoint.infty, measurable_const, fun h => absurd h hab⟩
  choose Φr hΦm hΦ using hrec
  -- the normalized curve
  set t : Fin (1 + 1) → ℝ := ![-1, 1] with ht
  have htm : StrictMono t := Fin.strictMono_iff_lt_succ.2 fun i => by
    fin_cases i
    show (-1 : ℝ) < 1
    norm_num
  have ht0 : t 0 = -1 := rfl
  have ht1 : t (Fin.last 1) = 1 := rfl
  obtain ⟨Ψ, hΨm, hΨ⟩ := MoT.Pf.S23_T5b.t23_5b (mu γ) ((↑) : ℚ → ℝ) Rat.denseRange_cast (denseSeq ℝ)
    (denseRange_denseSeq ℝ) 1 η hm hc Z hZ h0 (hfacts.mono fun e he => he.1) (hfacts.mono fun e he => he.2.1)
    (hfacts.mono fun e he => he.2.2.2.2.1) (hfacts.mono fun e he => he.2.2.2.2.2) (fun z => linkRel z univ) hF
    t htm ht0 ht1 (fun i => hrem (t i))
  set rc : ℝ → ℝ → C(ℝ, ℝ × ℝ) → (ℚ × ℚ × ℚ → OnePoint ℂ) × C(ℝ, ℝ × ℝ) :=
    fun a b z => (Φr a b (incr a b z), incr a b z) with hrc
  have hrcm : ∀ a b, Measurable (rc a b) := fun a b =>
    ((hΦm a b).comp (meas_incr a b)).prodMk (meas_incr a b)
  set Θ : C(ℝ, ℝ × ℝ) → C(ℝ, ℂ) := fun z => Ψ (fun i => rc (t i.castSucc) (t i.succ) z,
    fun m => rc (t 0 - (m + 1)) (t 0) z, fun m => rc (t (Fin.last 1)) (t (Fin.last 1) + (m + 1)) z) with hΘ
  have hΘm : Measurable Θ := hΨm.comp ((measurable_pi_iff.2 fun i => hrcm _ _).prodMk
    ((measurable_pi_iff.2 fun m => hrcm _ _).prodMk (measurable_pi_iff.2 fun m => hrcm _ _)))
  have hx : ∀ a b : ℝ, a < b → ∀ᵐ e ∂mu γ, xRec ((↑) : ℚ → ℝ) a b (η e) (Z e) = rc a b (Z e) := by
    intro a b hab
    filter_upwards [hΦ a b hab] with e he
    exact Prod.ext he rfl
  have hΘae : ∀ᵐ e ∂mu γ, ⇑(Θ (Z e)) = normCurve (denseSeq ℝ) 1 (η e) := by
    have x1 : ∀ᵐ e ∂mu γ, ∀ i : Fin 1, xRec ((↑) : ℚ → ℝ) (t i.castSucc) (t i.succ) (η e) (Z e) =
        rc (t i.castSucc) (t i.succ) (Z e) :=
      ae_all_iff.2 fun i => hx _ _ (htm Fin.castSucc_lt_succ)
    have x2 : ∀ᵐ e ∂mu γ, ∀ m : ℕ, xRec ((↑) : ℚ → ℝ) (t 0 - (m + 1)) (t 0) (η e) (Z e) =
        rc (t 0 - (m + 1)) (t 0) (Z e) :=
      ae_all_iff.2 fun m => hx _ _ (sub_lt_self _ (by positivity))
    have x3 : ∀ᵐ e ∂mu γ, ∀ m : ℕ, xRec ((↑) : ℚ → ℝ) (t (Fin.last 1)) (t (Fin.last 1) + (m + 1)) (η e) (Z e) =
        rc (t (Fin.last 1)) (t (Fin.last 1) + (m + 1)) (Z e) :=
      ae_all_iff.2 fun m => hx _ _ (lt_add_of_pos_right _ (by positivity))
    filter_upwards [hΨ, x1, x2, x3] with e he h1 h2 h3
    rw [← he, hΘ]
    simp only [h1, h2, h3]
  set G : C(ℝ, ℝ × ℝ) → C(ℝ, ℂ) := fun z =>
    ⟨fun s => (Θ z s - Θ z 0) / (Θ z 1 - Θ z 0), by fun_prop⟩ with hG
  set M : C(ℝ, ℝ × ℝ) → ℝ := fun z => ‖Θ z 1 - Θ z 0‖ with hM
  have hev : ∀ s : ℝ, Measurable fun z => Θ z s := fun s => (continuous_eval_const s).measurable.comp hΘm
  have hGm : Measurable G := ContinuousMap.measurable_iff_eval.2 fun s =>
    ((hev s).sub (hev 0)).div ((hev 1).sub (hev 0))
  have hMm : Measurable M := ((hev 1).sub (hev 0)).norm
  -- the normalized curve, the curve over its value at one, and the capacity
  have hnorm : ∀ᵐ e ∂mu γ, ⇑(G (Z e)) = (fun s => η e s / η e 1) ∧ M (Z e) = ‖η e 1‖ / ‖(normPair (denseSeq ℝ) 1 (η e)).1‖ ∧
      η e 1 ≠ 0 := by
    filter_upwards [hΘae, hfacts, hone, hη] with e he hf h01 h1
    have hz : η e 0 = 0 := by rw [h1]; exact h01.1
    have hz1 : η e 1 ≠ 0 := by rw [h1]; exact h01.2
    have hA := (MoT.Pf.S23_T8.normalized_bound (denseRange_denseSeq ℝ) (hc e) hf.2.1 hf.2.2.2.2.2).1
    have hd : ∀ s, Θ (Z e) s - Θ (Z e) 0 = η e s / (normPair (denseSeq ℝ) 1 (η e)).1 := by
      intro s
      rw [congr_fun he s, congr_fun he 0]
      simp only [normCurve, hz]
      ring
    refine ⟨funext fun s => ?_, ?_, hz1⟩
    · show (Θ (Z e) s - Θ (Z e) 0) / (Θ (Z e) 1 - Θ (Z e) 0) = η e s / η e 1
      rw [hd, hd, div_div_div_cancel_right₀ hA]
    · show ‖Θ (Z e) 1 - Θ (Z e) 0‖ = _
      rw [hd, norm_div]
  -- the modulus of the value at one
  have hfld : ∀ᵐ e ∂mu γ, Rec (![0], volume.map (G (Z e))) = chg γ ⊤ (mulChart (η e 1)) e.1 ∧ η e 1 ≠ 0 ∧
      Rad γ e.1 := by
    filter_upwards [hnorm, hfield, har, hη] with e he hf ha h1
    have harea : planeArea γ e.1 = volume.map (η e) := by rw [h1]; exact ha.1
    have := rec_eq hf.1 hf.2.1 harea (hc e) he.2.2
    have e1 : (fun s => (η e 1)⁻¹ * η e s) = ⇑(G (Z e)) := by
      rw [he.1]
      funext s
      rw [inv_mul_eq_div]
    rw [e1] at this
    exact ⟨this, he.2.2, hf.2.2⟩
  obtain ⟨N, hNm, hN⟩ := MoT.Pf.S23_T5b.exists_measurable_of_determined (mu γ) Z hZ (fun e => ‖η e 1‖)
    (hm 1).norm (measurableSet_eq_fun (hZ.comp measurable_snd) measurable_fst) _ hfld (by
      intro e e' ⟨h1, hu, hR⟩ ⟨h2, hv, hR'⟩ hZe
      rw [hZe, h2] at h1
      exact norm_eq_of_chg hu hv h1.symm hR hR')
  refine ⟨G, N, M, hGm, hNm, hMm, ?_⟩
  filter_upwards [hnorm, hN, hη, hlen] with e he hn h1 hl
  have hz : (L fun s : ℚ => lengthPair γ e.1 (quantumCurve γ e.1 (toC e.2)) s) = Z e := by
    rw [hl]
    exact hL (Z e)
  simp only [hz, ← h1]
  exact ⟨he.1, hn, he.2.1⟩

/-! ## The theorem -/

/-- The curve `r • G z`. -/
def scaled (G : C(ℝ, ℝ × ℝ) → C(ℝ, ℂ)) (r : C(ℝ, ℝ × ℝ) → ℝ) (z : C(ℝ, ℝ × ℝ)) : C(ℝ, ℂ) :=
  ⟨fun s => (r z : ℂ) * G z s, by fun_prop⟩

/-- The field and the curve built from the pair. -/
def built (Rec : (Fin 1 → ℂ) × Measure ℂ → PlaneField) (L : (ℚ → ℝ × ℝ) → C(ℝ, ℝ × ℝ))
    (G : C(ℝ, ℝ × ℝ) → C(ℝ, ℂ)) (r : C(ℝ, ℝ × ℝ) → ℝ) (f : ℝ → ℝ × ℝ) : PlaneField × Contour :=
  let w := scaled G r (L fun s : ℚ => f s)
  (Rec (![0], volume.map w), toC w)

theorem meas_built {Rec : (Fin 1 → ℂ) × Measure ℂ → PlaneField} {L : (ℚ → ℝ × ℝ) → C(ℝ, ℝ × ℝ)}
    {G : C(ℝ, ℝ × ℝ) → C(ℝ, ℂ)} {r : C(ℝ, ℝ × ℝ) → ℝ} (hRec : Measurable Rec) (hL : Measurable L)
    (hG : Measurable G) (hr : Measurable r) : Measurable (built Rec L G r) := by
  have hw : Measurable fun z => scaled G r z := ContinuousMap.measurable_iff_eval.2 fun s =>
    (Complex.measurable_ofReal.comp hr).mul ((continuous_eval_const s).measurable.comp hG)
  have hmap : Measurable fun z => (volume : Measure ℝ).map (scaled G r z) := by
    refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    have hj : Measurable fun p : C(ℝ, ℝ × ℝ) × ℝ => scaled G r p.1 p.2 :=
      continuous_eval.measurable.comp ((hw.comp measurable_fst).prodMk measurable_snd)
    have : (fun z => (volume : Measure ℝ).map (scaled G r z) B) =
        fun z => volume (Prod.mk z ⁻¹' ((fun p : C(ℝ, ℝ × ℝ) × ℝ => scaled G r p.1 p.2) ⁻¹' B)) := by
      funext z
      rw [Measure.map_apply (scaled G r z).continuous.measurable hB]
      rfl
    rw [this]
    exact measurable_measure_prodMk_left (hj hB)
  have hf : Measurable fun f : ℝ → ℝ × ℝ => L fun s : ℚ => f s :=
    hL.comp (measurable_pi_iff.2 fun s => measurable_pi_apply _)
  exact (hRec.comp (measurable_const.prodMk (hmap.comp hf))).prodMk (meas_toC.comp (hw.comp hf))

theorem similar_eq {γ : ℝ} {h : PlaneField} {c : Contour} {Rec : (Fin 1 → ℂ) × Measure ℂ → PlaneField}
    (hR : Recovers γ Rec h) (hmov : Moves γ h) (harea : planeArea γ h = volume.map c.η) (hc : Continuous c.η)
    {b : ℂ} (hb : b ≠ 0) {w : C(ℝ, ℂ)} (hw : ∀ s, b * c.η s = w s) :
    similar γ b (h, c) = (Rec (![0], volume.map w), toC w) := by
  have h1 := rec_eq hR hmov harea hc (inv_ne_zero hb)
  have e : (fun s => (b⁻¹)⁻¹ * c.η s) = ⇑w := by
    funext s
    rw [inv_inv]
    exact hw s
  rw [e] at h1
  refine Prod.ext h1.symm ?_
  show dilate b c = toC w
  unfold dilate toC
  congr 1
  funext s
  exact hw s

theorem conj_div_norm {u : ℂ} (hu : u ≠ 0) : (starRingEnd ℂ) u / (‖u‖ : ℂ) = (‖u‖ : ℂ) / u := by
  have hn : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hu)
  rw [div_eq_div_iff hn hu, Complex.conj_mul', sq]

theorem both (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2) :
    (∃ Φ : (ℝ → ℝ × ℝ) → PlaneField × Contour, Measurable Φ ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
        let η := fun x => quantumCurve γ (h x) (ξ x)
        let Z := fun x => lengthPair γ (h x) (η x)
        ∀ᵐ x ∂P, (η x).η 1 ≠ 0 ∧
          similar γ ((starRingEnd ℂ) ((η x).η 1) / (‖(η x).η 1‖ : ℂ)) (h x, η x) = Φ (Z x)) ∧
    ∃ Φ : (ℝ → ℝ × ℝ) → PlaneField × Contour, Measurable Φ ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
        let η := fun x => quantumCurve γ (h x) (ξ x)
        let Z := fun x => lengthPair γ (h x) (η x)
        ∀ᵐ x ∂P, ∃ r : ℝ, HasCap ((η x).interval (-1) 1) r ∧
          similar γ (((r⁻¹ : ℝ) : ℂ) * ((starRingEnd ℂ) ((η x).η 1) / (‖(η x).η 1‖ : ℂ))) (h x, η x) =
            Φ (Z x) := by
  obtain ⟨Rec, hRm, hRec⟩ := exists_rec hγ
  obtain ⟨L, hLm, hL⟩ := MoT.Sec23.exists_of_rat
  obtain ⟨G, N, M, hGm, hNm, hMm, hcan⟩ := canonical hγ hRec hL
  have H := fun {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour}
      (hC : Coupled γ P h ξ) => transfer hγ (G := fun h c =>
        let η := quantumCurve γ h c
        let z := L fun s : ℚ => lengthPair γ h η s
        ⇑(G z) = (fun t => η.η t / η.η 1) ∧ N z = ‖η.η 1‖ ∧
          M z = ‖η.η 1‖ / ‖(normPair (denseSeq ℝ) 1 η.η).1‖) hcan hC
  have hpt : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour),
      Coupled γ P h ξ → ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
        let z := L fun s : ℚ => lengthPair γ (h x) η s
        η.η 1 ≠ 0 ∧ Continuous η.η ∧ Function.Surjective η.η ∧ η.η 0 = 0 ∧ Recovers γ Rec (h x) ∧ Moves γ (h x) ∧
          planeArea γ (h x) = volume.map η.η ∧ ⇑(G z) = (fun t => η.η t / η.η 1) ∧ N z = ‖η.η 1‖ ∧
          M z = ‖η.η 1‖ / ‖(normPair (denseSeq ℝ) 1 η.η).1‖ := by
    intro Ω _ P h ξ hC
    have hfield : ∀ᵐ x ∂P, Recovers γ Rec (h x) ∧ Moves γ (h x) := by
      refine ae_of_ae_map (p := fun k : PlaneField => Recovers γ Rec k ∧ Moves γ k) hC.field.1 ?_
      rw [hC.field.2]
      filter_upwards [hRec, MoT.Pf.S17_N7.ae_moves hγ] with k h1 h2 using ⟨h1, h2⟩
    filter_upwards [H hC, hfield, ae_one_ne hγ hC, MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC,
      MoT.Pf.S17_N17_3.n17_3_area γ hγ P h ξ hC] with x hx hf h01 hq ha
    exact ⟨h01.2, hq.2.1.1, hq.2.2.1, h01.1, hf.1, hf.2, ha.1, hx⟩
  refine ⟨⟨built Rec L G N, meas_built hRm hLm hGm hNm, ?_⟩,
    ⟨built Rec L G M, meas_built hRm hLm hGm hMm, ?_⟩⟩
  · intro Ω _ P h ξ hC
    intro η Z
    filter_upwards [hpt P h ξ hC] with x hx
    obtain ⟨h1, hc, -, -, hR, hmov, harea, hG, hN, -⟩ := hx
    refine ⟨h1, ?_⟩
    have hn : (‖(η x).η 1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h1)
    rw [conj_div_norm h1]
    refine similar_eq hR hmov harea hc (div_ne_zero hn h1) fun s => ?_
    show _ = (N _ : ℂ) * G _ s
    rw [hN, congr_fun hG s]
    show (‖(η x).η 1‖ : ℂ) / (η x).η 1 * (η x).η s = (‖(η x).η 1‖ : ℂ) * ((η x).η s / (η x).η 1)
    ring
  · intro Ω _ P h ξ hC
    intro η Z
    filter_upwards [hpt P h ξ hC] with x hx
    obtain ⟨h1, hc, hs, h0, hR, hmov, harea, hG, -, hM⟩ := hx
    have hnt : ((η x).η '' Icc (-1 : ℝ) 1).Nontrivial := by
      refine ⟨_, ⟨0, by norm_num, rfl⟩, _, ⟨1, by norm_num, rfl⟩, ?_⟩
      show (η x).η 0 ≠ (η x).η 1
      rw [show (η x).η 0 = 0 from h0]
      exact Ne.symm h1
    have hA := (MoT.Pf.S23_T8.normalized_bound (denseRange_denseSeq ℝ) hc hs hnt).1
    obtain ⟨F, hF, -⟩ := MoT.Pf.S23_T5a.exists_data (denseRange_denseSeq ℝ) (T := 1) hc hs hnt
      (Homeomorph.refl ℂ) (η' := (η x).η) (fun _ => rfl) differentiableOn_id
    set r : ℝ := ‖(normPair (denseSeq ℝ) 1 (η x).η).1‖ with hr
    have hr0 : 0 < r := norm_pos_iff.2 hA
    have hcap : HasCap ((η x).interval (-1) 1) r := by
      refine MoT.Pf.S23_T9c.hasCap_of_isNormalizer (isCompact_Icc.image hc)
        ((isConnected_Icc (by norm_num : (-1 : ℝ) ≤ 1)).image _ hc.continuousOn) (loc_interval hc) hnt
        (z := F (2 : ℝ)) ⟨F, hF, 2, by norm_num, rfl⟩
    refine ⟨r, hcap, ?_⟩
    have hn : (‖(η x).η 1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h1)
    rw [conj_div_norm h1]
    refine similar_eq hR hmov harea hc
      (mul_ne_zero (Complex.ofReal_ne_zero.2 (inv_ne_zero hr0.ne')) (div_ne_zero hn h1)) fun s => ?_
    show _ = (M _ : ℂ) * G _ s
    rw [hM, congr_fun hG s]
    show ((r⁻¹ : ℝ) : ℂ) * ((‖(η x).η 1‖ : ℂ) / (η x).η 1) * (η x).η s =
      ((‖(η x).η 1‖ / r : ℝ) : ℂ) * ((η x).η s / (η x).η 1)
    push_cast
    ring

theorem t23_9 (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2) :
    ∃ Φ : (ℝ → ℝ × ℝ) → PlaneField × Contour, Measurable Φ ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
        let η := fun x => quantumCurve γ (h x) (ξ x)
        let Z := fun x => lengthPair γ (h x) (η x)
        ∀ᵐ x ∂P, (η x).η 1 ≠ 0 ∧
          similar γ ((starRingEnd ℂ) ((η x).η 1) / (‖(η x).η 1‖ : ℂ)) (h x, η x) = Φ (Z x) :=
  (both γ hγ).1

theorem t23_9_cap (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2) :
    ∃ Φ : (ℝ → ℝ × ℝ) → PlaneField × Contour, Measurable Φ ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
        let η := fun x => quantumCurve γ (h x) (ξ x)
        let Z := fun x => lengthPair γ (h x) (η x)
        ∀ᵐ x ∂P, ∃ r : ℝ, HasCap ((η x).interval (-1) 1) r ∧
          similar γ (((r⁻¹ : ℝ) : ℂ) * ((starRingEnd ℂ) ((η x).η 1) / (‖(η x).η 1‖ : ℂ))) (h x, η x) =
            Φ (Z x) :=
  (both γ hγ).2

end MoT.Pf.S23_T9
