import MoT.Num.N23_4_Rotate
import MoT.FullEE
import MoT.Pf.S19_AtTime
import MoT.S26TRAD
import MoT.Pf.S17_N17_2b
import MoT.S03F3
import MoT.S04C1A
import MoT.SRO3A
import MoT.S08KC

/-!
# Proposition 23.4: the two relations of the contour do not see a rotation

The field is turned with the curve. The law of the cone field does not change (the radial part depends on the modulus only,
the law of the lateral field is invariant), so the turned pair is again a coupling. The quantum area, the clock, the walks and
their lengths are those of the first pair, turned.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Classical

namespace MoT.N23.Turn

open MoT MoT.Sfc IGBlueprint.Lib

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} {u : ℂ}

theorem unit_ne (hu : ‖u‖ = 1) : u ≠ 0 := fun h => by rw [h, norm_zero] at hu; exact zero_ne_one hu

theorem unit_inv (hu : ‖u‖ = 1) : ‖u⁻¹‖ = 1 := by rw [norm_inv, hu, inv_one]

theorem measurable_chg_unit (γ : ℝ) {v : ℂ} (hv : v ≠ 0) : Measurable fun g : PlaneField => chg γ ⊤ (mulChart v) g := by
  have e : (fun g : PlaneField => chg γ ⊤ (mulChart v) g) =
      (fun p : ℂ × PlaneField => chg γ ⊤ (mulChart (if p.1 = 0 then 1 else p.1)) p.2) ∘ fun g => (v, g) := by
    funext g
    simp only [Function.comp, if_neg hv]
  rw [e]
  exact (MoT.Pf.S17_N7.measurable_chg_mul γ).comp (measurable_const.prodMk measurable_id)

/-- The law of the cone field does not change under a rotation. -/
theorem coneField_unit (hγ : γ ∈ Ioo 0 2) {v : ℂ} (hv : ‖v‖ = 1) :
    (coneField γ (4 - γ ^ 2)).map (fun g => chg γ ⊤ (mulChart v) g) = coneField γ (4 - γ ^ 2) := by
  have hv0 := unit_ne hv
  have hW : (0 : ℝ) < 4 - γ ^ 2 := by nlinarith [hγ.1, hγ.2]
  set d := coneDrift γ (4 - γ ^ 2) with hd
  have hd0 : 0 ≤ d := by rw [hd]; unfold coneDrift; exact div_nonneg hW.le (by linarith [hγ.1])
  set F : TwoSided × PlaneField → PlaneField := fun p => radField γ (firstHit 1 d p.1) p.2 with hF
  set T : PlaneField → PlaneField := MoT.S03F1.comp ⊤ fun z => v * z with hT
  have hT' := MoT.S03F3.symm_plane.1 v hv0
  have hcone : coneField γ (4 - γ ^ 2) = (twoSided.prod (gaussField ⊤ latC)).map F := rfl
  have hFm : AEMeasurable F (twoSided.prod (gaussField ⊤ latC)) := MoT.S08K.cone_meas γ (4 - γ ^ 2)
  have hprod : (twoSided.prod (gaussField ⊤ latC)).map (Prod.map id T) = twoSided.prod (gaussField ⊤ latC) := by
    have h1 : MeasurePreserving T (gaussField ⊤ latC) (gaussField ⊤ latC) :=
      ⟨MoT.S03F1.measurable_comp (conf_mul_plane hv0), hT'.2⟩
    exact ((MeasurePreserving.id twoSided).prod h1).map_eq
  have key : ∀ᵐ p ∂twoSided.prod (gaussField ⊤ latC), chg γ ⊤ (mulChart v) (F p) = F (Prod.map id T p) := by
    have h1 : ∀ᵐ p ∂twoSided.prod (gaussField ⊤ latC), MoT.S06O2.GoodTwo p.1 :=
      Measure.quasiMeasurePreserving_fst.ae MoT.S06O2.ae_goodTwo
    filter_upwards [h1] with p hp
    have hX : MoT.S06O2.GoodPath (firstHit 1 d p.1) := MoT.SRO3.firstHit_good zero_le_one d hp
    refine MoT.S04C1.chg_rad (conf_mul_plane hv0) hX hX (fun z _ _ => ?_) p.2
    have e1 : corr γ (mulChart v) z = 0 := by
      have : deriv (mulChart v) z = v := by
        unfold mulChart
        rw [deriv_const_mul_field, deriv_id'', mul_one]
      unfold corr
      rw [this, hv, Real.log_one, mul_zero]
    have e2 : ‖mulChart v z‖ = ‖z‖ := by
      unfold mulChart
      rw [norm_mul, hv, one_mul]
    rw [e1, add_zero]
    unfold MoT.SRO3.rad
    rw [e2]
  have hc := measurable_chg_unit γ hv0
  rw [hcone, AEMeasurable.map_map_of_aemeasurable hc.aemeasurable hFm,
    Measure.map_congr (show ((fun g => chg γ ⊤ (mulChart v) g) ∘ F) =ᵐ[_] F ∘ Prod.map id T from key)]
  have hFm' : AEMeasurable F ((twoSided.prod (gaussField ⊤ latC)).map (Prod.map id T)) := by rw [hprod]; exact hFm
  have hTm : AEMeasurable (Prod.map id T) (twoSided.prod (gaussField ⊤ latC)) :=
    measurable_fst.aemeasurable.prodMk (AEMeasurable.comp_snd hT'.1)
  rw [← AEMeasurable.map_map_of_aemeasurable hFm' hTm, hprod]

/-- The turned pair is again a coupling. -/
theorem coupled_turn (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) (θ : ℝ) {v : ℂ} (hv : ‖v‖ = 1) :
    Coupled γ P (fun x => chg γ ⊤ (mulChart v) (h x)) (fun x => MoT.Sfc.rotate θ (ξ x)) := by
  have hc := measurable_chg_unit γ (unit_ne hv)
  have hr := measurable_rotate θ
  refine ⟨hC.prob, ⟨hc.comp_aemeasurable hC.field.1, ?_⟩, ⟨hr.comp_aemeasurable hC.curve.1, ?_⟩, ?_⟩
  · have e := AEMeasurable.map_map_of_aemeasurable hc.aemeasurable hC.field.1
    refine e.symm.trans ?_
    rw [hC.field.2]
    exact coneField_unit hγ hv
  · have e := AEMeasurable.map_map_of_aemeasurable hr.aemeasurable hC.curve.1
    refine e.symm.trans ?_
    rw [hC.curve.2]
    exact n23_4_rotate_law hγ θ
  · exact hC.indep.comp hc hr

/-! ### The walks and the increments of length -/

/-- The multiplication by `u` on the sphere. -/
def mulS (hu : u ≠ 0) : Sph ≃ₜ Sph := (Homeomorph.mulLeft₀ u hu).onePointCongr

theorem mulS_coe (hu : u ≠ 0) : ⇑(mulS hu) = atInfinity fun z => u * z := by
  funext x
  cases x using OnePoint.rec <;> rfl

theorem areaTime_turn (hu : ‖u‖ = 1) {c : Contour} (hc : c.areaTime) : (dilate u c).areaTime := by
  have h1 := MoT.Full.time_dilate (μ := volume) hc (unit_ne hu)
  have h2 : (volume : Measure ℂ).map (fun z => u * z) = volume :=
    (rotation ⟨u, mem_sphere_zero_iff_norm.2 hu⟩).measurePreserving.map_eq
  rwa [h2] at h1

/-- The walks of `u η` at `t` are those of `η` at `t`, times `u`. -/
theorem walk_turn {k t : ℝ} {c : Contour} (hu : ‖u‖ = 1) (h1 : MoT.S26TRA.Clockable (reroot c t))
    (g : rootWalks k (clocked volume (dilate u (clocked volume (reroot c t)))) =
      ((rootWalks k (clocked volume (reroot c t))).1.map (atInfinity fun z => u * z),
        (rootWalks k (clocked volume (reroot c t))).2.map (atInfinity fun z => u * z))) (i : Side) :
    walk k (dilate u c) t i = (walk k c t i).map (mulS (unit_ne hu)) := by
  have hu0 := unit_ne hu
  obtain ⟨A, σ, hA, hσ, eA⟩ := h1
  have hA' := areaTime_turn hu hA
  have e1 : clocked volume (reroot c t) = A := MoT.S26TRA.clocked_of hA hσ eA
  have e2 : clocked volume (dilate u A) = dilate u A :=
    MoT.S26TRA.clocked_of hA' (σ := OrderIso.refl ℝ) rfl rfl
  have e3 : clocked volume (reroot (dilate u c) t) = dilate u A := by
    refine MoT.S26TRA.clocked_of hA' hσ ?_
    rw [MoT.Full.reroot_dilate, eA]
    rfl
  rw [e1, e2] at g
  have e4 : i.select (rootWalks k (dilate u A)).1 (rootWalks k (dilate u A)).2 =
      (i.select (rootWalks k A).1 (rootWalks k A).2).map (atInfinity fun z => u * z) := by
    rw [g]; cases i <;> rfl
  have cm : Continuous (atInfinity fun z => u * z) := by rw [← mulS_coe hu0]; exact (mulS hu0).continuous
  have ct : ∀ w, Continuous (translate w) := fun w => IGBlueprint.Lib.N30_2Trace.continuous_translate w
  unfold walk
  dsimp only
  rw [e3, e1, e4, mulS_coe hu0, IGBlueprint.Lib.N61_1.map_comp_curve cm (ct _), IGBlueprint.Lib.N61_1.map_comp_curve (ct _) cm]
  congr 1
  funext x
  cases x using OnePoint.rec with
  | infty => rfl
  | coe z => exact congrArg pt (mul_add _ _ _).symm

/-- The increments of length of the turned pair. -/
theorem increment_turn {t : ℝ} {c : Contour} {g : PlaneField} {S : Set ℝ} (hu : ‖u‖ = 1)
    (hG : GoodWalks γ g c S) (h0S : (0 : ℝ) ∈ S) (htS : t ∈ S) (ht : t ≠ 0)
    (hw : ∀ i, walk (γ ^ 2) (dilate u c) t i = (walk (γ ^ 2) c t i).map (mulS (unit_ne hu)))
    (hw0 : ∀ i, walk (γ ^ 2) (dilate u c) 0 i = (walk (γ ^ 2) c 0 i).map (mulS (unit_ne hu))) (i : Side) :
    increment γ (chg γ ⊤ (mulChart u⁻¹) g) (dilate u c) i 0 t = increment γ g c i 0 t := by
  have hu0 := unit_ne hu
  have hg : g = chg γ ⊤ (fun z => u * z + 0) (chg γ ⊤ (mulChart u⁻¹) g) := by
    have e : (fun z : ℂ => u * z + 0) = mulChart u := funext fun z => by rw [add_zero]; rfl
    rw [e, chg_comp γ (conf_mul_plane (inv_ne_zero hu0)) (conf_mul_plane hu0)]
    have e' : mulChart u⁻¹ ∘ mulChart u = id := funext fun z => inv_mul_cancel_left₀ hu0 z
    rw [e', chg_id]
  have move : ∀ s ∈ S, ∃ e : ℝ ≃o ℝ, MoT.Pf.S19_AtTime.Timed (walk (γ ^ 2) c s i) (mulS hu0) e ∧
      wallLen γ (chg γ ⊤ (mulChart u⁻¹) g) ((walk (γ ^ 2) c s i).map (mulS hu0)) =
        (wallLen γ g (walk (γ ^ 2) c s i)).map e := by
    intro s hs
    obtain ⟨e, H, -, hl⟩ := MoT.Pf.S19_AtTime.wallLen_move (γ := γ) (g := chg γ ⊤ (mulChart u⁻¹) g) (g' := g)
      (A' := walk (γ ^ 2) c s i) (b := u) (v := 0) hu0 hg (Φ := mulS hu0)
      (fun z => by rw [add_zero]; rfl) rfl
      (by rw [(hG.ends s hs i).1]; exact OnePoint.coe_ne_infty _) (hG.ends s hs i).2.1 (hG.common s hs i).1
    exact ⟨e, H, hl⟩
  obtain ⟨et, Ht, lt⟩ := move t htS
  obtain ⟨e0, H0, l0⟩ := move 0 h0S
  unfold increment
  rw [hw i, hw0 i]
  exact MoT.Pf.S19_AtTime.netLen_move Ht H0 lt l0 fun _ => hG.merge t htS 0 h0S ht i

/-- The path of lengths of the turned pair is that of the first one. -/
theorem lengthPair_turn (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) (hu : ‖u‖ = 1) :
    ∀ᵐ x ∂P, lengthPair γ (chg γ ⊤ (mulChart u⁻¹) (h x)) (dilate u (quantumCurve γ (h x) (ξ x))) =
      lengthPair γ (h x) (quantumCurve γ (h x) (ξ x)) := by
  have hu0 := unit_ne hu
  have := hC.prob
  set G : Contour → Prop := fun c => rootWalks (γ ^ 2) (clocked volume (dilate u c)) =
    ((rootWalks (γ ^ 2) c).1.map (atInfinity fun z => u * z), (rootWalks (γ ^ 2) c).2.map (atInfinity fun z => u * z))
    with hGdef
  have hGae : ∀ᵐ c ∂curveLaw γ, G c := MoT.Pf.S17_N17_2b.walks_dilate γ hγ u hu0
  have hzero : ∀ᵐ x ∂P, G (clocked volume (reroot (quantumCurve γ (h x) (ξ x)) 0)) :=
    MoT.S17BR.n17_6_curve_check γ hγ P h ξ hC (fun _ => 0) aemeasurable_const (indepFun_const_left _ _) G hGae
  have htime : ∀ᵐ x ∂P, ∀ᵐ t : ℝ, G (clocked volume (reroot (quantumCurve γ (h x) (ξ x)) t)) := by
    obtain ⟨hC1, hi⟩ := MoT.S26TRA.coupled_prod hC (gaussianReal 0 1)
    have h1 := MoT.S17BR.n17_6_curve_check γ hγ _ _ _ hC1 (fun q => q.2) measurable_snd.aemeasurable hi G hGae
    filter_upwards [Measure.ae_ae_of_ae_prod h1] with x hx using MoT.S26TRA.ac_gauss.ae_le hx
  filter_upwards [hzero, htime, MoT.S26TRA.ae_clockable hγ hC, MoT.S26TRA.ae_goodWalks hγ hC] with x a0 a1 a2 a3
  set η := quantumCurve γ (h x) (ξ x) with hη
  have key : ∀ᵐ t : ℝ, ∀ i, increment γ (chg γ ⊤ (mulChart u⁻¹) (h x)) (dilate u η) i 0 t =
      increment γ (h x) η i 0 t := by
    filter_upwards [a1, a3, Measure.ae_ne volume (0 : ℝ)] with t c1 c3 c4 i
    obtain ⟨S, h0S, htS, hG⟩ := c3
    exact increment_turn hu hG h0S htS c4 (walk_turn hu (a2 t) c1) (walk_turn hu (a2 0) a0) i
  have e : IsPair γ (chg γ ⊤ (mulChart u⁻¹) (h x)) (dilate u η) = IsPair γ (h x) η := by
    funext z
    refine propext (and_congr_right fun _ => ⟨fun h1 => ?_, fun h1 => ?_⟩)
    · filter_upwards [h1, key] with t c1 c2 i using (c1 i).trans (c2 i)
    · filter_upwards [h1, key] with t c1 c2 i using (c1 i).trans (c2 i).symm
  unfold lengthPair
  rw [e]

/-! ### The two relations -/

/-- The relations of the turned pair are those of the first one. -/
theorem areaRel_turn (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) (hu : ‖u‖ = 1) :
    ∀ᵐ x ∂P, ∀ i, areaRel γ i (chg γ ⊤ (mulChart u⁻¹) (h x)) (dilate u (ξ x)) = areaRel γ i (h x) (ξ x) := by
  have hu0 := unit_ne hu
  have hW : (0 : ℝ) < 4 - γ ^ 2 := by nlinarith [hγ.1, hγ.2]
  have hk : flowing (γ ^ 2) := MoT.Sfc.flowing_sq hγ
  have harea : ∀ᵐ x ∂P, MoT.Sk03.AreaGood γ (restrictField deletedPlane (h x)) := by
    refine ae_of_ae_map (p := fun g => MoT.Sk03.AreaGood γ (restrictField deletedPlane g)) hC.field.1 ?_
    rw [hC.field.2]; exact MoT.S05M4.ae_cone hγ hW
  have hmd : ∀ᵐ x ∂P, ξ x ∈ MoT.Pf.S17_N17_2.Md := by
    refine ae_of_ae_map (p := fun c => c ∈ MoT.Pf.S17_N17_2.Md) hC.curve.1 ?_
    rw [hC.curve.2]; exact MoT.Pf.S17_N17_2.ae_md hk
  filter_upwards [harea, hmd, MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC, lengthPair_turn hγ hC hu]
    with x H hξ Q L i
  obtain ⟨hT, -, -, -, -, τ, -, h0, hτ⟩ := Q
  have e0 : chg γ ⊤ (mulChart u⁻¹) (h x) = chg γ ⊤ (fun z => u⁻¹ * z) (h x) := rfl
  have harea' : planeArea γ (chg γ ⊤ (mulChart u⁻¹) (h x)) = (planeArea γ (h x)).map fun z => u * z :=
    MoT.Full.area_mul hγ H hu0
  have hcl : clocked volume (dilate u (ξ x)) = dilate u (ξ x) := by
    rw [MoT.Pf.S17_N17_2.clocked_dilate hξ hu0]
    refine congrArg Contour.mk (funext fun t => ?_)
    show u * (ξ x).η ((‖u‖ ^ 2)⁻¹ * t) = u * (ξ x).η t
    rw [hu, one_pow, inv_one, one_mul]
  have hcurve : quantumCurve γ (chg γ ⊤ (mulChart u⁻¹) (h x)) (dilate u (ξ x)) =
      dilate u (quantumCurve γ (h x) (ξ x)) := by
    have h1 := (MoT.Full.curve_mul hγ H hξ hu0 hT h0 hτ).1
    rwa [hcl, ← e0] at h1
  have htime : ∀ t, quantumTime γ (chg γ ⊤ (mulChart u⁻¹) (h x)) (dilate u (ξ x)) t = quantumTime γ (h x) (ξ x) t := by
    intro t
    have m : ∀ a b : ℝ, planeArea γ (chg γ ⊤ (mulChart u⁻¹) (h x)) ((dilate u (ξ x)).interval a b) =
        planeArea γ (h x) ((ξ x).interval a b) := fun a b => by
      rw [harea', MoT.Full.interval_dilate, (MoT.Full.mul_me hu0).map_apply,
        preimage_image_eq _ (mul_right_injective₀ hu0)]
    unfold quantumTime MoT.Sfc.clock
    rw [m, m]
  unfold areaRel
  simp only [hcurve, htime, L]

/-- **The relations of the contour do not see a rotation.** -/
theorem n23_4_rotate_rel (hγ : γ ∈ Ioo 0 2) (A : Contour → ℝ → ℝ × ℝ)
    (hA : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour),
      Sfc.Coupled γ P h ξ → ∀ᵐ x ∂P, ∀ i, areaRel γ i (h x) (ξ x) = relOf A i (ξ x)) (θ : ℝ) :
    ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, relOf A i (Sfc.rotate θ c) = relOf A i c := by
  have hcurve : IsProbabilityMeasure (curveLaw γ) := by
    have h1 := MoT.Pf.S23_T10.coupled_sam hγ
    have := h1.prob
    rw [← h1.curve.2]
    exact (Measure.isProbabilityMeasure_map_iff h1.curve.1).2 inferInstance
  set P := (coneField γ (4 - γ ^ 2)).prod (curveLaw γ) with hP
  have hC : Coupled γ P Prod.fst Prod.snd := by
    refine ⟨by infer_instance, ⟨measurable_fst.aemeasurable, ?_⟩, ⟨measurable_snd.aemeasurable, ?_⟩,
      indepFun_prod measurable_id measurable_id⟩
    · show P.map Prod.fst = _
      rw [hP]; simp
    · show P.map Prod.snd = _
      rw [hP]; simp
  have hu : ‖cis θ‖ = 1 := by
    unfold cis
    exact Complex.norm_exp_ofReal_mul_I θ
  have hC' := coupled_turn hγ hC θ (unit_inv hu)
  have key : ∀ᵐ p ∂P, ∀ i, relOf A i (Sfc.rotate θ p.2) = relOf A i p.2 := by
    filter_upwards [hA _ P _ _ hC, hA _ P _ _ hC', areaRel_turn hγ hC hu] with p h1 h2 h3 i
    exact (h2 i).symm.trans ((h3 i).trans (h1 i))
  obtain ⟨g, hg⟩ := (Measure.ae_ae_of_ae_prod (p := fun p : PlaneField × Contour =>
    ∀ i, relOf A i (Sfc.rotate θ p.2) = relOf A i p.2) key).exists
  exact hg

end MoT.N23.Turn
