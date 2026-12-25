import MoT.Num.N23_ray_patch
import MoT.Pf.S17_N7c

/-! # 23.6, the local comparison on a ray: one chart piece, the random part

On a.e. sample of the cone field, the chaos over the base of one chart piece exists and has total mass at most
the constant of
the chord times the length which the ray has on the piece (`patch_prob`). `chaos_agree` and `vague_sum`
put the pieces together. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT MoT.Sfc MoT.Anc

namespace MoT.N23.Piece

open MoT.N23 MoT.N23.Rays

/-- On a compact part of the disk the approximations over the plane field are those of its restriction. -/
theorem chaos_agree (γ : ℝ) (g : PlaneField) (w : ℂ) (r : ℝ) (ρ : Measure ℂ) {K : Set ℂ} (hK : IsCompact K)
    (hKB : K ⊆ Metric.ball w r) :
    ∀ᶠ j in atTop, (chaosSeqAll γ g ρ j).restrict K = (chaosOn γ (restrictField (ballW w r) g) ρ j).restrict K := by
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open Metric.isOpen_ball hKB
  have hex : Tendsto (fun s : ℝ => Real.exp (-s)) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 (hex.eventually_le_const hδ)
  have h2 : Tendsto (fun j : ℕ => ((2 ^ j : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  filter_upwards [h2.eventually_ge_atTop s₀] with j hj
  unfold chaosSeqAll chaosOn
  rw [restrict_withDensity hK.measurableSet, restrict_withDensity hK.measurableSet]
  refine withDensity_congr_ae ((ae_restrict_iff' hK.measurableSet).2 (ae_of_all _ fun z hz => ?_))
  show ENNReal.ofReal _ = ENNReal.ofReal _
  congr 2
  refine intervalIntegral.integral_congr fun s hs => ?_
  have hs' : s₀ ≤ s := by
    rw [uIcc_of_le (by linarith [Nat.cast_nonneg (α := ℝ) (2 ^ j)])] at hs
    exact hj.trans hs.1
  have hball : Metric.closedBall z (Real.exp (-s)) ⊆ Metric.ball w r :=
    ((Metric.closedBall_subset_closedBall (hs₀ s hs')).trans (Metric.closedBall_subset_cthickening hz δ)).trans hsub
  show chaosDensAll γ g s z = areaDens (γ / 2) (restrictField (ballW w r) g) s z
  have hp : (s, z) ∈ (S03A2.areaS (γ / 2)).ok (ballW w r) := by
    show Metric.closedBall z (Real.exp (-(s + 0))) ⊆ points (ballW w r)
    rw [add_zero]
    exact hball
  have h1 := (S03A2.areaS (γ / 2)).D_window (V := ballW w r) (U := ⊤) le_top g hp
  rw [S03A2.areaS_D, S03A2.areaS_D] at h1
  rw [h1]
  unfold chaosDensAll areaDens
  rw [ite_eq_left (show Metric.closedBall z (Real.exp (-s)) ⊆ points ⊤ from fun _ _ => trivial)]
  congr 2
  ring

/-- Vague limits add. -/
theorem vague_sum {ι : Type*} (I : Finset ι) {U : Set ℂ} (m : ι → ℕ → Measure ℂ) (μ : ι → Measure ℂ)
    (h : ∀ i ∈ I, S03A2.Vg U (m i) (μ i)) (hf : ∀ i ∈ I, S03A2.LocFin U (m i)) :
    S03A2.Vg U (fun j => ∑ i ∈ I, m i j) (∑ i ∈ I, μ i) := by
  refine ⟨?_, fun K hK hKU => ?_, fun f hfc hfs hfU => ?_⟩
  · rw [Measure.finsetSum_apply]
    exact Finset.sum_eq_zero fun i hi => (h i hi).1
  · rw [Measure.finsetSum_apply]
    exact ENNReal.sum_lt_top.2 fun i hi => (h i hi).2.1 K hK hKU
  · have hint : ∀ ν : Measure ℂ, ν (tsupport f) < ⊤ → Integrable f ν := by
      intro ν hν
      have : IsFiniteMeasure (ν.restrict (tsupport f)) := ⟨by rwa [Measure.restrict_apply_univ]⟩
      obtain ⟨C, hC⟩ := hfs.exists_bound_of_continuous hfc
      have h1 : IntegrableOn f (tsupport f) ν := Integrable.of_bound hfc.aestronglyMeasurable C (ae_of_all _ hC)
      exact (integrableOn_iff_integrable_of_support_subset (subset_tsupport f)).1 h1
    have hlim : Tendsto (fun j => ∑ i ∈ I, ∫ z, f z ∂(m i j)) atTop (𝓝 (∑ i ∈ I, ∫ z, f z ∂(μ i))) :=
      tendsto_finsetSum I fun i hi => (h i hi).2.2 f hfc hfs hfU
    rw [integral_finsetSum_measure fun i hi => hint _ ((h i hi).2.1 _ hfs hfU)]
    refine hlim.congr' ?_
    have hfin : ∀ᶠ j in atTop, ∀ i ∈ I, m i j (tsupport f) < ⊤ :=
      (Finset.eventually_all I).2 fun i hi => hf i hi _ hfs hfU
    filter_upwards [hfin] with j hj
    exact (integral_finsetSum_measure fun i hi => hint _ (hj i hi)).symm

/-- On a.e. sample, the chaos over one chart piece exists and is at most `c` times the length of the piece. -/
theorem patch_prob (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (w : ℂ) {p : ℝ} (hp : γ ^ 2 / 4 < p)
    {A C : Curve} (hAp : A.finish = pole) {μ μC : Measure ℝ} (hμ : IsContentMeasure (dim γ) A μ)
    (hμC : IsContentMeasure (dim γ) C μC) (hcon : ContactsNull (dim γ) A)
    {a b s t : ℝ} {σ : ℝ ≃o ℝ} {U : Set ℂ} {f : ℂ → ℂ} (ha0 : 0 < a) (hb1 : b < 1) (ha' : 0 < σ a) (hb' : σ b < 1)
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hfi : InjOn f U)
    (hi : InjOn (point C) (Icc (σ a) (σ b)))
    (hC : ∀ u ∈ Icc (σ a) (σ b), C.run u = pt (point C u) ∧ point C u ∈ U)
    (hA : ∀ s ∈ Icc a b, A.run s = pt (f (point C (σ s))))
    (hCs : C.Simple) (hs : a ≤ s) (hst : s < t) (ht : t ≤ b) (hball : ∀ u ∈ Icc s t, point A u ∈ Metric.ball w (1 / 10))
    (c : ℝ≥0) (hc : 0 < c)
    (hid : ∀ (B : Window) (x y : ℝ), 0 < x → x < y → y < 1 →
      (∀ u ∈ Icc x y, C.run u = pt (point C u) ∧ point C u ∈ points B) → InjOn (point C) (Icc x y) →
      ∀ ν : Measure (Fld B), LocGFF B ν → ∀ᵐ k ∂ν, ∃ (M : Measure ℂ) (l : Measure ℝ),
        ChaosGood γ k ((μC.restrict (Ioo x y)).map (point C)) M ∧ IsPieceLen γ k C (Ioo x y) l ∧
          M = c • l.map (point C))
    [IsFiniteMeasure ((μ.restrict (Ioo s t)).map (point A))]
    (he : ∫⁻ z, ∫⁻ v, edist z v ^ (-p) ∂((μ.restrict (Ioo s t)).map (point A))
      ∂((μ.restrict (Ioo s t)).map (point A)) < ⊤)
    (hbase : (μ.restrict (Ioo s t)).map (point A) =
      ((((μC.restrict (Ioo (σ s) (σ t))).map (point C)).withDensity
        fun z => ENNReal.ofReal (‖deriv f z‖ ^ dim γ)).map (U.piecewise f fun _ => 0))) :
    ∀ᵐ h ∂coneField γ (4 - γ ^ 2),
      IsCommonLength γ (shiftField γ (patchCentre w) h) A (Sfc.wallLen γ (shiftField γ (patchCentre w) h) A) →
      MoT.Pf.S18_N4.Edge γ (shiftField γ (patchCentre w) h) A →
      ∃ M : Measure ℂ, ChaosGood γ (restrictField (ballW w (1 / 10)) (shiftField γ (patchCentre w) h))
          ((μ.restrict (Ioo s t)).map (point A)) M ∧
        M univ ≤ c * Sfc.wallLen γ (shiftField γ (patchCentre w) h) A (Ioo s t) := by
  set σj := (μ.restrict (Ioo s t)).map (point A) with hσj
  set B : Window := ballW w (1 / 10) with hB
  set x := σ s with hx
  set y := σ t with hy
  have hxy : x < y := σ.strictMono hst
  have h0x : 0 < x := ha'.trans_le (σ.monotone hs)
  have hy1 : y < 1 := (σ.monotone ht).trans_lt hb'
  have hs0 : 0 < s := ha0.trans_le hs
  have ht1 : t < 1 := ht.trans_lt hb1
  have hsubx : Icc x y ⊆ Icc (σ a) (σ b) := Icc_subset_Icc (σ.monotone hs) (σ.monotone ht)
  have hin : ∀ u ∈ Icc x y, σ.symm u ∈ Icc s t := fun u hu =>
    ⟨(σ.le_symm_apply).2 hu.1, (σ.symm_apply_le).2 hu.2⟩
  have hrunA : ∀ u ∈ Icc x y, A.run (σ.symm u) = pt (f (point C u)) := by
    intro u hu
    have h1 := hA (σ.symm u) ⟨hs.trans (hin u hu).1, (hin u hu).2.trans ht⟩
    rwa [σ.apply_symm_apply] at h1
  have hpA : ∀ u ∈ Icc x y, point A (σ.symm u) = f (point C u) := by
    intro u hu
    show value (A.run _) = _
    rw [hrunA u hu]
    rfl
  have hfinA : ∀ v ∈ Icc s t, A.run v = pt (point A v) := by
    intro v hv
    have h1 := hA v ⟨hs.trans hv.1, hv.2.trans ht⟩
    have h2 : point A v = f (point C (σ v)) := by
      show value (A.run v) = _
      rw [h1]
      rfl
    rw [h1, h2]
  have hinjA : InjOn (point A) (Icc s t) := by
    intro u hu v hv h
    have hm : ∀ v ∈ Icc s t, σ v ∈ Icc x y := fun v hv => ⟨σ.monotone hv.1, σ.monotone hv.2⟩
    have hp' : ∀ v ∈ Icc s t, point A v = f (point C (σ v)) := fun v hv => by
      have := hpA (σ v) (hm v hv)
      rwa [σ.symm_apply_apply] at this
    rw [hp' u hu, hp' v hv] at h
    have h3 := hfi (hC _ (hsubx (hm u hu))).2 (hC _ (hsubx (hm v hv))).2 h
    exact σ.injective (hi (hsubx (hm u hu)) (hsubx (hm v hv)) h3)
  -- the window of the chart
  set W : Window := ⟨U ∩ f ⁻¹' Metric.ball w (1 / 10), hf.continuousOn.isOpen_inter_preimage hU
    Metric.isOpen_ball⟩ with hW
  have hfW : Conf f W B := ⟨hf.mono inter_subset_left, hfi.mono inter_subset_left, fun z hz => hz.2⟩
  have hCW : ∀ u ∈ Icc x y, C.run u = pt (point C u) ∧ point C u ∈ points W := by
    intro u hu
    refine ⟨(hC u (hsubx hu)).1, (hC u (hsubx hu)).2, ?_⟩
    show f (point C u) ∈ Metric.ball w (1 / 10)
    rw [← hpA u hu]
    exact hball _ (hin u hu)
  have hCi : InjOn (point C) (Icc x y) := hi.mono hsubx
  -- the fields
  set τm : ℂ → ℂ := fun z => z - patchCentre w with hτm
  have hτ : Conf τm B deletedPlane := by
    refine ⟨(differentiable_id.sub_const _).differentiableOn, fun u _ v _ h => sub_left_injective h, fun z hz => ?_⟩
    have hz' : ‖z - w‖ < 1 / 10 := by
      rw [← dist_eq_norm]
      exact hz
    have hpd : points deletedPlane = {0}ᶜ := isOpen_compl_singleton.interior_eq
    rw [hpd, mem_compl_iff, mem_singleton_iff]
    intro h0
    change z - patchCentre w = 0 at h0
    have h1 : z - w = -(1 / 2) := by
      unfold patchCentre at h0
      linear_combination h0
    rw [h1, norm_neg] at hz'
    norm_num at hz'
  have hτf : Conf (τm ∘ f) W deletedPlane :=
    ⟨hτ.diff.comp hfW.diff hfW.maps, hτ.inj.comp hfW.inj hfW.maps, hτ.maps.comp hfW.maps⟩
  set φ : PlaneField → Fld B := fun h => chg γ B τm (restrictField deletedPlane h) with hφ
  have hφeq : ∀ h, restrictField B (shiftField γ (patchCentre w) h) = φ h := by
    intro h
    have h1 : restrictField B (shiftField γ (patchCentre w) h) = chg γ B (τm ∘ id) h := by
      rw [MoT.Pf.S17_N7.restr_eq γ (le_top : B ≤ ⊤)]
      have hf1 : Conf τm (⊤ : Window) ⊤ :=
        ⟨(differentiable_id.sub_const _).differentiableOn, fun u _ v _ h => sub_left_injective h, fun _ _ => trivial⟩
      have hg1 : Conf id B (⊤ : Window) := ⟨differentiableOn_id, injOn_id _, fun _ _ => trivial⟩
      exact chg_comp γ hf1 hg1 h
    have h2 : φ h = chg γ B (id ∘ τm) h := by
      show chg γ B τm (restrictField deletedPlane h) = _
      rw [MoT.Pf.S17_N7.restr_eq γ (le_top : deletedPlane ≤ ⊤)]
      have hf2 : Conf id deletedPlane (⊤ : Window) := ⟨differentiableOn_id, injOn_id _, fun _ _ => trivial⟩
      exact chg_comp γ hf2 hτ h
    rw [h1, h2]
    rfl
  have hψeq : ∀ h, chg γ W f (φ h) = chg γ W (τm ∘ f) (restrictField deletedPlane h) := fun h =>
    chg_comp γ hτ hfW (restrictField deletedPlane h)
  have hφm : Measurable φ := (measurable_chg γ hτ).comp (IGBlueprint.Lib.N25_2.measurable_restrictField le_top)
  have hψm : Measurable fun h => chg γ W (τm ∘ f) (restrictField deletedPlane h) :=
    (measurable_chg γ hτf).comp (IGBlueprint.Lib.N25_2.measurable_restrictField le_top)
  -- the chaos over the base of the piece
  set P := point C '' Icc x y with hP
  have hPc : IsCompact P :=
    isCompact_Icc.image_of_continuousOn (continuousOn_point fun u hu => (hC u (hsubx hu)).1)
  have hPW : P ⊆ points W := by
    rintro _ ⟨u, hu, rfl⟩
    exact (hCW u hu).2
  set P' := point A '' Icc s t with hP'
  have hP'c : IsCompact P' := isCompact_Icc.image_of_continuousOn (continuousOn_point hfinA)
  have hP'B : P' ⊆ points B := by
    rintro _ ⟨u, hu, rfl⟩
    exact hball u hu
  have hPP' : f '' P = P' := by
    ext z
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨σ.symm u, hin u hu, hpA u hu⟩
    · rintro ⟨v, hv, rfl⟩
      have hm : σ v ∈ Icc x y := ⟨σ.monotone hv.1, σ.monotone hv.2⟩
      have := hpA (σ v) hm
      rw [σ.symm_apply_apply] at this
      exact ⟨_, ⟨σ v, hm, rfl⟩, this.symm⟩
  have hnullP' : σj P'ᶜ = 0 := by
    rw [hσj, Measure.map_apply (measurable_point_fixed A) hP'c.measurableSet.compl,
      Measure.restrict_apply (measurable_point_fixed A hP'c.measurableSet.compl)]
    refine measure_mono_null (t := ∅) (fun u hu => ?_) measure_empty
    exact (hu.1 ⟨u, Ioo_subset_Icc_self hu.2, rfl⟩).elim
  have hlg : LocGFF B ((coneField γ (4 - γ ^ 2)).map φ) := ray_field γ _ hτ
  have hgood := ChaosLoc.chaos_good_loc γ hγ (U := B) σj ⟨P', hP'c, hP'B, hnullP'⟩ ⟨p, hp, he⟩ _ hlg
  -- the contacts
  set T := Ioo s t ∩ A.run ⁻¹' (A.run '' (Icc 0 s ∪ Icc t 1)) with hT
  have hTm : MeasurableSet T :=
    measurableSet_Ioo.inter (((isCompact_Icc.union isCompact_Icc).image (continuous_run A)).isClosed.preimage
      (continuous_run A)).measurableSet
  have hTsub : T ⊆ Icc s t := fun v hv => Ioo_subset_Icc_self hv.1
  set E := point A '' T with hE
  have hEm : MeasurableSet E :=
    hTm.image_of_continuousOn_injOn ((continuousOn_point hfinA).mono hTsub) (hinjA.mono hTsub)
  have hEnull : σj E = 0 := by
    rw [hσj, Measure.map_apply (measurable_point_fixed A) hEm,
      Measure.restrict_apply (measurable_point_fixed A hEm)]
    refine measure_mono_null (t := T) (fun u hu => ?_) (contacts_null hAp hμ hcon hs0 ht1 hinjA hfinA)
    obtain ⟨v, hv, hvu⟩ := hu.1
    rwa [← hinjA (hTsub hv) (Ioo_subset_Icc_self hu.2) hvu]
  have e1 := ae_of_ae_map hφm.aemeasurable hgood.1
  have e2 := ae_of_ae_map hφm.aemeasurable (hgood.2 P'ᶜ hP'c.measurableSet.compl hnullP')
  have e3 := ae_of_ae_map hφm.aemeasurable (hgood.2 E hEm hEnull)
  have e4 := ae_of_ae_map hψm.aemeasurable
    (hid W x y h0x hxy hy1 hCW hCi _ (ray_field γ (4 - γ ^ 2) hτf))
  filter_upwards [e1, e2, e3, e4] with h h1 h2 h3 h4 hcl hedge
  obtain ⟨M, hM⟩ := h1
  rw [hφeq]
  refine ⟨M, hM, ?_⟩
  obtain ⟨M1, l, hM1, hl, hMl⟩ := h4
  rw [← hψeq] at hM1 hl
  have hbc : BaseChart (dim γ) f W ((μC.restrict (Ioo x y)).map (point C)) σj := by
    intro D hD hDm
    set τj := (μC.restrict (Ioo x y)).map (point C) with hτj
    have hτP : τj Pᶜ = 0 := by
      rw [hτj, Measure.map_apply (measurable_point_fixed C) hPc.measurableSet.compl,
        Measure.restrict_apply (measurable_point_fixed C hPc.measurableSet.compl)]
      refine measure_mono_null (t := ∅) (fun u hu => ?_) measure_empty
      exact (hu.1 ⟨u, Ioo_subset_Icc_self hu.2, rfl⟩).elim
    have hΦ : Measurable (U.piecewise f fun _ => 0) :=
      hf.continuousOn.measurable_piecewise continuousOn_const hU.measurableSet
    have hDU : D ⊆ U := fun z hz => (hD hz).1
    have hfD : MeasurableSet (f '' D) :=
      hDm.image_of_continuousOn_injOn (hf.continuousOn.mono hDU) (hfi.mono hDU)
    rw [← withDensity_apply _ hDm, hbase, Measure.map_apply hΦ hfD]
    refine measure_congr ?_
    have hae : ∀ᵐ z ∂τj.withDensity (fun z => ENNReal.ofReal (‖deriv f z‖ ^ dim γ)), z ∈ P :=
      (withDensity_absolutelyContinuous _ _).ae_le (show ∀ᵐ z ∂τj, z ∈ P from ae_iff.2 hτP)
    filter_upwards [hae] with z hz
    have hzU : z ∈ U := (hPW hz).1
    show (z ∈ (U.piecewise f fun _ => 0) ⁻¹' (f '' D)) = (z ∈ D)
    rw [mem_preimage, piecewise_eq_of_mem U f _ hzU, hfi.mem_image_iff hDU hzU]
  obtain ⟨M', hM', himg⟩ := chaos_chart hγ hM hfW hbc
  have hMM : M' = M1 := hM'.unique hM1
  rw [hMM, hMl] at himg
  have hlm : Measurable σ.symm := σ.symm.continuous.measurable
  have hnull : ∀ i : Side, l {u | u ∈ Ioo x y ∧ σ.symm u ∉ seen A i} = 0 := by
    intro i
    set D := points W ∩ (U.piecewise f fun _ => 0) ⁻¹' E with hD
    have hΦ : Measurable (U.piecewise f fun _ => 0) :=
      hf.continuousOn.measurable_piecewise continuousOn_const hU.measurableSet
    have hDm : MeasurableSet D := W.isOpen.measurableSet.inter (hΦ hEm)
    have hfD : f '' D ⊆ E := by
      rintro _ ⟨z, hz, rfl⟩
      have h5 := hz.2
      rwa [mem_preimage, piecewise_eq_of_mem U f _ hz.1.1] at h5
    have h6 : (c • l.map (point C)) D = 0 := by
      rw [himg D inter_subset_left hDm]
      exact measure_mono_null hfD (h3 M hM)
    rw [Measure.smul_apply, Measure.map_apply (measurable_point_fixed C) hDm, ENNReal.smul_def, smul_eq_mul] at h6
    have h7 : l (point C ⁻¹' D) = 0 := (mul_eq_zero.1 h6).resolve_left (by simpa using hc.ne')
    refine measure_mono_null (fun u hu => ?_) h7
    have huI : u ∈ Icc x y := Ioo_subset_Icc_self hu.1
    have hv : σ.symm u ∈ Ioo s t := ⟨(σ.lt_symm_apply).2 hu.1.1, (σ.symm_apply_lt).2 hu.1.2⟩
    refine ⟨(hCW u huI).2, ?_⟩
    show (U.piecewise f fun _ => 0) (point C u) ∈ E
    rw [piecewise_eq_of_mem U f _ (hC u (hsubx huI)).2, ← hpA u huI]
    refine ⟨σ.symm u, ⟨hv, ?_⟩, rfl⟩
    by_contra hiso
    refine hu.2 (seen_of_isolated A hAp s t _ hs0 hv.1 hv.2 ht1 ?_ ?_ ?_ i)
    · intro p1 hp1 p2 hp2 h8
      rw [hfinA p1 hp1, hfinA p2 hp2] at h8
      exact hinjA hp1 hp2 (OnePoint.coe_injective h8)
    · intro v hv' h8
      rw [hfinA v hv'] at h8
      exact OnePoint.coe_ne_infty _ h8
    · rintro ⟨v, hv', h8⟩
      refine hiso ⟨v, ?_, h8⟩
      rcases le_or_gt v s with h9 | h9
      · exact Or.inl ⟨hv'.1.1, h9⟩
      · exact Or.inr ⟨not_lt.1 fun h10 => hv'.2 ⟨h9, h10⟩, hv'.1.2⟩
  rw [← hφeq] at hl
  have hw := wall_chart γ hγ hfW (shiftField γ (patchCentre w) h) C A hedge hAp σ.symm x y h0x hxy hy1
    (by rw [hx, σ.symm_apply_apply]; exact hs0) (by rw [hy, σ.symm_apply_apply]; exact ht1) hCs hCW hCi
    (fun u hu => hrunA u hu) l hl hnull
  rw [hx, hy, σ.symm_apply_apply, σ.symm_apply_apply] at hw
  have hc' := piece_of_common γ hγ (shiftField γ (patchCentre w) h) A _ hcl hedge hAp B s t
  have huniq := pieceLen_unique γ (restrictField B (shiftField γ (patchCentre w) h)) A s t hs0 ht1
    (fun u hu => ⟨hfinA u (Ioo_subset_Icc_self hu), hball u (Ioo_subset_Icc_self hu)⟩) _ _ hw hc'
  have hfull : M P'ᶜ = 0 := h2 M hM
  have hMP : M univ = M P' := by
    rw [← measure_add_measure_compl hP'c.measurableSet, hfull, add_zero]
  rw [hMP, ← hPP', ← himg P hPW hPc.measurableSet, Measure.smul_apply,
    Measure.map_apply (measurable_point_fixed C) hPc.measurableSet, ENNReal.smul_def, smul_eq_mul]
  refine mul_le_mul_right ((measure_mono (subset_univ _)).trans_eq ?_) _
  have h9 : (l.map σ.symm) univ = l univ := by rw [Measure.map_apply hlm MeasurableSet.univ, preimage_univ]
  rw [← h9, huniq, Measure.restrict_apply_univ]

end MoT.N23.Piece
