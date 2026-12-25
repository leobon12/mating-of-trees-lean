import MoT.Num.N23_5_lengthDef
import MoT.S03A2F
import MoT.S03A4
import MoT.S03S2A
import MoT.S13C0A
import MoT.SrfGroup
import MoT.Pf.S18_N4f
import MoT.Pf.S18_N4g
import IGBlueprint.Lib.N17_2Window

/-! # 23.5, d, step (d): from the length in `ℍ` to the length in the plane -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT.Sfc MoT.Anc
open QuantumZipper (IsVagueLimitOnR)

namespace MoT.N23.Piece

local notation "QH" => QuantumZipper.H

theorem flat_hWin {J : Set ℝ} (hJ : IsOpen J) : FlatEdge hWin J := by
  refine ⟨hJ, fun x _ => ⟨1, one_pos, ?_⟩⟩
  rw [inter_comm]
  rfl

/-- A limit of the length of the restriction to a smaller window is a limit for the field itself. -/
theorem edge_up {γ : ℝ} {U V : Window} {I : Set ℝ} (hVU : V ≤ U) (hI : FlatEdge V I) {h : Fld U} {ν : Measure ℝ}
    (H : IsVagueLimitOnR I (edgeSeq γ (restrictField V h)) ν) : IsVagueLimitOnR I (edgeSeq γ h) ν := by
  refine S03A2.Vg.congr H (fun K hK hKI => ?_)
  exact (S03A2.Rep.window hVU (S03A2.edgeS_fits γ hI) subset_rfl (S03A2.edge_rep γ h I) (S03A2.edge_rep γ _ I)
    K hK hKI).mono fun j hj => hj.symm

/-! ## Images of measures under an injective continuous map of an open set of the line -/

theorem lint_image {μ : Measure ℝ} {I : Set ℝ} {g : ℝ → ℝ} (hI : MeasurableSet I) (hgc : ContinuousOn g I)
    (hgi : InjOn g I) {A : Set ℝ} (hA : A ⊆ I) (G : ℝ → ℝ≥0∞) :
    ∫⁻ s in g '' A, G s ∂(Measure.map g (μ.restrict I)) = ∫⁻ t in A, G (g t) ∂μ := by
  have he := hgc.measurableEmbedding hI hgi
  have hm : Measure.map g (μ.restrict I) = Measure.map (I.domRestrict g) (μ.comap Subtype.val) := by
    rw [← map_comap_subtype_coe hI, AEMeasurable.map_map_of_aemeasurable]
    · rfl
    · rw [map_comap_subtype_coe hI]; exact hgc.aemeasurable hI
    · exact measurable_subtype_coe.aemeasurable
  rw [hm, he.restrict_map, he.lintegral_map]
  have hpre : I.domRestrict g ⁻¹' (g '' A) = Subtype.val ⁻¹' A := by
    ext ⟨x, hx⟩
    exact ⟨fun ⟨y, hy, e⟩ => show x ∈ A from hgi (hA hy) hx e ▸ hy, fun h => ⟨x, h, rfl⟩⟩
  rw [hpre]
  show ∫⁻ a, (fun t => G (g t)) (Subtype.val a) ∂((μ.comap (Subtype.val : I → ℝ)).restrict (Subtype.val ⁻¹' A)) = _
  rw [← (MeasurableEmbedding.subtype_coe hI).lintegral_map (fun t => G (g t)),
    ← (MeasurableEmbedding.subtype_coe hI).restrict_map, map_comap_subtype_coe hI,
    Measure.restrict_restrict_of_subset hA]

/-! ## The charts -/

theorem continuousAt_value_of {p : Sph} (hp : p ≠ pole) : ContinuousAt value p := by
  obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hp
  exact (OnePoint.isOpenEmbedding_coe (X := ℂ)).continuousAt_iff.1 continuousAt_id

theorem pt_value {p : Sph} (hp : p ≠ pole) : pt (value p) = p := by
  obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hp
  rfl

theorem pole_notMem_half' : pole ∉ half := fun ⟨z, _, e⟩ => OnePoint.coe_ne_infty z e

/-- A uniformization of a region which misses the pole, in finite coordinates. -/
theorem conf_of_uniformization {F : SphereMap} {U : Set Sph} (hF : IsUniformization F half U) (hU : pole ∉ U) :
    MoT.Conf (localCoord F) hWin ⊤ := by
  obtain ⟨-, -, hb, -, hd⟩ := hF
  have hm : ∀ z ∈ QH, F (pt z) ∈ U := fun z hz => hb.mapsTo (S13C0.pt_mem.2 hz)
  have hne : ∀ z ∈ QH, F (pt z) ≠ pole := fun z hz h => hU (h ▸ hm z hz)
  refine ⟨fun z hz => (hd z (S13C0.pt_mem.2 hz) (hne z hz)).differentiableWithinAt, fun a ha b hb' e => ?_,
    fun _ _ => trivial⟩
  have h1 : F (pt a) = F (pt b) := by
    rw [← pt_value (hne a ha), ← pt_value (hne b hb')]
    exact congrArg pt e
  exact OnePoint.coe_injective (hb.injOn (S13C0.pt_mem.2 ha) (S13C0.pt_mem.2 hb') h1)

theorem shore_conf {A : Curve} (hA : OpenChord A) {i : Side} {F : SphereMap} {J : Set ℝ} {u : ℝ → ℝ}
    (hF : ShoreChart A i F J u) : MoT.Conf (localCoord F) hWin ⊤ := by
  obtain ⟨U, ⟨z, -, e⟩, hun, -⟩ := hF.comp
  refine conf_of_uniformization hun fun h => ?_
  rw [e] at h
  exact connectedComponentIn_subset _ _ h ⟨1, ⟨zero_le_one, le_rfl⟩, hA.finish⟩

structure HalfFacts (A : Curve) (F : SphereMap) (J : Set ℝ) (u : ℝ → ℝ) : Prop where
  conf : MoT.Conf (localCoord F) hWin hWin
  cont : ContinuousOn (localCoord F) (points hWin ∪ onLine J)
  maps : MapsTo (localCoord F) (points hWin ∪ onLine J) QH
  real : ∀ s ∈ J, localCoord F (s : ℂ) = value (A.run (u s))
  inj : InjOn u J

theorem half_facts {A : Curve} (hA : OpenChord A) {i : Side} {F : SphereMap} {J : Set ℝ} {u : ℝ → ℝ}
    (hF : HalfChart A i F J u) : HalfFacts A F J u := by
  obtain ⟨U, ⟨z₀, -, e⟩, hun, hcl⟩ := hF.comp
  have hUh : U ⊆ half := by
    rw [e]; exact (connectedComponentIn_subset _ _).trans sdiff_subset
  have hc := conf_of_uniformization hun fun h => pole_notMem_half' (hUh h)
  have hb := hun.2.2.1
  have hmem : ∀ z ∈ QH, F (pt z) ∈ half := fun z hz => hUh (hb.mapsTo (S13C0.pt_mem.2 hz))
  have hreal : ∀ s ∈ J, F (pt (s : ℂ)) = A.run (u s) := fun s hs => hF.value s hs
  have hrun : ∀ s ∈ J, A.run (u s) ∈ half := fun s hs => hA.inside ⟨u s, hF.maps hs, rfl⟩
  have hin : ∀ z ∈ points hWin ∪ onLine J, F (pt z) ∈ half := by
    rintro z (hz | ⟨s, hs, rfl⟩)
    · exact hmem z hz
    · rw [hreal s hs]; exact hrun s hs
  have hloc : ∀ z ∈ points hWin ∪ onLine J, localCoord F z ∈ QH := by
    intro z hz
    have h1 : F (pt z) ≠ pole := fun h => pole_notMem_half' (h ▸ hin z hz)
    have h2 : pt (value (F (pt z))) ∈ half := by rw [pt_value h1]; exact hin z hz
    exact S13C0.pt_mem.1 h2
  have hclos : MapsTo pt (points hWin ∪ onLine J) (closure half) := by
    rintro z (hz | ⟨s, -, rfl⟩)
    · exact subset_closure (S13C0.pt_mem.2 hz)
    · have h1 : (s : ℂ) ∈ closure QH := by
        have : QH = {z : ℂ | 0 < z.im} := rfl
        rw [this, Complex.closure_setOfPred_lt_im]
        simp
      exact map_mem_closure OnePoint.continuous_coe h1 fun w hw => S13C0.pt_mem.2 hw
  refine ⟨⟨hc.diff, hc.inj, fun z hz => hloc z (Or.inl hz)⟩, fun z hz => ?_, hloc, fun s hs => ?_, ?_⟩
  · have h1 : F (pt z) ≠ pole := fun h => pole_notMem_half' (h ▸ hin z hz)
    have h2 : ContinuousOn (F ∘ pt) (points hWin ∪ onLine J) :=
      hcl.comp OnePoint.continuous_coe.continuousOn hclos
    exact ContinuousAt.comp_continuousWithinAt (f := F ∘ pt) (x := z) (continuousAt_value_of h1) (h2 z hz)
  · exact congrArg value (hreal s hs)
  · have := hF.mono
    cases i
    · exact (show StrictMonoOn u J from this).injOn
    · exact (show StrictAntiOn u J from this).injOn

/-! ## The length in one chart of the plane, near a point of its edge -/

/-- The length of `k` on `I`, when `k` is on `V` the pull-back by `ψ` of a field with the rule, plus a continuous function. -/
theorem len_of_chart {γ : ℝ} {k : HField} {I J₀ : Set ℝ} {V : Window} {ψ : ℂ → ℂ} {g : ℝ → ℝ} {h₀ : HField}
    {w : ℂ → ℝ} (hVH : V ≤ hWin) (hc : EdgeChart ψ V hWin I J₀ g) (R : EdgeRule γ hWin J₀ h₀)
    (hw : ContinuousOn w (points hWin ∪ onLine J₀)) (hk : restrictField V k = chg γ V ψ (h₀ + regular hWin w)) :
    ∀ B ⊆ I, MeasurableSet B → edgeLen γ I k B =
      ∫⁻ s in g '' B, ENNReal.ofReal (Real.exp (γ / 2 * w s)) ∂edgeLen γ J₀ h₀ := by
  obtain ⟨hl, -, hf⟩ := R w hw V ψ I g hc
  rw [← hk] at hl hf
  have h1 : edgeLen γ I k = edgeLen γ I (restrictField V k) :=
    Pf.S18_N4f.edgeLen_eq hc.2.1.1 (edge_up hVH hc.2.1 hl)
  intro B hB hBm
  rw [h1]
  exact hf B hB hBm

/-- The rule of the length on a small edge passes to the chart of the plane. -/
theorem rule_of_chart {γ : ℝ} {k : HField} {I J₀ : Set ℝ} {V : Window} {ψ : ℂ → ℂ} {g : ℝ → ℝ} {h₀ : HField}
    {w : ℂ → ℝ} (hVH : V ≤ hWin) (hc : EdgeChart ψ V hWin I J₀ g) (hJ₀ : IsOpen J₀) (R : EdgeRule γ hWin J₀ h₀)
    (hw : ContinuousOn w (points hWin ∪ onLine J₀)) (hk : restrictField V k = chg γ V ψ (h₀ + regular hWin w)) :
    EdgeRule γ hWin I k := by
  have hIo : IsOpen I := hc.2.1.1
  have hgc := Pf.S18_N4f.continuousOn_boundary hc
  have hgi : InjOn g I := S03A4.edge_inj (flat_hWin hJ₀) hc
  have hlen := len_of_chart hVH hc R hw hk
  intro u' hu' V' ψ' I' g' hc'
  have hI'o : IsOpen I' := hc'.2.1.1
  have hg'c := Pf.S18_N4f.continuousOn_boundary hc'
  have hg'i : InjOn g' I' := S03A4.edge_inj (flat_hWin hIo) hc'
  rcases I'.eq_empty_or_nonempty with rfl | hI'ne
  · have h0 := Pf.S18_N4f.edgeRule_empty γ hWin k u' (hu'.mono (union_subset_union_right _ (by simp [onLine])))
      V' ψ' ∅ g' ⟨hc'.1, ⟨isOpen_empty, fun x hx => hx.elim⟩, fun x hx => hx.elim⟩
    refine ⟨h0.1, h0.2.1, fun B hB hBm => ?_⟩
    rw [subset_empty_iff.1 hB]
    simp
  set Y := chg γ V' ψ' (k + regular hWin u') with hYdef
  set f' : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (Real.exp (γ / 2 * u' t)) with hf'def
  set lam := edgeLen γ I k with hlamdef
  set lam₀ := edgeLen γ J₀ h₀ with hlam₀def
  set f₀ : ℝ → ℝ≥0∞ := J₀.piecewise (fun s => ENNReal.ofReal (Real.exp (γ / 2 * w s))) 0 with hf₀def
  have hf₀m : Measurable f₀ := by
    refine ContinuousOn.measurable_piecewise ?_ continuousOn_const hJ₀.measurableSet
    have h1 : ContinuousOn (fun s : ℝ => w s) J₀ :=
      hw.comp Complex.continuous_ofReal.continuousOn fun s hs => Or.inr ⟨s, hs, rfl⟩
    exact ENNReal.continuous_ofReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn (h1.const_smul (γ / 2)))
  have hgJ : g '' I ⊆ J₀ := fun _ ⟨s, hs, e⟩ => e ▸ (hc.2.2 s hs).1
  -- the length of `k`, pushed forward to the edge of the chart in `ℍ`
  have hpush : Measure.map g (lam.restrict I) = (lam₀.withDensity f₀).restrict (g '' I) := by
    have he := hgc.measurableEmbedding hIo.measurableSet hgi
    refine Measure.ext fun T hT => ?_
    have hm : MeasurableSet (I ∩ g ⁻¹' T) := by
      have : I ∩ g ⁻¹' T = Subtype.val '' (I.domRestrict g ⁻¹' T) := by
        ext x
        exact ⟨fun ⟨hx, hxT⟩ => ⟨⟨x, hx⟩, hxT, rfl⟩, fun ⟨⟨y, hy⟩, hyT, e⟩ => e ▸ ⟨hy, hyT⟩⟩
      rw [this]
      exact hIo.measurableSet.subtype_image (he.measurable hT)
    have hgIm : MeasurableSet (g '' I) := hIo.measurableSet.image_of_continuousOn_injOn hgc hgi
    rw [Measure.map_apply_of_aemeasurable (hgc.aemeasurable hIo.measurableSet) hT,
      Measure.restrict_apply' hIo.measurableSet, Measure.restrict_apply hT,
      withDensity_apply _ (hT.inter hgIm), inter_comm, hlen _ inter_subset_left hm, image_inter_preimage,
      inter_comm]
    refine setLIntegral_congr_fun (hT.inter hgIm) fun s hs => ?_
    simp only [hf₀def, piecewise_eq_of_mem _ _ _ (hgJ hs.2)]
  -- near each point of the edge of the chart
  have loc : ∀ x' : I', ∃ O : Set ℝ, IsOpen O ∧ (x' : ℝ) ∈ O ∧ O ⊆ I' ∧ ∃ ν : Measure ℝ,
      IsVagueLimitOnR O (edgeSeq γ Y) ν ∧ diffuseSupport O ν ∧
        ∀ B ⊆ O, MeasurableSet B → ν B = ∫⁻ t in g' '' B, f' t ∂lam := by
    rintro ⟨x', hx'⟩
    set t₀ := g' x' with ht₀def
    have ht₀ : t₀ ∈ I := (hc'.2.2 x' hx').1
    obtain ⟨r, hr, hVb⟩ := hc.2.1.2 t₀ ht₀
    obtain ⟨r₂, hr₂, hIb⟩ := Metric.isOpen_iff.1 hIo t₀ ht₀
    set ρ := min r r₂ / 2 with hρdef
    have hρ : 0 < ρ := by positivity
    have hρr : ρ < r := lt_of_lt_of_le (half_lt_self (lt_min hr hr₂)) (min_le_left _ _)
    have hρr₂ : ρ < r₂ := lt_of_lt_of_le (half_lt_self (lt_min hr hr₂)) (min_le_right _ _)
    set K : Set ℂ := Metric.closedBall (t₀ : ℂ) ρ ∩ {z | 0 ≤ z.im} with hKdef
    have hKc : IsCompact K :=
      (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
    have hKup : ∀ z ∈ K, 0 < z.im → z ∈ points V := by
      intro z hz hzi
      have h1 : z ∈ Metric.ball (t₀ : ℂ) r ∩ {z | 0 < z.im} :=
        ⟨Metric.mem_ball.2 ((Metric.mem_closedBall.1 hz.1).trans_lt hρr), hzi⟩
      rw [← hVb] at h1
      exact h1.1
    have hKreal : ∀ z ∈ K, ¬ 0 < z.im → z = (z.re : ℂ) ∧ z.re ∈ I := by
      intro z hz hzi
      have h0 : z.im = 0 := le_antisymm (not_lt.1 hzi) hz.2
      have h1 : z = (z.re : ℂ) := Complex.ext rfl (by simp [h0])
      refine ⟨h1, hIb (Metric.mem_ball.2 ?_)⟩
      have h2 := Metric.mem_closedBall.1 hz.1
      rw [h1, Complex.isometry_ofReal.dist_eq] at h2
      exact h2.trans_lt hρr₂
    set ψb : ℂ → ℂ := fun z => if 0 < z.im then ψ z else (g z.re : ℂ) with hψbdef
    have hψbup : ∀ z : ℂ, 0 < z.im → ψb z = ψ z := fun z hz => if_pos hz
    have hψbre : ∀ s : ℝ, ψb (s : ℂ) = (g s : ℂ) := fun s => by
      simp [hψbdef]
    have hcont : ContinuousOn ψb K := by
      intro z hz
      by_cases hzi : 0 < z.im
      · have hzV := hKup z hz hzi
        have h1 : ContinuousAt ψ z := (hc.1.diff.differentiableAt (V.isOpen.mem_nhds hzV)).continuousAt
        have h2 : ψ =ᶠ[𝓝 z] ψb := by
          filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hzi] with y hy
          exact (hψbup y hy).symm
        exact (h1.congr h2).continuousWithinAt
      · obtain ⟨hzr, hzI⟩ := hKreal z hz hzi
        have hsplit : K = (K ∩ {z | 0 < z.im}) ∪ (K ∩ {z | ¬ 0 < z.im}) := by
          rw [← inter_union_distrib_left]
          refine (inter_eq_left.2 fun y _ => ?_).symm
          exact em (0 < y.im)
        have hval : ψb z = (g z.re : ℂ) := if_neg hzi
        rw [hsplit]
        refine ContinuousWithinAt.union ?_ ?_
        · show Tendsto ψb (𝓝[K ∩ {z | 0 < z.im}] z) (𝓝 (ψb z))
          rw [hval]
          have h1 := (hc.2.2 z.re hzI).2
          rw [← hzr] at h1
          refine (h1.mono_left (nhdsWithin_mono _ fun y hy => hKup y hy.1 hy.2)).congr' ?_
          filter_upwards [self_mem_nhdsWithin] with y hy
          exact (hψbup y hy.2).symm
        · show Tendsto ψb (𝓝[K ∩ {z | ¬ 0 < z.im}] z) (𝓝 (ψb z))
          rw [hval]
          have h1 : Tendsto Complex.re (𝓝[K ∩ {z | ¬ 0 < z.im}] z) (𝓝[I] z.re) :=
            tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
              (Complex.continuous_re.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
              (eventually_nhdsWithin_of_forall fun y hy => (hKreal y hy.1 hy.2).2)
          have h2 := Complex.continuous_ofReal.continuousAt.tendsto.comp ((hgc z.re hzI).tendsto.comp h1)
          refine h2.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with y hy
          exact (if_neg hy.2).symm
    have hinj : InjOn ψb K := by
      intro a ha b hb e
      have himg : ∀ z ∈ K, 0 < z.im → 0 < (ψb z).im := fun z hz hzi => by
        rw [hψbup z hzi]; exact hc.1.maps (hKup z hz hzi)
      have h0 : ∀ z : ℂ, ¬ 0 < z.im → (ψb z).im = 0 := fun z hz => by
        rw [show ψb z = (g z.re : ℂ) from if_neg hz, Complex.ofReal_im]
      by_cases hai : 0 < a.im <;> by_cases hbi : 0 < b.im
      · rw [hψbup a hai, hψbup b hbi] at e
        exact hc.1.inj (hKup a ha hai) (hKup b hb hbi) e
      · exact absurd (himg a ha hai) (by rw [e, h0 b hbi]; exact lt_irrefl 0)
      · exact absurd (himg b hb hbi) (by rw [← e, h0 a hai]; exact lt_irrefl 0)
      · obtain ⟨har, haI⟩ := hKreal a ha hai
        obtain ⟨hbr, hbI⟩ := hKreal b hb hbi
        rw [har, hbr, hψbre, hψbre] at e
        rw [har, hbr, hgi haI hbI (Complex.ofReal_injective e)]
    -- the inverse of the chart, extended to the plane
    have hKsub : K ⊆ points hWin ∪ onLine I := by
      intro z hz
      by_cases hzi : 0 < z.im
      · exact Or.inl hzi
      · obtain ⟨hzr, hzI⟩ := hKreal z hz hzi
        exact Or.inr ⟨z.re, hzI, hzr.symm⟩
    obtain ⟨u'', hu''⟩ : ∃ u'' : C(ℂ, ℝ), ∀ z ∈ K, u'' (ψb z) = u' z := by
      have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
      have hemb : IsClosedEmbedding (K.restrict ψb) :=
        (continuousOn_iff_continuous_restrict.1 hcont).isClosedEmbedding hinj.injective
      set E := hemb.isEmbedding.toHomeomorph
      have hc1 : Continuous fun y => u' (E.symm y : ℂ) :=
        (continuousOn_iff_continuous_restrict.1 (hu'.mono hKsub)).comp E.symm.continuous
      obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq hemb.isClosed_range ⟨_, hc1⟩
      refine ⟨G, fun z hz => ?_⟩
      have h1 := DFunLike.congr_fun hG (E ⟨z, hz⟩)
      simp only [ContinuousMap.restrict_apply, ContinuousMap.coe_mk, Homeomorph.symm_apply_apply] at h1
      exact h1
    -- the neighbourhood
    obtain ⟨δ₁, hδ₁, hd1⟩ := Metric.tendsto_nhdsWithin_nhds.1 (hc'.2.2 x' hx').2 ρ hρ
    obtain ⟨δ₂, hδ₂, hd2⟩ := Metric.continuousWithinAt_iff.1 (hg'c x' hx') ρ hρ
    obtain ⟨r', hr', hV'b⟩ := hc'.2.1.2 x' hx'
    obtain ⟨δ₃, hδ₃, hd3⟩ := Metric.isOpen_iff.1 hI'o x' hx'
    set δ := min (min δ₁ δ₂) (min r' δ₃) with hδdef
    have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (lt_min hr' hδ₃)
    have hδ1 : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
    have hδ2 : δ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
    have hδr : δ ≤ r' := (min_le_right _ _).trans (min_le_left _ _)
    have hδ3 : δ ≤ δ₃ := (min_le_right _ _).trans (min_le_right _ _)
    set O := Ioo (x' - δ) (x' + δ) with hOdef
    set W : Window := halfBallW x' δ with hWdef
    have hWp : ∀ z ∈ points W, dist z (x' : ℂ) < δ ∧ 0 < z.im := fun z hz => ⟨Metric.mem_ball.1 hz.1, hz.2⟩
    have hWV' : W ≤ V' := by
      intro z hz
      have h1 : z ∈ Metric.ball (x' : ℂ) r' ∩ {z | 0 < z.im} :=
        ⟨Metric.mem_ball.2 ((hWp z hz).1.trans_le hδr), (hWp z hz).2⟩
      rw [← hV'b] at h1
      exact h1.1
    have hOdist : ∀ t ∈ O, dist t x' < δ := fun t ht => by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]
    have hOI' : O ⊆ I' := fun t ht => hd3 (Metric.mem_ball.2 ((hOdist t ht).trans_le hδ3))
    have hgO : ∀ t ∈ O, dist (g' t) t₀ < ρ := fun t ht => hd2 (hOI' ht) ((hOdist t ht).trans_le hδ2)
    have hgOI : ∀ t ∈ O, g' t ∈ I := fun t ht => hIb (Metric.mem_ball.2 ((hgO t ht).trans hρr₂))
    have hflat : FlatEdge W O := by
      refine ⟨isOpen_Ioo, fun t ht => ⟨δ - dist t x', sub_pos.2 (hOdist t ht), ?_⟩⟩
      have hsub : Metric.ball (t : ℂ) (δ - dist t x') ⊆ Metric.ball (x' : ℂ) δ := by
        refine Metric.ball_subset_ball' ?_
        rw [Complex.isometry_ofReal.dist_eq]; linarith
      ext z
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hsub h.1, h.2⟩, h.1⟩⟩
    have hψ'K : ∀ z ∈ points W, ψ' z ∈ K ∧ 0 < (ψ' z).im := by
      intro z hz
      have h1 : dist (ψ' z) (t₀ : ℂ) < ρ := hd1 (hWV' hz) ((hWp z hz).1.trans_le hδ1)
      have h2 : 0 < (ψ' z).im := hc'.1.maps (hWV' hz)
      exact ⟨⟨Metric.mem_closedBall.2 h1.le, h2.le⟩, h2⟩
    have hψ'W : MoT.Conf ψ' W V := ⟨hc'.1.diff.mono hWV', hc'.1.inj.mono hWV', fun z hz =>
      hKup _ (hψ'K z hz).1 (hψ'K z hz).2⟩
    have hψ'H : MoT.Conf ψ' W hWin := ⟨hψ'W.diff, hψ'W.inj, hc'.1.maps.mono_left hWV'⟩
    have hΦ : MoT.Conf (ψ ∘ ψ') W hWin :=
      ⟨hc.1.diff.comp hψ'W.diff hψ'W.maps, hc.1.inj.comp hψ'W.inj hψ'W.maps, hc.1.maps.comp hψ'W.maps⟩
    have hchart : EdgeChart (ψ ∘ ψ') W hWin O J₀ (g ∘ g') := by
      refine ⟨hΦ, hflat, fun t ht => ⟨(hc.2.2 _ (hgOI t ht)).1, ?_⟩⟩
      have h1 : Tendsto ψ' (𝓝[points W] (t : ℂ)) (𝓝[points V] ((g' t : ℝ) : ℂ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((hc'.2.2 t (hOI' ht)).2.mono_left (nhdsWithin_mono _ hWV'))
          (eventually_nhdsWithin_of_forall fun z hz => hψ'W.maps hz)
      exact (hc.2.2 _ (hgOI t ht)).2.comp h1
    have hsum : ContinuousOn (fun z => w z + u'' z) (points hWin ∪ onLine J₀) := hw.add u''.continuous.continuousOn
    obtain ⟨hl2, hd2', hf2⟩ := R _ hsum W (ψ ∘ ψ') O (g ∘ g') hchart
    -- the field of this chart is the field of the chart of `ℍ`
    have hfield : restrictField W Y = chg γ W (ψ ∘ ψ') (h₀ + regular hWin (fun z => w z + u'' z)) := by
      have hidW : MoT.Conf id W V' := ⟨differentiableOn_id, injOn_id _, fun _ hz => hWV' hz⟩
      have hidV : MoT.Conf id V hWin := ⟨differentiableOn_id, injOn_id _, fun _ hz => hVH hz⟩
      have h1 : restrictField W Y = chg γ W ψ' (k + regular hWin u') := by
        rw [← S03S2.chg_incl γ hWV' Y, hYdef, MoT.chg_comp γ hc'.1 hidW]
        rfl
      have h2 : chg γ W ψ' k = chg γ W (ψ ∘ ψ') (h₀ + regular hWin w) := by
        have h3 : chg γ W ψ' (restrictField V k) = chg γ W ψ' k := by
          rw [← S03S2.chg_incl γ hVH k, MoT.chg_comp γ hidV hψ'W]
          rfl
        rw [← h3, hk, MoT.chg_comp γ hc.1 hψ'W]
      have hwc : ContinuousOn w (points hWin) := hw.mono subset_union_left
      have hwΦ : ContinuousOn (fun z => w ((ψ ∘ ψ') z)) (points W) :=
        hwc.comp hΦ.diff.continuousOn hΦ.maps
      have huΦ : ContinuousOn (fun z => u'' ((ψ ∘ ψ') z)) (points W) :=
        u''.continuous.comp_continuousOn hΦ.diff.continuousOn
      have h4 : regular W (fun z => u' (ψ' z)) = regular W (fun z => u'' ((ψ ∘ ψ') z)) := by
        refine S03S2.reg_congr fun z hz => ?_
        have h5 := hu'' _ (hψ'K z hz).1
        rw [hψbup _ (hψ'K z hz).2] at h5
        exact h5.symm
      have h6 : regular W (fun z => w ((ψ ∘ ψ') z) + u'' ((ψ ∘ ψ') z)) =
          regular W (fun z => w ((ψ ∘ ψ') z)) + regular W (fun z => u'' ((ψ ∘ ψ') z)) :=
        S03S2.reg_add (hwΦ.locallyIntegrableOn W.isOpen.measurableSet)
          (huΦ.locallyIntegrableOn W.isOpen.measurableSet)
      rw [h1, S03S2.chg_add γ hψ'H k (hu'.mono subset_union_left), h2, S03S2.chg_add γ hΦ h₀ hwc,
        S03S2.chg_add γ hΦ h₀ (hsum.mono subset_union_left), h4, h6, add_assoc]
    rw [← hfield] at hl2 hd2' hf2
    refine ⟨O, isOpen_Ioo, ⟨by linarith, by linarith⟩, hOI', _, edge_up hWV' hflat hl2, hd2', fun B hB hBm => ?_⟩
    rw [hf2 B hB hBm]
    set A := g' '' B with hAdef
    have hAI : A ⊆ I := fun _ ⟨t, ht, e⟩ => e ▸ hgOI t (hB ht)
    have hgA : g '' A ⊆ g '' I := image_mono hAI
    have hAm : MeasurableSet A :=
      hBm.image_of_continuousOn_injOn (hg'c.mono (hB.trans hOI')) (hg'i.mono (hB.trans hOI'))
    have hgAm : MeasurableSet (g '' A) :=
      hAm.image_of_continuousOn_injOn (hgc.mono hAI) (hgi.mono hAI)
    set F : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (Real.exp (γ / 2 * u'' s)) with hFdef
    have hFm : Measurable F := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((u''.continuous.comp Complex.continuous_ofReal).measurable.const_mul _))
    have h1 : ∫⁻ x in (g ∘ g') '' B, ENNReal.ofReal (Real.exp (γ / 2 * (w x + u'' x))) ∂lam₀ =
        ∫⁻ s in g '' A, (f₀ * F) s ∂lam₀ := by
      rw [image_comp]
      refine setLIntegral_congr_fun hgAm fun s hs => ?_
      simp only [Pi.mul_apply, hf₀def, piecewise_eq_of_mem _ _ _ (hgJ (hgA hs)), hFdef]
      rw [mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
    have h2 : ∫⁻ s in g '' A, (f₀ * F) s ∂lam₀ = ∫⁻ t in A, F (g t) ∂lam := by
      rw [← setLIntegral_withDensity_eq_setLIntegral_mul lam₀ hf₀m hFm hgAm,
        ← lint_image hIo.measurableSet hgc hgi hAI F, hpush, Measure.restrict_restrict_of_subset hgA]
    refine h1.trans (h2.trans (setLIntegral_congr_fun hAm fun t ht => ?_))
    obtain ⟨b, hb, rfl⟩ := ht
    have h3 : ((g' b : ℝ) : ℂ) ∈ K := by
      refine ⟨Metric.mem_closedBall.2 ?_, by simp⟩
      rw [Complex.isometry_ofReal.dist_eq]
      exact (hgO b (hB hb)).le
    have h4 := hu'' _ h3
    rw [hψbre] at h4
    simp only [hFdef, hf'def, h4]
  -- gluing
  choose O hO hxO hOI ν hν hνd hνf using loc
  obtain ⟨T, hTc, hTu⟩ := TopologicalSpace.isOpen_iUnion_countable O hO
  have hTne : T.Nonempty := by
    obtain ⟨x, hx⟩ := hI'ne
    have h1 : x ∈ ⋃ i ∈ T, O i := hTu ▸ mem_iUnion.2 ⟨⟨x, hx⟩, hxO _⟩
    obtain ⟨i, hi, -⟩ := mem_iUnion₂.1 h1
    exact ⟨i, hi⟩
  obtain ⟨e, he⟩ := hTc.exists_eq_range hTne
  set E : ℕ → Set ℝ := fun n => O (e n) with hEdef
  have hcov : I' ⊆ ⋃ n, E n := by
    intro x hx
    have h1 : x ∈ ⋃ i ∈ T, O i := hTu ▸ mem_iUnion.2 ⟨⟨x, hx⟩, hxO _⟩
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 h1
    rw [he] at hi
    obtain ⟨n, rfl⟩ := hi
    exact mem_iUnion.2 ⟨n, hxi⟩
  obtain ⟨hlim, hdiff, hres⟩ := Pf.S18_N4f.glue_limit (μ := edgeSeq γ Y) (I := I') E (fun n => ν (e n))
    (fun n => hO _) (fun n => hOI _) hcov (fun n => hν _) (fun n => hνd _)
  set Lam := Measure.sum fun n => (ν (e n)).restrict (disjointed E n)
  have hY : edgeLen γ I' Y = Lam := Pf.S18_N4f.edgeLen_eq hI'o hlim
  refine ⟨hY ▸ hlim, hY ▸ hdiff, fun B hB hBm => ?_⟩
  have hDm : ∀ n, MeasurableSet (disjointed E n) :=
    fun n => MeasurableSet.disjointed (fun m => (hO (e m)).measurableSet) n
  have hBU : B = ⋃ n, B ∩ disjointed E n := by
    rw [← inter_iUnion, iUnion_disjointed, inter_eq_left.2 (hB.trans hcov)]
  have hsubI : ∀ n, B ∩ disjointed E n ⊆ I' := fun n => inter_subset_left.trans hB
  have hterm : ∀ n, Lam (B ∩ disjointed E n) = ∫⁻ t in g' '' (B ∩ disjointed E n), f' t ∂lam := by
    intro n
    have hsub : B ∩ disjointed E n ⊆ E n := inter_subset_right.trans (disjointed_subset E n)
    rw [← Measure.restrict_eq_self Lam hsub, hres n]
    exact hνf _ _ hsub (hBm.inter (hDm n))
  have hdisj : Pairwise (Function.onFun Disjoint fun n => B ∩ disjointed E n) :=
    fun a b hab => (disjoint_disjointed E hab).mono inter_subset_right inter_subset_right
  have himg : g' '' B = ⋃ n, g' '' (B ∩ disjointed E n) := by
    conv_lhs => rw [hBU]
    rw [image_iUnion]
  have hdisj' : Pairwise (Function.onFun Disjoint fun n => g' '' (B ∩ disjointed E n)) := by
    intro a b hab
    refine disjoint_left.2 fun y ⟨p, hp, hpy⟩ ⟨q, hq, hqy⟩ => ?_
    have hpq : p = q := hg'i (hsubI a hp) (hsubI b hq) (hpy.trans hqy.symm)
    exact disjoint_left.1 (hdisj hab) hp (hpq ▸ hq)
  have himm : ∀ n, MeasurableSet (g' '' (B ∩ disjointed E n)) := fun n =>
    (hBm.inter (hDm n)).image_of_continuousOn_injOn (hg'c.mono (hsubI n)) (hg'i.mono (hsubI n))
  rw [hY]
  conv_lhs => rw [hBU]
  rw [measure_iUnion hdisj fun n => hBm.inter (hDm n), himg, lintegral_iUnion himm hdisj']
  exact tsum_congr hterm

/-! ## The charts of the plane factor through the charts of `ℍ` -/

/-- Near a point of the edge of a shore chart of the plane, its field is the field of a chart of `ℍ`, pulled back, plus a
continuous function. -/
theorem local_data {γ : ℝ} {A : Curve} (hA : OpenChord A) (hcov : HalfCover A) {h : HField} {G : PlaneField}
    {φ : ℂ → ℝ} (hφ : ContinuousOn φ IGBlueprint.H) (hG : restrictField hWin G = h + regular hWin φ)
    {i : Side} {F : SphereMap} {J : Set ℝ} {u : ℝ → ℝ} (hF : ShoreChart A i F J u) {x : ℝ} (hx : x ∈ J) :
    ∃ (F₀ : SphereMap) (J₀ : Set ℝ) (u₀ : ℝ → ℝ), HalfChart A i F₀ J₀ u₀ ∧ HalfFacts A F₀ J₀ u₀ ∧
      ∃ (V : Window) (ψ : ℂ → ℂ) (I : Set ℝ) (g : ℝ → ℝ), x ∈ I ∧ I ⊆ J ∧ V ≤ hWin ∧ EdgeChart ψ V hWin I J₀ g ∧
        EqOn u (u₀ ∘ g) I ∧ ContinuousOn (fun z => φ (localCoord F₀ z)) (points hWin ∪ onLine J₀) ∧
        restrictField V (chg γ hWin (localCoord F) G) =
          chg γ V ψ (chg γ hWin (localCoord F₀) h + regular hWin (fun z => φ (localCoord F₀ z))) := by
  obtain ⟨F₀, J₀, u₀, hF₀, V, ψ, I, g, hxI, hIJ, hVH, hc, -, -, hu, hF'⟩ := hcov.factor i F J u hF x hx
  have hf := half_facts hA hF₀
  have hVH' : V ≤ hWin := fun z hz => hVH hz
  have hw : ContinuousOn (fun z => φ (localCoord F₀ z)) (points hWin ∪ onLine J₀) := hφ.comp hf.cont hf.maps
  refine ⟨F₀, J₀, u₀, hF₀, hf, V, ψ, I, g, hxI, hIJ, hVH', hc, hu, hw, ?_⟩
  have hFc := shore_conf hA hF
  have hidV : MoT.Conf id V hWin := ⟨differentiableOn_id, injOn_id _, fun _ hz => hVH' hz⟩
  have hidH : MoT.Conf id hWin ⊤ := ⟨differentiableOn_id, injOn_id _, fun _ _ => trivial⟩
  have hF₀top : MoT.Conf (localCoord F₀) hWin ⊤ := ⟨hf.conf.diff, hf.conf.inj, fun _ _ => trivial⟩
  have h1 : restrictField V (chg γ hWin (localCoord F) G) = chg γ V (localCoord F) G := by
    rw [← S03S2.chg_incl γ hVH' (chg γ hWin (localCoord F) G), MoT.chg_comp γ hFc hidV]
    rfl
  have h2 : chg γ V (localCoord F) G = chg γ V (localCoord F₀ ∘ ψ) G := Pf.S18_N4g.chg_congr γ hF' G
  have h3 : chg γ hWin (localCoord F₀) (restrictField hWin G) = chg γ hWin (localCoord F₀) G := by
    rw [← S03S2.chg_incl γ le_top G, MoT.chg_comp γ hidH hf.conf]
    rfl
  have h4 : chg γ V ψ (chg γ hWin (localCoord F₀) G) = chg γ V (localCoord F₀ ∘ ψ) G :=
    MoT.chg_comp γ hF₀top hc.1 G
  rw [h1, h2, ← h4, ← h3, hG, S03S2.chg_add γ hf.conf h hφ]

/-- **The rule of the length in every shore chart of the plane.** -/
theorem n23_5_lenD_edge (γ : ℝ) (A : Curve) (hA : OpenChord A) (hcov : HalfCover A) (h : HField) (G : PlaneField)
    (φ : ℂ → ℝ) (hφ : ContinuousOn φ IGBlueprint.H) (hG : restrictField hWin G = h + regular hWin φ) (ν : Measure ℝ)
    (hν : HalfLength γ h A ν) (i : Side) (F : SphereMap) (J : Set ℝ) (u : ℝ → ℝ) (hF : ShoreChart A i F J u) :
    EdgeRule γ hWin J (chg γ hWin (localCoord F) G) := by
  have loc : ∀ x : J, ∃ I : Set ℝ, IsOpen I ∧ (x : ℝ) ∈ I ∧ I ⊆ J ∧ EdgeRule γ hWin I (chg γ hWin (localCoord F) G) := by
    intro x
    obtain ⟨F₀, J₀, u₀, hF₀, -, V, ψ, I, g, hxI, hIJ, hVH, hc, -, hw, hk⟩ :=
      local_data (γ := γ) hA hcov hφ hG hF x.2
    exact ⟨I, hc.2.1.1, hxI, hIJ, rule_of_chart hVH hc hF₀.isOpen (hν.edge i F₀ J₀ u₀ hF₀) hw hk⟩
  choose I hI hxI hIJ hR using loc
  rcases J.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact Pf.S18_N4f.edgeRule_empty γ hWin _
  obtain ⟨T, hTc, hTu⟩ := TopologicalSpace.isOpen_iUnion_countable I hI
  have hTne : T.Nonempty := by
    have h1 : x₀ ∈ ⋃ t ∈ T, I t := hTu ▸ mem_iUnion.2 ⟨⟨x₀, hx₀⟩, hxI _⟩
    obtain ⟨t, ht, -⟩ := mem_iUnion₂.1 h1
    exact ⟨t, ht⟩
  obtain ⟨e, he⟩ := hTc.exists_eq_range hTne
  refine Pf.S18_N4f.edgeRule_of_cover (flat_hWin hF.isOpen) (fun n => I (e n)) (fun n => hI _) (fun n => hIJ _)
    (fun x hx => ?_) (fun n => hR _)
  have h1 : x ∈ ⋃ t ∈ T, I t := hTu ▸ mem_iUnion.2 ⟨⟨x, hx⟩, hxI _⟩
  obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 h1
  rw [he] at ht
  obtain ⟨n, rfl⟩ := ht
  exact mem_iUnion.2 ⟨n, hxt⟩

/-- No probability: the field `G` of the plane is `h` plus a continuous function on `ℍ`, and `h` has a length along the chord.
The length of `G` is that of `h` with the density `exp (γ φ / 2)`, glued over the charts of `hcov`. -/
theorem n23_5_lenD (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (A : Curve) (hA : OpenChord A) (hcov : HalfCover A) (h : HField) (G : PlaneField)
    (φ : ℂ → ℝ) (hφ : ContinuousOn φ IGBlueprint.H) (hG : restrictField hWin G = h + regular hWin φ) (ν : Measure ℝ)
    (hν : HalfLength γ h A ν) : ∃ ν' : Measure ℝ, Sfc.IsCommonLength γ G A ν' := by
  have hrun : ∀ t ∈ Ioo (0 : ℝ) 1, A.run t ∈ half := fun t ht => hA.inside ⟨t, ht, rfl⟩
  have hne : ∀ t ∈ Ioo (0 : ℝ) 1, A.run t ≠ pole := fun t ht h => pole_notMem_half' (h ▸ hrun t ht)
  set d : ℝ → ℝ≥0∞ :=
    (Ioo (0 : ℝ) 1).piecewise (fun t => ENNReal.ofReal (Real.exp (γ / 2 * φ (value (A.run t))))) 0 with hddef
  have hdm : Measurable d := by
    refine ContinuousOn.measurable_piecewise ?_ continuousOn_const measurableSet_Ioo
    have h1 : ContinuousOn (fun t => value (A.run t)) (Ioo (0 : ℝ) 1) := fun t ht =>
      (continuousAt_value_of (hne t ht)).comp_continuousWithinAt
        (IGBlueprint.Lib.N17_2Window.continuous_run A).continuousWithinAt
    have h2 : ContinuousOn (fun t => φ (value (A.run t))) (Ioo (0 : ℝ) 1) := hφ.comp h1 fun t ht => by
      have h3 : pt (value (A.run t)) ∈ half := by rw [pt_value (hne t ht)]; exact hrun t ht
      exact S13C0.pt_mem.1 h3
    exact ENNReal.continuous_ofReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn (h2.const_smul (γ / 2)))
  refine ⟨ν.withDensity d, fun i => ⟨?_, fun F J u hF => ?_⟩⟩
  · exact withDensity_absolutelyContinuous ν d (measure_mono_null (compl_subset_compl.2 (hcov.seen i)) (hν.seen i))
  set k := chg γ hWin (localCoord F) G with hkdef
  rw [← edgeLen_half]
  have hR := n23_5_lenD_edge γ A hA hcov h G φ hφ hG ν hν i F J u hF
  have hJlim := (hR.len (flat_hWin hF.isOpen)).1
  have huJ : InjOn u J := hF.injOn
  have loc : ∀ x : J, ∃ I : Set ℝ, IsOpen I ∧ (x : ℝ) ∈ I ∧ I ⊆ J ∧
      ∀ B ⊆ I, MeasurableSet B → (ν.withDensity d) (u '' B) = edgeLen γ J k B := by
    intro x
    obtain ⟨F₀, J₀, u₀, hF₀, hf, V, ψ, I, g, hxI, hIJ, hVH, hc, hu, hw, hk⟩ :=
      local_data (γ := γ) hA hcov hφ hG hF x.2
    have hIo : IsOpen I := hc.2.1.1
    refine ⟨I, hIo, hxI, hIJ, fun B hB hBm => ?_⟩
    have hres := (S03A4.edge_restrict (le_refl hWin) (flat_hWin hIo) hIJ hJlim).2
    rw [show restrictField hWin k = k from by
      rw [← S03S2.chg_incl γ (le_refl hWin) k]; exact MoT.chg_id γ k] at hres
    have h1 : edgeLen γ J k B = edgeLen γ I k B := by
      rw [hres, Measure.restrict_eq_self _ hB]
    rw [h1, len_of_chart hVH hc (hν.edge i F₀ J₀ u₀ hF₀) hw hk B hB hBm]
    set C := g '' B with hCdef
    have hgc := Pf.S18_N4f.continuousOn_boundary hc
    have hgi : InjOn g I := S03A4.edge_inj (flat_hWin hF₀.isOpen) hc
    have hCJ : C ⊆ J₀ := fun _ ⟨s, hs, e⟩ => e ▸ (hc.2.2 s (hB hs)).1
    have hCm : MeasurableSet C := hBm.image_of_continuousOn_injOn (hgc.mono hB) (hgi.mono hB)
    have huC : u '' B = u₀ '' C := by
      rw [hCdef, ← image_comp]
      exact (hu.mono hB).image_eq
    have huCm : MeasurableSet (u₀ '' C) :=
      hCm.image_of_continuousOn_injOn (hF₀.cont.mono hCJ) (hf.inj.mono hCJ)
    have hchart := hν.chart i F₀ J₀ u₀ hF₀
    rw [← edgeLen_half] at hchart
    have h2 : ν.restrict (u₀ '' C) = (Measure.map u₀ ((edgeLen γ J₀ (chg γ hWin (localCoord F₀) h)).restrict J₀)).restrict
        (u₀ '' C) := by
      rw [← hchart, Measure.restrict_restrict_of_subset (image_mono hCJ)]
    rw [huC, withDensity_apply _ huCm, h2, lint_image hF₀.isOpen.measurableSet hF₀.cont hf.inj hCJ d]
    refine setLIntegral_congr_fun hCm fun s hs => ?_
    have h3 := hF₀.maps (hCJ hs)
    simp only [hddef, piecewise_eq_of_mem _ _ _ h3, hf.real s (hCJ hs)]
  choose I hI hxI hIJ hE using loc
  rcases J.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  obtain ⟨T, hTc, hTu⟩ := TopologicalSpace.isOpen_iUnion_countable I hI
  have hTne : T.Nonempty := by
    have h1 : x₀ ∈ ⋃ t ∈ T, I t := hTu ▸ mem_iUnion.2 ⟨⟨x₀, hx₀⟩, hxI _⟩
    obtain ⟨t, ht, -⟩ := mem_iUnion₂.1 h1
    exact ⟨t, ht⟩
  obtain ⟨e, he⟩ := hTc.exists_eq_range hTne
  set E : ℕ → Set ℝ := fun n => I (e n) with hEdef
  have hcovJ : J ⊆ ⋃ n, E n := by
    intro x hx
    have h1 : x ∈ ⋃ t ∈ T, I t := hTu ▸ mem_iUnion.2 ⟨⟨x, hx⟩, hxI _⟩
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 h1
    rw [he] at ht
    obtain ⟨n, rfl⟩ := ht
    exact mem_iUnion.2 ⟨n, hxt⟩
  have hDm : ∀ n, MeasurableSet (disjointed E n) :=
    fun n => MeasurableSet.disjointed (fun m => (hI (e m)).measurableSet) n
  have huae : AEMeasurable u ((edgeLen γ J k).restrict J) := hF.cont.aemeasurable hF.isOpen.measurableSet
  refine Measure.ext fun S hS => ?_
  rw [Measure.restrict_apply hS, Measure.map_apply_of_aemeasurable huae hS,
    Measure.restrict_apply' hF.isOpen.measurableSet]
  set B := J ∩ u ⁻¹' S with hBdef
  have hBm : MeasurableSet B := by
    have h1 : B = Subtype.val '' (J.restrict u ⁻¹' S) := by
      ext x
      exact ⟨fun ⟨hx, hxS⟩ => ⟨⟨x, hx⟩, hxS, rfl⟩, fun ⟨⟨y, hy⟩, hyS, e⟩ => e ▸ ⟨hy, hyS⟩⟩
    rw [h1]
    exact hF.isOpen.measurableSet.subtype_image (hF.cont.domRestrict.measurable hS)
  have hBJ : B ⊆ J := inter_subset_left
  have hSu : S ∩ u '' J = u '' B := by
    rw [hBdef, image_inter_preimage, inter_comm]
  have hRHS : u ⁻¹' S ∩ J = B := inter_comm _ _
  rw [hSu, hRHS]
  have hBU : B = ⋃ n, B ∩ disjointed E n := by
    rw [← inter_iUnion, iUnion_disjointed, inter_eq_left.2 (hBJ.trans hcovJ)]
  have hsubJ : ∀ n, B ∩ disjointed E n ⊆ J := fun n => inter_subset_left.trans hBJ
  have hdisj : Pairwise (Function.onFun Disjoint fun n => B ∩ disjointed E n) :=
    fun a b hab => (disjoint_disjointed E hab).mono inter_subset_right inter_subset_right
  have himg : u '' B = ⋃ n, u '' (B ∩ disjointed E n) := by
    conv_lhs => rw [hBU]
    rw [image_iUnion]
  have hdisj' : Pairwise (Function.onFun Disjoint fun n => u '' (B ∩ disjointed E n)) := by
    intro a b hab
    refine disjoint_left.2 fun y ⟨p, hp, hpy⟩ ⟨q, hq, hqy⟩ => ?_
    have hpq : p = q := huJ (hsubJ a hp) (hsubJ b hq) (hpy.trans hqy.symm)
    exact disjoint_left.1 (hdisj hab) hp (hpq ▸ hq)
  have himm : ∀ n, MeasurableSet (u '' (B ∩ disjointed E n)) := fun n =>
    (hBm.inter (hDm n)).image_of_continuousOn_injOn (hF.cont.mono (hsubJ n)) (huJ.mono (hsubJ n))
  rw [himg, measure_iUnion hdisj' himm]
  conv_rhs => rw [hBU]
  rw [measure_iUnion hdisj fun n => hBm.inter (hDm n)]
  exact tsum_congr fun n => hE _ _ (inter_subset_right.trans (disjointed_subset E n)) (hBm.inter (hDm n))

/-! ## A common length is unique -/

theorem isOpen_image_of_shore {A : Curve} {i : Side} {F : SphereMap} {J : Set ℝ} {u : ℝ → ℝ} (hF : ShoreChart A i F J u) :
    IsOpen (u '' J) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hF.isOpen x hx
  set a := x - r / 2 with ha
  set b := x + r / 2 with hb
  have hax : a < x := by rw [ha]; linarith
  have hxb : x < b := by rw [hb]; linarith
  have hab : Icc a b ⊆ J := fun y hy => hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.1, hy.2])
  have haJ : a ∈ J := hab ⟨le_rfl, (hax.trans hxb).le⟩
  have hbJ : b ∈ J := hab ⟨(hax.trans hxb).le, le_rfl⟩
  have hsub : Ioo a b ⊆ J := Ioo_subset_Icc_self.trans hab
  have hm := hF.mono
  cases i
  · have hm' : StrictMonoOn u J := hm
    refine mem_of_superset (Ioo_mem_nhds (hm' haJ hx hax) (hm' hx hbJ hxb)) ?_
    exact (intermediate_value_Ioo (hax.trans hxb).le (hF.cont.mono hab)).trans (image_mono hsub)
  · have hm' : StrictAntiOn u J := hm
    refine mem_of_superset (Ioo_mem_nhds (hm' hx hbJ hxb) (hm' haJ hx hax)) ?_
    exact (intermediate_value_Ioo' (hax.trans hxb).le (hF.cont.mono hab)).trans (image_mono hsub)

/-- One side suffices: a measure which has the length on one side is determined by the field. -/
theorem shore_length_unique {γ : ℝ} {h : PlaneField} {A : Curve} {i : Side} {m m' : Measure ℝ}
    (hm : Sfc.IsShoreLength γ h A i m) (hm' : Sfc.IsShoreLength γ h A i m') : m = m' := by
  let P := {p : SphereMap × Set ℝ × (ℝ → ℝ) // ShoreChart A i p.1 p.2.1 p.2.2}
  let O : P → Set ℝ := fun p => p.1.2.2 '' p.1.2.1
  have hseen : seen A i = ⋃ p, O p := by
    ext t
    constructor
    · rintro ⟨F, J, u, hF, ht⟩
      exact mem_iUnion.2 ⟨⟨(F, J, u), hF⟩, ht⟩
    · intro ht
      obtain ⟨p, hp⟩ := mem_iUnion.1 ht
      exact ⟨_, _, _, p.2, hp⟩
  obtain ⟨T, hTc, hTu⟩ := TopologicalSpace.isOpen_iUnion_countable O fun p => isOpen_image_of_shore p.2
  have h1 : m.restrict (seen A i) = m'.restrict (seen A i) := by
    rw [hseen, ← hTu]
    refine (Measure.restrict_biUnion_congr hTc).2 fun p _ => ?_
    exact (hm.2 _ _ _ p.2).trans (hm'.2 _ _ _ p.2).symm
  rwa [Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hm.1), Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hm'.1)] at h1

theorem common_length_unique {γ : ℝ} {h : PlaneField} {A : Curve} {m m' : Measure ℝ}
    (hm : Sfc.IsCommonLength γ h A m) (hm' : Sfc.IsCommonLength γ h A m') (i : Side) : m = m' :=
  shore_length_unique (hm i) (hm' i)

end MoT.N23.Piece
