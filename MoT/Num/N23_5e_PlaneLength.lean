import MoT.Num.N23_5_lenD

/-! # 23.5, step e: the length of the chord in the plane, with its measure named

`Piece.n23_5_lenD` says that some measure is the length of the chord in the plane field. Step e needs to know which one: the length in the
field on `ℍ` with the density `e^{γφ/2}`, where `φ` is the difference of the two fields. The proof is the one of `n23_5_lenD`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT.N23.Piece MoT.Sfc MoT.Anc

namespace MoT.N23.ChordChaos

/-- **The length of the chord in the plane**: if the plane field is `h + φ` on `ℍ`, it is `e^{γφ/2}` times the length in `h`. -/
theorem plane_length {γ : ℝ} {A : Curve} (hA : OpenChord A) (hcov : HalfCover A) {h : HField} {G : PlaneField} {φ : ℂ → ℝ}
    (hφ : ContinuousOn φ IGBlueprint.H) (hG : restrictField hWin G = h + regular hWin φ) {ν : Measure ℝ} (hν : HalfLength γ h A ν) :
    Sfc.IsCommonLength γ G A (ν.withDensity fun t => ENNReal.ofReal (Real.exp (γ / 2 * φ (point A t)))) := by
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
  have hdν : (ν.withDensity fun t => ENNReal.ofReal (Real.exp (γ / 2 * φ (point A t)))) = ν.withDensity d := by
    refine withDensity_congr_ae ?_
    have h0 : ∀ᵐ t ∂ν, t ∈ halfSeen A .left := ae_iff.2 (hν.seen .left)
    filter_upwards [h0] with t ⟨F, J, u, hF, x, hx, e⟩
    have ht : t ∈ Ioo (0 : ℝ) 1 := e ▸ hF.maps hx
    rw [hddef, piecewise_eq_of_mem _ _ _ ht]; rfl
  rw [hdν]
  refine fun i => ⟨?_, fun F J u hF => ?_⟩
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
    have h1 : B = Subtype.val '' (J.domRestrict u ⁻¹' S) := by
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

end MoT.N23.ChordChaos
