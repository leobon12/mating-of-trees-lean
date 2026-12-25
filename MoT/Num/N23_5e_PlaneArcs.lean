import MoT.Num.N23_5e_Chord

/-! # 23.5, step e: from the arcs of the chord to measures in the plane, for one realization

The field in the plane is the field of the wedge plus a function `φ` which is continuous on `ℍ`. The chaos and the length both get the density
`e^{γφ/2}`. Two measures which agree on the arcs of a simple curve agree on the curve (`restrict_eq_of_arcs`), and the chaos does not charge
the complement of the chord (`vague_null`). So an equality for all arcs on the wedge is an equality of measures in the plane (`assemble`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.N23.ChordChaos

variable {γ : ℝ}

/-- Two measures which agree on the arcs of a simple curve agree on the curve. -/
theorem restrict_eq_of_arcs {e : ℝ → ℂ} (hc : ContinuousOn e (Ioi 0)) (hi : InjOn e (Ioi 0)) {μ₁ μ₂ : Measure ℂ}
    (h : ∀ a b : ℝ, 0 ≤ a → a < b → μ₁ (e '' Ioc a b) = μ₂ (e '' Ioc a b)) (hf : ∀ a b : ℝ, 0 ≤ a → a < b → μ₁ (e '' Ioc a b) ≠ ∞) :
    ∀ B : Set ℂ, MeasurableSet B → μ₁ (B ∩ e '' Ioi 0) = μ₂ (B ∩ e '' Ioi 0) := by
  have hE : MeasurableEmbedding ((Ioi (0 : ℝ)).domRestrict e) := hc.measurableEmbedding measurableSet_Ioi hi
  have hv : MeasurableEmbedding (Subtype.val : Ioi (0 : ℝ) → ℝ) := MeasurableEmbedding.subtype_coe measurableSet_Ioi
  set κ : Measure ℂ → Measure ℝ := fun μ => (μ.comap ((Ioi (0 : ℝ)).domRestrict e)).map Subtype.val with hκ
  have hκa : ∀ (μ : Measure ℂ) (S : Set ℝ), κ μ S = μ (e '' (S ∩ Ioi 0)) := by
    intro μ S
    rw [hκ]
    dsimp only
    rw [hv.map_apply, hE.comap_apply]
    exact congrArg μ (image_domRestrict e (Ioi 0) S)
  have hIoc : ∀ a b : ℝ, Ioc a b ∩ Ioi 0 = Ioc (max a 0) b := by
    intro a b; ext x; simp only [mem_inter_iff, mem_Ioc, mem_Ioi, max_lt_iff]; tauto
  have key : κ μ₁ = κ μ₂ := by
    refine Measure.ext_of_Ioc' _ _ (fun a b _ => ?_) (fun a b _ => ?_)
    · rw [hκa, hIoc]
      rcases lt_or_ge (max a 0) b with hb | hb
      · exact hf _ _ (le_max_right _ _) hb
      · rw [Ioc_eq_empty (not_lt.2 hb), image_empty, measure_empty]; exact ENNReal.zero_ne_top
    · rw [hκa, hκa, hIoc]
      rcases lt_or_ge (max a 0) b with hb | hb
      · exact h _ _ (le_max_right _ _) hb
      · rw [Ioc_eq_empty (not_lt.2 hb), image_empty, measure_empty, measure_empty]
  intro B _
  have hB : B ∩ e '' Ioi 0 = e '' ((e ⁻¹' B) ∩ Ioi 0) := by rw [inter_comm (e ⁻¹' B), image_inter_preimage, inter_comm]
  rw [hB, ← hκa, ← hκa, key]

/-- An open set which no approximation charges has no mass in the vague limit. -/
theorem vague_null {U O : Set ℂ} {μs : ℕ → Measure ℂ} {M : Measure ℂ} (H : QuantumZipper.IsVagueLimitOn U μs M) (hO : IsOpen O)
    (hOU : O ⊆ U) (h0 : ∀ j, μs j O = 0) : M O = 0 := by
  refine measure_null_of_locally_null O fun x hx => ?_
  obtain ⟨f, hf1, hfc, hfd, hfr, hfx⟩ := exists_contDiff_tsupport_subset (n := 0) (hO.mem_nhds hx)
  have hf : Continuous f := hfd.continuous
  have hpos : ∀ z, 0 ≤ f z := fun z => (hfr (mem_range_self z)).1
  have hz : ∀ j, ∫ z, f z ∂μs j = 0 := fun j => by
    refine integral_eq_zero_of_ae ?_
    refine Filter.mem_of_superset (compl_mem_ae_iff.2 (h0 j)) fun z hz => ?_
    exact image_eq_zero_of_notMem_tsupport fun h => hz (hf1 h)
  have hM : ∫ z, f z ∂M = 0 := by
    have := H.2.2 f hf hfc (hf1.trans hOU)
    simp only [hz] at this
    exact tendsto_nhds_unique this tendsto_const_nhds
  have hint : Integrable f M := by
    rw [← integrableOn_iff_integrable_of_support_subset (subset_tsupport f)]
    refine Measure.integrableOn_of_bounded (M := 1) (H.2.1 _ hfc (hf1.trans hOU)).ne hf.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (hpos z)]
    exact (hfr (mem_range_self z)).2
  have hae := (integral_eq_zero_iff_of_nonneg hpos hint).1 hM
  refine ⟨{z | f z ≠ 0}, mem_nhdsWithin_of_mem_nhds ((isOpen_ne_fun hf continuous_const).mem_nhds ?_), hae⟩
  show f x ≠ 0
  rw [hfx]; exact one_ne_zero

/-- The part of `ℍ` off an open chord is open. -/
theorem isOpen_off {A : Curve} (hA : OpenChord A) : IsOpen (IGBlueprint.H \ point A '' Ioo 0 1) := by
  have hH : IsOpen IGBlueprint.H := hWin.isOpen
  have hcl : IsClosed (pt ⁻¹' A.trace) :=
    (isCompact_Icc.image_of_continuousOn (IGBlueprint.Lib.N17_2Window.continuous_run A).continuousOn).isClosed.preimage OnePoint.continuous_coe
  convert hH.sdiff hcl using 1
  ext z
  refine and_congr_right fun hz => not_congr ⟨?_, ?_⟩
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨w, -, hw⟩ := hA.inside ⟨t, ht, rfl⟩
    refine ⟨t, ⟨ht.1.le, ht.2.le⟩, ?_⟩
    unfold point; rw [← hw]; rfl
  · rintro ⟨t, ht, e⟩
    refine ⟨t, ⟨lt_of_le_of_ne ht.1 fun h => ?_, lt_of_le_of_ne ht.2 fun h => ?_⟩, by unfold point; rw [e]; rfl⟩
    · rw [← h] at e
      have h2 : z = 0 := OnePoint.coe_injective (e.symm.trans hA.start)
      rw [h2] at hz; exact lt_irrefl (0 : ℝ) hz
    · rw [h] at e
      exact OnePoint.coe_ne_infty z (e.symm.trans hA.finish)

/-- **One realization.** -/
theorem assemble {x : HField × Curve} {G : PlaneField} {φ : ℂ → ℝ} {τ : ℝ → ℝ≥0} {m ν νG : Measure ℝ} {M M₀ : Measure ℂ} {C : ℝ≥0∞}
    (hx : Fine γ x) (hA : OpenChord x.2) (hφ : ContinuousOn φ IGBlueprint.H) (hG : restrictField hWin G = x.1 + regular hWin φ)
    (hm : m (Ioo 0 1)ᶜ = 0) (hτ : Clock γ x τ) (hr : ChaosRule γ hWin x.1 (m.map (point x.2)) M₀) (hC : C ≠ ∞)
    (hMC : ∀ a b : ℝ, 0 ≤ a → a < b → M₀ (tip x.2 '' Ioc (τ a) (τ b)) = C * ENNReal.ofReal (b - a))
    (hν : ∀ a b : ℝ, 0 ≤ a → a ≤ b → ν {t | t ∈ Ioo 0 1 ∧ point x.2 t ∈ tip x.2 '' Ioc (τ a) (τ b)} = ENNReal.ofReal (b - a))
    (hνG : νG = ν.withDensity fun t => ENNReal.ofReal (Real.exp (γ / 2 * φ (point x.2 t))))
    (hM : QuantumZipper.IsVagueLimitOn IGBlueprint.H (chaosSeq γ G (m.map (point x.2))) M) :
    M = C • (νG.restrict (Ioo 0 1)).map (point x.2) := by
  have hH : IsOpen IGBlueprint.H := hWin.isOpen
  have hpm := measurable_point x.2
  set A := x.2 with hAdef
  set T : Set ℂ := point A '' Ioo 0 1 with hT
  set f : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.exp (γ / 2 * φ z)) with hf
  set N : Measure ℂ := (ν.restrict (Ioo 0 1)).map (point A) with hN
  have hTH : T ⊆ IGBlueprint.H := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨w, hw, e⟩ := hA.inside ⟨t, ht, rfl⟩
    unfold point; rw [← e]; exact hw
  have hO := isOpen_off hA
  have hTm : MeasurableSet T := by
    have : T = IGBlueprint.H \ (IGBlueprint.H \ T) := (sdiff_sdiff_cancel_left hTH).symm
    rw [this]; exact hH.measurableSet.diff hO.measurableSet
  -- the chaos of the plane field from the chaos of the wedge field
  have h1 : ∀ B ⊆ IGBlueprint.H, MeasurableSet B → M B = ∫⁻ z in B, f z ∂M₀ := by
    obtain ⟨M', h2, h3⟩ := hr.2 φ hφ hWin id (Anc.conf_id hWin) (m.map (point A)) (by
      simp [Measure.map_id])
    rw [chg_id, ← hG] at h2
    have h4 : M = M' := by
      refine QuantumZipper.isVagueLimitOn_unique hH hM ?_
      rw [chaosSeq_eq]; exact h2
    intro B hB hBm
    rw [h4, h3 B hB hBm, image_id]
  -- nothing off the chord
  have h5 : M (IGBlueprint.H \ T) = 0 := by
    refine vague_null hM hO sdiff_subset fun j => withDensity_absolutelyContinuous _ _ ?_
    rw [Measure.map_apply hpm hO.measurableSet]
    exact measure_mono_null (fun t ht h => ht.2 ⟨t, h, rfl⟩) hm
  -- on the wedge the chaos and the multiple of the length agree on the chord
  have hTe : (fun s => tip A (τ s)) '' Ioi 0 = T := (clock_trace hτ).trans (trace_eq hx).symm
  have hinj : Function.Injective (tip A) := (cap_time (Zip.capOf_spec hx.drives) hx.nice).choose_spec.2.2.2.2.1
  have h6 : ∀ B : Set ℂ, MeasurableSet B → M₀ (B ∩ T) = (C • N) (B ∩ T) := by
    have harc : ∀ a b : ℝ, 0 ≤ a → a < b → M₀ ((fun s => tip A (τ s)) '' Ioc a b) = C * ENNReal.ofReal (b - a) := fun a b ha hab => by
      rw [← clock_arc hτ ha hab.le]; exact hMC a b ha hab
    have hc1 : ContinuousOn (fun s => tip A (τ s)) (Ioi 0) := (cont_tip hx).comp_continuousOn (hτ.cont.mono Ioi_subset_Ici_self)
    have hi1 : InjOn (fun s => tip A (τ s)) (Ioi 0) := fun s hs t ht e =>
      hτ.mono.injOn (Ioi_subset_Ici_self hs) (Ioi_subset_Ici_self ht) (hinj e)
    rw [← hTe]
    refine restrict_eq_of_arcs hc1 hi1 (fun a b ha hab => ?_) fun a b ha hab => ?_
    · have hms : MeasurableSet ((fun s => tip A (τ s)) '' Ioc a b) :=
        measurableSet_Ioc.image_of_continuousOn_injOn (hc1.mono fun s hs => lt_of_le_of_lt ha hs.1)
          (hi1.mono fun s hs => lt_of_le_of_lt ha hs.1)
      rw [harc a b ha hab, Measure.smul_apply, smul_eq_mul, hN, Measure.map_apply hpm hms, Measure.restrict_apply (hpm hms),
        ← hν a b ha hab.le, clock_arc hτ ha hab.le]
      congr 2; ext t; exact and_comm
    · rw [harc a b ha hab]; exact ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top
  have h7 : M₀.restrict T = (C • N).restrict T := by
    ext B hB; rw [Measure.restrict_apply hB, Measure.restrict_apply hB, h6 B hB]
  set g : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.exp (γ / 2 * IGBlueprint.H.indicator φ z)) with hg
  have hgm : Measurable g := by
    have : Measurable (IGBlueprint.H.indicator φ) := by
      have := hφ.measurable_piecewise (g := fun _ => (0 : ℝ)) continuousOn_const hH.measurableSet
      rwa [show IGBlueprint.H.piecewise φ (fun _ => (0 : ℝ)) = IGBlueprint.H.indicator φ from piecewise_eq_indicator] at this
    exact ((this.const_mul _).exp).ennreal_ofReal
  have hfg : ∀ z ∈ T, f z = g z := fun z hz => by simp only [hf, hg]; rw [indicator_of_mem (hTH hz)]
  ext B hB
  have h8 : M B = M (B ∩ T) := by
    refine le_antisymm ?_ (measure_mono inter_subset_left)
    calc M B ≤ M ((B ∩ T) ∪ ((IGBlueprint.H \ T) ∪ IGBlueprint.Hᶜ)) := measure_mono fun z hz => by
          by_cases h : z ∈ T
          · exact Or.inl ⟨hz, h⟩
          · by_cases h' : z ∈ IGBlueprint.H
            · exact Or.inr (Or.inl ⟨h', h⟩)
            · exact Or.inr (Or.inr h')
      _ ≤ M (B ∩ T) + (M (IGBlueprint.H \ T) + M IGBlueprint.Hᶜ) :=
          (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
      _ = M (B ∩ T) := by rw [h5, hM.1, add_zero, add_zero]
  have hBT := hB.inter hTm
  have hpB : MeasurableSet (point A ⁻¹' B ∩ Ioo 0 1) := (hpm hB).inter measurableSet_Ioo
  have hset : point A ⁻¹' (B ∩ T) ∩ Ioo 0 1 = point A ⁻¹' B ∩ Ioo 0 1 := by
    ext t; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, t, h.2, rfl⟩, h.2⟩⟩
  rw [h8, h1 _ (inter_subset_right.trans hTH) hBT, setLIntegral_congr_fun hBT fun z hz => hfg z hz.2,
    ← Measure.restrict_restrict_of_subset (inter_subset_right : B ∩ T ⊆ T), h7,
    Measure.restrict_restrict_of_subset (inter_subset_right : B ∩ T ⊆ T), Measure.restrict_smul, lintegral_smul_measure,
    Measure.smul_apply, hN, setLIntegral_map hBT hgm hpm, Measure.restrict_restrict (hpm hBT), hset,
    Measure.map_apply hpm hB, Measure.restrict_apply (hpm hB), hνG, withDensity_apply _ hpB]
  congr 1
  exact (setLIntegral_congr_fun hpB fun t ht => hfg _ ⟨t, ht.2, rfl⟩).symm

end MoT.N23.ChordChaos
