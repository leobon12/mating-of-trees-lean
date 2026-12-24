import MoT.S35Z2A

/-!
# DMS 1.18 and 1.19 for surfaces, part A: the setting for an arbitrary embedding

In the paper the items speak of a path-decorated quantum surface `(ℍ, h, η; 0, ∞)`; the field `h` is known up to `h ↦ h(a ·) + Q log a` only.
`SurfSetting` and `SurfFull` ask for the law of the surface, not for the law of the field in one chosen chart (`Zip.Setting`, `Zip.Full`).
`SurfFull.chart`: beside every embedding there is the one of the chosen chart, on the same probability space and with the same surface.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Full

open MoT.Zip MoT.Sk35 MoT.S35Z2A

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve}
  {F : (e : Side) → Ω → For.Forest γ e.opp}

/-- **The setting of DMS 1.18 for a surface**: the path-decorated surface `(ℍ, h, c; 0, ∞)` is the wedge of weight `3γ²/2 - 2` with an independent
`SLE_{κ'}`. The embedding `(h, c)` is arbitrary; it may be random and depend on everything. -/
structure SurfSetting (γ : ℝ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → HField) (c : Ω → Curve) : Prop where
  prob : IsProbabilityMeasure P
  law : HasLawOn P (fun ω => deco γ (h ω, c ω)) (((thickField γ (topW γ)).prod (adjLaw (ctr γ) 0 0)).map (deco γ))

/-- **The whole figure for a surface**: the same with the two independent forests `F` below the real line. -/
structure SurfFull (γ : ℝ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → HField) (c : Ω → Curve)
    (F : (e : Side) → Ω → For.Forest γ e.opp) : Prop where
  prob : IsProbabilityMeasure P
  law : HasLawOn P (fun ω => (deco γ (h ω, c ω), F .left ω, F .right ω)) ((figLaw γ).map Fig.surf)

/-- The setting in the chosen chart is one of the surface. -/
theorem surfFull_of_full (H : Zip.Full γ P h c F) : SurfFull γ P h c F := by
  have ms : Measurable (Fig.surf (γ := γ)) := ((measurable_deco γ).comp measurable_fst).prodMk measurable_snd
  refine ⟨H.prob, ms.comp_aemeasurable H.law.1, ?_⟩
  rw [show figLaw γ = _ from H.law.2.symm]
  exact (AEMeasurable.map_map_of_aemeasurable ms.aemeasurable H.law.1).symm

/-- The same without the forests. -/
theorem surfSetting_of_setting (H : Zip.Setting γ P h c) : SurfSetting γ P h c := by
  refine ⟨H.prob, (measurable_deco γ).comp_aemeasurable H.law.1, ?_⟩
  rw [← H.law.2]
  exact (AEMeasurable.map_map_of_aemeasurable (measurable_deco γ).aemeasurable H.law.1).symm

/-- The figure without its forests. -/
theorem SurfFull.setting (H : SurfFull γ P h c F) : SurfSetting γ P h c := by
  refine ⟨H.prob, measurable_fst.comp_aemeasurable H.law.1, ?_⟩
  have ms : Measurable (Fig.surf (γ := γ)) := ((measurable_deco γ).comp measurable_fst).prodMk measurable_snd
  have e1 : P.map (fun ω => deco γ (h ω, c ω)) = ((figLaw γ).map Fig.surf).map Prod.fst := by
    rw [← H.law.2]; exact (AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable H.law.1).symm
  rw [e1, Measure.map_map measurable_fst ms]
  have e2 : (Prod.fst ∘ Fig.surf (γ := γ)) = deco γ ∘ Prod.fst := rfl
  rw [e2, ← Measure.map_map (measurable_deco γ) measurable_fst]
  congr 1
  unfold figLaw
  rw [Measure.map_fst_prod, measure_univ, one_smul]

attribute [local irreducible] dex in
/-- `Z` reads the chart, right on a measurable set of surfaces which has probability one. -/
theorem chart_read (hγ : Range γ) : ∃ (G : Set (DBead γ 1)) (Z : DBead γ 1 → HField × Curve), MeasurableSet G ∧ Measurable Z ∧
    (∀ d ∈ G, deco γ (Z d) = d) ∧ ∀ᵐ x ∂((thickField γ (topW γ)).prod (adjLaw (ctr γ) 0 0)), deco γ x ∈ G ∧ Z (deco γ x) = x := by
  have h0 := (sq_range hγ).1
  have := prob_chord hγ
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have : StandardBorelSpace Curve := Lib.N56_3Fin.borel_curve
  obtain ⟨A, mA, hA, hone⟩ := slice (γ := γ) (W := topW γ) h0 (by unfold topW; nlinarith [(sq_range hγ).2.1])
  have : StandardBorelSpace A := mA.standardBorel
  obtain ⟨Z, mZ, hZ⟩ := exists_section mA hone
  let Ψ : (A × Curve) × ℝ → Dec hWin 1 := fun q => dex γ q.2 ((q.1.1 : HField), fun _ => q.1.2)
  have mΨ : Measurable Ψ := (measurable_dex γ).comp
    (((measurable_subtype_coe.comp (measurable_fst.comp measurable_fst)).prodMk
      (measurable_pi_iff.2 fun _ => measurable_snd.comp measurable_fst)).prodMk measurable_snd)
  have hinj : Function.Injective Ψ := by
    rintro ⟨⟨a, k⟩, S⟩ ⟨⟨a', k'⟩, S'⟩ e
    have e : dex γ S ((a : HField), fun _ => k) = dex γ S' ((a' : HField), fun _ => k') := e
    have e1 : dex γ (S + -S') ((a : HField), fun _ => k) = ((a' : HField), fun _ => k') := by
      rw [← dex_dex, e, dex_dex, add_neg_cancel, dex_zero]
    have e2 : dfl γ (S + -S') a = a' := (dex_fst (S + -S') ((a : HField), fun _ => k)).symm.trans (congrArg Prod.fst e1)
    have h1 : S + -S' = 0 := hone a a.2 _ (by rw [dfl_chg, e2]; exact a'.2)
    rw [h1, dex_zero] at e1
    have e3 := congrArg Prod.fst e1
    have e4 := congrFun (congrArg Prod.snd e1) 0
    exact Prod.ext (Prod.ext (Subtype.ext e3) e4) (by show S = S'; linarith)
  have hemb := mΨ.measurableEmbedding hinj
  have hdeco : ∀ (S : ℝ) (p : Dec hWin 1), DBead.mk γ (dex γ S p) = DBead.mk γ p := fun S p =>
    (Quot.sound ⟨Real.exp S, Real.exp_pos S, by unfold dex; rfl⟩).symm
  refine ⟨{d | ∃ a ∈ A, ∃ k, d = deco γ (a, k)}, Z, ?_, mZ, ?_, ?_⟩
  · show MeasurableSet ((DBead.mk γ (n := 1)) ⁻¹' {d | ∃ a ∈ A, ∃ k, d = deco γ (a, k)})
    convert hemb.measurableSet_range using 1
    ext p
    constructor
    · rintro ⟨a, ha, k, hp⟩
      obtain ⟨t, ht, h2⟩ := (DBead.mk_eq_iff γ _ _).1 hp.symm
      exact ⟨((⟨a, ha⟩, k), Real.log t), by rw [h2]; exact (dex_log ht _).symm⟩
    · rintro ⟨⟨⟨a, k⟩, S⟩, rfl⟩
      exact ⟨a, a.2, k, hdeco S _⟩
  · rintro d ⟨a, ha, k, rfl⟩
    rw [hZ a ha k]
  · have h1 : ∀ᵐ x ∂((thickField γ (topW γ)).prod (adjLaw (ctr γ) 0 0)), x.1 ∈ A := Measure.quasiMeasurePreserving_fst.ae hA
    filter_upwards [h1] with x hx using ⟨⟨x.1, hx, x.2, rfl⟩, hZ _ hx _⟩

/-- **Every embedding has the chart of the setting beside it**, with the same decorated surface. -/
theorem SurfFull.chart (hγ : Range γ) (H : SurfFull γ P h c F) : ∃ (h' : Ω → HField) (c' : Ω → Curve), Zip.Full γ P h' c' F ∧
    ∀ᵐ ω ∂P, deco γ (h ω, c ω) = deco γ (h' ω, c' ω) := by
  obtain ⟨G, Z, mG, mZ, g1, g2⟩ := chart_read hγ
  have := prob_chord hγ
  have ms : Measurable (Fig.surf (γ := γ)) := ((measurable_deco γ).comp measurable_fst).prodMk measurable_snd
  have mW : Measurable fun s : DBead γ 1 × For.Forest γ Side.left.opp × For.Forest γ Side.right.opp => ((Z s.1, s.2) : Fig γ) :=
    (mZ.comp measurable_fst).prodMk measurable_snd
  have g3 : ∀ᵐ q ∂figLaw γ, deco γ q.1 ∈ G ∧ Z (deco γ q.1) = q.1 := by
    unfold figLaw; exact Measure.quasiMeasurePreserving_fst.ae g2
  refine ⟨fun ω => (Z (deco γ (h ω, c ω))).1, fun ω => (Z (deco γ (h ω, c ω))).2, ⟨H.prob, mW.comp_aemeasurable H.law.1, ?_⟩, ?_⟩
  · have e1 : P.map (fun ω => ((Z (deco γ (h ω, c ω)), F .left ω, F .right ω) : Fig γ)) = ((figLaw γ).map Fig.surf).map
        fun s => ((Z s.1, s.2) : Fig γ) := by
      rw [← H.law.2]; exact (AEMeasurable.map_map_of_aemeasurable mW.aemeasurable H.law.1).symm
    refine e1.trans ?_
    rw [Measure.map_map mW ms]
    have e2 : (fun s => ((Z s.1, s.2) : Fig γ)) ∘ Fig.surf =ᵐ[figLaw γ] id := by
      filter_upwards [g3] with q hq using Prod.ext hq.2 rfl
    rw [Measure.map_congr e2, Measure.map_id]; rfl
  · have h1 : ∀ᵐ s ∂((figLaw γ).map (Fig.surf (γ := γ))), s.1 ∈ G :=
      (ae_map_iff ms.aemeasurable (measurable_fst mG)).2 (g3.mono fun q hq => hq.1)
    filter_upwards [HasLawOn.ae H.law h1] with ω hω using (g1 _ hω).symm

end MoT.Full
