import IGBlueprint.Lib.N51_1FinTreLim
import MoT.S11C1A
import MoT.S11TC

/-!
# 11.C1, part B: the coupling of the sample with the limit of 11.4 on one window

The window field is standard Borel, so the wedge has a conditional law given its window; the chord is carried over as a whole. The curves are
compared at a dense sequence of times.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper.TV (tvDist)
open scoped NNReal ENNReal Real Classical

namespace MoT.S11C1

open Anc Sk11

/-- The dense times at which curves are compared. -/
abbrev tm (i : ℕ) : ℝ≥0∞ := TopologicalSpace.denseSeq ℝ≥0∞ i

/-- **One window.** A law `μ` with a field on the window of radius `R` and a curve is coupled with a law `a ⊗ b` of a whole field and a curve. -/
theorem window {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {R : ℝ}
    {U : Ω → Fld (ballWin hWin R) × (ℝ≥0∞ → Sph)} (hU : Measurable U) (a : Measure HField) [IsProbabilityMeasure a]
    (b : Measure (ℝ≥0∞ → Sph)) [IsProbabilityMeasure b] :
    ∃ Pr : Measure (Ω × HField × (ℝ≥0∞ → Sph)), Pr.map Prod.fst = μ ∧ Pr.map Prod.snd = a.prod b ∧
      Pr {e | (U e.1).1 ≠ near R e.2.1 ∨ ∃ i, (U e.1).2 (tm i) ≠ e.2.2 (tm i)} ≤ tvDist (μ.map U) ((a.map (near R)).prod b) := by
  have s1 : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have s2 : StandardBorelSpace (Fld (ballWin hWin R)) := LQGMetric.standardBorelSpace_distOn _
  have s3 : StandardBorelSpace Sph := Lib.N51_1Fin.Tre.sb_sph
  have hn : Measurable (near R : HField → Fld (ballWin hWin R)) := S11ZG.measurable_near R
  have hq : IsProbabilityMeasure (a.map (near R : HField → Fld (ballWin hWin R))) :=
    (Measure.isProbabilityMeasure_map_iff hn.aemeasurable).2 inferInstance
  have : Nonempty HField := ⟨0⟩
  set κ : Kernel (Fld (ballWin hWin R)) HField := condDistrib (fun h : HField => h) (near R) a with hκ
  have hc : (a.map (near R)) ⊗ₘ κ = a.map fun h => (near R h, h) := compProd_map_condDistrib hn.aemeasurable aemeasurable_id
  have hκa : κ ∘ₘ (a.map (near R)) = a := by
    rw [← Measure.snd_compProd, hc, Measure.snd, Measure.map_map measurable_snd (hn.prodMk measurable_id')]
    exact Measure.map_id
  have hκn : ∀ᵐ e ∂a.map (near R), ∀ᵐ h ∂κ e, near R h = e := by
    have hm : MeasurableSet {p : Fld (ballWin hWin R) × HField | near R p.2 = p.1} := measurableSet_eq_fun (hn.comp measurable_snd) measurable_fst
    refine Measure.ae_ae_of_ae_compProd (p := fun p => near R p.2 = p.1) ?_
    rw [hc, ae_map_iff (hn.prodMk measurable_id').aemeasurable hm]
    exact Eventually.of_forall fun _ => rfl
  have hK : (κ ∥ₖ (Kernel.id : Kernel (ℝ≥0∞ → Sph) (ℝ≥0∞ → Sph))) ∘ₘ ((a.map (near R)).prod b) = a.prod b := by
    refine (Measure.prod_eq fun s t hs ht => ?_).symm
    rw [Measure.bind_apply (hs.prod ht) (Kernel.aemeasurable _)]
    simp only [Kernel.parallelComp_apply_prod]
    rw [lintegral_prod_mul (f := fun x => κ x s) (g := fun y => (Kernel.id : Kernel (ℝ≥0∞ → Sph) (ℝ≥0∞ → Sph)) y t)
      (Kernel.measurable_coe κ hs).aemeasurable (Kernel.measurable_coe _ ht).aemeasurable]
    congr 1
    · rw [← Measure.bind_apply hs κ.aemeasurable, hκa]
    · rw [← Measure.bind_apply ht (Kernel.aemeasurable _), Measure.id_comp]
  set A : Set ((Fld (ballWin hWin R) × (ℝ≥0∞ → Sph)) × HField × (ℝ≥0∞ → Sph)) :=
    {p | near R p.2.1 = p.1.1} ∩ ⋂ i, {p | p.1.2 (tm i) = p.2.2 (tm i)} with hA
  have mA : MeasurableSet A := by
    refine (measurableSet_eq_fun (hn.comp (measurable_fst.comp measurable_snd)) (measurable_fst.comp measurable_fst)).inter
      (MeasurableSet.iInter fun i => measurableSet_eq_fun (β := Sph) ?_ ?_)
    · exact (measurable_pi_apply _).comp (measurable_snd.comp measurable_fst)
    · exact (measurable_pi_apply _).comp (measurable_snd.comp measurable_snd)
  have hnull : ∀ᵐ e ∂(a.map (near R)).prod b, (κ ∥ₖ (Kernel.id : Kernel (ℝ≥0∞ → Sph) (ℝ≥0∞ → Sph))) e {z | (e, z) ∉ A} = 0 := by
    have h1 : ∀ᵐ e ∂(a.map (near R)).prod b, ∀ᵐ h ∂κ e.1, near R h = e.1 := Measure.quasiMeasurePreserving_fst.ae hκn
    filter_upwards [h1] with e he
    have hs : MeasurableSet {z : HField × (ℝ≥0∞ → Sph) | (e, z) ∉ A} := (measurable_prodMk_left mA).compl
    rw [Kernel.parallelComp_apply, Kernel.id_apply, Measure.prod_dirac, Measure.map_apply (by fun_prop) hs]
    refine measure_mono_null (fun h hh hh' => hh ⟨hh', mem_iInter.2 fun i => rfl⟩) he
  obtain ⟨Pr, p1, p2, p3⟩ := couple μ hU ((a.map (near R)).prod b) (κ ∥ₖ Kernel.id) mA hnull
  refine ⟨Pr, p1, p2.trans hK, (measure_mono fun e he hA' => ?_).trans p3⟩
  rcases he with he | ⟨i, hi⟩
  · exact he hA'.1.symm
  · exact hi (mem_iInter.1 hA'.2 i)

/-- The same for a function which is measurable up to null sets. -/
theorem window' {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {R : ℝ}
    {U : Ω → Fld (ballWin hWin R) × (ℝ≥0∞ → Sph)} (hU : AEMeasurable U μ) (a : Measure HField) [IsProbabilityMeasure a]
    (b : Measure (ℝ≥0∞ → Sph)) [IsProbabilityMeasure b] :
    ∃ Pr : Measure (Ω × HField × (ℝ≥0∞ → Sph)), Pr.map Prod.fst = μ ∧ Pr.map Prod.snd = a.prod b ∧
      Pr {e | (U e.1).1 ≠ near R e.2.1 ∨ ∃ i, (U e.1).2 (tm i) ≠ e.2.2 (tm i)} ≤ tvDist (μ.map U) ((a.map (near R)).prod b) := by
  obtain ⟨Pr, p1, p2, p3⟩ := window (μ := μ) hU.measurable_mk a b
  refine ⟨Pr, p1, p2, ?_⟩
  rw [Measure.map_congr hU.ae_eq_mk]
  refine (measure_mono_ae ?_).trans p3
  have h : ∀ᵐ e ∂Pr, U e.1 = hU.mk U e.1 := by
    have h1 : ∀ᵐ x ∂(Pr.map Prod.fst), U x = hU.mk U x := p1.symm ▸ hU.ae_eq_mk
    exact ae_of_ae_map measurable_fst.aemeasurable h1
  filter_upwards [h] with e he h2
  change (U e.1).1 ≠ near R e.2.1 ∨ ∃ i, (U e.1).2 (tm i) ≠ e.2.2 (tm i) at h2
  rw [he] at h2
  exact h2

/-- **Windows which grow slowly.** If `d n N → 0` for each `n`, there are `m N → ∞` with `d (m N) N → 0`. -/
theorem diagonal {d : ℕ → ℕ → ℝ≥0∞} (h : ∀ n, Tendsto (d n) atTop (𝓝 0)) :
    ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧ Tendsto (fun N => d (m N) N) atTop (𝓝 0) := by
  have e : ∀ n : ℕ, ∃ N₀, ∀ N ≥ N₀, d n N ≤ ((n : ℝ≥0∞) + 1)⁻¹ := fun n =>
    eventually_atTop.1 (ENNReal.tendsto_nhds_zero.1 (h n) _ (ENNReal.inv_pos.2 (by finiteness)))
  choose N₀ hN₀ using e
  set m : ℕ → ℕ := fun N => Nat.findGreatest (fun n => N₀ n ≤ N) N with hm
  have m1 : Tendsto m atTop atTop := tendsto_atTop.2 fun n => by
    filter_upwards [eventually_ge_atTop (max n (N₀ n))] with N hN
    exact Nat.le_findGreatest ((le_max_left _ _).trans hN) ((le_max_right _ _).trans hN)
  refine ⟨m, m1, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (ENNReal.tendsto_inv_nat_nhds_zero.comp m1) (Eventually.of_forall fun _ => bot_le) ?_⟩
  filter_upwards [m1.eventually_ge_atTop 1] with N hN
  have h1 : N₀ (m N) ≤ N := Nat.findGreatest_of_ne_zero (P := fun n => N₀ n ≤ N) (n := N) rfl (by show m N ≠ 0; omega)
  exact (hN₀ _ _ h1).trans (ENNReal.inv_le_inv.2 le_self_add)

/-- **11.C1**, repaired form. -/
theorem coupling' {γ w : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {S : Ω → Stage} {G : Ω → HField} {σ : Test hWin}
    (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w) (hS : SlitSample γ w P S G σ) :
    ∃ Pr : ℕ → Measure ((Ω × ℝ) × HField × (ℝ≥0∞ → Sph)),
      (∀ N : ℕ, HasLawOn (Pr N) Prod.fst (P.prod (heightLaw (N + 1)))) ∧
      (∀ N, HasLawOn (Pr N) Prod.snd ((unitWedge γ (w + 2) (.len .left)).prod
        ((stageLaw (γ ^ 2) (.adjacent (w - 2) 0)).map fun a => S11G.zoom a 1))) ∧
      ∀ R > 0, Tendsto (fun N => Pr N {e |
          near R (zoomJ γ w σ (S e.1.1) (G e.1.1) e.1.2) ≠ near R e.2.1 ∨
          ∃ i, S11G.zoom (S e.1.1) (scaleJ γ w σ (S e.1.1) (G e.1.1) e.1.2) (tm i) ≠ e.2.2 (tm i)}) atTop (𝓝 0) := by
  have hP := hS.field.prob
  have hr : (-2 : ℝ) < 0 := by norm_num
  have := S11T.stage_prob (S11T.ord hγ).1 (S11T.left_ok hw) hr
  have hp2 : IsProbabilityMeasure ((stageLaw (γ ^ 2) (.adjacent (w - 2) 0)).map fun a => S11G.zoom a 1) :=
    (Measure.isProbabilityMeasure_map_iff (S11T.measurable_zoom 1).aemeasurable).2 inferInstance
  have hpos : ∀ N : ℕ, (0 : ℝ) < N + 1 := fun N => by positivity
  have hC := (S11T.cost hγ hw hS).1
  have hsample : ∀ (R : ℝ) (N : ℕ), AEMeasurable (fun q : Ω × ℝ => (near R (zoomJ γ w σ (S q.1) (G q.1) q.2),
      S11G.zoom (S q.1) (scaleJ γ w σ (S q.1) (G q.1) q.2))) (P.prod (heightLaw (N + 1))) := fun R N => by
    have := heightLaw_prob (hpos N)
    have hm : AEMeasurable (fun q : Ω × ℝ => (S11T.dat γ w S G q.1, q.2 + -pinC γ w σ (S q.1) (G q.1))) (P.prod (heightLaw (N + 1))) :=
      ((S11T.aem_dat hS).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
        (measurable_snd.aemeasurable.add (hC.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst))
    refine ((S11T.measurable_both hγ R).comp_aemeasurable hm).congr ?_
    filter_upwards [S11T.ae_height (hpos N) (S11T.ae_pos hγ hw hS), S11T.ae_height (hpos N) (S11T.ae_simple hγ hw hS)] with q h6 h7
    refine Prod.ext ?_ ?_
    · exact (congrArg (near R) (S11T.zoom_shift γ .left 1 q.2 _ (fieldK γ w (G q.1)) (h6 _))).symm
    · show S11T.chordZoom _ = S11G.zoom _ _
      rw [S11T.scaleJ_eq]; exact S11T.chordZoom_eq h7.1 _
  have hlim : ∀ n : ℕ, Tendsto (fun N : ℕ => tvDist ((P.prod (heightLaw (N + 1))).map fun q =>
      (near ((n : ℝ) + 1) (zoomJ γ w σ (S q.1) (G q.1) q.2), S11G.zoom (S q.1) (scaleJ γ w σ (S q.1) (G q.1) q.2)))
      (((unitWedge γ (w + 2) (.len .left)).map (near ((n : ℝ) + 1))).prod
        ((stageLaw (γ ^ 2) (.adjacent (w - 2) 0)).map fun a => S11G.zoom a 1))) atTop (𝓝 0) := fun n =>
    (S11T.zoom_tendsto hγ hw hS (hpos n)).comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  obtain ⟨m, m1, m2⟩ := diagonal hlim
  have hex := fun N : ℕ =>
    have := heightLaw_prob (hpos N)
    window' (hsample ((m N : ℝ) + 1) N) (unitWedge γ (w + 2) (.len .left))
      ((stageLaw (γ ^ 2) (.adjacent (w - 2) 0)).map fun a => S11G.zoom a 1)
  choose Pr p1 p2 p3 using hex
  refine ⟨Pr, fun N => ⟨measurable_fst.aemeasurable, p1 N⟩, fun N => ⟨measurable_snd.aemeasurable, p2 N⟩, fun R _ => ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds m2 (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ).comp m1).eventually_ge_atTop R] with N hN
  refine (measure_mono fun e he => ?_).trans (p3 N)
  refine he.imp_left fun h1 h2 => h1 (S11ZA.near_mono ?_ h2)
  have : R ≤ (m N : ℝ) := hN
  linarith

end MoT.S11C1
