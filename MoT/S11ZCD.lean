import MoT.S11ZCB
import MoT.S11ZAD

/-!
# The zoom at a point of the plane, part D: densities, and a random height

* `compare`: a law which near the root has a density with respect to the model has the same zooms, in the limit; the germ of the model is trivial
  (`S11ZG.germ_plane`). Text `13-roots.tex` 88 to 102.
* `tv_mix`: laws which are close for almost every height are close jointly with the height.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper.TV (tvDist le_tvDist le_tvDist')
open scoped NNReal ENNReal Real Classical

namespace MoT.S11ZC

open Anc

variable {γ : ℝ}

/-- The zoom can be read on radius `δ`. -/
def readable (γ r R δ b : ℝ) : Set PlaneField := {h | scaleC γ δ b h = scaleC γ r b h ∧ scaleC γ r b h * R ≤ δ}

/-- The event `S` of the zoom, read on radius `δ`. -/
def onSmall (γ R δ b : ℝ) (S : Set (Fld (ballWin ⊤ R))) : Set PlaneField := {h | scaleC γ δ b h * R ≤ δ ∧ near R (zoomC γ δ b h) ∈ S}

theorem mem_onSmall {r R δ b : ℝ} {S : Set (Fld (ballWin ⊤ R))} {h : PlaneField} (hp : h ∈ readable γ r R δ b) :
    h ∈ onSmall γ R δ b S ↔ near R (zoomC γ r b h) ∈ S := by
  have e : zoomC γ δ b h = zoomC γ r b h := by rw [zoomC_eq, zoomC_eq, hp.1]
  exact ⟨fun h => e ▸ h.2, fun h => ⟨by rw [hp.1]; exact hp.2, e.symm ▸ h⟩⟩

theorem readable_event {r R δ b : ℝ} (hδ : δ ≤ r) :
    MeasurableSet[MeasurableSpace.comap (near r) inferInstance] (readable γ r R δ b)ᶜ := by
  have := LQGMetric.standardBorelSpace_distOn (⊤ : Window)
  have := LQGMetric.standardBorelSpace_distOn (ballWin ⊤ r)
  refine MeasurableSet.compl (S11ZA.saturated (S11ZG.measurable_near r) ?_ fun h h' he hp => ?_)
  · exact (measurableSet_eq_fun (measurable_scale1 γ δ b) (measurable_scale1 γ r b)).inter
      (measurableSet_le ((measurable_scale1 γ r b).mul_const R) measurable_const)
  · show scaleC γ δ b h' = scaleC γ r b h' ∧ scaleC γ r b h' * R ≤ δ
    rw [scaleC_near r b he.symm, scaleC_near δ b (near_mono hδ he.symm)]
    exact hp

theorem measurable_read (γ r R b : ℝ) : Measurable fun h : PlaneField => near R (zoomC γ r b h) :=
  (S11ZG.measurable_near R).comp (measurable_zoom1 γ r b)

theorem onSmall_event {R δ b : ℝ} {S : Set (Fld (ballWin ⊤ R))} (hS : MeasurableSet S) :
    MeasurableSet[MeasurableSpace.comap (near δ) inferInstance] (onSmall γ R δ b S) := by
  have := LQGMetric.standardBorelSpace_distOn (⊤ : Window)
  have := LQGMetric.standardBorelSpace_distOn (ballWin ⊤ δ)
  refine S11ZA.saturated (S11ZG.measurable_near δ) ?_ fun h h' he hp => ?_
  · exact (measurableSet_le ((measurable_scale1 γ δ b).mul_const R) measurable_const).inter (measurable_read γ δ R b hS)
  · have h2 : scaleC γ δ b h' = scaleC γ δ b h := scaleC_near δ b he.symm
    refine ⟨by rw [h2]; exact hp.1, ?_⟩
    rw [zoomC_eq, h2, rescale_near (scaleC_pos _ _ _ _) hp.1 b he.symm]
    exact hp.2

/-- The radii `1/(n+1)`. -/
abbrev rd (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem rd_small {r : ℝ} (hr : 0 < r) : ∀ᶠ n in atTop, rd n ≤ r :=
  (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hr)).mono fun _ h => h.le

/-- A law with a density near the root has the same zoom as the model, in the limit. -/
theorem compare {θ r : ℝ} (hr : 0 < r) {N : Measure PlaneField} [IsProbabilityMeasure N] [IsProbabilityMeasure (modelC θ)]
    (hac : N.map (near r) ≪ (modelC θ).map (near r)) {R : ℝ}
    (hread : ∀ δ, 0 < δ → δ ≤ r → Tendsto (fun b => modelC θ (readable γ r R δ b)ᶜ) atTop (𝓝 0)) :
    Tendsto (fun b => tvDist (N.map fun h => near R (zoomC γ r b h)) ((modelC θ).map fun h => near R (zoomC γ r b h))) atTop (𝓝 0) := by
  set M := modelC θ
  refine ENNReal.tendsto_nhds_zero.2 fun c hc => ?_
  have hc1 : min c 1 ≠ ⊤ := ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne
  set ε := (min c 1).toReal / 3 with hε'
  have hε : 0 < ε := div_pos (ENNReal.toReal_pos (lt_min hc one_pos).ne' hc1) (by norm_num)
  have hsum : ENNReal.ofReal ε + ENNReal.ofReal ε + ENNReal.ofReal ε ≤ c := by
    rw [← ENNReal.ofReal_add hε.le hε.le, ← ENNReal.ofReal_add (by positivity) hε.le, show ε + ε + ε = (min c 1).toReal by rw [hε']; ring,
      ENNReal.ofReal_toReal hc1]
    exact min_le_left _ _
  have hclose := S11ZA.germ_close (S11ZG.measurable_near r) hac (S11ZG.nearN_le ⊤) (S11ZG.nearN_anti ⊤)
    (S11ZG.nearN_trivial (S11ZG.germ_plane θ)) ((rd_small hr).mono fun n hn => S11ZG.comap_near_mono ⊤ hn) hε
  obtain ⟨n, hn, hnr⟩ := (hclose.and (rd_small hr)).exists
  have hn0 : 0 < rd n := by unfold rd; positivity
  have hM := hread (rd n) hn0 hnr
  have hN := S11ZA.small_events (S11ZG.measurable_near r) hac (fun b => readable_event hnr) hM
  have hε2 : 0 < ENNReal.ofReal ε := ENNReal.ofReal_pos.2 hε
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hM _ hε2, ENNReal.tendsto_nhds_zero.1 hN _ hε2] with b hMb hNb
  have hm := measurable_read γ r R b
  have a1 : ∀ (L : Measure PlaneField) (S : Set (Fld (ballWin ⊤ R))),
      L ((fun h => near R (zoomC γ r b h)) ⁻¹' S) ≤ L (onSmall γ R (rd n) b S) + L (readable γ r R (rd n) b)ᶜ := fun L S =>
    (measure_mono fun p hp => by
      by_cases h : p ∈ readable γ r R (rd n) b
      · exact Or.inl ((mem_onSmall h).2 hp)
      · exact Or.inr h).trans (measure_union_le _ _)
  have a2 : ∀ (L : Measure PlaneField) (S : Set (Fld (ballWin ⊤ R))),
      L (onSmall γ R (rd n) b S) ≤ L ((fun h => near R (zoomC γ r b h)) ⁻¹' S) + L (readable γ r R (rd n) b)ᶜ := fun L S =>
    (measure_mono fun p hp => by
      by_cases h : p ∈ readable γ r R (rd n) b
      · exact Or.inl ((mem_onSmall h).1 hp)
      · exact Or.inr h).trans (measure_union_le _ _)
  have a3 : ∀ {x y z u v e : ℝ≥0∞}, x ≤ y + e → y ≤ z + e → z ≤ u + e → e + e + e ≤ v → x ≤ u + v := fun {x y z u v e} p q w t =>
    calc x ≤ u + e + e + e := p.trans (add_le_add_left (q.trans (add_le_add_left w e)) e)
      _ = u + (e + e + e) := by ring
      _ ≤ u + v := add_le_add_right t u
  refine QuantumZipper.D3Plus.tvDist_le_of_forall_le (fun S hS => ?_) fun S hS => ?_ <;>
    rw [Measure.map_apply hm hS, Measure.map_apply hm hS]
  · have h3 := hn _ (onSmall_event (γ := γ) (b := b) hS)
    exact a3 ((a1 N S).trans (add_le_add_right hNb _)) h3.1 ((a2 M S).trans (add_le_add_right hMb _)) hsum
  · have h3 := hn _ (onSmall_event (γ := γ) (b := b) hS)
    exact a3 ((a1 M S).trans (add_le_add_right hMb _)) h3.2 ((a2 N S).trans (add_le_add_right hNb _)) hsum

/-! ## A random height -/

/-- Laws which are close for almost every value of an independent parameter are close together with the parameter. -/
theorem tv_mix {X Y T : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace T] {N : Measure Y} [IsProbabilityMeasure N]
    {H : Measure T} [IsProbabilityMeasure H] {U : Measure X} [IsProbabilityMeasure U] {G : Y × T → X} (hG : Measurable G) {ε : ℝ≥0∞}
    (h : ∀ᵐ b ∂H, tvDist (N.map fun y => G (y, b)) U ≤ ε) : tvDist ((N.prod H).map fun q => (q.2, G q)) (H.prod U) ≤ ε := by
  have hT : Measurable fun q : Y × T => (q.2, G q) := measurable_snd.prodMk hG
  have hb : ∀ b, Measurable fun y => G (y, b) := fun b => hG.comp measurable_prodMk_right
  have key : ∀ S, MeasurableSet S → (N.prod H).map (fun q => (q.2, G q)) S = ∫⁻ b, N.map (fun y => G (y, b)) (Prod.mk b ⁻¹' S) ∂H := fun S hS => by
    rw [Measure.map_apply hT hS, Measure.prod_apply_symm (hT hS)]
    refine lintegral_congr fun b => ?_
    rw [Measure.map_apply (hb b) (measurable_prodMk_left hS)]; rfl
  have hc : ∀ f : T → ℝ≥0∞, ∫⁻ b, (f b + ε) ∂H = (∫⁻ b, f b ∂H) + ε := fun f => by
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  refine QuantumZipper.D3Plus.tvDist_le_of_forall_le (fun S hS => ?_) fun S hS => ?_ <;> rw [key S hS, Measure.prod_apply hS, ← hc]
  · exact lintegral_mono_ae (h.mono fun b hb => tsub_le_iff_left.1 ((le_tvDist (measurable_prodMk_left hS)).trans hb))
  · exact lintegral_mono_ae (h.mono fun b hb => tsub_le_iff_left.1 ((le_tvDist' (measurable_prodMk_left hS)).trans hb))

theorem height_prob {N : ℝ} (hN : 0 < N) : IsProbabilityMeasure (heightLaw N) := by
  refine cond_isProbabilityMeasure_of_finite ?_ ?_
  · rw [Real.volume_Icc]; exact (ENNReal.ofReal_pos.2 (by linarith)).ne'
  · rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top

theorem height_ge (N : ℝ) : ∀ᵐ b ∂heightLaw N, N ≤ b := (ae_cond_mem measurableSet_Icc).mono fun _ hb => hb.1

end MoT.S11ZC
