import MoT.Num.N23_5e_WedgeChaos

/-! # Lemma 23.5, local form: from the plane field to the class "locally a free field plus a continuous function"

In a disk of the cover the plane field is a zero boundary field plus a continuous function, so a property which passes through additions holds for the
zero boundary field too. A field of the class has in the disk a law which is dominated by that of a zero boundary field plus a continuous
function (`ChordChaos.dom_good`), so it has the property there; then the disks are glued (`class_of_plane`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT.Anc

namespace MoT.N23.Local

/-- **From the plane field to the class.** Let `G` be a property of a field on a window and a curve which passes through continuous additions,
to smaller windows, and from a countable cover to the union. If it holds almost surely for the plane field on `ℍ` and an independent curve, it
holds almost surely for every law of the class `LocGFF` and an independent curve. -/
theorem class_of_plane (κ : Measure Curve) [IsProbabilityMeasure κ] (G : ∀ V : Window, Fld V → Curve → Prop)
    (hadd : ∀ (V : Window) (k : Fld V) (c : Curve) (u : ℂ → ℝ), ContinuousOn u (points V) → G V k c → G V (k + regular V u) c)
    (hres : ∀ (W V : Window) (k : Fld V) (c : Curve), W ≤ V → G V k c → G W (restrictField W k) c)
    (hglue : ∀ (V : Window) (k : Fld V) (c : Curve) (W : ℕ → Window), Sk03.LocTest k → (∀ i, W i ≤ V) →
      points V ⊆ ⋃ i, points (W i) → (∀ i, G (W i) (restrictField (W i) k) c) → G V k c)
    (hplane : ∀ᵐ y ∂planeGFF.prod κ, G hWin (restrictField hWin y.1) y.2)
    (V : Window) (hV : V ≤ hWin) (μ : Measure (Fld V)) [IsProbabilityMeasure μ] (hμ : LocGFF V μ) :
    ∀ᵐ y ∂μ.prod κ, G V y.1 y.2 := by
  have ht := S03A2M.locTest_ae hμ
  obtain ⟨z, r, hz, hc, hd⟩ := hμ
  have hW : ∀ i, ballW (z i) (r i) ≤ V := fun i => Metric.ball_subset_closedBall.trans (hz i)
  have hfree := (S03S2.free_pinned (K := S03F1.kerC) .plane S03F1.circ_pin.1).2
  have h1 : ∀ i, ∀ᵐ y ∂μ.prod κ, G (ballW (z i) (r i)) (restrictField (ballW (z i) (r i)) y.1) y.2 := fun i => by
    have hm := Lib.N2_3R.measurable_restrictField (hW i)
    have hB : ballW (z i) (r i) ≤ hWin := (hW i).trans hV
    have key : ∃ (Z : PlaneField → Fld (ballW (z i) (r i))) (u : PlaneField → ℂ → ℝ),
        LQGMetric.IsZeroBoundaryGFF (ballW (z i) (r i)) Z planeGFF ∧
        (∀ ω, ∃ g, ∃ c : ℝ, (InnerProductSpace.HarmonicOnNhd g (Metric.ball (z i) (r i)) ∨ g = fun _ => 0) ∧ u ω = fun z => g z + c) ∧
        ∀ᵐ ω ∂planeGFF, restrictField (ballW (z i) (r i)) ω = Z ω + regular (ballW (z i) (r i)) (u ω) :=
      S03S2.split_cell (P := planeGFF) .plane hfree (.disk (z i) (r i)) le_top le_top
    obtain ⟨Z, u, hZ, h2, h3⟩ := key
    have hu : ∀ ω, ContinuousOn (u ω) (points (ballW (z i) (r i))) := fun ω => by
      obtain ⟨g, c, hg, e⟩ := h2 ω
      rw [e]
      refine ContinuousOn.add ?_ continuousOn_const
      rcases hg with hg | rfl
      · exact fun w hw => (hg w hw).1.continuousAt.continuousWithinAt
      · exact continuousOn_const
    have hZG : ∀ᵐ p ∂(planeGFF.map Z).prod κ, G _ p.1 p.2 := by
      have hmap : (planeGFF.map Z).prod κ = (planeGFF.prod κ).map fun y => (Z y.1, y.2) := by
        have := Measure.map_prod_map planeGFF κ hZ.measurable measurable_id
        rw [Measure.map_id] at this; exact this
      rw [hmap]
      refine S03F2.ae_law ((hZ.measurable.comp measurable_fst).prodMk measurable_snd)
        (p := fun p : Fld (ballW (z i) (r i)) × Curve => G _ p.1 p.2) ?_
      filter_upwards [hplane, (Measure.quasiMeasurePreserving_fst (μ := planeGFF) (ν := κ)).ae h3] with y hM hy
      have h4 := hres _ _ _ _ hB hM
      rw [S03S2.rest_rest hB le_top, hy] at h4
      have h5 := hadd _ _ _ _ (hu y.1).neg h4
      have e : regular (ballW (z i) (r i)) (-u y.1) = -regular (ballW (z i) (r i)) (u y.1) := S03S2.reg_neg (S03S2.loc_cont (hu y.1))
      rw [e, add_neg_cancel_right] at h5
      exact h5
    have h2 := ChordChaos.dom_good κ (Good := fun p => G _ p.1 p.2) (fun h c u hu hG => hadd _ h c u hu hG) hZ hZG (hd i)
    have h3 := Measure.map_prod_map μ κ hm measurable_id
    rw [Measure.map_id] at h3
    rw [h3] at h2
    exact ae_of_ae_map (hm.prodMap measurable_id).aemeasurable h2
  filter_upwards [ae_all_iff.2 h1, (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := κ)).ae ht] with y hy hty
  exact hglue V y.1 y.2 _ hty hW hc hy

/-- What holds for almost every pair under the product law holds almost surely for an independent field and chord on any space. -/
theorem of_law {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {V : Window} {k : Ω → Fld V}
    {A : Ω → Curve} (hk : AEMeasurable k P) (hA : HasLawOn P A (adjLaw (γ ^ 2) 0 0)) (hi : IndepFun k A P)
    {p : Fld V × Curve → Prop} (h : ∀ᵐ y ∂(P.map k).prod (adjLaw (γ ^ 2) 0 0), p y) : ∀ᵐ x ∂P, p (k x, A x) := by
  have := (Measure.isProbabilityMeasure_map_iff (μ := P) hA.1).2 inferInstance
  have := (Measure.isProbabilityMeasure_map_iff (μ := P) hk).2 inferInstance
  rw [← hA.2, ← (indepFun_iff_map_prod_eq_prod_map_map hk hA.1).1 hi] at h
  exact ae_of_ae_map (hk.prodMk hA.1) h

end MoT.N23.Local
