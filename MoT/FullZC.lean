import MoT.Sk35JoinA

/-!
# DMS 1.18, in the chosen chart: the law of the two doubly forested sides, and of the whole figure after the cut
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Full

open MoT.Zip MoT.Sk35 MoT.S35Z2A

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve}
  {F : (e : Side) → Ω → For.Forest γ e.opp}

/-- **"The entire image is invariant"**, for a fixed `u ≥ 0`: the decorated surface after the actual cut at the quantum natural time `u`, with the
two forests which then hang below the real line, has the law of the figure. -/
theorem figure_invariant (hγ : Range γ) (H : Zip.Full γ P h c F) (u : ℝ≥0) :
    IdentDistrib (fun ω => let s := (codeOf γ (h ω, c ω) (fun e => F e ω)).shift u
        (deco γ (cutNat γ (h ω, c ω) u), lower s .left, lower s .right))
      (fun ω => (deco γ (h ω, c ω), F .left ω, F .right ω)) P P := by
  obtain ⟨⟨R, hR⟩, -⟩ := MoT.S35Z2A.reads_figure hγ
  have H' := slid_full hγ hR H u
  have ms : Measurable (Fig.surf (γ := γ)) := ((measurable_deco γ).comp measurable_fst).prodMk measurable_snd
  have h1 : IdentDistrib (slid R h c F u) (figOf h c F) P P := ⟨H'.law.1, H.law.1, H'.law.2.trans H.law.2.symm⟩
  have h2 := h1.comp ms
  have h3 : ∀ᵐ ω ∂P, (Fig.surf (slid R h c F u ω)) = (let s := (codeOf γ (h ω, c ω) (fun e => F e ω)).shift u
        (deco γ (cutNat γ (h ω, c ω) u), lower s .left, lower s .right)) := by
    filter_upwards [(MoT.S35Z2B.shifted_code hγ hR H).1 u, ae_slid hγ hR H u] with ω a1 a2
    have a3 : (slid R h c F u ω).low = lower ((codeOf γ (h ω, c ω) fun e => F e ω).shift u) := by rw [a2.2, MoT.Sk35.figOf_code]
    exact Prod.ext a1 (Prod.ext (congrFun a3 .left) (congrFun a3 .right))
  exact ⟨h2.aemeasurable_fst.congr h3, h2.aemeasurable_snd, (Measure.map_congr h3).symm.trans h2.map_eq⟩

/-- Four independent factors in another order. -/
theorem mid4 {A B C D : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D] (a : Measure A) (b : Measure B)
    (c : Measure C) (d : Measure D) [IsProbabilityMeasure a] [IsProbabilityMeasure b] [IsProbabilityMeasure c] [IsProbabilityMeasure d] :
    MeasurePreserving (fun q : (A × B) × C × D => ((q.1.1, q.2.1), q.1.2, q.2.2)) ((a.prod b).prod (c.prod d)) ((a.prod c).prod (b.prod d)) := by
  have h1 := measurePreserving_prodAssoc a b (c.prod d)
  have h2 := (measurePreserving_prodAssoc b c d).symm
  have h3 := (Measure.measurePreserving_swap (μ := b) (ν := c)).prod (MeasurePreserving.id d)
  have h4 := measurePreserving_prodAssoc c b d
  have h5 := (measurePreserving_prodAssoc a c (b.prod d)).symm
  exact h5.comp (((MeasurePreserving.id a).prod (h4.comp (h3.comp h2))).comp h1)

/-- **The two sides of DMS Figure 1.19**: independent doubly forested wedges of weight `γ² - 2`. Side `e` consists of the exterior beads of this side
of the chord, of the circle disks of the chord on this side, and of the forest `F e` below the real line. -/
theorem sides_doubly (hγ : Range γ) (H : Zip.Full γ P h c F) :
    HasLawOn P (fun ω => (For.doubly (For.exterior γ .left (one (h ω, c ω)), forestOf γ (h ω, c ω) .left, F .left ω),
        For.doubly (For.exterior γ .right (one (h ω, c ω)), F .right ω, forestOf γ (h ω, c ω) .right)))
      ((For.doublyForestedWedge γ (γ ^ 2 - 2)).prod (For.doublyForestedWedge γ (γ ^ 2 - 2))) := by
  have := isProb_chord (show 0 < ctr γ by linarith [(ctr_range hγ).1])
  have hr := (thm31_1_sides hγ (S35J1.base_setting hγ)).1
  have hw : For.wedge₀ γ (γ ^ 2 - 2) = wedge γ (γ ^ 2 - 2) := ite_eq_right (by linarith [(sq_range hγ).2.1] : ¬ γ ^ 2 - 2 = 0)
  let w := wedge γ (γ ^ 2 - 2)
  let L := For.forestLaw γ .left
  let R := For.forestLaw γ .right
  let μ := (thickField γ (topW γ)).prod (adjLaw (ctr γ) 0 0)
  let r : HField × Curve → (Chain (Bead γ) × For.Forest γ .left) × Chain (Bead γ) × For.Forest γ .right := fun x =>
    ((For.exterior γ .left (one x), forestOf γ x .left), (For.exterior γ .right (one x), forestOf γ x .right))
  have h1 : HasLawOn (μ.prod (R.prod L)) (Prod.map r id) (((w.prod L).prod (w.prod R)).prod (R.prod L)) := by
    have hr' : AEMeasurable r μ := hr.1
    have e : μ.map r = (w.prod L).prod (w.prod R) := hr.2
    refine ⟨(hr'.comp_fst).prodMk measurable_snd.aemeasurable, ?_⟩
    have h2 : Prod.map r id =ᵐ[μ.prod (R.prod L)] Prod.map (hr'.mk r) id := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hr'.ae_eq_mk] with q hq
      exact Prod.ext hq rfl
    rw [Measure.map_congr h2, ← Measure.map_prod_map _ _ hr'.measurable_mk measurable_id, Measure.map_id, ← Measure.map_congr hr'.ae_eq_mk, e]
  have h2 := mid4 (w.prod L) (w.prod R) R L
  have h3 := (measurePreserving_prodAssoc w L R).prod
    (((MeasurePreserving.id w).prod (Measure.measurePreserving_swap (μ := R) (ν := L))).comp (measurePreserving_prodAssoc w R L))
  have h4 := h3.comp h2
  have hd : Measurable (For.doubly (γ := γ)) := For.measurable_doubly
  have h5 : HasLawOn ((w.prod (L.prod R)).prod (w.prod (L.prod R))) (Prod.map For.doubly For.doubly)
      ((For.doublyForestedWedge γ (γ ^ 2 - 2)).prod (For.doublyForestedWedge γ (γ ^ 2 - 2))) := by
    refine ⟨(hd.prodMap hd).aemeasurable, ?_⟩
    rw [← Measure.map_prod_map _ _ hd hd]
    unfold For.doublyForestedWedge
    rw [hw]
  exact HasLawOn.trans' (HasLawOn.trans' (HasLawOn.trans' H.law h1) ⟨h4.measurable.aemeasurable, h4.map_eq⟩) h5

end MoT.Full
