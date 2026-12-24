import MoT.S22C1E
import MoT.S22C1G
import MoT.S21BR

/-!
# 22.C1: the records of a half, the pinch and the index

The set and the pinch are read
from one sample (parts A, B, F). For the index, the area sums of the beads in the Poisson label are a stable subordinator for the wedge; they are a
Borel function of the chain of surfaces (parts C, D), so equal laws of the chains carry them to the half (part E), and their closed range is the
set of the residual times (part G).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open IGBlueprint MoT.Sfc MoT.Lev MoT.SkB

namespace MoT.S22C1

variable {γ : ℝ}

/-- Almost surely every timed list of the half at `a` has the five properties of `Half`, and the half has a list. -/
theorem ae_half (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} (hC : Coupled γ P h ξ)
    (a : ℝ) (e : Side) : ∀ᵐ x ∂P, (∃ r, IsHalf γ (h x) (quantumCurve γ (h x) (ξ x)) a e r) ∧
      (∀ V p, IsComp (openHalf (quantumCurve γ (h x) (ξ x)) a e) V → IsBlock γ (h x) (outward (quantumCurve γ (h x) (ξ x)) a e) V p →
        ∃ F b, BeadLift γ (h x) (quantumCurve γ (h x) (ξ x)) a e V p F b) ∧
      ∀ r V F b, HalfLift γ (h x) (quantumCurve γ (h x) (ξ x)) a e r V F b →
        Half γ (h x) (quantumCurve γ (h x) (ξ x)) (lengthPair γ (h x) (quantumCurve γ (h x) (ξ x))) a e r V F b := by
  filter_upwards [MoT.S19BRA.n19_3_lift γ hγ P h ξ hC a e, MoT.S19BRA.n19_3_read γ hγ P h ξ hC a e, MoT.S21BR.n21_H2 γ hγ P h ξ hC a e, MoT.S21BR.n21_H2_onto γ hγ P h ξ hC a e,
    MoT.S21BR.n21_H1 γ hγ P h ξ hC a e] with x h1 h2 h3 h4 h5
  exact ⟨h1.1, h1.2, fun r V F b hl => ⟨hl, h2 r V F b hl, h3 r V F b hl, h4 r V F b hl, h5 r V F b hl⟩⟩

/-- **22.C1, the set.** -/
theorem c22_1 : ∀ (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (hthin : 2 < γ ^ 2) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ),
    ∀ᵐ x ∂P, ∀ (a : ℚ) (e : Side),
      let η := quantumCurve γ (h x) (ξ x)
      let Z := lengthPair γ (h x) η
      let z : ℝ≥0 → ℝ × ℝ := fun u => Z (a + e.sign * u) - Z a
      let W := onSphere (win (halfImage η a e))
      let S : Region → Set ℝ≥0 := fun V => {u | pt (η.η (a + e.sign * u)) ∈ V}
      simMin z = (⋃ (V : Region) (_ : IsComp W V), Ioo (InfSet.sInf (S V)) (SupSet.sSup (S V)))ᶜ ∧
      (∀ V, IsComp W V → BddAbove (S V) ∧ IsGap (simMin z) (InfSet.sInf (S V)) (SupSet.sSup (S V))) ∧
      (∀ V V', IsComp W V → IsComp W V' → V ≠ V' →
        Disjoint (Ioo (InfSet.sInf (S V)) (SupSet.sSup (S V))) (Ioo (InfSet.sInf (S V')) (SupSet.sSup (S V')))) ∧
      InjOn z (simMin z) ∧
      ∀ i, volume ((fun t => coord i (z t)) '' simMin z) = 0 := by
  intro γ hγ hthin Ω _ P h ξ hC
  refine ae_all_iff.2 fun a => ae_all_iff.2 fun e => ?_
  filter_upwards [ae_half hγ hC a e] with x ⟨⟨r, hr⟩, hL, hH⟩
  obtain ⟨V, F, b, hl⟩ := exists_halfLift hL hr
  exact (hH r V F b hl).records hthin

/-- **22.C1, the pinch.** -/
theorem c22_1_pinch : ∀ (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (hthin : 2 < γ ^ 2) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ),
    ∀ᵐ x ∂P, ∀ (a : ℚ) (e : Side),
      let η := quantumCurve γ (h x) (ξ x)
      let Z := lengthPair γ (h x) η
      let z : ℝ≥0 → ℝ × ℝ := fun u => Z (a + e.sign * u) - Z a
      let W := onSphere (win (halfImage η a e))
      let S : Region → Set ℝ≥0 := fun V => {u | pt (η.η (a + e.sign * u)) ∈ V}
      (∀ V, IsComp W V → ∃ p, IsBlock γ (h x) (outward η a e) V p) ∧
      ∀ p : Region → Dec hWin 1, (∀ V, IsComp W V → IsBlock γ (h x) (outward η a e) V (p V)) →
        ∀ t ∈ simMin z, ∀ i, coord i (z t) ≤ 0 ∧
          ENNReal.ofReal (-coord i (z t)) =
            ∑' V : {V : Region // IsComp W V ∧ SupSet.sSup (S V) ≤ t}, bankTotal γ (p V.1).1 (e.select i.opp i) := by
  intro γ hγ hthin Ω _ P h ξ hC
  refine ae_all_iff.2 fun a => ae_all_iff.2 fun e => ?_
  filter_upwards [ae_half hγ hC a e] with x ⟨⟨r, hr⟩, hL, hH⟩
  refine ⟨fun U hU => ?_, fun p hp t ht i => ?_⟩
  · obtain ⟨V, h2, h3⟩ := hr
    obtain ⟨n, ⟨hn, rfl⟩, -⟩ := h3 U hU
    obtain ⟨⟨l, q⟩, hq⟩ := Option.isSome_iff_exists.1 hn
    exact ⟨q, (h2 n l q hq).2.2⟩
  · obtain ⟨r', V, F, b, hl, hf⟩ := exists_list hr hL p hp
    exact (hH r' V F b hl).pinch hthin hf ht i

theorem measurable_cumul (v : ℝ≥0) : Measurable (Anc.cumul γ .area v) := by
  have hD := S04C2B.measurable_total γ .area
  have e : Anc.cumul γ .area v = fun r => (S04C2B.sumOn (Anc.Gauge.total γ .area) (Iic (v : ℝ)) (pointMeasure r)).toReal := by
    funext r
    rw [S04C2B.sumOn_pointMeasure hD measurableSet_Iic]; rfl
  rw [e]
  exact ((S04C2B.measurable_sumOn hD measurableSet_Iic).comp S04C2B.measurable_pointMeasure).ennreal_toReal

/-- The cumulative areas of the thin wedge with curves are a stable subordinator. -/
theorem raw_sub (hγ : γ ∈ Ioo 0 2) {w : ℝ} (hw : 0 < w) (hw' : w < γ ^ 2 / 2) {n : ℕ} (μ : Measure (Fin n → Curve)) :
    ∃ c > 0, IsStableSub (-wedgeDrift γ w / γ) c (fun v s => Anc.cumul γ .area v (forget s)) (rawDecorated γ w μ) := by
  obtain ⟨c, hc, hX⟩ := S04C2B.subord hγ hw hw' .area
  have e : rawWedge γ w = thinRaw γ w := by unfold rawWedge; rw [ite_eq_right (not_le.2 hw')]
  have : IsProbabilityMeasure (thinRaw γ w) := by rw [← e]; infer_instance
  have hf : Measurable (forget : RawChain (Dec hWin n) → RawChain HField) := RawChain.measurable_map measurable_fst
  refine ⟨c, hc, carry hX hf.aemeasurable aemeasurable_id ?_ measurable_cumul (fun v => Filter.EventuallyEq.rfl) ?_⟩
  · rw [Measure.map_id, ← e]; exact map_forget γ w μ
  · exact ae_forget γ w μ (e ▸ hX.mono.and hX.cadlag)

/-- **22.C1, the index.** -/
theorem c22_1_index : ∀ (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (hthin : 2 < γ ^ 2) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (a : ℚ) (e : Side),
    ∃ T : ℝ≥0 → Ω → ℝ, IsStableSub (1 - 2 / γ ^ 2) 1 T P ∧
      ∀ᵐ x ∂P,
        let η := quantumCurve γ (h x) (ξ x)
        let Z := lengthPair γ (h x) η
        let z : ℝ≥0 → ℝ × ℝ := fun u => Z (a + e.sign * u) - Z a
        NNReal.toReal '' simMin z = closure (range fun v => T v x) := by
  intro γ hγ hthin Ω _ P h ξ hC a e
  have hγ0 : 0 < γ := hγ.1
  have hw : 0 < 2 - γ ^ 2 / 2 := by nlinarith [hγ.1, hγ.2]
  have hw' : 2 - γ ^ 2 / 2 < γ ^ 2 / 2 := by linarith
  have hβ : -wedgeDrift γ (2 - γ ^ 2 / 2) / γ = 1 - 2 / γ ^ 2 := by unfold wedgeDrift; field_simp; ring
  have hP : IsProbabilityMeasure P := hC.prob
  obtain ⟨r, hrm, hr, hlaw⟩ := MoT.Pf.S19_mainA.prop19_1 γ hγ P h ξ hC a
  have hm : ∀ e, AEMeasurable (fun x => beads γ (r e x)) P := fun e => (measurable_beads γ 1).comp_aemeasurable (hrm e)
  have : IsProbabilityMeasure (halfLaw γ) := by unfold halfLaw; exact (Measure.isProbabilityMeasure_map_iff (measurable_beads γ 1).aemeasurable).2 inferInstance
  -- the law of one half
  have hmap : P.map (fun x => beads γ (r e x)) = halfLaw γ := by
    cases e
    · have h1 := congrArg (Measure.map Prod.fst) hlaw
      rwa [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable ((hm _).prodMk (hm _)), Measure.map_fst_prod, measure_univ, one_smul] at h1
    · have h1 := congrArg (Measure.map Prod.snd) hlaw
      rwa [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable ((hm _).prodMk (hm _)), Measure.map_snd_prod, measure_univ, one_smul] at h1
  obtain ⟨K, β, hK⟩ := raw_facts hγ hw hw' (fillLaw γ)
  obtain ⟨c, hc, hX⟩ := raw_sub hγ hw hw' (fillLaw γ)
  rw [hβ] at hX
  have htame : ∀ᵐ x ∂P, Tame K β ((r e x).map (DBead.mk γ)) := by
    have h1 : ∀ᵐ s ∂halfLaw γ, s ∈ TameC γ 1 K β :=
      (ae_map_iff (measurable_beads γ 1).aemeasurable (measurableSet_tameC K β)).2 (hK.mono fun s hs => hs.1)
    rw [← hmap] at h1
    exact ae_of_ae_map (hm e) h1
  have hT := carry hX (hm e) (measurable_beads γ 1).aemeasurable hmap (Y := fun v s => (totC γ 1 K β v s).toReal)
    (fun v => (measurable_totC K β v).ennreal_toReal) (fun v => hK.mono fun s hs => hs.2 v) (htame.mono fun x hx => tame_path hx)
  refine ⟨_, unit_label hc hT, ?_⟩
  filter_upwards [ae_half hγ hC a e, hr, htame] with x ⟨_, hL, hH⟩ hr hx
  obtain ⟨V, F, b, hl⟩ := exists_halfLift hL (hr e)
  have H := hH _ V F b hl
  have hk : 0 < c.toNNReal⁻¹ := inv_pos.2 (Real.toNNReal_pos.2 hc)
  have h1 : (range fun v : ℝ≥0 => (totC γ 1 K β ((c.toNNReal⁻¹ * v : ℝ≥0) : ℝ) (beads γ (r e x))).toReal) =
      range fun v : ℝ≥0 => (tot K β v ((r e x).map (DBead.mk γ))).toReal := by
    ext t
    constructor
    · rintro ⟨v, rfl⟩; exact ⟨c.toNNReal⁻¹ * v, rfl⟩
    · rintro ⟨v, rfl⟩
      refine ⟨c.toNNReal * v, ?_⟩
      show (totC γ 1 K β ((c.toNNReal⁻¹ * (c.toNNReal * v) : ℝ≥0) : ℝ) (beads γ (r e x))).toReal = _
      rw [inv_mul_cancel_left₀ (inv_pos.1 hk).ne']
      rfl
  show NNReal.toReal '' simMin (half (lengthPair γ (h x) (quantumCurve γ (h x) (ξ x))) a e) = _
  rw [h1, range_eq hl hL (fun r V F b hl => (hH r V F b hl).read) hthin hx]
  ext t
  constructor
  · rintro ⟨u, hu, rfl⟩; exact (H.simMin_iff hthin u).1 hu
  · exact fun ht => ⟨⟨t, ht.1⟩, (H.simMin_iff hthin _).2 ht, rfl⟩

end MoT.S22C1
