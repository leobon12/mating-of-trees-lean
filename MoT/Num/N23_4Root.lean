import MoT.Num.N23_4Pieces
import MoT.Num.N23_4_Clock
import MoT.Num.N23_4Stat
import MoT.Num.N23_4Min
import MoT.Num.N23_4ScaleRel
import MoT.Num.N23_4ShiftRel
import MoT.Pf.S21_H4Def
import MoT.Num.N23_4_Fibres
import MoT.Num.N23_4_Colours
import MoT.Num.N23_4_Linear
import MoT.Num.N23_4_Map
import MoT.Num.N23_4_Ray
import MoT.Num.N23_4_Rotate
import MoT.Num.N23_4_TurnRel
import MoT.Num.N23_4Moments
import MoT.Num.N23_4Displacement
import MoT.Num.N23_4Orth
import MoT.Num.N23_4MixingScale
import MoT.Pf.N23_4_Invariant
import MoT.Num.N23_4_Mirror
import MoT.Num.N23_4_Close

/-! # Proposition 23.4 from separate statements

`E` is realised as the pair of tree relations of a measurable, continuous version `A` of the common minimiser `pairA`.
The second curve is the conditionally independent copy given `E` (`IsResample`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical RealInnerProductSpace
open IGBlueprint

namespace MoT.N23

variable (γ : ℝ) (hγ : γ ∈ Ioo 0 2)

include hγ

/-- The change of clock, and the two relations are closed. From `quantum_clock` and 21.2. -/
theorem n23_4_time (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Sfc.Coupled γ P h ξ) :
    ∀ᵐ x ∂P, (StrictMono (quantumTime γ (h x) (ξ x)) ∧ Continuous (quantumTime γ (h x) (ξ x)) ∧
        Function.Surjective (quantumTime γ (h x) (ξ x)) ∧
        ∀ t, (Sfc.quantumCurve γ (h x) (ξ x)).η (quantumTime γ (h x) (ξ x) t) = (ξ x).η t) ∧
      ∀ i, IsClosed (areaRel γ i (h x) (ξ x)) := by
  exact n23_4_clock γ hγ Ω P h ξ hC

/-- (a) `E` is a closed relation of `ξ` and of the common minimiser. -/
theorem n23_4_min :
    ∃ A : Contour → ℝ → ℝ × ℝ, Measurable A ∧ (∀ c, Continuous (A c)) ∧ (∀ᵐ c ∂Sfc.curveLaw γ, A c = pairA γ c) ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour),
        Sfc.Coupled γ P h ξ → ∀ᵐ x ∂P, ∀ i, areaRel γ i (h x) (ξ x) = relOf A i (ξ x) := by
  exact min_main γ hγ

variable (A : Contour → ℝ → ℝ × ℝ) (hAm : Measurable A) (hAc : ∀ c, Continuous (A c))
  (hA : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour),
    Sfc.Coupled γ P h ξ → ∀ᵐ x ∂P, ∀ i, areaRel γ i (h x) (ξ x) = relOf A i (ξ x))

omit hγ in
include hAm hAc in
/-- (a) `E` is Borel. -/
theorem n23_4_meas (i : Side) : MeasurableSet {q : Contour × ℝ × ℝ | q.2 ∈ relOf A i q.1} := by
  have hu : Measurable (Function.uncurry fun t c => A c t) :=
    (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable (u := fun t c => A c t) (fun c => hAc c)
      (fun t => ((measurable_pi_apply t).comp hAm).stronglyMeasurable)).measurable
  have hz : Measurable fun p : ℝ × Contour => Sfc.coord i (A p.2 p.1) := by
    cases i
    · exact measurable_fst.comp hu
    · exact measurable_snd.comp hu
  have hzc : ∀ c, Continuous fun t => Sfc.coord i (A c t) := fun c => by
    cases i
    · exact continuous_fst.comp (hAc c)
    · exact continuous_snd.comp (hAc c)
  set cl : ℚ → Contour × ℝ × ℝ → ℝ := fun r q => max (min q.2.1 q.2.2) (min (max q.2.1 q.2.2) (r : ℝ)) with hcl
  have key : {q : Contour × ℝ × ℝ | q.2 ∈ relOf A i q.1} =
      {q | Sfc.coord i (A q.1 q.2.1) = Sfc.coord i (A q.1 q.2.2)} ∩
        ⋂ r : ℚ, {q | Sfc.coord i (A q.1 q.2.1) ≤ Sfc.coord i (A q.1 (cl r q))} := by
    ext ⟨c, s, t⟩
    simp only [relOf, Sfc.treeRel, mem_ofPred_eq, mem_inter_iff, mem_iInter, hcl]
    refine and_congr_right fun _ => ⟨fun h r => h _ ?_, fun h u hu => ?_⟩
    · rw [mem_uIcc]
      rcases le_total s t with hst | hst
      · left; rw [min_eq_left hst, max_eq_right hst]; exact ⟨le_max_left _ _, max_le hst (min_le_left _ _)⟩
      · right; rw [min_eq_right hst, max_eq_left hst]; exact ⟨le_max_left _ _, max_le hst (min_le_left _ _)⟩
    · have hcl' : IsClosed {x : ℝ | Sfc.coord i (A c s) ≤ Sfc.coord i (A c (max (min s t) (min (max s t) x)))} :=
        isClosed_le continuous_const ((hzc c).comp (continuous_const.max (continuous_const.min continuous_id)))
      have hall : ∀ x : ℝ, Sfc.coord i (A c s) ≤ Sfc.coord i (A c (max (min s t) (min (max s t) x))) := fun x =>
        hcl'.closure_subset_iff.2 (range_subset_iff.2 h) (Rat.denseRange_cast (𝕜 := ℝ) x)
      have hu' : u ∈ Icc (min s t) (max s t) := hu
      have := hall u
      rwa [min_eq_right hu'.2, max_eq_right hu'.1] at this
  rw [key]
  have hf : ∀ g : Contour × ℝ × ℝ → ℝ, Measurable g → Measurable fun q => Sfc.coord i (A q.1 (g q)) :=
    fun g hg => hz.comp (hg.prodMk measurable_fst)
  have h1 : Measurable fun q : Contour × ℝ × ℝ => q.2.1 := measurable_fst.comp measurable_snd
  have h2 : Measurable fun q : Contour × ℝ × ℝ => q.2.2 := measurable_snd.comp measurable_snd
  refine (measurableSet_eq_fun (hf _ h1) (hf _ h2)).inter (MeasurableSet.iInter fun r => ?_)
  exact measurableSet_le (hf _ h1) (hf _ ((h1.min h2).max ((h1.max h2).min measurable_const)))

include hAm hAc hA

/-- (b) Time shift with recentering, and dilation: both keep the law of `ξ` and carry `E` along. -/
theorem n23_4_covariant (t a : ℝ) (ha : 0 < a) :
    ((Sfc.curveLaw γ).map (fun c => Sfc.reroot c t) = Sfc.curveLaw γ ∧
      ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, relOf A i (Sfc.reroot c t) = (fun p : ℝ × ℝ => (p.1 + t, p.2 + t)) ⁻¹' relOf A i c) ∧
    ((Sfc.curveLaw γ).map (scale a) = Sfc.curveLaw γ ∧
      ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i,
        relOf A i (scale a c) = (fun p : ℝ × ℝ => (p.1 / a ^ 2, p.2 / a ^ 2)) ⁻¹' relOf A i c) := by
  exact ⟨⟨(curveLaw_reroot γ hγ t).2, Shift.n23_4_shift_rel hγ A hAm hAc hA t⟩, map_scale_curveLaw γ hγ a ha,
    Dil.n23_4_scale_rel hγ A hA a ha⟩

/-- (b) The resampled pair exists. -/
theorem n23_4_resample : ∃ Q, IsResample γ A Q := 
  MoT.Pf.N23_4_Resample.exists_resample γ hγ A hAm hAc

/-- (b) Its law under time shift, re-rooting at a fixed point and dilation. The re-rooting clause: `hit ξ b` is not a
function of `E`, so it is not a bijection of the conditioning data. Take mass transport: integrate over `b` in a set, use the
area clock and the shift clause, get it for a.e. `b`, then every `b` by dilation and rotation (`b = 0` apart: `0` is a.s.
hit once). -/
theorem n23_4_invariant (Q : Measure (Contour × Contour)) (hQ : IsResample γ A Q) : PairInvariant Q := 
  MoT.Pf.N23_4_Invariant.invariant_of γ hγ A hAm hAc (fun t a ha => n23_4_covariant γ hγ A hAm hAc hA t a ha)
    (fun θ => (n23_4_equivariant γ hγ A hAm hAc hA θ).1) Q hQ

/-- (c) The displacement is integrable. -/
theorem n23_4_displacement (Q : Measure (Contour × Contour)) (hQ : IsResample γ A Q) (hI : PairInvariant Q) (b : ℂ) :
    ∫⁻ p, ‖p.2.η (hit p.1 b)‖ₑ ∂Q < ⊤ := 
  displacement_of_map γ hγ A Q hQ hI (n23_4_map γ hγ A hAm hAc hA Q hQ) b

/-- (f) Hence the orthogonal map is no reflection. -/
theorem n23_4_rotation (Q : Measure (Contour × Contour)) (hQ : IsResample γ A Q)
    (hLR : ∀ᵐ c ∂Sfc.curveLaw γ, relOf A .left c ≠ relOf A .right c) :
    ∀ᵐ p ∂Q, ∀ L : ℂ →L[ℝ] ℂ, (∀ t, L (p.1.η t) = p.2.η t) → (∀ z, ‖L z‖ = ‖z‖) → ∃ θ : ℝ, p.2 = Sfc.rotate θ p.1 := 
  MoT.Pf.N23_4_Compare.rotation_of γ hγ A hAm hAc (n23_4_equivariant γ hγ A hAm hAc hA) Q hQ hLR

/-- (g) Conditional comparison: equal `E` gives equal curves up to rotation. No conditional kernel on `Contour` is
needed: with `N` the curve normalised by `arg ξ(1)`, `hrot` gives `Q(N ∈ B, N' ∈ B) = P(N ∈ B)`, so `P(N ∈ B | code)` is
0 or 1 and `N` is a.e. a function of `code`. This also gives `n23_4_inverse`. -/
theorem n23_4_compare (Q : Measure (Contour × Contour)) (hQ : IsResample γ A Q)
    (hrot : ∀ᵐ p ∂Q, ∃ θ : ℝ, p.2 = Sfc.rotate θ p.1) :
    ∃ S : Set Contour, (∀ᵐ c ∂Sfc.curveLaw γ, c ∈ S) ∧ ∀ c ∈ S, ∀ c' ∈ S,
      (∀ i, relOf A i c = relOf A i c') → ∃ θ : ℝ, c' = Sfc.rotate θ c := 
  MoT.Pf.N23_4_Compare.n23_4_compare γ hγ A hAm hAc hA Q hQ hrot

omit hA in
/-- (g) Borel inversion. -/
theorem n23_4_inverse (S : Set Contour) (hS : ∀ᵐ c ∂Sfc.curveLaw γ, c ∈ S)
    (h : ∀ c ∈ S, ∀ c' ∈ S, (∀ i, relOf A i c = relOf A i c') → ∃ θ : ℝ, c' = Sfc.rotate θ c) :
    ∃ G : (ℝ → ℝ × ℝ) → Contour, Measurable G ∧ ∀ᵐ c ∂Sfc.curveLaw γ, ∃ θ : ℝ, c = Sfc.rotate θ (G (A c)) := 
  MoT.Pf.N23_4_Compare.n23_4_inverse γ hγ A hAm hAc S hS h

omit A hAm hAc hA in
/-- **23.4.** The statement of `N23_4.lean`. -/
theorem n23_4_root :
    ∃ E : Side → Set (Contour × ℝ × ℝ), (∀ i, MeasurableSet (E i)) ∧
      (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour),
        Sfc.Coupled γ P h ξ → ∀ᵐ x ∂P,
          (StrictMono (quantumTime γ (h x) (ξ x)) ∧ Continuous (quantumTime γ (h x) (ξ x)) ∧
            Function.Surjective (quantumTime γ (h x) (ξ x)) ∧
            ∀ t, (Sfc.quantumCurve γ (h x) (ξ x)).η (quantumTime γ (h x) (ξ x) t) = (ξ x).η t) ∧
          ∀ i, IsClosed (areaRel γ i (h x) (ξ x)) ∧ areaRel γ i (h x) (ξ x) = {p | (ξ x, p) ∈ E i}) ∧
      (∃ S : Set Contour, (∀ᵐ c ∂Sfc.curveLaw γ, c ∈ S) ∧ ∀ c ∈ S, ∀ c' ∈ S,
        (∀ i p, (c, p) ∈ E i ↔ (c', p) ∈ E i) → ∃ θ : ℝ, c' = Sfc.rotate θ c) ∧
      (∀ᵐ c ∂Sfc.curveLaw γ, Continuous (pairA γ c) ∧
        ∀ i, Sfc.treeRel (fun t => Sfc.coord i (pairA γ c t)) = {p | (c, p) ∈ E i}) ∧
      ∃ G : (ℝ → ℝ × ℝ) → Contour, Measurable G ∧ ∀ᵐ c ∂Sfc.curveLaw γ, ∃ θ : ℝ, c = Sfc.rotate θ (G (pairA γ c)) := by
  obtain ⟨A, hAm, hAc, hAp, hA⟩ := n23_4_min γ hγ
  obtain ⟨Q, hQ⟩ := n23_4_resample γ hγ A hAm hAc hA
  have hI := n23_4_invariant γ hγ A hAm hAc hA Q hQ
  have hD := n23_4_displacement γ hγ A hAm hAc hA Q hQ hI
  have hrot : ∀ᵐ p ∂Q, ∃ θ : ℝ, p.2 = Sfc.rotate θ p.1 := by
    have hray : ∀ᵐ p ∂Q, ∀ a b : ℚ × ℚ, SameRay ℝ
        (p.2.η (hit p.1 (ratPt a + ratPt b)) - p.2.η (hit p.1 (ratPt a)))
        (p.2.η (hit p.1 (ratPt a + 2 * ratPt b)) - p.2.η (hit p.1 (ratPt a + ratPt b))) :=
      ae_all_iff.2 fun a => ae_all_iff.2 fun b => n23_4_ray γ hγ A hAm hAc hA Q hQ hI hD (ratPt a) (ratPt b)
    filter_upwards [n23_4_map γ hγ A hAm hAc hA Q hQ, hray,
      n23_4_orthogonal γ hγ A Q hQ (Erg.mixing hγ),
      n23_4_rotation γ hγ A hAm hAc hA Q hQ (n23_4_colours γ hγ A hAm hAc hA)] with p hφ hr ho hrt
    obtain ⟨φ, hφt, hφx, h0, -⟩ := hφ
    obtain ⟨L, hL⟩ := n23_4_linear φ h0 (fun a b => by simp only [hφx]; exact hr a b)
    have hLt : ∀ t, L (p.1.η t) = p.2.η t := fun t => (hL _).symm.trans (hφt t)
    exact hrt L hLt (ho L hLt)
  obtain ⟨S, hS, hSu⟩ := n23_4_compare γ hγ A hAm hAc hA Q hQ hrot
  obtain ⟨G, hG, hGc⟩ := n23_4_inverse γ hγ A hAm hAc S hS hSu
  refine ⟨fun i => {q | q.2 ∈ relOf A i q.1}, n23_4_meas A hAm hAc, ?_, ⟨S, hS, fun c hc c' hc' h => ?_⟩, ?_, G, hG, ?_⟩
  · intro Ω _ P h ξ hC
    filter_upwards [n23_4_time γ hγ Ω P h ξ hC, hA Ω P h ξ hC] with x hx hx'
    exact ⟨hx.1, fun i => ⟨hx.2 i, hx' i⟩⟩
  · exact hSu c hc c' hc' fun i => Set.ext fun p => h i p
  · filter_upwards [hAp] with c hc
    rw [← hc]
    exact ⟨hAc c, fun i => rfl⟩
  · filter_upwards [hAp, hGc] with c hc hg
    rwa [← hc]

end MoT.N23
