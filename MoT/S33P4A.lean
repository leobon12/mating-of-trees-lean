import MoT.S29N0
import MoT.S28C3B
import MoT.S29N0D

/-!
# Piece 33.P4, part A: real points and disconnection (deterministic)

`a` is the chord `c` in capacity time. `off_outer`: if a component `V` of the complement of the chord is not disconnected by the time `t`, then
every free real point on its boundary, on the side `e`, lies beyond the outermost visit of this side by the time `t`. (Text: "the interface makes
first visits to real points on that side in the same order as the walk".) `comp_unique`, `outer_comp`: a free real point is on the boundary
of exactly one component, and this component is outside the wall.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S33P4

open MoT.For MoT.S29N0

variable {a : Stage} {c : Curve} {e : Side} {V V' : Set ℂ} {t : ℝ≥0}

theorem pt_inj {z w : ℂ} (h : pt z = pt w) : z = w := OnePoint.coe_injective h

theorem realPt_inj {x y : ℝ} (h : realPt x = realPt y) : x = y := by exact_mod_cast pt_inj h

theorem sign_cancel (e : Side) (x : ℝ) : e.sign * (e.sign * x) = x := by cases e <;> simp [Side.sign]

/-! ## The trace -/

theorem finite_range (h : Zip.Drives a c) : c.finiteTrace = range a.η := by
  ext z
  constructor
  · intro hz
    rw [← h.path] at hz
    obtain ⟨s, -, hs⟩ := N8_3.finiteTrace_range h.gen hz
    exact ⟨s, hs⟩
  · rintro ⟨s, rfl⟩
    show pt (a.η s) ∈ c.trace
    rw [← h.path, N9_2Path.trace_path h.gen]
    have h1 : (0 : ℝ) < 1 + s := by positivity
    refine ⟨s / (1 + s), ⟨by positivity, by rw [div_le_one h1]; linarith⟩, ?_⟩
    have h2 : (s : ℝ) / (1 + s) < 1 := by rw [div_lt_one h1]; linarith
    have h3 : (s : ℝ) / (1 + s) / (1 - s / (1 + s)) = s := by field_simp; ring
    unfold Stage.fromTime
    rw [ite_eq_left h2, h3, Real.toNNReal_coe]

theorem real_trace (h : Zip.Drives a c) {y : ℝ} : realPt y ∈ c.trace ↔ (y : ℂ) ∈ range a.η := by
  rw [← finite_range h]; rfl

/-! ## The outermost visit -/

theorem outer_mem (h : Zip.Drives a c) (e : Side) (t : ℝ≥0) : ((e.sign * Zip.outer a e t : ℝ) : ℂ) ∈ a.track t := by
  have hc : IsClosed {r : ℝ | 0 ≤ r ∧ ((e.sign * r : ℝ) : ℂ) ∈ a.track t} :=
    isClosed_Ici.inter ((track_compact h t).isClosed.preimage (by fun_prop : Continuous fun r : ℝ => ((e.sign * r : ℝ) : ℂ)))
  have hb : BddAbove {r : ℝ | 0 ≤ r ∧ ((e.sign * r : ℝ) : ℂ) ∈ a.track t} := ⟨_, fun r hr => le_outer h e t hr.1 hr.2⟩
  have h0 : (0 : ℝ) ∈ {r : ℝ | 0 ≤ r ∧ ((e.sign * r : ℝ) : ℂ) ∈ a.track t} :=
    ⟨le_rfl, 0, ⟨le_rfl, zero_le⟩, by rw [eta_zero h]; simp⟩
  exact (hc.csSup_mem ⟨0, h0⟩ hb).2

/-- A free real point between the origin and a visited real point is cut off from `∞`. -/
theorem not_rest (h : Zip.Drives a c) {r R : ℝ} (hr : 0 < r) (hrR : r < R) (hR : ((e.sign * R : ℝ) : ℂ) ∈ a.track t)
    (hn : ((e.sign * r : ℝ) : ℂ) ∉ a.track t) : ((e.sign * r : ℝ) : ℂ) ∉ closure (rest a t) := by
  obtain ⟨u, hu, hu'⟩ := hR
  have h1 : ((e.sign * r : ℝ) : ℂ) ∈ closure (InteractingSLE.fillH (a.track t)) := by
    cases e
    · refine InteractingSLE.RealContact.Term.mem_closure_fillH_between (eta_cont h).continuousOn (fun s _ => eta_im h s) hu.2
        (zero_le : (0 : ℝ≥0) ≤ t) (by rw [hu', Complex.ofReal_im]) (by rw [eta_zero h]; rfl) ?_ ?_ hn
      · rw [hu', Complex.ofReal_re]; simp [Side.sign, hrR]
      · rw [eta_zero h]; simp [Side.sign, hr]
    · refine InteractingSLE.RealContact.Term.mem_closure_fillH_between (eta_cont h).continuousOn (fun s _ => eta_im h s)
        (zero_le : (0 : ℝ≥0) ≤ t) hu.2 (by rw [eta_zero h]; rfl) (by rw [hu', Complex.ofReal_im]) ?_ ?_ hn
      · rw [eta_zero h]; simp [Side.sign, hr]
      · rw [hu', Complex.ofReal_re]; simp [Side.sign, hrR]
  rcases InteractingSLE.HalfPlaneSep.isFreeAt_or_isTrappedAt (track_compact h t).isClosed hn with h2 | ⟨ε, hε, h2⟩
  · exact absurd h1 (InteractingSLE.RealContact.Term.notMem_closure_of_isFreeAt h2)
  · intro h3
    obtain ⟨w, hw, hd⟩ := Metric.mem_closure_iff.1 h3 ε hε
    refine disjoint_left.1 h2 (Metric.mem_ball'.2 hd) ?_
    rw [← hull_eq h t]; exact hw

/-- **What is not disconnected lies beyond the outermost visit.** -/
theorem off_outer (h : Zip.Drives a c) (hV : IsComp (IGBlueprint.H \ range a.η) V) (ht : ¬ Zip.closeCap a V ≤ t) {r : ℝ} (hr : 0 < r)
    (hc : ((e.sign * r : ℝ) : ℂ) ∈ closure V) (hn : ((e.sign * r : ℝ) : ℂ) ∉ range a.η) : Zip.outer a e t < r := by
  have hsub : a.track t ⊆ range a.η := image_subset_range _ _
  have h1 : V ⊆ rest a t := by
    rcases ((closing h hV).1 t).1 with h1 | h1
    · exact h1
    · exact absurd (csInf_le (s := {t | IsComp (IGBlueprint.H \ a.track t) V}) (OrderBot.bddBelow _) h1.1) ht
  by_contra hle
  have hm := outer_mem h e t
  rcases (not_lt.1 hle).lt_or_eq with h2 | h2
  · exact not_rest h hr h2 hm (fun h3 => hn (hsub h3)) (closure_mono h1 hc)
  · rw [← h2] at hm; exact hn (hsub hm)

/-! ## The component at a free real point -/

/-- Two components with one free real point on their boundaries are equal. -/
theorem comp_unique {A : Set Sph} {U U' : Region} (hA : IsClosed A) (hU : IsComp (half \ A) U) (hU' : IsComp (half \ A) U') {x : ℝ}
    (hx : realPt x ∉ A) (h1 : realPt x ∈ closure U) (h2 : realPt x ∈ closure U') : U = U' := by
  obtain ⟨q, hq, rfl⟩ := hU
  obtain ⟨q', hq', rfl⟩ := hU'
  obtain ⟨δ, hδ, hb⟩ := S28C1.near_real hA hx
  have hm : pt ((x : ℂ) + (δ / 2 : ℝ) * Complex.I) ∈ pt '' (Metric.ball (x : ℂ) δ ∩ QuantumZipper.H) := by
    refine mem_image_of_mem _ ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ
    · show 0 < ((x : ℂ) + (δ / 2 : ℝ) * Complex.I).im
      simp [hδ]
  exact S28C3.comp_meet ⟨q, hq, rfl⟩ ⟨q', hq', rfl⟩ (hb q hq h1 hm) (hb q' hq' h2 hm)

/-- A component of the complement of `A` with a free point of the ray `s` on its boundary is outside `A` on the side `s`. -/
theorem outer_of {A : Curve} {s : Side} {U : Region} (hU : IsComp (half \ A.trace) U) {x : ℝ} (hx : x ∈ s.ray) (hn : realPt x ∉ A.trace)
    (hc : realPt x ∈ closure U) : Outer A s U := by
  obtain ⟨q, hq, rfl⟩ := hU
  exact S28C1.outer_iff.2 ⟨q, ⟨hq, x, hx, hn, hc⟩, rfl⟩

/-- At a free point of the ray `s` there is a component. -/
theorem exists_outer {A : Curve} {s : Side} {x : ℝ} (hx : x ∈ s.ray) (hn : realPt x ∉ A.trace) :
    ∃ U, Outer A s U ∧ realPt x ∈ closure U := by
  have hA : IsClosed A.trace := N9_8.isClosed_trace A
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 (hA.isOpen_compl.preimage OnePoint.continuous_coe) (x : ℂ) hn
  set B : Set Sph := pt '' (Metric.ball (x : ℂ) δ ∩ QuantumZipper.H)
  have h1 : IsPreconnected B :=
    (InteractingSLE.HalfPlaneSep.isPreconnected_ball_inter_H (x : ℂ) δ).image _ OnePoint.continuous_coe.continuousOn
  have h2 : B ⊆ half \ A.trace := by
    rintro _ ⟨z, hz, rfl⟩; exact ⟨⟨z, hz.2, rfl⟩, hb hz.1⟩
  have h3 : (x : ℂ) ∈ closure (Metric.ball (x : ℂ) δ ∩ QuantumZipper.H) := by
    refine Metric.isOpen_ball.inter_closure ⟨Metric.mem_ball_self hδ, mem_clH ?_⟩
    rw [Complex.ofReal_im]
  have h4 : realPt x ∈ closure B := image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ h3)
  obtain ⟨q, hq⟩ := closure_nonempty_iff.1 ⟨_, h4⟩
  have h5 : realPt x ∈ closure (connectedComponentIn (half \ A.trace) q) := closure_mono (h1.subset_connectedComponentIn hq h2) h4
  exact ⟨_, outer_of ⟨q, h2 hq, rfl⟩ hx hn h5, h5⟩

/-! ## Components in the plane and in the sphere -/

theorem comp_plane (h : Zip.Drives a c) {U : Region} (hU : IsComp (half \ c.trace) U) :
    pt '' (pt ⁻¹' U) = U ∧ IsComp (IGBlueprint.H \ range a.η) (pt ⁻¹' U) := by
  obtain ⟨q, hq, rfl⟩ := hU
  rw [S12E1.half_sdiff, finite_range h] at hq ⊢
  obtain ⟨z, hz, rfl⟩ := hq
  rw [← S12E1.pt_comp hz]
  have e : pt ⁻¹' (pt '' connectedComponentIn (IGBlueprint.H \ range a.η) z) = connectedComponentIn (IGBlueprint.H \ range a.η) z :=
    preimage_image_eq _ fun _ _ => pt_inj
  rw [e]
  exact ⟨rfl, z, hz, rfl⟩

theorem comp_sphere (h : Zip.Drives a c) (hV : IsComp (IGBlueprint.H \ range a.η) V) : IsComp (half \ c.trace) (pt '' V) := by
  obtain ⟨z, hz, rfl⟩ := hV
  refine ⟨pt z, ?_, ?_⟩
  · rw [S12E1.half_sdiff, finite_range h]; exact mem_image_of_mem _ hz
  · rw [S12E1.half_sdiff, finite_range h, ← S12E1.pt_comp hz]

theorem closure_plane {z : ℂ} {U : Set ℂ} (h : pt z ∈ closure (pt '' U)) : z ∈ closure U := by
  have := OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image (s := U) (X := ℂ)
  rw [this]; exact h

end MoT.S33P4
