import MoT.Num.N30_Def
import MoT.Num.N30_BigDomains
import InteractingSLE.Foundations.Topology.PathComplement.Torhorst

/-!
# Only finitely many large disks are cut out by a fixed time

`shrink`: a chord has cut out only finitely many disks of diameter at least `r` by the time `T`. This holds for every chord, without probability, from `finite_big`
and the continuity of the trace.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric IGBlueprint QuantumZipper.CA.Topo
open scoped NNReal ENNReal

namespace MoT.N30

open MoT.S29N0

/-- A bounded component stays in every disk which contains the trace. -/
theorem comp_ball {T : Set ℂ} {M : ℝ} (hT : T ⊆ closedBall 0 M) {U : Set ℂ} (hU : IsComp (IGBlueprint.H \ T) U)
    (hb : Bornology.IsBounded U) : U ⊆ closedBall 0 M := by
  obtain ⟨z, hz, rfl⟩ := hU
  intro w hw
  by_contra hwM
  rw [mem_closedBall_zero_iff, not_le] at hwM
  have hwH : w ∈ IGBlueprint.H := (connectedComponentIn_subset _ _ hw).1
  have hw0 : 0 < ‖w‖ := by
    refine norm_pos_iff.2 fun h => ?_
    rw [h, Lib.N11_1FinStpRim.mem_H] at hwH; simp at hwH
  have h1 : IsPreconnected ((fun s : ℝ => (s : ℂ) * w) '' Ici 1) := isPreconnected_Ici.image _ (by fun_prop)
  have h2 : (fun s : ℝ => (s : ℂ) * w) '' Ici 1 ⊆ IGBlueprint.H \ T := by
    rintro _ ⟨s, hs, rfl⟩
    have hs' : (1 : ℝ) ≤ s := hs
    refine ⟨?_, fun h => ?_⟩
    · rw [Lib.N11_1FinStpRim.mem_H] at hwH ⊢
      rw [Complex.re_ofReal_mul s w |> fun _ => Complex.im_ofReal_mul s w]; positivity
    · have h3 := mem_closedBall_zero_iff.1 (hT h)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h3
      nlinarith
  have h3 := h1.subset_connectedComponentIn (x := w) ⟨1, mem_Ici.2 le_rfl, by simp⟩ h2
  rw [← connectedComponentIn_eq hw] at h3
  obtain ⟨C, hC⟩ := (hb.subset h3).exists_norm_le
  have h4 := hC _ ⟨max 1 ((|C| + 1) / ‖w‖), mem_Ici.2 (le_max_left _ _), rfl⟩
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h4
  have h5 := mul_le_mul_of_nonneg_right (le_max_right 1 ((|C| + 1) / ‖w‖)) hw0.le
  rw [div_mul_cancel₀ _ hw0.ne'] at h5
  linarith [le_abs_self C]

theorem ulc_seg (M : ℝ) : ULC ((fun s : ℝ => (s : ℂ)) '' Icc (-M) M) := by
  have h := InteractingSLE.ulc_image_Icc (γ := fun s : ℝ => ((s - M : ℝ) : ℂ)) (t := 2 * M) (by fun_prop)
  convert h using 1
  ext z
  constructor
  · rintro ⟨s, hs, rfl⟩; exact ⟨s + M, ⟨by linarith [hs.1], by linarith [hs.2]⟩, by simp⟩
  · rintro ⟨s, hs, rfl⟩; exact ⟨s - M, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩

/-- **Only finitely many disks of diameter at least `r` are cut out by the time `T`.** -/
theorem shrink {a : Stage} {c : Curve} (h : Zip.Drives a c) (T : ℝ≥0) (r : ℝ) (hr : 0 < r) :
    {U : Set ℂ | IsComp (IGBlueprint.H \ a.track T) U ∧ Bornology.IsBounded U ∧ r ≤ Metric.diam U}.Finite := by
  have hK := track_compact h T
  obtain ⟨M, hM⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  have hseg : IsCompact ((fun s : ℝ => (s : ℂ)) '' Icc (-M) M) := isCompact_Icc.image (by fun_prop)
  have hu1 : ULC (a.track T) := by
    have h1 := InteractingSLE.ulc_image_Icc (γ := fun s : ℝ => a.η s.toNNReal) (t := T)
      ((eta_cont h).comp continuous_real_toNNReal).continuousOn
    convert h1 using 1
    ext z
    constructor
    · rintro ⟨s, hs, rfl⟩; exact ⟨s, ⟨s.2, by exact_mod_cast hs.2⟩, by simp⟩
    · rintro ⟨s, hs, rfl⟩; exact ⟨s.toNNReal, ⟨zero_le, Real.toNNReal_le_iff_le_coe.2 hs.2⟩, rfl⟩
  have ho : IsOpen (IGBlueprint.H \ a.track T) := Lib.N11_1FinStpRim.isOpen_H.sdiff hK.isClosed
  refine finite_big (hK.union hseg) (ULC.union_of_isCompact_of_isClosed hK hseg.isClosed hu1 (ulc_seg M)) hr M _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro _ ⟨⟨z, -, rfl⟩, -⟩ _ ⟨⟨w, -, rfl⟩, -⟩ hne
    exact (InteractingSLE.connectedComponentIn_eq_or_disjoint z w).resolve_left hne
  · rintro _ ⟨⟨z, -, rfl⟩, -⟩; exact ho.connectedComponentIn
  · rintro _ ⟨⟨z, -, rfl⟩, -⟩; exact isPreconnected_connectedComponentIn
  · rintro _ ⟨⟨z, -, rfl⟩, -⟩
    refine disjoint_left.2 fun w hw => ?_
    have h1 := connectedComponentIn_subset _ _ hw
    rintro (h2 | ⟨s, -, rfl⟩)
    · exact h1.2 h2
    · have := Lib.N11_1FinStpRim.mem_H.1 h1.1; simp at this
  · rintro U ⟨hU, hb, -⟩ w hw
    have hUM := comp_ball hM hU hb
    obtain ⟨z, -, rfl⟩ := hU
    have h1 := InteractingSLE.frontier_connectedComponentIn_subset_compl ho z hw
    have h2 : w ∈ closedBall (0 : ℂ) M := closure_minimal hUM isClosed_closedBall hw.1
    have h3 : 0 ≤ w.im := closure_minimal (s := connectedComponentIn (IGBlueprint.H \ a.track T) z) (t := {z : ℂ | 0 ≤ z.im})
      (fun v hv => (Lib.N11_1FinStpRim.mem_H.1 (connectedComponentIn_subset _ _ hv).1).le) (isClosed_le continuous_const Complex.continuous_im) hw.1
    by_cases h4 : w ∈ a.track T
    · exact Or.inl h4
    · have h5 : w.im = 0 := le_antisymm (not_lt.1 fun h5 => h1 ⟨h5, h4⟩) h3
      have h6 := (Complex.abs_re_le_norm w).trans (mem_closedBall_zero_iff.1 h2)
      exact Or.inr ⟨w.re, abs_le.1 h6, Complex.ext (by simp) (by simp [h5])⟩
  · rintro U ⟨hU, hb, -⟩; exact comp_ball hM hU hb
  · rintro U ⟨-, -, hd⟩; exact hd

end MoT.N30
