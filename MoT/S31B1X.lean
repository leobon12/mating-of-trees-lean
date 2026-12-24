import MoT.S31B1W
import MoT.S31B3H

/-!
# Piece 31.B1, part X: the map on the closed middle (deterministic)

`Both.exists_paste`: one map which is continuous on the closed middle of `x'`, is `onChord` on the chord, and on every closed circle disk is the
identification with its partner. For the continuity: circle disks which accumulate have small images (`S31T.finite_large_comps_path`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Classical

namespace MoT.S31B1

open MoT.For MoT.Zip MoT.Sk28 MoT.Sk31 MoT.S28C1 MoT.S33J1 MoT.S31B3

section Paste
variable {ι : Type*} {C K : Set ℂ} {q : ℂ → ℂ} {W : ι → Set ℂ} {ψ : ι → ℂ → ℂ}

/-- **The glued map is continuous** (`S31B3.paste_cont` for a set which need not be convex). `small`: near each point only finitely many beads have a large image. -/
theorem paste_cont' (hq : ContinuousOn q K) (hW : ∀ i, IsClosed (W i))
    (hψ : ∀ i, ContinuousOn (ψ i) (W i)) (agree : ∀ i, ∀ z ∈ W i, z ∈ K → ψ i z = q z) (cover : ∀ z ∈ C, z ∈ K ∨ ∃ i, z ∈ W i)
    (rel : ∀ i z, z ∈ W i → z ∉ K → W i ∈ 𝓝 z) (uniq : ∀ i j z, z ∉ K → z ∈ W i → z ∈ W j → i = j)
    (small : ∀ R ε : ℝ, 0 < ε → {i | (∃ z ∈ W i, z ∈ K ∧ ‖z‖ ≤ R) ∧ ∃ x ∈ W i, ∃ y ∈ W i, ε ≤ dist (ψ i x) (ψ i y)}.Finite) :
    ContinuousOn (paste K q W ψ) C := by
  set Q := paste K q W ψ with hQ
  have QK : EqOn Q q K := paste_mid
  have QW : ∀ i, EqOn Q (ψ i) (W i) := paste_bead agree uniq
  intro z₀ h0
  by_cases hz : z₀ ∈ K
  swap
  · obtain ⟨i, hi⟩ := (cover z₀ h0).resolve_left hz
    have h1 : ContinuousWithinAt Q (W i) z₀ := ((hψ i) z₀ hi).congr (QW i) (QW i hi)
    exact h1.mono_of_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (rel i z₀ hi hz))
  rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨δ, hδ, hK1⟩ := Metric.tendsto_nhdsWithin_nhds.1 (hq z₀ hz) (ε / 2) hε2
  set B := {i | (∃ z ∈ W i, z ∈ K ∧ ‖z‖ ≤ ‖z₀‖ + δ) ∧ ∃ x ∈ W i, ∃ y ∈ W i, ε / 2 ≤ dist (ψ i x) (ψ i y)} with hB
  have hBf : B.Finite := small _ _ hε2
  -- the finitely many large beads
  have h2 : ∀ i, ∀ᶠ z in 𝓝 z₀, z ∈ W i → dist (Q z) (Q z₀) < ε := fun i => by
    by_cases hi : z₀ ∈ W i
    · have h3 : ContinuousWithinAt Q (W i) z₀ := ((hψ i) z₀ hi).congr (QW i) (QW i hi)
      exact eventually_nhdsWithin_iff.1 (h3.eventually (Metric.ball_mem_nhds _ hε))
    · filter_upwards [(hW i).isOpen_compl.mem_nhds hi] with z h3 h4 using absurd h4 h3
  obtain ⟨δ', hδ', hB1⟩ := Metric.eventually_nhds_iff.1 ((hBf.eventually_all).2 fun i _ => h2 i)
  refine ⟨min δ δ', lt_min hδ hδ', fun z hzC hd => ?_⟩
  have hd1 := hd.trans_le (min_le_left _ _)
  have hd2 := hd.trans_le (min_le_right _ _)
  by_cases hzK : z ∈ K
  · rw [QK hzK, QK hz]; exact (hK1 hzK hd1).trans (half_lt_self hε)
  obtain ⟨i, hi⟩ := (cover z hzC).resolve_left hzK
  -- a point of `K` in the bead, near `z₀`
  obtain ⟨w, hw, hwK, hwd⟩ : ∃ w ∈ W i, w ∈ K ∧ dist w z₀ < δ := by
    by_cases h3 : z₀ ∈ W i
    · exact ⟨z₀, h3, hz, by rwa [dist_self]⟩
    · exact exists_mid convex_univ hW (fun _ => subset_univ _) (fun i z h1 h2 => mem_nhdsWithin_of_mem_nhds (rel i z h1 h2)) hi (mem_univ _) h3 hd1
  by_cases hiB : i ∈ B
  · exact hB1 hd2 i hiB hi
  have h4 : dist (Q z) (Q w) < ε / 2 := by
    by_contra hcon
    refine hiB ⟨⟨w, hw, hwK, ?_⟩, z, hi, w, hw, ?_⟩
    · have := norm_le_norm_add_norm_sub' w z₀
      rw [← dist_eq_norm] at this; linarith
    · rw [← QW i hi, ← QW i hw]; exact not_lt.1 hcon
  have h5 : dist (Q w) (Q z₀) < ε / 2 := by rw [QK hwK, QK hz]; exact hK1 hwK hwd
  calc dist (Q z) (Q z₀) ≤ dist (Q z) (Q w) + dist (Q w) (Q z₀) := dist_triangle _ _ _
    _ < ε := by linarith

end Paste

variable {γ : ℝ} {x x' : HField × Curve} {u : ℝ≥0} {d d' : CutData} {φ φ' : Side → Pos → Pos} {e : Side} {U U' : Set ℂ} {b' : Sweep}

/-- Near a point of a closed circle disk off the chord there is only the disk. -/
theorem disk_nhds (R : Ready γ x u) (hb : IsBubble (capOf x.2) e U b') (ho : b'.op = ⊥) {z : ℂ} (hz : z ∈ closure U) (hn : z ∉ range (capOf x.2).η) :
    U ∈ 𝓝 z ∧ ∀ V, IsComp (IGBlueprint.H \ range (capOf x.2).η) V → z ∈ closure V → V = U := by
  have h0 := shut_im (S34J1.bubble_sub hb) hz
  obtain ⟨N, -, -, ⟨ρ, hρ, h1, -, -⟩, h3⟩ := near R h0 hn
  obtain rfl := h3 _ hb.comp hz
  have hH : 0 < z.im := lt_of_le_of_ne h0 fun h => hn (by
    have e1 : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by simpa using h.symm)
    rw [e1] at hz ⊢
    exact circle_edge hb ho hz)
  refine ⟨mem_of_superset (inter_mem (ball_mem_nhds z hρ) ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hH)) h1, h3⟩

/-- The closed middle is the chord with the circle disks. -/
theorem mid_cover (R : Ready γ x u) {z : ℂ} (hz : z ∈ closure (midOpen x.2)) (hn : z ∉ range (capOf x.2).η) :
    ∃ e U b, IsBubble (capOf x.2) e U b ∧ b.op = ⊥ ∧ z ∈ closure U := by
  obtain ⟨V, hV, hzV, ⟨ρ, hρ, h1, -, -⟩, -⟩ := near R (shut_im mid_H hz) hn
  rcases kinds R hV with ⟨e, b, hb, ho, -⟩ | ⟨e, b, hb⟩
  · exact ⟨e, V, b, hb, ho, hzV⟩
  · obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 hz _ isOpen_ball (mem_ball_self hρ)
    exact absurd hw' (disjoint_left.1 (bead_mid R hb) (h1 ⟨hw, mid_H hw'⟩))

/-- **The map on the closed middle.** -/
theorem Both.exists_paste (B : Both γ x x' u d d' φ φ') : ∃ q : ℂ → ℂ, ContinuousOn q (closure (midOpen x'.2)) ∧
    EqOn q (onChord γ x x' u) (range (capOf x'.2).η) ∧
    ∀ e U' b', IsBubble (capOf x'.2) e U' b' → b'.op = ⊥ → ∃ U ψ, Partner γ x x' u e U' U ψ ∧ EqOn q ψ (closure U') := by
  have R := B.ready
  have R' := B.ready'
  let ι : Type := {U' : Set ℂ // ∃ e b', IsBubble (capOf x'.2) e U' b' ∧ b'.op = ⊥}
  choose e b hb ho using fun i : ι => i.2
  choose V ψ hP using fun i : ι => B.circle (hb i) (ho i)
  have agree : ∀ i : ι, ∀ z ∈ closure i.1, z ∈ range (capOf x'.2).η → ψ i z = onChord γ x x' u z := fun i => (hP i).agree
  have uniq : ∀ (i j : ι) z, z ∉ range (capOf x'.2).η → z ∈ closure i.1 → z ∈ closure j.1 → i = j := fun i j z hz h1 h2 =>
    Subtype.ext ((disk_nhds R' (hb i) (ho i) h1 hz).2 _ (hb j).comp h2).symm
  have hV : Function.Injective V := fun i j h => by
    obtain ⟨bi, hi, -⟩ := (hP i).bub
    obtain ⟨bj, hj, -⟩ := (hP j).bub
    have h1 : closeNat γ x (V i) = closeNat γ x (V j) := by rw [h]
    have h2 := R.sides.apart _ _ _ _ _ _ hi hj h1
    rw [(hP i).time, (hP j).time] at h1
    exact Subtype.ext (R'.fine.one (e i) _ _ _ _ (hb i) (h2 ▸ hb j) (add_left_cancel h1))
  let q := paste (range (capOf x'.2).η) (onChord γ x x' u) (fun i : ι => closure i.1) ψ
  have hq : ∀ i : ι, EqOn q (ψ i) (closure i.1) := paste_bead agree uniq
  refine ⟨q, ?_, paste_mid, fun e₀ U' b' hb' ho' => ?_⟩
  · refine paste_cont' B.chord_cont (fun i => isClosed_closure) (fun i => (hP i).cont) agree (fun z hz => ?_)
      (fun i z h1 h2 => mem_of_superset (disk_nhds R' (hb i) (ho i) h1 h2).1 subset_closure) uniq fun r ε hε => ?_
    · by_cases hn : z ∈ range (capOf x'.2).η
      · exact .inl hn
      · obtain ⟨e, U, b, h1, h2, h3⟩ := mid_cover R' hz hn
        exact .inr ⟨⟨U, e, b, h1, h2⟩, h3⟩
    -- large images
    have hc : IsCompact (range (capOf x'.2).η ∩ closedBall 0 r) := (isCompact_closedBall _ _).inter_left (range_closed R')
    obtain ⟨m, hm⟩ := (hc.image_of_continuousOn (B.chord_cont.mono inter_subset_left)).isBounded.exists_norm_le
    have hF := S31T.finite_large_comps_path (η := x.2.run) zero_le_one (N17_2Window.continuous_run x.2).continuousOn (m + 1) (show 0 < ε / 4 by positivity)
    refine (hF.preimage hV.injOn).subset ?_
    rintro i ⟨⟨z, hz, hzK, hzr⟩, y, hy, w, hw, hyw⟩
    obtain ⟨b, hb, -⟩ := (hP i).bub
    have himg : ∀ p ∈ closure i.1, ψ i p ∈ closure (V i) := fun p hp => by
      have := (hP i).cont.image_closure (mem_image_of_mem _ hp)
      rwa [(hP i).bij.image_eq] at this
    have hzm : ‖ψ i z‖ ≤ m := by
      rw [agree i z hz hzK]; exact hm _ (mem_image_of_mem _ ⟨hzK, by rwa [mem_closedBall_zero_iff]⟩)
    obtain ⟨p, hp, hfar⟩ : ∃ p ∈ closure i.1, ε / 2 ≤ dist (ψ i z) (ψ i p) := by
      by_contra hcon
      push Not at hcon
      have h1 := hcon y hy
      have h2 := hcon w hw
      have h3 := dist_triangle_left (ψ i y) (ψ i w) (ψ i z)
      linarith
    obtain ⟨s, hs, hsd⟩ := Metric.mem_closure_iff.1 (himg z hz) (min 1 (ε / 12)) (lt_min one_pos (by positivity))
    obtain ⟨t, ht, htd⟩ := Metric.mem_closure_iff.1 (himg p hp) (ε / 12) (by positivity)
    have hcomp : IsComp (IGBlueprint.H \ pt ⁻¹' (x.2.run '' Icc 0 1)) (V i) := by
      have := hb.comp
      rw [← S33P4.finite_range R.drives] at this
      exact this
    refine ⟨hcomp, s, hs, ?_, t, ht, ?_⟩
    · have h1 : ‖s‖ ≤ ‖ψ i z‖ + dist (ψ i z) s := by rw [dist_comm, dist_eq_norm]; exact norm_le_norm_add_norm_sub' _ _
      linarith [hsd.trans_le (min_le_left _ _)]
    · have h1 := dist_triangle4 (ψ i z) s t (ψ i p)
      rw [dist_comm t] at h1
      linarith [hsd.trans_le (min_le_right _ _)]
  · let i : ι := ⟨U', e₀, b', hb', ho'⟩
    have h1 : e i = e₀ := one_side_det B.smp' (hb i) hb'
    exact ⟨V i, ψ i, h1 ▸ hP i, hq i⟩

end MoT.S31B1
