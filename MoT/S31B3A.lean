import IGBlueprint.Lib.N25_6WindowReadMeas

/-!
# Piece 31.B3, part A: a map glued from a closed set and a shrinking family of closed sets

`C` is the closed half-plane (any convex set would do), `K` the closed middle, `W i` the closed exterior beads. A map which is continuous on `K` and on
each `W i`, and whose images of the `W i` near a given point shrink, is continuous on `C`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Classical

namespace MoT.S31B3

/-- The glued map. -/
def paste {ι : Type*} (K : Set ℂ) (q : ℂ → ℂ) (W : ι → Set ℂ) (ψ : ι → ℂ → ℂ) (z : ℂ) : ℂ :=
  if z ∈ K then q z else if h : ∃ i, z ∈ W i then ψ h.choose z else 0

variable {ι : Type*} {C K : Set ℂ} {q : ℂ → ℂ} {W : ι → Set ℂ} {ψ : ι → ℂ → ℂ}

theorem paste_mid : EqOn (paste K q W ψ) q K := fun _ hz => ite_eq_left hz

theorem paste_bead (agree : ∀ i, ∀ z ∈ W i, z ∈ K → ψ i z = q z) (uniq : ∀ i j z, z ∉ K → z ∈ W i → z ∈ W j → i = j) (i : ι) :
    EqOn (paste K q W ψ) (ψ i) (W i) := fun z hz => by
  unfold paste
  split_ifs with h1 h2
  · exact (agree i z hz h1).symm
  · rw [uniq _ _ z h1 h2.choose_spec hz]
  · exact absurd ⟨i, hz⟩ h2

/-- On a segment from a point of `W i` to a point outside there is a point of `K`. -/
theorem exists_mid (hC : Convex ℝ C) (hW : ∀ i, IsClosed (W i)) (hWC : ∀ i, W i ⊆ C)
    (rel : ∀ i z, z ∈ W i → z ∉ K → W i ∈ 𝓝[C] z) {i : ι} {z z₀ : ℂ} (hz : z ∈ W i) (h0 : z₀ ∈ C) (hn : z₀ ∉ W i) {r : ℝ} (hr : dist z z₀ < r) :
    ∃ w ∈ W i, w ∈ K ∧ dist w z₀ < r := by
  by_contra hcon
  push Not at hcon
  have hsC : segment ℝ z z₀ ⊆ C := hC.segment_subset (hWC i hz) h0
  have hsr : ∀ w ∈ segment ℝ z z₀, dist w z₀ < r := fun w hw => by
    have : segment ℝ z z₀ ⊆ ball z₀ r := (convex_ball z₀ r).segment_subset (mem_ball.2 hr) (mem_ball_self (dist_nonneg.trans_lt hr))
    exact this hw
  have hp : IsPreconnected (segment ℝ z z₀) := (convex_segment z z₀).isPreconnected
  have : PreconnectedSpace (segment ℝ z z₀) := isPreconnected_iff_preconnectedSpace.1 hp
  let A : Set (segment ℝ z z₀) := {w | (w : ℂ) ∈ W i}
  have hA : IsClopen A := by
    refine ⟨(hW i).preimage continuous_subtype_val, isOpen_iff_mem_nhds.2 fun w hw => ?_⟩
    exact preimage_coe_mem_nhds_subtype.2
      (nhdsWithin_mono _ hsC (rel i w hw fun hK => not_lt.2 (hcon w hw hK) (hsr w w.2)))
  have h1 : A = univ := hA.eq_univ ⟨⟨z, left_mem_segment ℝ z z₀⟩, hz⟩
  have h2 : (⟨z₀, right_mem_segment ℝ z z₀⟩ : segment ℝ z z₀) ∈ A := h1 ▸ mem_univ _
  exact hn h2

/-- **The glued map is continuous.** `small`: near each point only finitely many beads have a large image. -/
theorem paste_cont (hC : Convex ℝ C) (hq : ContinuousOn q K) (hW : ∀ i, IsClosed (W i)) (hWC : ∀ i, W i ⊆ C)
    (hψ : ∀ i, ContinuousOn (ψ i) (W i)) (agree : ∀ i, ∀ z ∈ W i, z ∈ K → ψ i z = q z) (cover : ∀ z ∈ C, z ∈ K ∨ ∃ i, z ∈ W i)
    (rel : ∀ i z, z ∈ W i → z ∉ K → W i ∈ 𝓝[C] z) (uniq : ∀ i j z, z ∉ K → z ∈ W i → z ∈ W j → i = j)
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
    exact h1.mono_of_mem_nhdsWithin (rel i z₀ hi hz)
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
    · exact exists_mid hC hW hWC rel hi h0 h3 hd1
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

end MoT.S31B3
