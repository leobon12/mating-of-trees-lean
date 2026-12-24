import MoT.S27O3I
import MoT.S33P3BB

/-!
# 27.O3, part J: the stable law, on spaces in `Type` and with measurable marks

`bands_ae`: the bands of `bandJump` are infinite and ordered by size. `stable0`: line coordinates, sizes, marks and the matrix `rootPos` have
together the law of the same with `rootNeg`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S27O3

open MoT.Lev MoT.S33M3 MoT.Zip MoT.Sec27

theorem bands_of {𝓓 : Type} [MeasurableSpace 𝓓] {p : ℝ} {z : ℝ≥0 → ℝ} {D : ℝ≥0 → 𝓓} (h : Smp p z D)
    (h1 : ∀ r ∈ jumps z, ∀ r' ∈ jumps z, jump z r = jump z r' → r = r')
    (h2 : ∀ m : ℕ, ∀ t : ℝ≥0, 0 < t → (jumps (yp z 1 m) ∩ Iic t).Infinite) : Bands z := by
  refine ⟨fun r hr r' hr' => h1 r hr r' hr', fun m δ hδ => ?_, fun m => ?_, fun r hr => ?_⟩
  · refine (Pf.S27_F1.finite_jumps h.base.good.cadlag hδ (lineTime z ((m : ℝ) + 1))).subset ?_
    rintro r ⟨hr, hr'⟩
    refine ⟨not_lt.1 fun hlt => ?_, lt_of_lt_of_le hr' (le_abs_self _)⟩
    exact absurd (coord_ge h.base (by positivity) hlt) (not_le.2 hr.2.2)
  · have hS := h.seg 1 one_pos m
    have hpos : 0 < lineTime (yp z 1 m) (1 / (1 : ℕ)) := by
      refine pos_iff_ne_zero.2 fun h0 => ?_
      have h3 := hS.good.at_line hS.good.pos.le
      rw [h0] at h3
      have h4 : yp z 1 m 0 = 0 := by simp [yp, sh]
      rw [h4] at h3
      have := hS.good.pos
      linarith
    obtain ⟨t, ht, ht'⟩ := exists_between hpos
    refine ((h2 m t ht).image (f := fun u => lineTime z ((m : ℝ) / (1 : ℕ)) + u) (fun a _ b _ hab => add_left_cancel hab)).mono ?_
    rintro _ ⟨u, ⟨hu, hu'⟩, rfl⟩
    exact (h.at_band one_pos (j := m) (r₀ := u) ⟨hS.good.mem_seg.2 ⟨hu, lt_of_le_of_lt hu' ht'⟩, rfl⟩).2 ⟨0, one_pos, by simp⟩
  · refine coord_ge h.base le_rfl ?_
    rw [h.base.line0]
    exact S32L6C.pos_of_jump (V := z) (ne_of_gt hr)

section Main
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {X : ℝ≥0 → Ω → ℝ}
variable {𝓓 : Type} [MeasurableSpace 𝓓] [StandardBorelSpace 𝓓] {K : Kernel ℝ 𝓓} [IsMarkovKernel K] {D : ℝ≥0 → Ω → 𝓓}

theorem smp_ae (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (hD : HasMarks K X D P) :
    ∀ᵐ ω ∂P, Smp p (path X ω) (path D ω) ∧ Bands (path X ω) := by
  have h2 : ∀ m : ℕ, ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → (jumps (yp (path X ω) 1 m) ∩ Iic t).Infinite := fun m =>
    S33P3B.ae_infinite hp (shift_stable hp hX (by positivity : (0 : ℝ) ≤ (m : ℝ) / (1 : ℕ)))
  filter_upwards [good_ae hp hX one_pos, seg_ae hp hX hD, S33P3B.ae_distinct hp hX, ae_all_iff.2 h2] with ω a1 a2 a3 a4
  have h : Smp p (path X ω) (path D ω) := ⟨a1.1, a2⟩
  exact ⟨h, bands_of h a3 a4⟩

/-- Sizes and marks, line coordinates, matrix, in the order of `Cod`. -/
def Dat (z : ℝ≥0 → ℝ) (D : ℝ≥0 → 𝓓) (M : ℕ × ℕ → ℕ × ℕ → ℝ) : Cod 𝓓 :=
  (fun i => lineCoord z (bandJump z i), fun i => (jump z (bandJump z i), D (bandJump z i)), M)

theorem stable0 (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (hD : HasMarks K X D P) :
    IdentDistrib (fun ω => Dat (path X ω) (path D ω) (rootPos (path X ω))) (fun ω => Dat (path X ω) (path D ω) (rootNeg (path X ω))) P P := by
  have : Nonempty 𝓓 := nonempty_of_isProbabilityMeasure (K 0)
  have hS := smp_ae hp hX hD
  have hN : ∀ n : ℕ, 0 < n + 1 := Nat.succ_pos
  have h1 : ∀ n : ℕ, IdentDistrib (fun ω => ((Code p (n + 1) (Bs (path X ω) (path D ω) (n + 1))).1,
      (Dat (path X ω) (path D ω) (rootNeg (path X ω))).2)) (fun ω => Dat (path X ω) (path D ω) (rootPos (path X ω))) P P := fun n => by
    have h2 := (seq_ident hp hX hD (hN n)).comp (measurable_Code p (n + 1))
    refine ((IdentDistrib.of_ae_eq h2.aemeasurable_fst ?_).symm.trans h2).trans (IdentDistrib.of_ae_eq h2.aemeasurable_snd ?_)
    · filter_upwards [hS] with ω ⟨a1, a2⟩
      obtain ⟨β, h3, -⟩ := a1.code_back (hN n) a2
      show Code p (n + 1) (Bs (path X ω) (path D ω) (n + 1)) = _
      rw [h3]; rfl
    · filter_upwards [hS] with ω ⟨a1, a2⟩ using a1.code_fwd (hN n) a2
  refine (ident_lim (Y' := fun ω => (Dat (path X ω) (path D ω) (rootNeg (path X ω))).1) h1 ?_).symm
  filter_upwards [hS] with ω ⟨a1, a2⟩
  refine tendsto_pi_nhds.2 fun i => tendsto_iff_dist_tendsto_zero.2 ?_
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  obtain ⟨β, h3, h4⟩ := a1.code_back (hN n) a2
  rw [h3, Real.dist_eq]
  exact (h4 i).trans_eq (by push_cast; rfl)

end Main

end MoT.S27O3
