import MoT.S27O3D
import MoT.S27O3E
import MoT.S27O3F
import MoT.S27O3G

/-!
# 27.O3, part H: the segment of a jump, and the point which `pnt` finds
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S27O3

open MoT.Lev MoT.S33M3 MoT.Zip

variable {𝓓 : Type} [MeasurableSpace 𝓓] {p : ℝ} {z : ℝ≥0 → ℝ} {D : ℝ≥0 → 𝓓} {N : ℕ}

/-- What is used of one sample, except for the bands. -/
structure Smp (p : ℝ) (z : ℝ≥0 → ℝ) (D : ℝ≥0 → 𝓓) : Prop where
  base : Pa z 1
  seg : ∀ N : ℕ, 0 < N → ∀ j, Seg p z D N j

/-- `r` is the jump `r₀` of the segment `j`. -/
def At (z : ℝ≥0 → ℝ) (N j : ℕ) (r₀ r : ℝ≥0) : Prop := r₀ ∈ segJumps (yp z N j) 0 (1 / N) ∧ lineTime z ((j : ℝ) / N) + r₀ = r

theorem coord_ge (h : Pa z 1) {y : ℝ} {r : ℝ≥0} (hy : 0 ≤ y) (hr : lineTime z y < r) : y ≤ lineCoord z r := by
  obtain ⟨t, ht, htr⟩ := exists_lt_of_csInf_lt (h.core.line_passage y hy).1 hr
  have h1 := csInf_le (h.bdd r) (mem_image_of_mem z (⟨zero_le, htr.le⟩ : t ∈ Icc 0 r))
  have h2 : z t < -y := ht
  have h3 : lineCoord z r = -sInf (z '' Icc 0 r) := rfl
  linarith

/-- No jump at a passage of the line. -/
theorem line_ne (h : Pa z 1) {y : ℝ} (hy : 0 ≤ y) {r : ℝ≥0} (hr : r ∈ jumps z) : lineTime z y ≠ r := by
  rintro rfl
  have h0 : 0 < lineTime z y := S32L6C.pos_of_jump (V := z) (ne_of_gt hr)
  have h1 : -y ≤ Function.leftLim z (lineTime z y) := by
    have : (𝓝[<] (lineTime z y)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h0⟩
    refine ge_of_tendsto (h.left_tendsto _) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht using Pa.before_line ht
  have h2 : 0 < jump z (lineTime z y) := hr
  rw [jump, h.at_line hy] at h2
  linarith

namespace Smp
variable (h : Smp p z D) (hN : 0 < N)
include h hN

theorem at_jump {j : ℕ} {r₀ r : ℝ≥0} (H : At z N j r₀ r) : r ∈ jumps z ∧ jump (yp z N j) r₀ = jump z r := by
  have hx : (0 : ℝ) ≤ (j : ℝ) / N := by positivity
  have h1 := sh_jump h.base hx r₀
  rw [H.2] at h1
  exact ⟨show 0 < jump z r by rw [h1]; exact H.1.1, h1.symm⟩

theorem at_coord {j : ℕ} {r₀ r : ℝ≥0} (H : At z N j r₀ r) :
    lineCoord z r = (j : ℝ) / N + lineCoord (yp z N j) r₀ ∧ (j : ℝ) / N < lineCoord z r ∧ lineCoord z r < ((j : ℝ) + 1) / N := by
  have hx : (0 : ℝ) ≤ (j : ℝ) / N := by positivity
  have h1 : lineCoord z (lineTime z ((j : ℝ) / N) + r₀) = (j : ℝ) / N + lineCoord (yp z N j) r₀ := sh_coord h.base hx
  rw [H.2] at h1
  have h2 := coord_lt (h.seg N hN j).mir (h.seg N hN j).good H.1
  rw [add_div]
  exact ⟨h1, by linarith [h2.1], by linarith [h2.2]⟩

/-- The segment of a jump in the band `m`. -/
theorem at_band {j m : ℕ} {r₀ r : ℝ≥0} (H : At z N j r₀ r) : r ∈ bnd z m ↔ ∃ c < N, j = m * N + c := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨-, h1, h2⟩ := h.at_coord hN H
  rw [div_lt_iff₀ hN'] at h1
  rw [lt_div_iff₀ hN'] at h2
  constructor
  · rintro ⟨-, h3, h4⟩
    have h5 : (m : ℝ) * N < j + 1 := (mul_le_mul_of_nonneg_right h3 hN'.le).trans_lt h2
    have h6 : (j : ℝ) < (m + 1) * N := h1.trans (mul_lt_mul_of_pos_right h4 hN')
    have h5 : m * N < j + 1 := by exact_mod_cast h5
    have h6 : j < (m + 1) * N := by exact_mod_cast h6
    exact ⟨j - m * N, by rw [add_mul, one_mul] at h6; omega, by omega⟩
  · rintro ⟨c, hc, rfl⟩
    have hc' : (c : ℝ) + 1 ≤ N := by exact_mod_cast hc
    push_cast at h1 h2
    refine ⟨(h.at_jump hN H).1, ?_, ?_⟩
    · refine le_of_mul_le_mul_right ?_ hN'
      have : (0 : ℝ) ≤ c := Nat.cast_nonneg c
      linarith
    · refine lt_of_mul_lt_mul_right ?_ hN'.le
      linarith

theorem at_uniq {j j' : ℕ} {r₀ r₀' r : ℝ≥0} (H : At z N j r₀ r) (H' : At z N j' r₀' r) : j = j' := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨-, h1, h2⟩ := h.at_coord hN H
  obtain ⟨-, h3, h4⟩ := h.at_coord hN H'
  have h5 := (div_lt_div_iff_of_pos_right hN').1 (h1.trans h4)
  have h6 := (div_lt_div_iff_of_pos_right hN').1 (h3.trans h2)
  have h5 : j < j' + 1 := by exact_mod_cast h5
  have h6 : j' < j + 1 := by exact_mod_cast h6
  omega

/-- **Every jump is in a segment.** -/
theorem exists_at {r : ℝ≥0} (hr : r ∈ jumps z) : ∃ j r₀, At z N j r₀ r := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h0 : 0 < r := S32L6C.pos_of_jump (V := z) (ne_of_gt hr)
  have hx : ∀ j : ℕ, (0 : ℝ) ≤ (j : ℝ) / N := fun j => by positivity
  have hex : ∃ j : ℕ, r ≤ lineTime z ((j : ℝ) / N) := by
    obtain ⟨j, hj⟩ := exists_nat_gt (lineCoord z r * N)
    refine ⟨j, not_lt.1 fun hlt => ?_⟩
    have := coord_ge h.base (hx j) hlt
    rw [div_le_iff₀ hN'] at this
    linarith
  obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := Nat.exists_eq_succ_of_ne_zero fun h1 => by
    have := Nat.find_spec hex
    rw [h1, Nat.cast_zero, zero_div, h.base.line0] at this
    exact absurd h0 (not_lt.2 this)
  have h1 : lineTime z ((j : ℝ) / N) < r := not_le.1 (Nat.find_min hex (by omega))
  have h2 : r < lineTime z ((j : ℝ) / N + 1 / N) := by
    have := Nat.find_spec hex
    rw [hj] at this
    have e : ((j + 1 : ℕ) : ℝ) / N = (j : ℝ) / N + 1 / N := by push_cast; ring
    rw [e] at this
    exact lt_of_le_of_ne this (line_ne h.base (e ▸ hx (j + 1)) hr).symm
  refine ⟨j, r - lineTime z ((j : ℝ) / N), (sh_seg h.base (hx j) (h.seg N hN j).good).1 ?_, add_tsub_cancel_of_le h1.le⟩
  rw [add_tsub_cancel_of_le h1.le]
  exact ⟨hr, h1, h2⟩

variable [StandardBorelSpace 𝓓] [Nonempty 𝓓]

/-- **The point `(m,k)`** is found in the records, whatever the times are. -/
theorem find (B : Bands z) {ρ : ℕ → Rcd 𝓓} {t : ∀ j, segJumps (yp z N j) 0 (1 / N) → ℝ≥0}
    (hρ : ∀ j, (ρ j).2 = pts (t j) (cc (yp z N j) (dp z D N j) (1 / N))) {i : ℕ × ℕ} {j : ℕ} {r₀ : ℝ≥0} (H : At z N j r₀ (bandJump z i)) :
    S27O3.seg N ρ i = j ∧ (pnt N ρ i).2 = (t j ⟨r₀, H.1⟩, jump z (bandJump z i), D (bandJump z i)) := by
  obtain ⟨m, k⟩ := i
  have hs := B.spec (m, k)
  obtain ⟨c, hc, rfl⟩ := (h.at_band hN H).1 hs.1
  let θ : (Σ l : Fin N, segJumps (yp z N (m * N + l)) 0 (1 / N)) → ℝ≥0 := fun i => lineTime z (((m * N + i.1 : ℕ) : ℝ) / N) + i.2
  have hA : ∀ i, At z N (m * N + i.1) i.2 (θ i) := fun i => ⟨i.2.2, rfl⟩
  have hb : ∀ i, θ i ∈ bnd z m := fun i => (h.at_band hN (hA i)).2 ⟨i.1, i.1.2, rfl⟩
  have hj : ∀ i : (Σ l : Fin N, segJumps (yp z N (m * N + l)) 0 (1 / N)), (cc (yp z N (m * N + i.1)) (dp z D N (m * N + i.1)) (1 / N) i.2).1 = jump z (θ i) :=
    fun i => (h.at_jump hN (hA i)).2
  have hinj : Function.Injective θ := by
    rintro ⟨l, r⟩ ⟨l', r'⟩ he
    have h1 := h.at_uniq hN (hA ⟨l, r⟩) (by rw [he]; exact hA ⟨l', r'⟩)
    have h2 : l = l' := Fin.ext (Nat.add_left_cancel h1)
    subst h2
    have h3 : (r : ℝ≥0) = r' := add_left_cancel (show lineTime z _ + (r : ℝ≥0) = lineTime z _ + (r' : ℝ≥0) from he)
    rw [Subtype.ext h3]
  have hsurj : ∀ r ∈ bnd z m, ∃ i, θ i = r := fun r hr => by
    obtain ⟨j, r', H'⟩ := h.exists_at hN hr.1
    obtain ⟨c', hc', rfl⟩ := (h.at_band hN H').1 hr
    exact ⟨⟨⟨c', hc'⟩, ⟨r', H'.1⟩⟩, H'.2⟩
  let i₀ : Σ l : Fin N, segJumps (yp z N (m * N + l)) 0 (1 / N) := ⟨⟨c, hc⟩, ⟨r₀, H.1⟩⟩
  have e0 : θ i₀ = bandJump z (m, k) := H.2
  have key := pnt_eq (𝓓 := 𝓓) (J := fun j => segJumps (yp z N j) 0 (1 / N)) hρ (m := m) (k := k) (fun i => by rw [hj]; exact (hb i).1)
    (fun δ hδ => by
      simp only [hj]
      refine ((B.fin m δ hδ).preimage hinj.injOn).subset fun i hi => ⟨hb i, hi⟩) i₀
    (fun i hi => by
      rw [hj, hj] at hi
      exact hinj (B.inj (hb i).1 (hb i₀).1 hi))
    (by
      simp only [hj]
      refine Eq.trans ?_ hs.2
      rw [← ncard_image_of_injective _ hinj, ← e0]
      congr 1
      ext r
      constructor
      · rintro ⟨i, hi, rfl⟩; exact ⟨hb i, hi⟩
      · rintro ⟨hr, hr'⟩
        obtain ⟨i, rfl⟩ := hsurj r hr
        exact ⟨i, hr', rfl⟩)
  refine ⟨?_, ?_⟩
  · rw [S27O3.seg, key]
  · rw [key]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · show (cc _ _ _ i₀.2).1 = _
      exact (hj i₀).trans (congrArg (jump z) e0)
    · exact congrArg D H.2

end Smp

end MoT.S27O3
