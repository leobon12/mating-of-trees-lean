import MoT.S33M2J

/-!
# 33.M2, part K: the step at one large jump

If `Inv` holds and `c` is the first large jump (in the order of the current path) which is not yet treated, then after the reversal of the
`N` pieces of its descent `Inv` holds with `c` added to the treated jumps.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S33M2

open MoT.Lev MoT.Pf.S27_F1

/-- The passages after `σ` in the time of the path. -/
theorem pass_aft {h : ℝ} {z : ℝ≥0 → ℝ} {σ : ℝ≥0} (hz : IsCadlag z) (hw : Reg (aft z σ)) (hh : 0 < h) (k : ℕ) :
    IsPass z σ (z σ - k * h) (σ + tk h (aft z σ) k) := by
  refine ⟨le_self_add, fun t h1 h2 => ?_, fun δ hδ => ?_⟩
  · obtain ⟨v, rfl⟩ := exists_add_of_le h1
    exact low_blk hz hw hh (lt_of_add_lt_add_left h2).le
  · obtain ⟨u, h1, h2, h3⟩ := dip_old hz hw (h := h) k hδ
    exact ⟨σ + u, by gcongr, by rw [add_assoc]; gcongr, h3⟩

/-- The new order of two times in the interval, by their blocks. -/
theorem order_blocks {N : ℕ} {h : ℝ} {z : ℝ≥0 → ℝ} {σ : ℝ≥0} (hw : Reg (aft z σ)) (hh : 0 < h) {j k : ℕ} (hj : j < N) (hk : k < N)
    {u v : ℝ≥0} (huv : v ≠ u) (h1 : tk h (aft z σ) k < u) (h2 : u ≤ tk h (aft z σ) (k + 1)) (h3 : tk h (aft z σ) j < v)
    (h4 : v ≤ tk h (aft z σ) (j + 1)) :
    tmap N h z σ (σ + v) < tmap N h z σ (σ + u) ↔ (v < u ∧ ¬ j < k) ∨ (u < v ∧ k < j) := by
  have hs := tk_strict hw hh
  have h7 : ∀ {i m : ℕ} {s u : ℝ≥0}, tk h (aft z σ) i < s → u ≤ tk h (aft z σ) (m + 1) → m < i → u < s := fun h h' hmi =>
    (h'.trans (hs.monotone (by omega))).trans_lt h
  rcases lt_trichotomy j k with hjk | rfl | hjk
  · have c1 := tmap_lt_of_blk hw hh hjk hk h3 h4 h1 h2
    have c2 := h7 h1 h4 hjk
    simp only [hjk, not_true, and_false, false_or, c2.not_gt, false_and, iff_false]
    exact c1.not_gt
  · simp only [lt_irrefl, not_false_iff, and_true, and_false, or_false]
    constructor
    · intro c
      by_contra hle
      exact absurd c (tmap_lt_of_same hw hh hk h1 h4 ((not_lt.1 hle).lt_of_ne huv.symm)).not_gt
    · exact fun c => tmap_lt_of_same hw hh hk h3 h2 c
  · have c1 := tmap_lt_of_blk hw hh hjk hj h1 h2 h3 h4
    have c2 := h7 h3 h2 hjk
    simp only [c1, true_iff]
    exact Or.inr ⟨c2, hjk⟩

section

variable {x z : ℝ≥0 → ℝ} (hx : Reg x) {a : ℝ} (ha : 0 < a) {N : ℕ} (hN : 1 ≤ N) {B Q : Set ℝ≥0} {φ : ℝ≥0 → ℝ≥0}
variable (I : Inv x a N B Q z φ) (hz : Reg z) {c : ℝ≥0} (hc : c ∈ jumps x) (hcB : c ∈ B) (hcQ : c ∉ Q) (hw : Reg (aft z (φ c)))
include hx hN I hz hc hcB hcQ hw

omit hz hw in
theorem rig_c {v : ℝ≥0} (hv : v ≤ circleTime x c 0 - c) : φ (c + v) = φ c + v ∧ z (φ c + v) = x (c + v) + (z (φ c) - x c) := by
  have h1 := I.rig c hcB hcQ (c + v) le_self_add (by
    have := add_le_add_right hv c
    rwa [add_tsub_cancel_of_le (pass_circle hx c 0).le] at this)
  rw [add_tsub_cancel_left] at h1
  exact ⟨h1.1, by rw [← h1.1]; exact h1.2⟩

/-- The duration of the descent of `c`. -/
theorem tk_dur : tk (jump x c / N) (aft z (φ c)) N = circleTime x c 0 - c := by
  have hl : 0 < jump x c := hc
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 := pass_aft hz.cad hw (div_pos hl hN') N
  have e : z (φ c) - N * (jump x c / N) = Function.leftLim z (φ c) := by
    rw [leftLim_eq, I.jmp c, mul_div_cancel₀ _ hN'.ne']
  rw [e] at h1
  exact add_left_cancel (h1.unique (I.dur c hc))

/-- The passages of the circle `c`, in the time of `x`. -/
theorem tk_circle {k : ℕ} (hk : k ≤ N) : circleTime x c (jump x c - k * (jump x c / N)) = c + tk (jump x c / N) (aft z (φ c)) k := by
  have hl : 0 < jump x c := hc
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hh : 0 < jump x c / N := div_pos hl hN'
  have hs := tk_strict hw hh
  have hd := tk_dur hx hN I hz hc hcB hcQ hw
  have hr := fun {v : ℝ≥0} hv => rig_c hx hN I hc hcB hcQ (v := v) hv
  rw [circleTime_eq]
  have e : Function.leftLim x c + (jump x c - k * (jump x c / N)) = x c - k * (jump x c / N) := by rw [leftLim_eq]; ring
  rw [e]
  refine IsPass.eq ⟨le_self_add, fun t h1 h2 => ?_, ?_⟩
  · obtain ⟨v, rfl⟩ := exists_add_of_le h1
    have h3 : v < tk (jump x c / N) (aft z (φ c)) k := lt_of_add_lt_add_left h2
    have h4 := (hr (hd ▸ h3.le.trans (hs.monotone hk))).2
    have h5 := low_blk hz.cad hw hh h3.le
    linarith
  · rcases hk.eq_or_lt with rfl | hlt
    · have h1 := (pass_circle hx c 0).dips
      rw [hd, add_tsub_cancel_of_le (pass_circle hx c 0).le, mul_div_cancel₀ _ hN'.ne', ← leftLim_eq]
      rwa [add_zero] at h1
    · intro δ hδ
      have h0 := hs k.lt_succ_self
      obtain ⟨u, h1, h2, h3⟩ := dip_old hz.cad hw (h := jump x c / N) k (lt_min hδ (tsub_pos_of_lt h0))
      have h4 : u ≤ tk (jump x c / N) (aft z (φ c)) (k + 1) := h2.le.trans
        ((add_le_add_right (min_le_right _ _) _).trans (add_tsub_cancel_of_le h0.le).le)
      have h5 := (hr (hd ▸ h4.trans (hs.monotone hlt))).2
      refine ⟨c + u, by gcongr, ?_, by linarith⟩
      rw [add_assoc]
      exact add_lt_add_right (h2.trans_le (add_le_add_right (min_le_left _ _) _)) _

/-- A time in the block `m` of the descent of `c` has positive height, whose integer part tells the block. -/
theorem height_blk (hL : Lc (aft z (φ c)) (jump x c)) {m : ℕ} (hm : m < N) {v : ℝ≥0} (h1 : tk (jump x c / N) (aft z (φ c)) m < v)
    (h2 : v < tk (jump x c / N) (aft z (φ c)) (m + 1)) :
    0 < height x c (c + v) ∧ ⌊N * height x c (c + v) / jump x c⌋ = (N : ℤ) - 1 - m := by
  have hl : 0 < jump x c := hc
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hh : 0 < jump x c / N := div_pos hl hN'
  have hs := tk_strict hw hh
  have hd := tk_dur hx hN I hz hc hcB hcQ hw
  have h3 := blk_bounds hw hh h1 h2.le
  have hNl : (N : ℝ) * (jump x c / N) = jump x c := mul_div_cancel₀ _ hN'.ne'
  have h4 : -jump x c < infOn (aft z (φ c)) 0 v := by
    have := blk_strict (h := jump x c / N) (k := N) hw (by rwa [hNl]) (h2.trans_le (hs.monotone hm))
    rwa [hNl] at this
  have h5 : infOn x c (c + v) = x c + infOn (aft z (φ c)) 0 v := by
    have hv : ∀ s ≤ v, x (c + s) = x c + aft z (φ c) s := fun s hsv => by
      have := (rig_c hx hN I hc hcB hcQ (v := s) (hd ▸ (hsv.trans h2.le).trans (hs.monotone hm))).2
      rw [aft_eq hz.cad]; linarith
    refine le_antisymm ?_ (le_infOn le_self_add fun t h6 h7 => ?_)
    · rw [← sub_le_iff_le_add']
      refine le_infOn zero_le fun s _ hsv => ?_
      rw [sub_le_iff_le_add', ← hv s hsv]
      refine infOn_le (m := x c - (m + 1 : ℕ) * (jump x c / N)) (fun t h6 h7 => ?_) le_self_add (by gcongr)
      obtain ⟨s', rfl⟩ := exists_add_of_le h6
      have h8 : s' ≤ v := le_of_add_le_add_left h7
      rw [hv s' h8]
      have := blk_low hw hh h2.le s' zero_le h8
      linarith
    · obtain ⟨s', rfl⟩ := exists_add_of_le h6
      have h8 : s' ≤ v := le_of_add_le_add_left h7
      rw [hv s' h8]
      have := infOn_le (x := aft z (φ c)) (s := 0) (t := v) (fun u _ hu => blk_low hw hh h2.le u zero_le hu) zero_le h8
      linarith
  have h6 : height x c (c + v) = jump x c - -infOn (aft z (φ c)) 0 v := by
    rw [height, ite_eq_right (not_lt.2 le_self_add), h5, leftLim_eq, max_eq_left (by linarith)]
    ring
  rw [h6]
  exact ⟨by linarith, floor_circle hN hl (by linarith) (by linarith)⟩

end

end MoT.S33M2
