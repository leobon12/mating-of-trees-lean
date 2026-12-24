import MoT.S33M2I
import MoT.S33M2E

/-!
# 33.M2, part J: what is true of the path and the time map after each step; the reversal of the line

`Inv x a N B Q z φ`: `z` is the path after the circles of the jumps in `Q` have been treated, `φ` the time map from `x` to `z`; `B` are the
large jumps of `x`. Here the first step, the line, `Q = ∅`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S33M2

open MoT.Lev MoT.Pf.S27_F1

/-- `Sk33.Flip` for the line and the circles of the jumps in `Q`. -/
def FlipQ (x : ℝ≥0 → ℝ) (a : ℝ) (N : ℕ) (Q : Set ℝ≥0) (s t : ℝ≥0) : Prop :=
  ⌊N * lineCoord x s / a⌋ < ⌊N * lineCoord x t / a⌋ ∨
    ∃ c ∈ Q, c < s ∧ 0 < height x c t ∧ ⌊N * height x c t / jump x c⌋ < ⌊N * height x c s / jump x c⌋

structure Inv (x : ℝ≥0 → ℝ) (a : ℝ) (N : ℕ) (B Q : Set ℝ≥0) (z : ℝ≥0 → ℝ) (φ : ℝ≥0 → ℝ≥0) : Prop where
  inj : Function.Injective φ
  surj : Function.Surjective φ
  mp : MeasurePreserving φ leb leb
  le : ∀ t, φ t ≤ lineTime x a ↔ t ≤ lineTime x a
  line : ∀ j : ℕ, j ≤ N → IsPass z 0 (-(j * a / N)) (lineTime x a - lineTime x (a - j * a / N))
  jmp : ∀ t, jump z (φ t) = jump x t
  dur : ∀ r ∈ jumps x, IsPass z (φ r) (Function.leftLim z (φ r)) (φ r + (circleTime x r 0 - r))
  pas : ∀ c ∈ Q, ∀ j : ℕ, j ≤ N → IsPass z (φ c) (Function.leftLim z (φ c) + j * jump x c / N)
    (φ c + (circleTime x c 0 - circleTime x c (jump x c - j * jump x c / N)))
  rig : ∀ r ∈ B, r ∉ Q → ∀ u, r ≤ u → u ≤ circleTime x r 0 → φ u = φ r + (u - r) ∧ z (φ u) = x u + (z (φ r) - x r)
  ord : ∀ r ∈ jumps x, r < lineTime x a → ∀ᵐ t ∂leb, t < lineTime x a →
    (φ t < φ r ↔ (t < r ∧ ¬ FlipQ x a N Q t r) ∨ (r < t ∧ FlipQ x a N Q r t))

/-- One step keeps "the descent of `ρ` has the duration `d`", for every jump `ρ` after `σ`. -/
theorem dur_after {N : ℕ} {h : ℝ} {z : ℝ≥0 → ℝ} {σ : ℝ≥0} (hz : IsCadlag z) (hw : Reg (aft z σ)) (hh : 0 < h) (hN : 1 ≤ N)
    (hup : ∀ t, 0 ≤ jump z t) {ρ d : ℝ≥0} (hρ : σ < ρ) (H : IsPass z ρ (Function.leftLim z ρ) (ρ + d)) :
    (∀ u, ρ ≤ u → u ≤ ρ + d → tmap N h z σ u = tmap N h z σ ρ + (u - ρ) ∧
      stp N h z σ (tmap N h z σ u) = z u + (stp N h z σ (tmap N h z σ ρ) - z ρ)) ∧
    IsPass (stp N h z σ) (tmap N h z σ ρ) (Function.leftLim (stp N h z σ) (tmap N h z σ ρ)) (tmap N h z σ ρ + d) := by
  have h1 := pass_rigid hz hw hh hN hup hρ H (by rw [leftLim_eq]; linarith [hup ρ]) fun m hm => le_leftLim hz hρ hm
  refine ⟨h1.1, ?_⟩
  have h2 := h1.2
  rw [add_tsub_cancel_left] at h2
  have h3 : Function.leftLim (stp N h z σ) (tmap N h z σ ρ) = Function.leftLim z ρ + (stp N h z σ (tmap N h z σ ρ) - z ρ) := by
    rw [leftLim_eq, jump_stp hz hw hh hN, leftLim_eq z]; ring
  rwa [h3]

/-- The depth of the line decides the block. -/
theorem floor_blk {x : ℝ≥0 → ℝ} (hx : Reg x) {a : ℝ} (ha : 0 < a) {N : ℕ} (hN : 1 ≤ N) {k : ℕ} (hL : Lc x ((k + 1 : ℕ) * (a / N)))
    {t : ℝ≥0} (h1 : tk (a / N) x k < t) (h2 : t < tk (a / N) x (k + 1)) : ⌊N * lineCoord x t / a⌋ = (k : ℤ) := by
  have hh : 0 < a / N := div_pos ha (by exact_mod_cast hN)
  have h3 := (blk_bounds hx hh h1 h2.le).1
  have h4 := blk_strict hx hL h2
  exact floor_line hN ha (by rw [lineCoord]; linarith) (by rw [lineCoord]; linarith)

theorem tk_line {x : ℝ≥0 → ℝ} (hx : Reg x) (h : ℝ) (k : ℕ) : tk h x k = lineTime x (k * h) := LT_eq hx.cad _

/-- **The first step: the line.** -/
theorem inv_line {x : ℝ≥0 → ℝ} (hx : Reg x) {a : ℝ} (ha : 0 < a) {N : ℕ} (hN : 1 ≤ N)
    (hL : ∀ k : ℕ, k < N → Lc x ((k + 1 : ℕ) * (a / N))) (B : Set ℝ≥0) (hB : B ⊆ jumps x) (hx0 : aft x 0 = x) :
    Inv x a N B ∅ (stp N (a / N) x 0) (tmap N (a / N) x 0) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hh : 0 < a / N := div_pos ha hN'
  have hw : Reg (aft x 0) := by rw [hx0]; exact hx
  have hs := tk_strict hx hh
  have hS : tk (a / N) x N = lineTime x a := by rw [tk_line hx]; congr 1; field_simp
  have hpos : ∀ r ∈ jumps x, 0 < r := fun r hr => pos_of_jump (show 0 < jump x r from hr).ne'
  have hdur : ∀ r ∈ jumps x, IsPass x r (Function.leftLim x r) (r + (circleTime x r 0 - r)) := fun r _ => by
    have := pass_circle hx r 0
    rwa [add_zero, ← add_tsub_cancel_of_le this.le] at this
  refine ⟨tmap_injective hw hh, tmap_surjective hw hh, tmap_measurePreserving hw hh, ?_, ?_, jump_stp hx.cad hw hh hN, ?_, ?_, ?_, ?_⟩
  · exact fun t => tmap_le_iff hw hh (fun _ => by rw [hx0, hS, zero_add]) t
  · intro j hj
    have h1 := pass_new hx.cad hw hh hN (Nat.sub_le N j)
    rw [hx0, hS, zero_add, hx.zero, Nat.cast_sub hj, tk_line hx, Nat.cast_sub hj] at h1
    have e1 : ((N : ℝ) - j) * (a / N) = a - j * a / N := by field_simp
    have e2 : (0 : ℝ) - (N - (N - j)) * (a / N) = -(j * a / N) := by ring
    rwa [e1, e2] at h1
  · exact fun r hr => (dur_after hx.cad hw hh hN hx.up (hpos r hr) (hdur r hr)).2
  · exact fun c hc => absurd hc (notMem_empty c)
  · intro r hr _ u h1 h2
    refine (dur_after hx.cad hw hh hN hx.up (hpos r (hB hr)) (hdur r (hB hr))).1 u h1 ?_
    rwa [add_tsub_cancel_of_le (pass_circle hx r 0).le]
  · intro r hr hrS
    have hne : ∀ k, tk (a / N) x k ≠ r := fun k e => by
      have hk := tk_pass (h := a / N) hx k
      have : jump x (tk (a / N) x k) = 0 := hk.no_jump hx.cad hx.up (by
        rw [hx.zero]; have : (0 : ℝ) ≤ k * (a / N) := by positivity
        linarith) (by rw [e]; exact hpos r hr)
      rw [e] at this
      exact (show 0 < jump x r from hr).ne' this
    obtain ⟨k, hk, h1, h2⟩ := exists_blk (tk_zero hx) (hpos r hr) (hrS.le.trans hS.ge)
    have h2' := h2.lt_of_ne (hne (k + 1)).symm
    have fr := floor_blk hx ha hN (hL k hk) h1 h2'
    have hflip : ∀ s t, FlipQ x a N ∅ s t ↔ ⌊N * lineCoord x s / a⌋ < ⌊N * lineCoord x t / a⌋ := fun s t => by simp [FlipQ]
    filter_upwards [ae_not_mem_countable (countable_range (tk (a / N) x)), ae_not_mem_countable (countable_singleton r)] with t h3 h4 htS
    have ht0 : 0 < t := pos_iff_ne_zero.2 fun e => h3 ⟨0, by rw [tk_zero hx, e]⟩
    obtain ⟨j, hj, h5, h6⟩ := exists_blk (tk_zero hx) ht0 (htS.le.trans hS.ge)
    have h6' : t < tk (a / N) x (j + 1) := h6.lt_of_ne fun e => h3 ⟨_, e.symm⟩
    have ft := floor_blk hx ha hN (hL j hj) h5 h6'
    simp only [hflip, fr, ft, Nat.cast_lt]
    have h7 : ∀ {i m : ℕ} {s u : ℝ≥0}, tk (a / N) x i < s → u ≤ tk (a / N) x (m + 1) → m < i → u < s := fun h h' hmi =>
      (h'.trans (hs.monotone (by omega))).trans_lt h
    have b1 : ∀ {i m : ℕ} {s u : ℝ≥0}, i < m → m < N → tk (a / N) x i < s → s ≤ tk (a / N) x (i + 1) → tk (a / N) x m < u →
        u ≤ tk (a / N) x (m + 1) → tmap N (a / N) x 0 u < tmap N (a / N) x 0 s := by
      intro i m s u him hm c1 c2 c3 c4
      have := tmap_lt_of_blk hw hh him hm (u := s) (v := u) (by rwa [hx0]) (by rwa [hx0]) (by rwa [hx0]) (by rwa [hx0])
      rwa [zero_add, zero_add] at this
    have b2 : ∀ {m : ℕ} {s u : ℝ≥0}, m < N → tk (a / N) x m < s → u ≤ tk (a / N) x (m + 1) → s < u →
        tmap N (a / N) x 0 s < tmap N (a / N) x 0 u := by
      intro m s u hm c1 c2 c3
      have := tmap_lt_of_same hw hh hm (u := s) (v := u) (by rwa [hx0]) (by rwa [hx0]) c3
      rwa [zero_add, zero_add] at this
    rcases lt_trichotomy j k with hjk | rfl | hjk
    · have c1 := b1 hjk hk h5 h6 h1 h2
      have c2 := h7 h1 h6 hjk
      simp only [hjk, not_true, and_false, false_or, c2.not_gt, false_and, iff_false]
      exact c1.not_gt
    · simp only [lt_irrefl, not_false_iff, and_true, and_false, or_false]
      constructor
      · intro c
        by_contra hle
        exact absurd c (b2 hk h1 h6 ((not_lt.1 hle).lt_of_ne (fun e => h4 e.symm))).not_gt
      · exact fun c => b2 hk h5 h2 c
    · have c1 := b1 hjk hj h1 h2 h5 h6
      have c2 := h7 h5 h2 hjk
      simp only [c1, true_iff]
      exact Or.inr ⟨c2, hjk⟩

end MoT.S33M2
