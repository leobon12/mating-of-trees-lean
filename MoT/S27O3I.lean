import MoT.S27O3H

/-!
# 27.O3, part I: the code of the records of one sample

`code_fwd`: from the forward records `Code` finds line coordinates, sizes, marks and the matrix `rootPos`. `code_back`: from the backward records
it finds the same sizes and marks, the matrix `rootNeg`, and line coordinates which are wrong by at most `1/N`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S27O3

open MoT.Lev MoT.S33M3 MoT.Zip

variable {𝓓 : Type} [MeasurableSpace 𝓓] {p : ℝ} {z : ℝ≥0 → ℝ} {D : ℝ≥0 → 𝓓} {N : ℕ}

theorem Pa.any {c : ℝ} (h : Pa z 1) (hc : 0 < c) : Pa z c := ⟨h.good, h.core, hc, h.line0⟩

namespace Smp
variable (h : Smp p z D) (hN : 0 < N)
include h hN

/-- Circles of different segments do not see each other. -/
theorem at_far {j j' : ℕ} {r₀ r₀' r r' : ℝ≥0} (H : At z N j r₀ r) (H' : At z N j' r₀' r') (hne : j ≠ j') : height z r r' = 0 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hj : ((j : ℝ) + 1) / N ≤ (j' : ℝ) / N := by
      refine div_le_div_of_nonneg_right ?_ hN'.le
      exact_mod_cast hlt
    have h0 : (0 : ℝ) < ((j : ℝ) + 1) / N := by positivity
    have hx : (0 : ℝ) ≤ (j : ℝ) / N := by positivity
    have h1 : r < lineTime z (((j : ℝ) + 1) / N) := by
      rw [← H.2, add_div, sh_line h.base hx (by positivity : (0 : ℝ) ≤ 1 / N)]
      exact (add_lt_add_iff_left _).2 (((h.seg N hN j).good.mem_seg).1 H.1).2
    have h2 : lineTime z (((j : ℝ) + 1) / N) ≤ r' := by
      refine le_trans (csInf_le_csInf (OrderBot.bddBelow _) (h.base.core.line_passage _ (h0.le.trans hj)).1 fun t ht => ?_)
        (le_self_add.trans H'.2.le)
      exact lt_of_lt_of_le ht (neg_le_neg hj)
    refine height_past ((h.base.bdd r').mono (image_mono (Icc_subset_Icc_left zero_le))) h1.le h2 ?_
    rw [h.base.at_line h0.le]
    exact (Pa.left_gt (Pa.any h.base h0) (h.at_jump hN H).1 h1).le
  · refine height_pre (not_le.1 fun hle => ?_)
    have h1 := (h.at_coord hN H).2.1
    have h2 := (h.at_coord hN H').2.2
    have h3 : lineCoord z r ≤ lineCoord z r' := neg_le_neg (csInf_le_csInf (h.base.bdd r') ((nonempty_Icc.2 zero_le).image _)
      (image_mono (Icc_subset_Icc_right hle)))
    have hj : ((j' : ℝ) + 1) / N ≤ (j : ℝ) / N := by
      refine div_le_div_of_nonneg_right ?_ hN'.le
      exact_mod_cast hlt
    linarith

theorem at_height {j : ℕ} {r₀ r₀' r r' : ℝ≥0} (H : At z N j r₀ r) (H' : At z N j r₀' r') : height z r r' = height (yp z N j) r₀ r₀' := by
  rw [← H.2, ← H'.2]
  exact sh_height h.base (by positivity)

variable [StandardBorelSpace 𝓓] [Nonempty 𝓓]

theorem code_fwd (B : Bands z) : Code p N (Fs z D N) =
    (fun i => lineCoord z (bandJump z i), fun i => (jump z (bandJump z i), D (bandJump z i)), rootPos z) := by
  choose j r₀ H using fun i => h.exists_at hN (B.spec i).1.1
  have hf := fun i => h.find hN B (ρ := Fs z D N) (t := fun j r => (r : ℝ≥0)) (fun j => rfl) (H i)
  have hreg : ∀ j, Reg (pth p (Fs z D N j)) (lineTime (yp z N j) (1 / N)) := fun j => ((h.seg N hN j).good.ur (h.seg N hN j).pc).reg
  have heq : ∀ j, ∀ u < lineTime (yp z N j) (1 / N), pth p (Fs z D N j) u = yp z N j u := fun j => (h.seg N hN j).good.pth_eq (h.seg N hN j).pc
  have hlt : ∀ i, r₀ i < lineTime (yp z N (j i)) (1 / N) := fun i => ((h.seg N hN (j i)).good.mem_seg.1 (H i).1).2
  refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (funext fun i => funext fun i' => ?_))
  · show ((S27O3.seg N (Fs z D N) i : ℕ) : ℝ) / N + LC (pth p (Fs z D N (S27O3.seg N (Fs z D N) i))) (pnt N (Fs z D N) i).2.1 = lineCoord z (bandJump z i)
    rw [(hf i).2, (hf i).1, LC_congr (hreg _) ((h.seg N hN _).good.reg _) (heq _) (hlt i),
      LC_eq ((h.seg N hN _).good.reg _) (hlt i) ((h.seg N hN _).good.bdd _), (h.at_coord hN (H i)).1]
  · show (pnt N (Fs z D N) i).2.2 = _
    rw [(hf i).2]
  · show (if S27O3.seg N (Fs z D N) i = S27O3.seg N (Fs z D N) i' then _ else _) = rootPos z i i'
    have hl : 0 < jump z (bandJump z i) := (B.spec i).1.1
    rw [(hf i).2, (hf i').2, (hf i).1, (hf i').1, show rootPos z i i' = modLen (jump z (bandJump z i))
      (height z (bandJump z i) (bandJump z i')) from rfl]
    split_ifs with he
    · have H' := H i'
      have hlt' := hlt i'
      rw [← he] at H' hlt'
      show modLen _ (HT _ (r₀ i) (r₀ i')) = _
      rw [HT_congr (hreg _) ((h.seg N hN _).good.reg _) (heq _) (hlt i) hlt', HT_eq ((h.seg N hN _).good.reg _)
        (S32L6C.pos_of_jump (V := yp z N (j i)) (ne_of_gt (H i).1.1)) (hlt i) hlt' ((h.seg N hN _).good.bdd' _ _), h.at_height hN (H i) H']
    · rw [h.at_far hN (H i) (H i') he, modLen_zero hl]

theorem code_back (B : Bands z) : ∃ β : ℕ × ℕ → ℝ, Code p N (Bs z D N) =
    (β, fun i => (jump z (bandJump z i), D (bandJump z i)), rootNeg z) ∧ ∀ i, |β i - lineCoord z (bandJump z i)| ≤ 1 / N := by
  choose j r₀ H using fun i => h.exists_at hN (B.spec i).1.1
  have hf := fun i => h.find hN B (ρ := Bs z D N) (t := fun j r => lineTime (yp z N j) (1 / N) - circleTime (yp z N j) r 0)
    (fun j => congrArg Prod.snd (h.seg N hN j).good.back_eq) (H i)
  have hreg : ∀ j, Reg (pth p (Bs z D N j)) (lineTime (yp z N j) (1 / N)) := fun j => by
    have h1 := (h.seg N hN j).gd.1.reg
    rwa [show (Bs z D N j).1 = lineTime (yp z N j) (1 / N) from congrArg Prod.fst (h.seg N hN j).good.back_eq] at h1
  have hlt : ∀ i, lineTime (yp z N (j i)) (1 / N) - circleTime (yp z N (j i)) (r₀ i) 0 < lineTime (yp z N (j i)) (1 / N) := fun i => by
    have h1 := (h.seg N hN (j i)).good
    obtain ⟨h2, h3⟩ := h1.mem_seg.1 (H i).1
    exact tsub_lt_self (zero_le.trans_lt h3) (zero_le.trans_lt (h1.circle_lt_top h2))
  have hpos : ∀ i, 0 < lineTime (yp z N (j i)) (1 / N) - circleTime (yp z N (j i)) (r₀ i) 0 := fun i => by
    have h1 := (h.seg N hN (j i)).good
    obtain ⟨h2, h3⟩ := h1.mem_seg.1 (H i).1
    exact tsub_pos_of_lt (h1.circle_lt_S h2 h3)
  refine ⟨fun i => (j i : ℝ) / N + (1 / N - lineCoord (yp z N (j i)) (r₀ i)), Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_)
    (funext fun i => funext fun i' => ?_)), fun i => ?_⟩
  · show ((S27O3.seg N (Bs z D N) i : ℕ) : ℝ) / N + LC (pth p (Bs z D N (S27O3.seg N (Bs z D N) i))) (pnt N (Bs z D N) i).2.1 = _
    rw [(hf i).2, (hf i).1, LC_eq (hreg _) (hlt i) ((h.seg N hN _).mir.bdd (h.seg N hN _).good (H i).1),
      (h.seg N hN _).mir.coord (h.seg N hN _).good (H i).1]
  · show (pnt N (Bs z D N) i).2.2 = _
    rw [(hf i).2]
  · show (if S27O3.seg N (Bs z D N) i = S27O3.seg N (Bs z D N) i' then _ else _) = rootNeg z i i'
    have hl : 0 < jump z (bandJump z i) := (B.spec i).1.1
    rw [(hf i).2, (hf i').2, (hf i).1, (hf i').1, show rootNeg z i i' = modLen (jump z (bandJump z i)) (jump z (bandJump z i) -
      modLen (jump z (bandJump z i)) (height z (bandJump z i) (bandJump z i'))) from rfl]
    split_ifs with he
    · have H' := H i'
      have hlt' := hlt i'
      rw [← he] at H' hlt'
      show modLen _ (HT _ (lineTime (yp z N (j i)) (1 / N) - circleTime (yp z N (j i)) (r₀ i) 0)
        (lineTime (yp z N (j i')) (1 / N) - circleTime (yp z N (j i')) (r₀ i') 0)) = _
      rw [← he, HT_eq (hreg _) (hpos i) (hlt i) hlt' (((h.seg N hN _).mir.bdd (h.seg N hN _).good H'.1).mono
        (image_mono (Icc_subset_Icc_left zero_le))), h.at_height hN (H i) H', ← (h.at_jump hN (H i)).2]
      exact mirror_height (h.seg N hN _).mir (h.seg N hN _).good (H i).1 H'.1
    · rw [h.at_far hN (H i) (H i') he, modLen_zero hl, sub_zero, modLen_self]
  · have h1 := h.at_coord hN (H i)
    have h2 := coord_lt (h.seg N hN (j i)).mir (h.seg N hN (j i)).good (H i).1
    rw [h1.1, abs_le]
    constructor <;> linarith [h2.1, h2.2]

end Smp

end MoT.S27O3
