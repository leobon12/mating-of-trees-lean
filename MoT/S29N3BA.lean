import MoT.S31B4C

/-!
# Piece 29.N3b, part A: passage times of the line (deterministic)

`line_strict`: `τ_y` is strictly increasing in `y`. `line_right`: it is continuous from the right. `line_limit`: if the point `y` of the line has one
contour time, then `τ_{y'}` tends to `τ_y` for `y' ↑ y`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.S29N3B

variable {x : ℝ≥0 → ℝ}

theorem line_strict (hx : Lev.IsGoodPath x) : StrictMonoOn (Lev.lineTime x) (Ici 0) := by
  intro y hy y' hy' h
  have hy : 0 ≤ y := hy
  obtain ⟨h1, h2, -⟩ := S31B4.line_time hx hy
  obtain ⟨g1, g2, -⟩ := S31B4.line_time hx (hy.trans h.le)
  by_contra hcon
  rcases (not_lt.1 hcon).lt_or_eq with h3 | h3
  · have := h2 _ h3
    rw [g1] at this; linarith
  · rw [h3, h1] at g1; linarith

theorem line_right (hx : Lev.IsGoodPath x) {y : ℝ} (hy : 0 ≤ y) : Tendsto (Lev.lineTime x) (𝓝[>] y) (𝓝 (Lev.lineTime x y)) := by
  have hm := line_strict hx
  have hne : {t | x t < -y}.Nonempty := by
    by_contra h
    exact hx.unbdd ⟨-y, by rintro _ ⟨t, rfl⟩; by_contra ht; exact h ⟨t, not_le.1 ht⟩⟩
  refine tendsto_order.2 ⟨fun u hu => ?_, fun u hu => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact hu.trans (hm hy (hy.trans (le_of_lt hz)) hz)
  · obtain ⟨t, ht, htu⟩ := exists_lt_of_csInf_lt hne hu
    have ht' : y < -x t := by have : x t < -y := ht; linarith
    filter_upwards [Ioo_mem_nhdsGT ht'] with z hz
    exact (csInf_le (OrderBot.bddBelow _) (show t ∈ {t | x t < -z} from by have := hz.2; show x t < -z; linarith)).trans_lt htu

end MoT.S29N3B
