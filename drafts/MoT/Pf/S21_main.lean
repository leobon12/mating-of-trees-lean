import MoT.Pf.S21_H3
import MoT.Pf.S21_F4
import MoT.Pf.S23_C4

/-!
# The main theorems 21.1, 21.2, 23.1, 23.2

paper/proof.tex: Lemma l:offsets, Theorem t:fibers, Lemma l:packing, Lemma l:powercost. `0 < γ < 2`, `k = γ²`.

They are assembled from the nodes: 21.1 from 21.O3, 21.2 from 21.F4 and 21.H3, 23.1 from 23.P7, 23.2 from 23.C4. A reduction:
the open statements used here are `MoT.Sfc.n21_O3` (`Sec21O3.lean`), `MoT.Sfc.n21_F3` (through 21.F4) and
`MoT.Sec21H.h21_1` (through 21.H3), besides those behind the nodes of earlier sections.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S21_main

open MoT MoT.Sfc MoT.Sec21H MoT.Pf.S21_H4

/-- **21.1.** At most `M = 2⌈k / (2(4 - k))⌉ - 1` vertices of one colour over a point, at all points at once. -/
theorem thm21_1 {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    ∀ᵐ x ∂P, ∀ (i : Side) (p : ℂ),
      {C : Set ℝ | C.Nontrivial ∧
          (∃ u, C = {v | (u, v) ∈ treeRel (fun r => coord i (lengthPair γ (h x) (η x) r))}) ∧
          ∃ u ∈ C, (η x).η u = p}.encard ≤ ((2 * ⌈γ ^ 2 / (2 * (4 - γ ^ 2))⌉₊ - 1 : ℕ) : ℕ∞) := by
  intro η
  filter_upwards [MoT.Sfc.n21_O3 γ hγ P h ξ hC] with x hx i p
  refine (hx i p).trans ?_
  have hk : 0 < γ ^ 2 / (2 * (4 - γ ^ 2)) := by
    have h1 := hγ.1
    have h2 := hγ.2
    have h3 : 0 < 4 - γ ^ 2 := by nlinarith
    positivity
  have hN : 0 < ⌈γ ^ 2 / (2 * (4 - γ ^ 2))⌉₊ := Nat.ceil_pos.2 hk
  exact_mod_cast show ⌈γ ^ 2 / (2 * (4 - γ ^ 2))⌉₊ ≤ 2 * ⌈γ ^ 2 / (2 * (4 - γ ^ 2))⌉₊ - 1 by omega

/-- **21.2.** -/
theorem thm21_2 {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (T : ℕ → ℝ) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    ∀ᵐ x ∂P, ∃ z : C(ℝ, ℝ × ℝ), ⇑z = lengthPair γ (h x) (η x) ∧
      (∀ s t : ℝ, (η x).η s = (η x).η t ↔ (s, t) ∈ linkRel z univ) ∧
      (∀ p : ℂ, ((η x).η ⁻¹' {p}).encard ≤ ((6 * (2 * ⌈γ ^ 2 / (2 * (4 - γ ^ 2))⌉₊ - 1) : ℕ) : ℕ∞)) ∧
      ∀ a ∈ range T ∪ range ((↑) : ℚ → ℝ), ∀ (e : Side) (u v : ℝ), 0 ≤ u → 0 ≤ v →
        (Relation.EqvGen (halfSame (η x) a e) u v ↔
          (a + e.sign * u, a + e.sign * v) ∈ linkRel z ((fun w : ℝ => a + e.sign * w) '' Ici 0)) := by
  intro η
  filter_upwards [MoT.Pf.S21_F4.n21_F4 γ hγ P h ξ hC, MoT.Pf.S21_H3.h21_3 γ hγ P h ξ hC T] with x h4 h3
  obtain ⟨z, hz, hlink, hfib⟩ := h4
  obtain ⟨z', hz', hhalf⟩ := h3
  obtain rfl : z' = z := DFunLike.coe_injective (hz'.trans hz.symm)
  exact ⟨z', hz, hlink, hfib, hhalf⟩

/-- **23.1.** A disk of radius `D^{5/4} / C` in every interval image of diameter `D` in `closedBall 0 2`; `C` has all
moments. -/
theorem thm23_1 (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2) :
    ∃ C : Contour → ℝ, Measurable C ∧ (∀ c, 1 ≤ C c) ∧
      (∀ p : ℝ, 0 < p → ∫⁻ c, ENNReal.ofReal (C c ^ p) ∂contourLaw (γ ^ 2) < ⊤) ∧
      ∀ᵐ c ∂contourLaw (γ ^ 2), ∀ σ τ : ℝ, σ < τ → c.interval σ τ ⊆ Metric.closedBall 0 2 →
        0 < Metric.diam (c.interval σ τ) →
        ∃ w : ℂ, Metric.ball w (Metric.diam (c.interval σ τ) ^ (5 / 4 : ℝ) / C c) ⊆ c.interval σ τ := by
  obtain ⟨C, hm, h1, hmom, h0, -, -⟩ := MoT.Pf.S23_P7.P7_packing γ hγ
  exact ⟨C, hm, h1, hmom, h0⟩

/-- **23.2.** -/
theorem thm23_2 {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω)
    (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (T : ℝ) (hT : 0 < T)
    (e : ℕ → ℝ) (he : DenseRange e) (N : ℕ → ℕ) (t : (n : ℕ) → Fin (N n + 1) → ℝ)
    (hmono : ∀ n, Monotone (t n)) (h0 : ∀ n, t n 0 = -T) (h1 : ∀ n, t n (Fin.last (N n)) = T)
    (hmesh : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i : Fin (N n), t n i.succ - t n i.castSucc ≤ ε) :
    let S : ℕ → Ω → ℝ := fun n x => ∑ i : Fin (N n),
      (Metric.diam ((quantumCurve γ (h x) (ξ x)).η '' Icc (t n i.castSucc) (t n i.succ)) /
        MoT.Sec23.capacity e T (quantumCurve γ (h x) (ξ x)).η) ^ 3
    (∀ n, AEMeasurable (S n) P) ∧ Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (S n x) ∂P) atTop (𝓝 0) := by
  exact MoT.Pf.S23_C4.c4_sum_cubes γ hγ P h ξ hC T hT e he N t hmono h0 h1 hmesh

end MoT.Pf.S21_main
