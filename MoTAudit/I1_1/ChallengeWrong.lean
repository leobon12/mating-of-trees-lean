import MoTAudit.Defs

/-! # Mating of trees, item 1.1 (a WRONG copy: the comparator must refuse it).

This is `Challenge.lean` with one change, made on purpose: in the statement `F ≠ G ∧` has become
`F = G ∧`. The comments are those of the true statement.

B. Duplantier, J. Miller, S. Sheffield, "Liouville quantum gravity as a mating of trees", item 1.1.
The definitions are in `MoTAudit/Defs.lean`, which imports Mathlib only: copied there, under their own names, from the
files of the library. The comparator checks that each declaration which the statement uses is identical to the one the proof is
checked against. The theorem is at the end.
-/

set_option autoImplicit false

/-! ## The statement -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical
open MoT

/-- **Definition 1.1 (quantum surface).** Let `0 < γ < 2` and `Q = 2/γ + γ/2`. A quantum surface is a pair `(D, h)` of a domain and a
distribution on it, up to `(D, h) ~ (ψ⁻¹(D), h ∘ ψ + Q log |ψ'|)` for conformal `ψ`. With `n` marked points, `ψ` also carries the marks.

*In Lean:* `Srf n` is `(D, h, x₁, …, x_n)`, where `D` is any open set; `chg γ V ψ h` is `h ∘ ψ + Q log |ψ'|` on `V`; `SameSrf γ` is the
equivalence; `Valid` says that the marks are admissible.
1. Coordinate changes compose.
2. For every `n` this is an equivalence relation on the surfaces with `n` admissible marks. So the definition makes sense.
3. A coordinate change keeps marks admissible.
4. The map `z ↦ z²` is conformal from the upper half of the unit disk onto the disk slit along `[0,1)`.
5. Over the one boundary point `1/4` of the slit disk there are two different accesses `F ≠ G`; this map carries them back to `1/2` and to
   `-1/2`.

*Difference from the paper.* A marked point on the boundary is an access (a prime end), not a point of the plane. Clauses 4 and 5 show why:
`ψ⁻¹(1/4)` would be ambiguous. -/
theorem MoTAudit.item_1_1 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    (∀ (U V W : Window) (f g : ℂ → ℂ), Conf f V U → Conf g W V → ∀ h : Fld U, chg γ W g (chg γ V f h) = chg γ W (f ∘ g) h) ∧
    (∀ n : ℕ, Equivalence fun S T : {S : Srf n // S.Valid} => SameSrf γ S.1 T.1) ∧
    (∀ (n : ℕ) (S : Srf n) (V : Window) (ψ : ℂ → ℂ), S.Valid → ConfOnto ψ V S.dom → (S.pull γ V ψ).Valid) ∧
    ConfOnto (fun z => z ^ 2) halfDisk slitDisk ∧
    ∃ F G : Filter ℂ, F = G ∧ IsMark slitDisk F ∧ IsMark slitDisk G ∧ F ≤ 𝓝 (1 / 4) ∧ G ≤ 𝓝 (1 / 4) ∧
      F.comap (fun z => z ^ 2) ⊓ 𝓟 (points halfDisk) = bdryMark halfDisk (1 / 2) ∧
      G.comap (fun z => z ^ 2) ⊓ 𝓟 (points halfDisk) = bdryMark halfDisk (-1 / 2) := by
  sorry
