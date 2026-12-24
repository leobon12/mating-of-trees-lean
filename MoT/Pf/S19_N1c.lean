import IGBlueprint.Lib.N17_1FinScale
import IGBlueprint.Lib.N73_1FinSym
import MoT.Sec19N1
import MoT.SfcLength

/-!
# 19.N19.1: the facts on the pieces, cut in three clauses

`PieceFacts` follows from three statements which can be proved independently.

* `PieceCharts`: the components of the interior of a half are the pieces of the plane cut along its
  two walls (topology: the charts, and which half a piece lies in).
* `WallShores`: on a bank of a piece, the length of the field in the chart is the length of the wall
  (the lengths, read in the chart).
* `WallOrder`: the time intervals of the pieces on a wall are disjoint, follow the labels, and carry
  all the length of the wall.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S19_N1

open MoT MoT.Sfc MoT.S19

variable {Ω : Type} [MeasurableSpace Ω]

/-- The components of the interior of a half are the sets of the pieces of its two walls. -/
def PieceCharts (γ : ℝ) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) : Prop :=
  ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
    let q := rootWalls γ (h x) η
    ∀ e : Side, ∀ U, IsComp (onSphere (win (halfImage η 0 e))) U ↔
      ∃ p, IsPiece planeRegion (halfWalls e q.2) p ∧ p.U = U

/-- The bank `s` of a piece, with the length of the field in the chart, is the wall on the time
interval of the piece, with the length of the wall. -/
def WallShores (γ : ℝ) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) : Prop :=
  ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
    let q := rootWalls γ (h x) η
    ∀ e : Side, ∀ d, IsHalfCut γ q e d → ∀ m, (d.out m).isSome → ∀ s : Side,
      (bankLen γ (fieldAt d.out m) s).map ((d.piece m).u s) =
        (wallLen γ (h x) (halfWalls e q.2 s)).restrict (Ioo ((d.piece m).a s) ((d.piece m).b s))

/-- The pieces follow each other along each wall in the order of the labels, and the times outside
all of them carry no length. -/
def WallOrder (γ : ℝ) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) : Prop :=
  ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
    let q := rootWalls γ (h x) η
    ∀ e : Side, ∀ d, IsHalfCut γ q e d → ∀ s : Side,
      (∀ m m', (d.out m).isSome → (d.out m').isSome → m ≠ m' →
        (lab d.out m < lab d.out m' ∧ (d.piece m).b s ≤ (d.piece m').a s) ∨
        (lab d.out m' < lab d.out m ∧ (d.piece m').b s ≤ (d.piece m).a s)) ∧
      wallLen γ (h x) (halfWalls e q.2 s)
        (⋃ m ∈ {m | (d.out m).isSome}, Ioo ((d.piece m).a s) ((d.piece m).b s))ᶜ = 0

/-! ## The sum over the pieces -/

/-- A measure carried by disjoint intervals which follow the order of their labels: the sum of its
restrictions is the measure, and it gives the prefix lengths. -/
lemma sum_intervals {ν : Measure ℝ} [NullSingletonClass ν] {I : Set ℕ} {a b l : ℕ → ℝ}
    (hab : ∀ m ∈ I, a m < b m)
    (hord : ∀ m ∈ I, ∀ m' ∈ I, m ≠ m' → (l m < l m' ∧ b m ≤ a m') ∨ (l m' < l m ∧ b m' ≤ a m))
    (hcov : ν (⋃ m ∈ I, Ioo (a m) (b m))ᶜ = 0) :
    (Measure.sum fun m => if m ∈ I then ν.restrict (Ioo (a m) (b m)) else 0) = ν ∧
      ∀ m ∈ I, ν (Iic (a m)) = (∑' j, if j ∈ I ∧ l j < l m then ν (Ioo (a j) (b j)) else 0) ∧
        ν (Iic (b m)) = ν (Iic (a m)) + ν (Ioo (a m) (b m)) := by
  set V : ℕ → Set ℝ := fun m => if m ∈ I then Ioo (a m) (b m) else ∅ with hV
  have hVm : ∀ m, MeasurableSet (V m) := fun m => by
    simp only [hV]; split_ifs
    exacts [measurableSet_Ioo, MeasurableSet.empty]
  have hdis : Pairwise (Function.onFun Disjoint V) := by
    intro m m' hne
    simp only [Function.onFun, hV]
    split_ifs with h1 h2
    · rw [Set.disjoint_left]
      intro t ht ht'
      rcases hord m h1 m' h2 hne with ⟨-, h⟩ | ⟨-, h⟩
      · exact absurd (ht.2.trans_le (h.trans ht'.1.le)) (lt_irrefl t)
      · exact absurd (ht'.2.trans_le (h.trans ht.1.le)) (lt_irrefl t)
    all_goals simp
  have hU : (⋃ m, V m) = ⋃ m ∈ I, Ioo (a m) (b m) := by
    refine iUnion_congr fun m => ?_
    by_cases hm : m ∈ I <;> simp [hV, hm]
  have hres : ν.restrict (⋃ m, V m) = ν := by
    refine Measure.restrict_eq_self_of_ae_mem ?_
    rw [hU]
    exact hcov
  have hsum : (Measure.sum fun m => ν.restrict (V m)) = ν := by
    rw [← Measure.restrict_iUnion hdis hVm, hres]
  have hmeas : ∀ A, MeasurableSet A → ν A = ∑' j, ν (A ∩ V j) := by
    intro A hA
    conv_lhs => rw [← hsum]
    rw [Measure.sum_apply _ hA]
    exact tsum_congr fun j => Measure.restrict_apply hA
  refine ⟨?_, fun m hm => ?_⟩
  · conv_rhs => rw [← hsum]
    congr 1
    funext j
    by_cases hj : j ∈ I <;> simp [hV, hj]
  have h1 : ν (Iic (a m)) = ∑' j, if j ∈ I ∧ l j < l m then ν (Ioo (a j) (b j)) else 0 := by
    rw [hmeas _ measurableSet_Iic]
    refine tsum_congr fun j => ?_
    by_cases hj : j ∈ I
    swap
    · simp [hV, hj]
    have hVj : V j = Ioo (a j) (b j) := by simp [hV, hj]
    rw [hVj]
    by_cases hjm : j = m
    · subst hjm
      have : Iic (a j) ∩ Ioo (a j) (b j) = ∅ :=
        eq_empty_of_forall_notMem fun t ht => absurd (ht.2.1.trans_le ht.1) (lt_irrefl _)
      simp [this]
    rcases hord j hj m hm hjm with ⟨hl, hle⟩ | ⟨hl, hle⟩
    · have : Iic (a m) ∩ Ioo (a j) (b j) = Ioo (a j) (b j) :=
        inter_eq_right.2 fun t ht => (ht.2.trans_le hle).le
      rw [this, ite_eq_left ⟨hj, hl⟩]
    · have : Iic (a m) ∩ Ioo (a j) (b j) = ∅ :=
        eq_empty_of_forall_notMem fun t ht =>
          absurd (ht.2.1.trans_le (ht.1.trans ((hab m hm).le.trans hle))) (lt_irrefl _)
      rw [this, ite_eq_right fun h => lt_asymm hl h.2, measure_empty]
  refine ⟨h1, ?_⟩
  have h2 : Iic (b m) = Iic (a m) ∪ Ioc (a m) (b m) := (Iic_union_Ioc_eq_Iic (hab m hm).le).symm
  rw [h2, measure_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc, measure_congr Ioo_ae_eq_Ioc.symm]

end MoT.Pf.S19_N1
