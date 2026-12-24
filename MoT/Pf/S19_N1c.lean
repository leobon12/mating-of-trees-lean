import MoT.Pf.S19_N1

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

open MoT MoT.Sfc MoT.Anc MoT.S19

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

/-- The facts on the pieces from the three clauses. -/
theorem pieceFacts_of (γ : ℝ) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hgood : RootGood γ P h ξ) (hA : PieceCharts γ P h ξ) (hB : WallShores γ P h ξ)
    (hO : WallOrder γ P h ξ) : PieceFacts γ P h ξ := by
  filter_upwards [hgood, hA, hB, hO] with x hg ha hb ho
  intro η q e d hd
  obtain ⟨S, h0, hG⟩ := hg
  have hna : ∀ s, NullSingletonClass (wallLen γ (h x) (halfWalls e q.2 s)) := by
    intro s
    have : ∀ i : Side, halfWalls e q.2 s = walk (γ ^ 2) η 0 i →
        NullSingletonClass (wallLen γ (h x) (halfWalls e q.2 s)) := by
      intro i hi
      rw [hi]
      exact ⟨(hG.common 0 h0 i).2.1⟩
    cases e <;> cases s
    all_goals first
      | exact this .left rfl
      | exact this .right rfl
  have hrun : ∀ m, (d.out m).isSome → IsPiece planeRegion (halfWalls e q.2) (d.piece m) := by
    intro m hm
    obtain ⟨⟨l', g⟩, hg'⟩ := Option.isSome_iff_exists.1 hm
    obtain ⟨l, h', c, hr, hp, -⟩ := hd.1 m l' g hg'
    simp only [RawChain.single] at hr
    split_ifs at hr
    have h3 : q.2 = c := congrArg Prod.snd (Prod.mk.inj (Option.some.inj hr)).2
    rw [h3]
    exact hp
  have htot : ∀ s m, (d.out m).isSome → bankTotal γ (fieldAt d.out m) s =
      wallLen γ (h x) (halfWalls e q.2 s) (Ioo ((d.piece m).a s) ((d.piece m).b s)) := by
    intro s m hm
    have hu : AEMeasurable ((d.piece m).u s) (bankLen γ (fieldAt d.out m) s) := by
      have hc : ContinuousOn ((d.piece m).u s) (Ioi 0) := ((hrun m hm).2 s).2.2.2.2.1
      have h1 : (bankLen γ (fieldAt d.out m) s).restrict (Ioi 0) = bankLen γ (fieldAt d.out m) s := by
        unfold bankLen
        rw [Measure.restrict_restrict measurableSet_Ioi, inter_self]
      rw [← h1]
      exact hc.aemeasurable measurableSet_Ioi
    have h2 := congrArg (fun μ : Measure ℝ => μ univ) (hb e d hd m hm s)
    simp only [Measure.map_apply_of_aemeasurable hu MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ] at h2
    exact h2
  have key : ∀ s, _ := fun s =>
    haveI := hna s
    sum_intervals (ν := wallLen γ (h x) (halfWalls e q.2 s)) (I := {m | (d.out m).isSome})
      (a := fun m => (d.piece m).a s) (b := fun m => (d.piece m).b s) (l := lab d.out)
      (fun m hm => ((hrun m hm).2 s).2.2.1)
      (fun m hm m' hm' hne => (ho e d hd s).1 m m' hm hm' hne) (ho e d hd s).2
  refine ⟨fun U => ?_, fun s => ?_, fun s m hm => ?_⟩
  · rw [ha e U]
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨m, hm, -, hU⟩ := hd.2.2.1 0 0 q.1 q.2 rfl p hp
      exact ⟨m, hm, hU⟩
    · rintro ⟨m, hm, hU⟩
      exact ⟨_, hrun m hm, hU⟩
  · conv_rhs => rw [← (key s).1]
    unfold shoreLen
    congr 1
    funext m
    by_cases hm : (d.out m).isSome
    · rw [ite_eq_left hm, ite_eq_left (show m ∈ {m | (d.out m).isSome} from hm), hb e d hd m hm s]
    · rw [ite_eq_right hm, ite_eq_right (show m ∉ {m | (d.out m).isSome} from hm)]
  · have h1 := (key s).2 m hm
    have hpre : wallLen γ (h x) (halfWalls e q.2 s) (Iic ((d.piece m).a s)) = prefixLen γ d.out s m := by
      rw [h1.1]
      unfold prefixLen
      refine tsum_congr fun j => ?_
      by_cases hj : (d.out j).isSome ∧ lab d.out j < lab d.out m
      · rw [ite_eq_left hj, ite_eq_left (show j ∈ {m | (d.out m).isSome} ∧ _ from hj), htot s j hj.1]
      · rw [ite_eq_right hj, ite_eq_right (show ¬(j ∈ {m | (d.out m).isSome} ∧ _) from hj)]
    exact ⟨hpre, by rw [h1.2, hpre, htot s m hm]⟩

end MoT.Pf.S19_N1
