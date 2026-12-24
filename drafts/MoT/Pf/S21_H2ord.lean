import MoT.Pf.S21_H2bo
import MoT.Pf.S19_N19_3ot
import MoT.Pf.S19_N19_8g
import MoT.Pf.S19_N19_8fill
import MoT.Pf.S19_N1z
import MoT.Pf.S19_N19_4
import MoT.Pf.S19_N19_4bI
import MoT.Pf.S18_main
import MoT.Pf.S17_main

/-!
# 21.H2: the order of the pieces at the time `t`

`OrderAt` from 19.N19.3 at every time (`MoT.Pf.S19_N19_3ot.n19_3_order`, with `reroot_ac` for the re-rooting). Its
premises at time `0` are filled here: the fillings and the facts of Section 17, the typed statements `thm17_1`,
`lemma18_1` and `n19_4_walk`, and the marks and banks of 19.N19.8, which are got from the clause (F) and from the clauses
of 19.N19.1. The list of the pieces of a half (`HalfCuts`) is made here from the charts of the pieces: the components of
a half are countably many, each is listed once with the parameter of its first point on the left wall as its label.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint TopologicalSpace

namespace MoT.Pf.S21_H2ord

open MoT MoT.Sfc MoT.Anc MoT.S19 MoT.Pf.S19_N19_8
open MoT.Pf.S19_N1 (PieceCharts WallOrder)

/-- The components of an open set of the sphere which comes from the plane are countably many. -/
lemma countable_comps (W : Window) : {U : Region | IsComp (onSphere W) U}.Countable := by
  have : SeparableSpace Sph := DenseRange.separableSpace OnePoint.denseRange_coe OnePoint.continuous_coe
  have : LocallyConnectedSpace Sph := inferInstance
  have hopen : IsOpen (onSphere W) := OnePoint.isOpenEmbedding_coe.isOpenMap _ W.isOpen
  refine Set.PairwiseDisjoint.countable_of_isOpen (s := id) ?_ ?_ ?_
  · rintro U ⟨z, -, rfl⟩ V ⟨w, -, rfl⟩ hne
    refine Set.disjoint_left.2 fun y hy hy' => hne ?_
    exact (connectedComponentIn_eq hy).trans (connectedComponentIn_eq hy').symm
  · rintro U ⟨z, -, rfl⟩
    exact hopen.connectedComponentIn
  · rintro U ⟨z, hz, rfl⟩
    exact ⟨z, mem_connectedComponentIn hz⟩

/-- **19.N19.1: each half has a list of its pieces**, from the charts of the pieces. -/
theorem halfCuts_of {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField}
    {ξ : Ω → Contour} (hA : PieceCharts γ P h ξ) : HalfCuts γ P h ξ := by
  classical
  filter_upwards [hA] with x hx e
  set q := rootWalls γ (h x) (quantumCurve γ (h x) (ξ x)) with hq
  set S : Set Region := {U | IsComp (onSphere (win (halfImage (quantumCurve γ (h x) (ξ x)) 0 e))) U} with hS
  have : Countable S := (countable_comps _).to_subtype
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat S
  have hp : ∀ U : S, ∃ p, IsPiece planeRegion (halfWalls e q.2) p ∧ p.U = U.1 := fun U => (hx e U.1).1 U.2
  choose p hp hpU using hp
  let pc : ℕ → Piece := fun m => if hm : ∃ U, f U = m then p hm.choose else default
  have hpc : ∀ U, pc (f U) = p U := fun U => by
    have hm : ∃ V, f V = f U := ⟨U, rfl⟩
    simp only [pc, dif_pos hm]
    rw [hf hm.choose_spec]
  let out : RawChain HField := fun m =>
    if ∃ U, f U = m then some ((pc m).a .left, chg γ hWin (localCoord (pc m).F) q.1) else none
  have hsome : ∀ m, (out m).isSome → ∃ U, f U = m := fun m hm => by
    by_contra hne
    simp only [out, if_neg hne] at hm
    exact Bool.false_ne_true hm
  have hlab : ∀ m, (out m).isSome → lab out m = (pc m).a .left := fun m hm => by
    simp only [lab, out, if_pos (hsome m hm), Option.map_some, Option.getD_some]
  refine ⟨⟨fun _ => 0, pc, out⟩, ?_, ?_, ?_, ?_⟩
  · intro m l' g hm
    obtain ⟨U, rfl⟩ := hsome m (Option.isSome_iff_exists.2 ⟨_, hm⟩)
    have hex : ∃ V, f V = f U := ⟨U, rfl⟩
    simp only [out, if_pos hex, Option.some.injEq, Prod.mk.injEq] at hm
    refine ⟨0, q.1, q.2, by simp [RawChain.single], ?_, hm.2.symm⟩
    change IsPiece planeRegion (halfWalls e q.2) (pc (f U))
    rw [hpc]
    exact hp U
  · intro m m' hm hm' _ hU
    obtain ⟨U, rfl⟩ := hsome m hm
    obtain ⟨V, rfl⟩ := hsome m' hm'
    change (pc (f U)).U = (pc (f V)).U at hU
    rw [hpc, hpc, hpU, hpU] at hU
    rw [Subtype.ext hU]
  · intro i l h' c hr p' hp'
    unfold RawChain.single at hr
    split_ifs at hr with hi
    have hc : c = q.2 := by
      have := (Prod.mk.inj (Option.some.inj hr)).2
      exact (congrArg Prod.snd this).symm
    subst hc
    let U : S := ⟨p'.U, (hx e p'.U).2 ⟨p', hp', rfl⟩⟩
    have hex : ∃ V, f V = f U := ⟨U, rfl⟩
    refine ⟨f U, by simp only [out, if_pos hex, Option.isSome_some], hi.symm, ?_⟩
    change (pc (f U)).U = p'.U
    rw [hpc, hpU]
  · intro m m' hm hm'
    change lab out m < lab out m' ↔ lab (RawChain.single q) 0 < lab (RawChain.single q) 0 ∨
      ((0 : ℕ) = 0 ∧ (pc m).a .left < (pc m').a .left)
    rw [hlab m hm, hlab m' hm']
    simp

/-- **The order of the pieces along the left wall is the order in which the outward curve fills them, at every time.** -/
theorem orderAt (γ : ℝ) (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (t : ℝ) : MoT.Sec21H.OrderAt γ P h ξ t := by
  have hA : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour),
      Coupled γ P h ξ → PieceCharts γ P h ξ := fun Ω _ P h ξ hC =>
    MoT.Pf.S19_N1.root_pieceCharts γ hγ P h ξ hC
  have hO : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour),
      Coupled γ P h ξ → WallOrder γ P h ξ := fun Ω _ P h ξ hC =>
    MoT.Pf.S19_N1o.wallOrder_of γ P h ξ (MoT.Pf.S19_N1q.rootGood γ hγ P h ξ hC)
      (MoT.Pf.S19_N1.sameOrder γ hγ P h ξ hC)
      (MoT.Pf.S19_N1q.fullLength γ hγ P h ξ hC (hA Ω P h ξ hC))
  have hF : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour),
      Coupled γ P h ξ → MoT.Pf.S19_N19_4.FillingFacts γ P h ξ := fun Ω _ P h ξ hC =>
    MoT.Pf.S19_N19_8fill.n19_8_filling γ hγ P h ξ hC
  exact MoT.Pf.S19_N19_3ot.n19_3_order γ hγ P h ξ hC t
    (MoT.Pf.S19_N19_2.fillings γ hγ)
    (fun Ω _ P h ξ hC => MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC)
    (fun Ω _ P h ξ hC => MoT.Pf.S17_N17_3.n17_3_area γ hγ P h ξ hC)
    (fun Ω _ P h ξ hC => MoT.Pf.S17_main.thm17_1 γ hγ P h ξ hC 0)
    (fun Ω _ P h ξ hC z T n => (MoT.Pf.S18_main.lemma18_1 γ hγ P h ξ hC z T n).1)
    (fun Ω _ P h ξ hC => MoT.Pf.S19_N19_4bI.n19_4_walk γ hγ P h ξ hC)
    (fun Ω _ P h ξ hC => n19_8_marks_of_charts γ hγ P h ξ hC (hA Ω P h ξ hC) (halfCuts_of (hA Ω P h ξ hC))
      (hO Ω P h ξ hC) (hF Ω P h ξ hC))
    (fun Ω _ P h ξ hC => n19_8_banks_of_charts γ hγ P h ξ hC (hA Ω P h ξ hC) (halfCuts_of (hA Ω P h ξ hC))
      (hO Ω P h ξ hC))

end MoT.Pf.S21_H2ord
