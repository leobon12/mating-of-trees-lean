import MoT.Pf.S19_N19_8g
import MoT.Pf.S19_N19_8fill
import MoT.Pf.S19_N1f
import MoT.Pf.S19_N1w
import MoT.Pf.S19_N1q
import MoT.Pf.S19_N1z
import MoT.Pf.S19_N19_3o
import MoT.Pf.S17_N17_6
import MoT.Pf.S18_N4
import MoT.Pf.S18_main

/-!
# Section 19 at time `0`: the joins

The named premises of the pieces of Section 19 are obtained from the proofs of 17.N17.3, 17.N17.6, 18.1, 18.N18.4,
18.N18.8, 19.N19.2 and of the clauses of 19.N19.1, 19.N19.3 and 19.N19.8.

* `halfCuts`: each half has a list of its pieces. The list is built directly: the blocks are countably many, and a piece
  is labelled with the time at which the left wall reaches it.
* `rootGood`, `rootClock`, `pieceCharts`, `wallShores`, `wallOrder`: 19.N19.1 without premises; `pieces`: the
  statement of `n19_1_pieces`.
* `blocks`: the statement of `n19_3_blocks`.
* `filling`: `FillingFacts`; `banks`, `marks`: the statements of `n19_8_banks`, `n19_8_marks`.
* `walk_arc_of`, `order`: the statements of `n19_4_walk` and the order of the blocks at time `0`, with `WalkArc` as the
  only premise.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S19_At0

open MoT MoT.Sfc MoT.Anc MoT.Pf.S19_N1
open MoT.S19 (BlockChart rootWalls halfWalls IsHalfCut)

/-! ## The list of the pieces -/

/-- If the components of the interior of a half are the sets of the pieces of its walls, then the half has a list of its
pieces. -/
lemma exists_cut {γ : ℝ} (q : Dec ⊤ 2) (c : Contour) (e : Side)
    (hA : ∀ U, IsComp (onSphere (win (halfImage c 0 e))) U ↔
      ∃ p, IsPiece planeRegion (halfWalls e q.2) p ∧ p.U = U) : ∃ d, IsHalfCut γ q e d := by
  set 𝒰 : Set Region := {U | IsComp (onSphere (win (halfImage c 0 e))) U} with h𝒰
  have hopen : ∀ U ∈ 𝒰, IsOpen (U : Set Sph) := fun U hU =>
    MoT.Pf.S19_N19_8.isOpen_of_isComp isOpen_interior hU
  have hne : ∀ U ∈ 𝒰, (pt ⁻¹' (U : Set Sph)).Nonempty := by
    intro U hU
    obtain ⟨w, hw, hUw⟩ := hU
    have hw' := hw
    obtain ⟨v, -, rfl⟩ := hw'
    exact ⟨v, hUw ▸ mem_connectedComponentIn hw⟩
  have hdisj : 𝒰.PairwiseDisjoint fun U : Region => pt ⁻¹' (U : Set Sph) := by
    intro U hU V hV hUV
    refine Set.disjoint_left.2 fun z hzU hzV => hUV ?_
    obtain ⟨w, -, hUw⟩ := hU
    obtain ⟨w', -, hVw⟩ := hV
    rw [hUw] at hzU ⊢
    rw [hVw] at hzV ⊢
    exact (connectedComponentIn_eq hzU).trans (connectedComponentIn_eq hzV).symm
  have hcount : 𝒰.Countable :=
    hdisj.countable_of_isOpen (fun U hU => (hopen U hU).preimage OnePoint.continuous_coe) hne
  obtain ⟨code, hcode⟩ := countable_iff_exists_injOn.1 hcount
  have hpc : ∀ U ∈ 𝒰, ∃ p, IsPiece planeRegion (halfWalls e q.2) p ∧ p.U = U := fun U hU => (hA U).1 hU
  choose! pc hpc1 hpc2 using hpc
  set piece : ℕ → Piece := fun m => if H : ∃ U ∈ 𝒰, code U = m then pc H.choose else default with hpiece
  set out : RawChain HField := fun m => if ∃ U ∈ 𝒰, code U = m then
      some ((piece m).a .left, chg γ hWin (localCoord (piece m).F) q.1) else none with hout
  have hsome : ∀ m, (out m).isSome ↔ ∃ U ∈ 𝒰, code U = m := by
    intro m
    by_cases H : ∃ U ∈ 𝒰, code U = m
    · simp [hout, H]
    · simp [hout, H]
  have hat : ∀ m, (out m).isSome → IsPiece planeRegion (halfWalls e q.2) (piece m) ∧ (piece m).U ∈ 𝒰 ∧
      code (piece m).U = m := by
    intro m hm
    have H := (hsome m).1 hm
    have h1 : piece m = pc H.choose := by simp only [hpiece, dif_pos H]
    obtain ⟨h2, h3⟩ := H.choose_spec
    rw [h1, hpc2 _ h2]
    exact ⟨hpc1 _ h2, h2, h3⟩
  have hlab : ∀ m, (out m).isSome → lab out m = (piece m).a .left := by
    intro m hm
    have H := (hsome m).1 hm
    simp only [lab, hout, if_pos H, Option.map_some, Option.getD_some]
  refine ⟨⟨fun _ => 0, piece, out⟩, ?_, ?_, ?_, ?_⟩
  · intro m l' g hm
    have hs : (out m).isSome := Option.isSome_of_eq_some hm
    have H := (hsome m).1 hs
    have h1 : out m = some ((piece m).a .left, chg γ hWin (localCoord (piece m).F) q.1) := by
      simp only [hout, if_pos H]
    have h2 := Option.some.inj (h1.symm.trans hm)
    exact ⟨0, q.1, q.2, rfl, (hat m hs).1, (congrArg Prod.snd h2).symm⟩
  · intro m m' hm hm' _ hU
    rw [← (hat m hm).2.2, ← (hat m' hm').2.2]
    exact congrArg code hU
  · intro i l h c hr p hp
    have hi : i = 0 := by
      by_contra hi
      simp [RawChain.single, hi] at hr
    subst hi
    have hq : q.2 = c := by
      simp only [RawChain.single] at hr
      exact congrArg (fun z => z.2.2) (Option.some.inj hr)
    have hpU : p.U ∈ 𝒰 := (hA p.U).2 ⟨p, hq ▸ hp, rfl⟩
    have H : ∃ U ∈ 𝒰, code U = code p.U := ⟨_, hpU, rfl⟩
    refine ⟨code p.U, (hsome _).2 H, rfl, ?_⟩
    have h1 : piece (code p.U) = pc H.choose := by simp only [hpiece, dif_pos H]
    show (piece (code p.U)).U = p.U
    rw [h1, hpc2 _ H.choose_spec.1]
    exact hcode H.choose_spec.1 hpU H.choose_spec.2
  · intro m m' hm hm'
    show lab out m < lab out m' ↔ _ ∨ _ ∧ (piece m).a .left < (piece m').a .left
    rw [hlab m hm, hlab m' hm']
    simp [lab]

/-! ## 19.N19.1 -/

variable {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
  (ξ : Ω → Contour) (hC : Coupled γ P h ξ)

include hγ hC

lemma rootGood : RootGood γ P h ξ := by
  filter_upwards [(MoT.Pf.S18_main.lemma18_1 γ hγ P h ξ hC (fun _ => 0) (fun _ => 0) 0).1] with x hx
  obtain ⟨s, hs⟩ := hx.exists
  exact ⟨_, Or.inl (Or.inr ⟨0, rfl⟩), hs⟩

lemma rootClock : RootClock γ P h ξ := by
  filter_upwards [MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC] with x hx
  exact ⟨hx.1, hx.2.1, hx.2.2.1⟩

/-- (17.2): the given curve is an increasing change of time of the curve in quantum time. -/
lemma clock_change : ∀ᵐ x ∂P, ∃ τ : ℝ ≃o ℝ, τ 0 = 0 ∧ ξ x = retime (quantumCurve γ (h x) (ξ x)) τ := by
  filter_upwards [MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC] with x hx
  obtain ⟨-, -, -, -, -, τ, -, h0, he⟩ := hx
  exact ⟨τ, h0, he⟩

/-- **19.N19.1**: the components of the two halves are the pieces of their walls. -/
theorem pieceCharts : PieceCharts γ P h ξ :=
  pieceCharts_of γ hγ P h ξ hC (rootGood γ hγ P h ξ hC) (rootClock γ hγ P h ξ hC) (clock_change γ hγ P h ξ hC)

/-- **19.N19.1**: the banks of the pieces carry the lengths of the walls. -/
theorem wallShores : WallShores γ P h ξ := by
  refine wallShores_of γ P h ξ (rootGood γ hγ P h ξ hC) ?_
  filter_upwards [MoT.Pf.S18_N4.n18_4_edge γ hγ P h ξ hC (fun _ => 0) (fun _ => 0)] with x hx
  intro i j F J u hs
  exact hx.1 0 (Or.inr ⟨0, rfl⟩) i j F J u hs

/-- **19.N19.1**: each half has a list of its pieces. -/
theorem halfCuts : MoT.Pf.S19_N19_8.HalfCuts γ P h ξ := by
  filter_upwards [pieceCharts γ hγ P h ξ hC] with x hx e
  exact exists_cut _ (quantumCurve γ (h x) (ξ x)) e (hx e)

/-- **19.N19.1**: the pieces of each half come in the same order on the two walls, and they fill the walls up to
length `0`. -/
theorem wallOrder : WallOrder γ P h ξ := by
  have hsame : MoT.Pf.S19_N1o.SameOrder γ P h ξ := by
    filter_upwards [n19_1_order γ hγ P h ξ hC, pieceCharts γ hγ P h ξ hC] with x hx hpc
    intro η q e d hd m m' hm hm' hlt
    have hpiece : ∀ k, (d.out k).isSome → d.idx k = 0 ∧ IsPiece planeRegion (halfWalls e q.2) (d.piece k) := by
      intro k hk
      obtain ⟨⟨l, g⟩, hg⟩ := Option.isSome_iff_exists.1 hk
      obtain ⟨l', h', c', hr, hp, -⟩ := hd.1 k l g hg
      unfold RawChain.single at hr
      split_ifs at hr with h1
      have hq : (h', c') = q := (Prod.mk.inj (Option.some.inj hr)).2.symm
      have hc' : c' = q.2 := congrArg Prod.snd hq
      subst hc'
      exact ⟨h1, hp⟩
    obtain ⟨h0, hp⟩ := hpiece m hm
    obtain ⟨h0', hp'⟩ := hpiece m' hm'
    refine hx e _ _ hp hp' ((hpc e _).2 ⟨_, hp, rfl⟩) ((hpc e _).2 ⟨_, hp', rfl⟩) (fun hU => ?_) hlt
    have hmm : m = m' := hd.2.1 m m' hm hm' (h0.trans h0'.symm) hU
    subst hmm
    exact lt_irrefl _ hlt
  exact MoT.Pf.S19_N1o.wallOrder_of γ P h ξ (rootGood γ hγ P h ξ hC) hsame
    (MoT.Pf.S19_N1q.fullLength γ hγ P h ξ hC (pieceCharts γ hγ P h ξ hC))

/-- **19.N19.1, the pieces** (the statement of `n19_1_pieces`). -/
theorem pieces :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      let q := rootWalls γ (h x) η
      (∀ U, IsComp (planeRegion \ ((q.2 0).trace ∪ (q.2 1).trace)) U →
        ∃! e : Side, IsComp (onSphere (win (halfImage η 0 e))) U) ∧
      ∀ e : Side, (∃ d, IsHalfCut γ q e d) ∧ ∀ d, IsHalfCut γ q e d →
        (∀ U, IsComp (onSphere (win (halfImage η 0 e))) U ↔ ∃ m, (d.out m).isSome ∧ (d.piece m).U = U) ∧
        (∀ s, shoreLen γ d s = wallLen γ (h x) (halfWalls e q.2 s)) ∧
        ∀ s m, (d.out m).isSome →
          wallLen γ (h x) (halfWalls e q.2 s) (Iic ((d.piece m).a s)) = MoT.Anc.prefixLen γ d.out s m ∧
          wallLen γ (h x) (halfWalls e q.2 s) (Iic ((d.piece m).b s)) =
            MoT.Anc.prefixLen γ d.out s m + bankTotal γ (fieldAt d.out m) s := by
  have hfacts := pieceFacts_of γ P h ξ (rootGood γ hγ P h ξ hC) (pieceCharts γ hγ P h ξ hC)
    (wallShores γ hγ P h ξ hC) (wallOrder γ hγ P h ξ hC)
  filter_upwards [rootGood γ hγ P h ξ hC, rootClock γ hγ P h ξ hC, halfCuts γ hγ P h ξ hC, hfacts]
    with x hg hcl hx hf
  intro η q
  obtain ⟨S, h0, hG⟩ := hg
  obtain ⟨hm, hp, hs⟩ := hcl
  refine ⟨fun U hU => ?_, fun e => ⟨hx e, hf e⟩⟩
  have hdiff : planeRegion \ ((q.2 0).trace ∪ (q.2 1).trace) = pt '' (MoT.Sfc.cut η 0)ᶜ := diff_walks hG h0
  rw [hdiff] at hU
  exact existsUnique_half hm hp hs hU

/-! ## 19.N19.3 and 19.N19.8 -/

/-- **19.N19.3, the blocks** (the statement of `n19_3_blocks`). -/
theorem blocks (t : ℝ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ e : Side, let A := outward η t e; let W := onSphere (win (halfImage η t e))
        let J := fun U : Set Sph => {s : ℝ | 0 < s ∧ pt (η.η (t + e.sign * s)) ∈ U}
        (∀ U, IsComp W U → A.singleBlock U ∧
            (∀ s₁ ∈ J U, ∀ s₂ ∈ J U, ∀ s ∈ Icc s₁ s₂, pt (η.η (t + e.sign * s)) ∈ closure U) ∧
            volume (J U) = planeArea γ (h x) (pt ⁻¹' U)) ∧
          (∀ U U', IsComp W U → IsComp W U' → U ≠ U' →
            Disjoint (Ioo (A.firstIn U) (A.lastIn U)) (Ioo (A.firstIn U') (A.lastIn U'))) ∧
          (∀ U U', IsComp W U → IsComp W U' → A.firstIn U < A.firstIn U' → ∀ s ∈ J U, ∀ s' ∈ J U', s < s') ∧
          volume {s : ℝ | 0 < s ∧ ∀ U, IsComp W U → pt (η.η (t + e.sign * s)) ∉ U} = 0 :=
  MoT.Pf.S19_N19_3.n19_3_blocks γ hγ P h ξ hC t (MoT.Pf.S19_N19_2.fillings γ hγ)
    (MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC) (MoT.Pf.S17_N17_3.n17_3_area γ hγ P h ξ hC)
    (MoT.Pf.S17_N17_6.n17_6 γ hγ P h ξ hC t)

lemma blockStays : ∀ᵐ x ∂P, MoT.Pf.S19_N19_8.BlockStays (quantumCurve γ (h x) (ξ x)) := by
  filter_upwards [blocks γ hγ P h ξ hC 0] with x hx
  intro e U hU s₁ s₂ s h1 h1U h2 h2U hs
  have h3 := ((hx e).1 U hU).2.1 s₁ ⟨h1, by rwa [zero_add]⟩ s₂ ⟨h2, by rwa [zero_add]⟩ s hs
  rwa [zero_add] at h3

lemma staysInBlocks : MoT.Pf.S19_N19_4.StaysInBlocks γ P h ξ := by
  filter_upwards [blockStays γ hγ P h ξ hC] with x hx
  intro η e U hU s₁ s₂ s h1 h1U h2U hs
  exact hx e U hU s₁ s₂ s h1 h1U (h1.trans_le (hs.1.trans hs.2)) h2U hs

/-- **19.N19.8 (F)**. -/
theorem filling : MoT.Pf.S19_N19_4.FillingFacts γ P h ξ :=
  MoT.Pf.S19_N19_8fill.n19_8_filling γ hγ P h ξ hC

/-- **19.N19.8 (N)**. -/
theorem banks : MoT.Pf.S19_N19_4.BankPoints γ P h ξ :=
  MoT.Pf.S19_N19_8.n19_8_banks_of γ hγ P h ξ hC
    (MoT.Pf.S19_N19_8.pieces_of_charts (pieceCharts γ hγ P h ξ hC))
    (MoT.Pf.S19_N19_8.pieces_apart γ hγ P h ξ hC (halfCuts γ hγ P h ξ hC) (wallOrder γ hγ P h ξ hC))

/-- **19.N19.8 (E)**. -/
theorem marks : MoT.Pf.S19_N19_4.MarkedCharts γ P h ξ :=
  MoT.Pf.S19_N19_8.n19_8_marks_of γ hγ P h ξ hC
    (MoT.Pf.S19_N19_8.pieces_of_charts (pieceCharts γ hγ P h ξ hC))
    (MoT.Pf.S19_N19_8.pieces_apart γ hγ P h ξ hC (halfCuts γ hγ P h ξ hC) (wallOrder γ hγ P h ξ hC))
    (blockStays γ hγ P h ξ hC) (filling γ hγ P h ξ hC)

/-! ## 19.N19.4 and the order of the blocks -/

/-- **19.N19.4, first half** (the statement of `n19_4_walk`), with `WalkArc` as the only premise. -/
theorem walk_arc_of (hArc : MoT.Pf.S19_N19_4.WalkArc γ P h ξ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ (e : Side) (V : Region) (f : SphereMap) (b : Curve), IsComp (onSphere (win (halfImage η 0 e))) V →
        BlockChart (outward η 0 e) V f b → ∀ i : Side,
        let d := MoT.S19.chartSide e i
        let B₀ := walk (γ ^ 2) η 0 i
        ∃ τ : ℝ → ℝ, StrictMonoOn τ (Ici 0) ∧
          (∀ r, 0 ≤ r → τ r ∈ unitInterval ∧ B₀.run (τ r) = f (realPt (d.sign * r))) ∧
          ∀ᵐ s : ℝ, 0 < s → pt (η.η (e.sign * s)) ∈ V →
            ∀ u ∈ unitInterval, ∀ z ∈ half, b.run u = z → f z = pt (η.η (e.sign * s)) →
              let B := walk (γ ^ 2) η (e.sign * s) i
              let m := B.merger B₀
              let X := MoT.S19.axisEnd b u d
              BddAbove (MoT.S19.axisSet b u d) ∧ 0 < X ∧ IsLeast (B.tailPairs B₀) m ∧ m.2 = τ X ∧
                ∃ α : Curve, α.start = z ∧ α.finish = realPt (d.sign * X) ∧
                  α.trace ⊆ b.run '' Icc 0 u ∩ b.run '' Icc u 1 ∧ α.map f = B.part 0 m.1 :=
  MoT.Pf.S19_N19_4.n19_4_walk γ hγ P h ξ hC (staysInBlocks γ hγ P h ξ hC)
    (MoT.Pf.S19_N19_8.pieces_of_charts (pieceCharts γ hγ P h ξ hC)) (marks γ hγ P h ξ hC)
    (banks γ hγ P h ξ hC) (filling γ hγ P h ξ hC) hArc

/-- **19.N19.3, the order of the blocks at time `0`**, with `WalkArc` as the only premise. -/
theorem order (hArc : MoT.Pf.S19_N19_4.WalkArc γ P h ξ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ (e : Side) (p p' : Piece),
        IsPiece planeRegion (fun s => walk (γ ^ 2) η 0 (e.select s.opp s)) p →
        IsPiece planeRegion (fun s => walk (γ ^ 2) η 0 (e.select s.opp s)) p' →
        IsComp (onSphere (win (halfImage η 0 e))) p.U → IsComp (onSphere (win (halfImage η 0 e))) p'.U →
        p.U ≠ p'.U →
        (p.a .left < p'.a .left ↔ (outward η 0 e).firstIn p.U < (outward η 0 e).firstIn p'.U) :=
  MoT.Pf.S19_N19_3o.n19_3_order_zero γ hγ P h ξ hC (MoT.Pf.S19_N19_2.fillings γ hγ)
    (MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC) (MoT.Pf.S17_N17_3.n17_3_area γ hγ P h ξ hC)
    (MoT.Pf.S17_N17_6.n17_6 γ hγ P h ξ hC 0)
    (fun z T n => (MoT.Pf.S18_main.lemma18_1 γ hγ P h ξ hC z T n).1) (walk_arc_of γ hγ P h ξ hC hArc)
    (marks γ hγ P h ξ hC) (banks γ hγ P h ξ hC)

end MoT.Pf.S19_At0
