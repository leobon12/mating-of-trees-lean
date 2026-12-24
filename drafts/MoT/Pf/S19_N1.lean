import MoT.Pf.S19_N1b
import MoT.Anc16Def

/-!
# 19.N19.1: the two root walks cut the cone into two independent chains of weight `2 - k/2`

The two statements `n19_1_law` and `n19_1_pieces` are proved here from named premises: the cut of the
cone along one walk with the other walk in its beads, Theorem 15.4 on chains, the conclusions of
Lemma 18.1 and of (17.2) at the time `0`, and the facts on the charts and lengths of the pieces.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S19

open MoT MoT.Sfc MoT.Anc

/-- The field of the cone with the two root walks: the walk from `0` to `∞` of the colour `left` is
the curve `0`, of the colour `right` the curve `1`. -/
def rootWalls (γ : ℝ) (h : PlaneField) (c : Contour) : Dec ⊤ 2 :=
  (h, ![walk (γ ^ 2) c 0 .left, walk (γ ^ 2) c 0 .right])

/-- The walls of the half `e`: the banks of the past half carry the colours exchanged. -/
def halfWalls (e : Side) (c : Fin 2 → Curve) (s : Side) : Curve := c (sideOf (e.select s.opp s))

/-- `d` lists the pieces of the half `e` of the plane cut along the two walks. -/
def IsHalfCut (γ : ℝ) (q : Dec ⊤ 2) (e : Side) (d : CutData) : Prop :=
  d.Of γ planeRegion (halfWalls e) (RawChain.single q)

/-- The half `e` as an ordered chain of surfaces. -/
def halfChain (γ : ℝ) (e : Side) (q : Dec ⊤ 2) : Chain (Bead γ) :=
  cut γ planeRegion (halfWalls e) (RawChain.single q)

end MoT.S19

namespace MoT.Pf.S19_N1

open MoT MoT.Sfc MoT.Anc MoT.S19

variable {Ω : Type} [MeasurableSpace Ω]

/-! ## The premises -/

/-- The conclusions of Lemma 18.1 at the time `0`. -/
def RootGood (γ : ℝ) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) : Prop :=
  ∀ᵐ x ∂P, ∃ S : Set ℝ, (0 : ℝ) ∈ S ∧ GoodWalks γ (h x) (quantumCurve γ (h x) (ξ x)) S

/-- (17.2): the curve in quantum time. -/
def RootClock (γ : ℝ) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) : Prop :=
  ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
    MeasureTime (planeArea γ (h x)) η ∧ η.proper ∧ Function.Surjective η.η

/-- The cut of the cone along one root walk, with the other walk in its beads: in charts of the beads
the fields are the beads of a wedge of weight `4 - γ²`, the curves are independent of them,
independent `SLE_k(-k/2; -k/2)`, and the two halves are the two sides of these curves. The charts and
the curves of the unused labels may use further randomness `Θ`. -/
def ConeBeads (γ : ℝ) (P : Measure Ω) (q : Ω → Dec ⊤ 2) : Prop :=
  ∃ (Θ : Type) (_ : MeasurableSpace Θ) (Q : Measure Θ) (_ : IsProbabilityMeasure Q)
    (X : Ω × Θ → RawChain HField) (c : Ω × Θ → ℕ → Fin 1 → Curve) (i : Fin 2),
    HasLawOn (P.prod Q) (fun p => plainBeads γ (X p)) (wedge γ (2 - γ ^ 2 / 2 + (2 - γ ^ 2 / 2))) ∧
    HasLawOn (P.prod Q) (fun p => (X p, c p)) (((P.prod Q).map X).prod (Measure.infinitePi fun _ : ℕ =>
      asProb (oneCurve (adjLaw (γ ^ 2) (2 - γ ^ 2 / 2 - 2) (2 - γ ^ 2 / 2 - 2))))) ∧
    ∀ᵐ p ∂P.prod Q,
      (∃ d, IsHalfCut γ (q p.1) .right d ∧ plainBeads γ d.out = sector γ i (attach (X p, c p))) ∧
      ∃ d, IsHalfCut γ (q p.1) .left d ∧ plainBeads γ d.out = sector γ i.rev (attach (X p, c p))

/-- Theorem 15.4 at the weights `2 - k/2`, `2 - k/2`: the law of the two sides, and the kernel form
on a random chain. These are parts of `MoT.Anc.anc_15_4` and `MoT.Anc.anc_15_text_kernel`. -/
structure Thm154 (γ : ℝ) : Prop where
  sides : HasLawOn (cutWedge γ (2 - γ ^ 2 / 2) (2 - γ ^ 2 / 2)) (fun r => (sector γ 0 r, sector γ 1 r))
    ((wedge γ (2 - γ ^ 2 / 2)).prod (wedge γ (2 - γ ^ 2 / 2)))
  kernel : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → RawChain HField) (c : Ω → ℕ → Fin 1 → Curve),
    HasLawOn P (fun ω => plainBeads γ (X ω)) (wedge γ (2 - γ ^ 2 / 2 + (2 - γ ^ 2 / 2))) →
    HasLawOn P (fun ω => (X ω, c ω)) ((P.map X).prod (Measure.infinitePi fun _ : ℕ =>
      asProb (oneCurve (adjLaw (γ ^ 2) (2 - γ ^ 2 / 2 - 2) (2 - γ ^ 2 / 2 - 2))))) →
    HasLawOn P (fun ω => (beads γ (attach (X ω, c ω)), sector γ 0 (attach (X ω, c ω)),
        sector γ 1 (attach (X ω, c ω))))
      ((cutWedge γ (2 - γ ^ 2 / 2) (2 - γ ^ 2 / 2)).map fun r => (beads γ r, sector γ 0 r, sector γ 1 r))

/-- The facts on the pieces of the two halves: each half has the pieces which are its components, and
the lengths on the walls are the lengths on the banks of the pieces. -/
def PieceFacts (γ : ℝ) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) : Prop :=
  ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
    let q := rootWalls γ (h x) η
    ∀ e : Side, ∀ d, IsHalfCut γ q e d →
      (∀ U, IsComp (onSphere (win (halfImage η 0 e))) U ↔ ∃ m, (d.out m).isSome ∧ (d.piece m).U = U) ∧
      (∀ s, shoreLen γ d s = wallLen γ (h x) (halfWalls e q.2 s)) ∧
      ∀ s m, (d.out m).isSome →
        wallLen γ (h x) (halfWalls e q.2 s) (Iic ((d.piece m).a s)) = prefixLen γ d.out s m ∧
        wallLen γ (h x) (halfWalls e q.2 s) (Iic ((d.piece m).b s)) =
          prefixLen γ d.out s m + bankTotal γ (fieldAt d.out m) s

/-! ## Extra randomness -/

/-- A property of the first coordinate which holds almost surely on the product holds almost surely.
No measurability is needed. -/
lemma ae_of_ae_fst {Θ : Type} [MeasurableSpace Θ] {P : Measure Ω} [SFinite P] {Q : Measure Θ}
    [IsProbabilityMeasure Q] {R : Ω → Θ → Prop} (h : ∀ᵐ p ∂P.prod Q, R p.1 p.2) :
    ∃ y, ∀ᵐ x ∂P, R x y := by
  have hs := (Measure.measurePreserving_swap (μ := Q) (ν := P)).quasiMeasurePreserving.ae h
  exact (Measure.ae_ae_of_ae_prod hs).exists

/-- A function which agrees on the product with a measurable one is measurable, with the same law. -/
lemma hasLawOn_of_prod {Θ δ : Type} [MeasurableSpace Θ] [MeasurableSpace δ] {P : Measure Ω} [SFinite P]
    {Q : Measure Θ} [IsProbabilityMeasure Q] {f : Ω → δ} {g : Ω × Θ → δ} {μ : Measure δ}
    (hg : HasLawOn (P.prod Q) g μ) (h : ∀ᵐ p ∂P.prod Q, f p.1 = g p) : HasLawOn P f μ := by
  have h' : ∀ᵐ p ∂P.prod Q, f p.1 = hg.1.mk g p := by
    filter_upwards [h, hg.1.ae_eq_mk] with p h1 h2 using h1.trans h2
  obtain ⟨y, hy⟩ := ae_of_ae_fst (R := fun x y => f x = hg.1.mk g (x, y)) h'
  have hf : AEMeasurable f P :=
    ⟨fun x => hg.1.mk g (x, y), hg.1.measurable_mk.comp measurable_prodMk_right, hy⟩
  refine ⟨hf, ?_⟩
  have h1 : (P.prod Q).map Prod.fst = P := by rw [Measure.map_fst_prod, measure_univ, one_smul]
  have h2 : AEMeasurable f ((P.prod Q).map Prod.fst) := by rwa [h1]
  calc P.map f = ((P.prod Q).map Prod.fst).map f := by rw [h1]
    _ = (P.prod Q).map (f ∘ Prod.fst) := AEMeasurable.map_map_of_aemeasurable h2 measurable_fst.aemeasurable
    _ = (P.prod Q).map g := Measure.map_congr h
    _ = μ := hg.2

/-! ## The two halves -/

/-- The sector of a half is the chain of any list of its pieces. -/
lemma halfChain_eq {γ : ℝ} {h : PlaneField} {c : Contour} {S : Set ℝ} (hG : GoodWalks γ h c S)
    (h0 : (0 : ℝ) ∈ S) {e : Side} {d : CutData} (hd : IsHalfCut γ (rootWalls γ h c) e d) :
    halfChain γ e (rootWalls γ h c) = plainBeads γ d.out := by
  refine cut_eq_of γ (halfWalls e) _ (fun i l h' c' hi => ?_) hd
  have hq : (h', c') = rootWalls γ h c := by
    unfold RawChain.single at hi
    split at hi
    · exact (Prod.mk.inj (Option.some.inj hi)).2.symm
    · cases hi
  have hc : c' = (rootWalls γ h c).2 := congrArg Prod.snd hq
  have hw : halfWalls e c' = fun s => walk (γ ^ 2) c 0 (e.select s.opp s) := by
    subst hc
    funext s
    cases e <;> cases s <;> rfl
  rw [hw]
  exact separated_walks hG h0 (fun s => e.select s.opp s) fun s => by cases e <;> cases s <;> rfl

/-- **19.N19.1, the law**, from the named premises. -/
theorem n19_1_law_of (γ : ℝ) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) (hgood : RootGood γ P h ξ)
    (hbeads : ConeBeads γ P fun x => rootWalls γ (h x) (quantumCurve γ (h x) (ξ x))) (h154 : Thm154 γ) :
    let q := fun x => rootWalls γ (h x) (quantumCurve γ (h x) (ξ x))
    HasLawOn P (fun x => (halfChain γ .left (q x), halfChain γ .right (q x)))
      ((wedge γ (2 - γ ^ 2 / 2)).prod (wedge γ (2 - γ ^ 2 / 2))) := by
  intro q
  have := hC.prob
  obtain ⟨Θ, _, Q, _, X, c, i, h1, h2, h3⟩ := hbeads
  have hk := h154.kernel (P.prod Q) X c h1 h2
  set W := wedge γ (2 - γ ^ 2 / 2) with hW
  set C := cutWedge γ (2 - γ ^ 2 / 2) (2 - γ ^ 2 / 2) with hCdef
  set F := fun r : RawChain (Dec hWin 1) => (beads γ r, sector γ 0 r, sector γ 1 r) with hFdef
  set att := fun p => attach (X p, c p) with hatt
  replace hk : HasLawOn (P.prod Q) (F ∘ att) (C.map F) := hk
  have hF : AEMeasurable F C :=
    (measurable_beads γ _).aemeasurable.prodMk h154.sides.1
  have hpair : HasLawOn (P.prod Q) (Prod.snd ∘ (F ∘ att)) (W.prod W) := by
    refine ⟨measurable_snd.comp_aemeasurable hk.1, ?_⟩
    rw [← AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hk.1, hk.2,
      AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hF]
    exact h154.sides.2
  have hsides : HasLawOn (P.prod Q) (fun p => (sector γ i.rev (att p), sector γ i (att p))) (W.prod W) := by
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · change HasLawOn (P.prod Q) (Prod.swap ∘ (Prod.snd ∘ (F ∘ att))) (W.prod W)
      refine ⟨measurable_swap.comp_aemeasurable hpair.1, ?_⟩
      have hprob : IsProbabilityMeasure W := by rw [hW]; infer_instance
      rw [← AEMeasurable.map_map_of_aemeasurable measurable_swap.aemeasurable hpair.1, hpair.2,
        Measure.prod_swap]
    · exact hpair
  refine hasLawOn_of_prod hsides ?_
  filter_upwards [h3, (Measure.quasiMeasurePreserving_fst (ν := Q)).ae hgood] with p hp hg
  obtain ⟨S, h0, hG⟩ := hg
  obtain ⟨⟨dr, hdr, er⟩, dl, hdl, el⟩ := hp
  exact Prod.ext ((halfChain_eq hG h0 hdl).trans el) ((halfChain_eq hG h0 hdr).trans er)

/-- **19.N19.1, the pieces**, from the named premises. -/
theorem n19_1_pieces_of (γ : ℝ) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) (hgood : RootGood γ P h ξ) (hclock : RootClock γ P h ξ)
    (hbeads : ConeBeads γ P fun x => rootWalls γ (h x) (quantumCurve γ (h x) (ξ x)))
    (hfacts : PieceFacts γ P h ξ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      let q := rootWalls γ (h x) η
      (∀ U, IsComp (planeRegion \ ((q.2 0).trace ∪ (q.2 1).trace)) U →
        ∃! e : Side, IsComp (onSphere (win (halfImage η 0 e))) U) ∧
      ∀ e : Side, (∃ d, IsHalfCut γ q e d) ∧ ∀ d, IsHalfCut γ q e d →
        (∀ U, IsComp (onSphere (win (halfImage η 0 e))) U ↔ ∃ m, (d.out m).isSome ∧ (d.piece m).U = U) ∧
        (∀ s, shoreLen γ d s = wallLen γ (h x) (halfWalls e q.2 s)) ∧
        ∀ s m, (d.out m).isSome →
          wallLen γ (h x) (halfWalls e q.2 s) (Iic ((d.piece m).a s)) = prefixLen γ d.out s m ∧
          wallLen γ (h x) (halfWalls e q.2 s) (Iic ((d.piece m).b s)) =
            prefixLen γ d.out s m + bankTotal γ (fieldAt d.out m) s := by
  have := hC.prob
  obtain ⟨Θ, _, Q, _, X, c, i, -, -, h3⟩ := hbeads
  have hex : ∀ᵐ x ∂P, ∀ e : Side,
      ∃ d, IsHalfCut γ (rootWalls γ (h x) (quantumCurve γ (h x) (ξ x))) e d := by
    obtain ⟨_, hy⟩ := ae_of_ae_fst (P := P) (Q := Q) (R := fun x _ => ∀ e : Side,
        ∃ d, IsHalfCut γ (rootWalls γ (h x) (quantumCurve γ (h x) (ξ x))) e d) <| by
      filter_upwards [h3] with p hp e
      obtain ⟨⟨dr, hdr, -⟩, dl, hdl, -⟩ := hp
      cases e
      exacts [⟨dl, hdl⟩, ⟨dr, hdr⟩]
    exact hy
  filter_upwards [hgood, hclock, hex, hfacts] with x hg hcl hx hf
  intro η q
  obtain ⟨S, h0, hG⟩ := hg
  obtain ⟨hm, hp, hs⟩ := hcl
  refine ⟨fun U hU => ?_, fun e => ⟨hx e, hf e⟩⟩
  have hdiff : planeRegion \ ((q.2 0).trace ∪ (q.2 1).trace) = pt '' (MoT.Sfc.cut η 0)ᶜ := diff_walks hG h0
  rw [hdiff] at hU
  exact existsUnique_half hm hp hs hU

end MoT.Pf.S19_N1
