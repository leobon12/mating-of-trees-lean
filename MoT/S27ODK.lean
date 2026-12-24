import MoT.S27ODJ
import MoT.S27OB
import MoT.S27OCK
import MoT.S27ODKDef

/-!
# 27.O2b in the corrected form: the forested wedge is a Borel function of its surface (40a-order.tex 227-272)

Almost every record of the text is well-formed, and the
theorem says so. The statement of `Sk27`, which asks the same for ALL records, is false (`S27OD.n27_O2b_false`).

Proof: the typical records are a Borel set (`Mark`), which the surface determines among well-formed records (`transfer`). On it the function keeps the
background and reads each forest by 27.O1b (`S27OB.n27_O1b`); off it the function is constant.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S27OD

open MoT.For MoT.Lev MoT.S27F6 MoT.S29N3B MoT.S27OC
open MoT.S27OB (fo)

variable {γ : ℝ} {s : Side}

/-- **27.O2b, corrected** (40a-order 227-272), for one or both banks forested. -/
theorem n27_O2b (hγ : γ ∈ Ioo (√2) 2) {W : ℝ} (hW : 0 < W) :
    (∀ s, ∃ f : Rec γ → Chain (Bead γ) × Forest γ s, Measurable f ∧ (∀ R R', Wf R → Wf R' → SameRec γ R R' → f R = f R') ∧
      ∀ᵐ q ∂(wedge γ W).prod (forestLaw γ s), Wf (q.1, only s q.2) ∧ f (q.1, only s q.2) = q) ∧
    ∃ f : Rec γ → Chain (Bead γ) × Forest γ .left × Forest γ .right, Measurable f ∧ (∀ R R', Wf R → Wf R' → SameRec γ R R' → f R = f R') ∧
      ∀ᵐ q ∂(wedge γ W).prod ((forestLaw γ .left).prod (forestLaw γ .right)),
        Wf (q.1, both fun | .left => q.2.1 | .right => q.2.2) ∧ f (q.1, both fun | .left => q.2.1 | .right => q.2.2) = q := by
  have hγ' : γ ∈ Ioo (0 : ℝ) 2 := ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩
  choose g hg hg1 hg2 using fun s => S27OB.n27_O1b hγ s
  obtain ⟨Φ, hΦ, hΦ'⟩ := exists_section hγ' hW
  -- the good chains, up to a null set a Borel set
  have hgood : ∀ᵐ x ∂wedge γ W, plainBeads γ (Φ x) = x ∧ Good γ (Φ x) := by
    have h1 := Measure.ae_ae_of_ae_prod (ae_rooted hγ hW .left)
    filter_upwards [h1, hΦ'] with x a b
    obtain ⟨G, r, c, d, -⟩ := a.exists
    exact ⟨b, d.same (c.trans b.symm)⟩
  obtain ⟨A, hA1, hA, hA2⟩ : ∃ A ⊆ {x | plainBeads γ (Φ x) = x ∧ Good γ (Φ x)}, MeasurableSet A ∧ ∀ᵐ x ∂wedge γ W, x ∈ A :=
    ⟨(toMeasurable (wedge γ W) {x | plainBeads γ (Φ x) = x ∧ Good γ (Φ x)}ᶜ)ᶜ, compl_subset_comm.1 (subset_toMeasurable _ _),
      (measurableSet_toMeasurable _ _).compl, by
        refine measure_eq_zero_iff_ae_notMem.1 ?_
        rw [measure_toMeasurable]; exact hgood⟩
  have hM : MeasurableSet (Mark A Φ) := measurable_mark hA hΦ
  have hiff : ∀ {R : Rec γ}, Wf R → (R ∈ Mark A Φ ↔ R.1 ∈ A ∧ Typ R) := fun W => mark_iff hA1 W
  -- the surface determines the set, the sides and what is read
  have key : ∀ {R R' : Rec γ}, Wf R → Wf R' → SameRec γ R R' → R ∈ Mark A Φ →
      R' ∈ Mark A Φ ∧ R.1 = R'.1 ∧ (∀ s, (R.2 s).isSome ↔ (R'.2 s).isSome) ∧ ∀ s, (R.2 s).isSome → g s (bareRec s R) = g s (bareRec s R') := by
    intro R R' h h' hs hR
    obtain ⟨a, b⟩ := (hiff h).1 hR
    obtain ⟨c1, c2, c3, c4⟩ := transfer hs h h' b
    refine ⟨(hiff h').2 ⟨c2 ▸ a, c1⟩, c2, c3, fun s hs1 => ?_⟩
    obtain ⟨G, hG⟩ := Option.isSome_iff_exists.1 hs1
    obtain ⟨G', hG'⟩ := Option.isSome_iff_exists.1 ((c3 s).1 hs1)
    unfold bareRec
    rw [fo_some hG, fo_some hG']
    exact hg1 s _ _ (wf_only (h.forest s G hG) (.inl rfl)).labels (wf_only (h'.forest s G' hG') (.inl rfl)).labels (c4 s G G' hG hG')
  have symm : ∀ {R R' : Rec γ}, SameRec γ R R' → SameRec γ R' R := fun ⟨r, r', a, b, c⟩ => ⟨r', r, b, a, c.symm⟩
  -- a function which is read on a Borel set of shapes
  have glue : ∀ {Y : Type} [MeasurableSpace Y] [Inhabited Y] (S : Set (Rec γ)) (f : Rec γ → Y), MeasurableSet S → Measurable f →
      (∀ R R', (∀ s, (R.2 s).isSome ↔ (R'.2 s).isSome) → R ∈ S → R' ∈ S) →
      (∀ R R', R ∈ S → R.1 = R'.1 → (∀ s, (R.2 s).isSome → g s (bareRec s R) = g s (bareRec s R')) → f R = f R') →
      ∃ F : Rec γ → Y, Measurable F ∧ (∀ R R', Wf R → Wf R' → SameRec γ R R' → F R = F R') ∧ ∀ R, R ∈ Mark A Φ → R ∈ S → F R = f R := by
    intro Y _ _ S f hS hf h1 h2
    refine ⟨fun R => if R ∈ Mark A Φ ∩ S then f R else default, Measurable.ite (hM.inter hS) hf measurable_const, fun R R' h h' hs => ?_,
      fun R a b => ite_eq_left ⟨a, b⟩⟩
    by_cases hR : R ∈ Mark A Φ ∩ S
    · obtain ⟨a, b, c, d⟩ := key h h' hs hR.1
      show ite _ _ _ = ite _ _ _
      rw [ite_eq_left hR, ite_eq_left ⟨a, h1 R R' c hR.2⟩]
      exact h2 R R' hR.2 b d
    · have hR' : R' ∉ Mark A Φ ∩ S := fun hR' => hR (by
        obtain ⟨a, -, c, -⟩ := key h' h (symm hs) hR'.1
        exact ⟨a, h1 R' R c hR'.2⟩)
      show ite _ _ _ = ite _ _ _
      rw [ite_eq_right hR, ite_eq_right hR']
  constructor
  · intro s
    obtain ⟨F, a1, a2, a3⟩ := glue {R | (R.2 s).isSome} (fun R => (R.1, g s (bareRec s R))) (measurable_here s)
      (measurable_fst.prodMk ((hg s).comp (measurable_bareRec s))) (fun R R' h => (h s).1) (fun R R' h1 h2 h3 => Prod.ext h2 (h3 s h1))
    refine ⟨F, a1, a2, ?_⟩
    filter_upwards [ae_rooted hγ hW s, Measure.quasiMeasurePreserving_fst.ae hA2, Measure.quasiMeasurePreserving_snd.ae (hg2 s)] with q ⟨r, b1, b2, b3⟩ c d
    have hw : Wf (q.1, only s q.2) := wf_only ⟨b3.reg, b3.dense⟩ (.inr ⟨r, b1, b2⟩)
    have h1 : (q.1, only s q.2) ∈ Mark A Φ := (hiff hw).2 ⟨c, r, b1, b2, of_only (p := fun t G => ∀ v ∈ jumps G.path, ∃ i, Inside γ r t.opp i (lineCoord G.path v)) b3.root⟩
    refine ⟨hw, (a3 _ h1 (by show (only s q.2 s).isSome; rw [only_self]; rfl)).trans (Prod.ext rfl ?_)⟩
    show g s (default, only s (fo (only s q.2) s)) = q.2
    rw [fo_some (only_self s q.2)]; exact d.2
  · obtain ⟨F, a1, a2, a3⟩ := glue ({R | (R.2 .left).isSome} ∩ {R | (R.2 .right).isSome})
      (fun R => (R.1, g .left (bareRec .left R), g .right (bareRec .right R))) ((measurable_here _).inter (measurable_here _))
      (measurable_fst.prodMk (((hg _).comp (measurable_bareRec _)).prodMk ((hg _).comp (measurable_bareRec _))))
      (fun R R' h h1 => ⟨(h _).1 h1.1, (h _).1 h1.2⟩) (fun R R' h1 h2 h3 => Prod.ext h2 (Prod.ext (h3 _ h1.1) (h3 _ h1.2)))
    refine ⟨F, a1, a2, ?_⟩
    have m1 : MeasurePreserving (Prod.map id Prod.fst : Chain (Bead γ) × Forest γ .left × Forest γ .right → Chain (Bead γ) × Forest γ .left)
        ((wedge γ W).prod ((forestLaw γ .left).prod (forestLaw γ .right))) ((wedge γ W).prod (forestLaw γ .left)) :=
      (MeasurePreserving.id _).prod measurePreserving_fst
    have m2 : MeasurePreserving (Prod.map id Prod.snd : Chain (Bead γ) × Forest γ .left × Forest γ .right → Chain (Bead γ) × Forest γ .right)
        ((wedge γ W).prod ((forestLaw γ .left).prod (forestLaw γ .right))) ((wedge γ W).prod (forestLaw γ .right)) :=
      (MeasurePreserving.id _).prod measurePreserving_snd
    filter_upwards [m1.quasiMeasurePreserving.ae (ae_rooted hγ hW .left), m2.quasiMeasurePreserving.ae (ae_rooted hγ hW .right),
      Measure.quasiMeasurePreserving_fst.ae hA2, m1.quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd.ae (hg2 .left)),
      m2.quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd.ae (hg2 .right))] with q ⟨r, b1, b2, b3⟩ ⟨r', b1', b2', b3'⟩ c d d'
    obtain ⟨x, G, K⟩ := q
    have b4 : Rooted γ r .right K := b3'.same b2' (b1'.trans b1.symm)
    have hw : Wf (x, both fun | .left => G | .right => K) := ⟨fun s T hT => by
      cases s
      · obtain rfl := Option.some.inj hT; exact ⟨b3.reg, b3.dense⟩
      · obtain rfl := Option.some.inj hT; exact ⟨b4.reg, b4.dense⟩, .inr ⟨r, b1, b2⟩⟩
    have h1 : (x, both fun | .left => G | .right => K) ∈ Mark A Φ := (hiff hw).2 ⟨c, r, b1, b2, fun s T hT => by
      cases s
      · obtain rfl := Option.some.inj hT; exact b3.root
      · obtain rfl := Option.some.inj hT; exact b4.root⟩
    exact ⟨hw, (a3 _ h1 ⟨rfl, rfl⟩).trans (Prod.ext rfl (Prod.ext d.2 d'.2))⟩

/-- **27.O1b for the same class of records**: `S27OB.n27_O1b`, with `Wf` instead of `S27OB.WF`. So one repair of `SameRec` serves the line and the wedge. -/
theorem n27_O1b (hγ : γ ∈ Ioo (√2) 2) (s : Side) :
    ∃ f : Rec γ → Forest γ s, Measurable f ∧ (∀ R R', Wf R → Wf R' → SameRec γ R R' → f R = f R') ∧
      ∀ᵐ F ∂forestLaw γ s, Wf (default, only s F) ∧ f (default, only s F) = F := by
  obtain ⟨f, h1, h2, h3⟩ := S27OB.n27_O1b hγ s
  refine ⟨f, h1, fun R R' h h' => h2 R R' h.labels h'.labels, ?_⟩
  filter_upwards [h3, ae_reg (s := s) hγ, ae_good (s := s) hγ] with F a b c
  exact ⟨wf_only ⟨b, fun u w h => S29N1.exists_jump c.2 h⟩ (.inl rfl), a.2⟩

end MoT.S27OD
