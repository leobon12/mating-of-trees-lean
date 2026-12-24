import IGBlueprint.S49Fill
import IGBlueprint.S60Lap
import IGBlueprint.Pockets
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N9_8
import IGBlueprint.Lib.N15_1Simple
import MoT.SfcTree
import MoT.Pf.S25_Fl1

/-! # 25.comp: the components of a bead, their filling intervals, roots, sides and orientation

Map row 25.comp; text 25.1 (`38-flats`); `docs/reading/sections-25-26.md` section 4, points 1-6. Definitions; every lemma is proved.

Already in `IGBlueprint`, used as they are, **not** renamed here:

* bead chart: `(ℍ; closing = 0, opening = pole)`, so `pairedFill` and the chord run *inwards*;
* component `V` of a bead: `V ∈ Γ.faces` for the chord `Γ`; its closure is taken in the closed bead;
* its filling interval in the chart, inward time: `[A.firstIn V, A.lastIn V]`; its block `A.inBlock V`; `A.singleBlock V`;
* its data for a seed in `V`: `d = fusedAt K w g z : Fusion`: cell `d.cell`, root `d.past.finish`, side `d.side`, chart `d.chart`
  (closed half-plane onto the closed component, `pole` to the root), filling `d.block`.

The colour of a coordinate of `Z = (Z^L, Z^R)` is a `Side` (`left` = L), with `MoT.Sfc.coord`. No new type of colours.

New here:

* `fillStart`, `fillEnd`, `fillRoot`, `IsBlock`: the filling interval `(c_V, d_V)` of a set under a timed path, read *outwards*
  (quantum time);
* `IsBeadComp`: what node Fl2 asks of one component;
* `GoesCcw`, `GoesCw`, `SeesTwo`, `Turns`: the table side = colour = orientation. `Turns d.side d.past d.chart` is node Fl11, **not** proved here.
  In words: side right iff the component is on the left of the inward chord iff the chord goes counterclockwise round it iff the
  jumping colour of its gap is R (the last equivalence is node Tr14).

The guard `SeesTwo` keeps the two rows from holding at once on an empty set of points; `not_turns_both` is the check of that.

`MoT.Pf.S25_Fl1` is the proof of node 25.Fl1 (not yet collected on `lead`); it is used only for `ae_isBeadComp`.

No law on a space of paths is stated here. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint

namespace MoT.Sec25Comp

/-! ## The filling interval of a timed path -/

section Path

variable {X : Type} [TopologicalSpace X]

/-- `c_V`: the first time at which `β` is in `V`. -/
def fillStart (β : ℝ → X) (V : Set X) : ℝ := sInf (β ⁻¹' V)

/-- `d_V`: the last time at which `β` is in `V`. -/
def fillEnd (β : ℝ → X) (V : Set X) : ℝ := sSup (β ⁻¹' V)

/-- The root of `V`: the value at the ends of the filling interval. -/
def fillRoot (β : ℝ → X) (V : Set X) : X := β (fillStart β V)

/-- `β` fills `V` in one block: its visits of `V` are dense in `[c_V, d_V]`, this interval is mapped onto the closure of `V`, and the
block starts and ends at one point. -/
structure IsBlock (β : ℝ → X) (V : Set X) : Prop where
  nonempty : (β ⁻¹' V).Nonempty
  below : BddBelow (β ⁻¹' V)
  above : BddAbove (β ⁻¹' V)
  lt : fillStart β V < fillEnd β V
  dense : closure (β ⁻¹' V) = Icc (fillStart β V) (fillEnd β V)
  image : β '' Icc (fillStart β V) (fillEnd β V) = closure V
  ends : β (fillStart β V) = β (fillEnd β V)

end Path

/-! ## One component in the bead chart -/

/-- What node Fl2 asks of the component with data `d`: `Γ` is the chord of the bead and `A` its filling, both read inwards in the chart. -/
structure IsBeadComp (Γ A : Curve) (d : Fusion) : Prop where
  face : d.cell ∈ Γ.faces
  born : ∃ t, Γ.born d.cell t ∧ Γ.part 0 t = d.past
  block : A.singleBlock d.cell
  filled : A.inBlock d.cell = d.block
  start : (A.inBlock d.cell).start = d.past.finish
  finish : (A.inBlock d.cell).finish = d.past.finish
  chart : Extended d.chart half d.cell
  inj : InjOn d.chart (closure half)
  root : d.chart pole = d.past.finish

/-! ## Side, colour and orientation -/

/-- `c` goes counterclockwise round the component with chart `f`: of two boundary points which it visits once, it visits first the one
which comes first on the line. -/
def GoesCcw (c : Curve) (f : SphereMap) : Prop :=
  ∀ x y : ℝ, x < y → (∃! t, t ∈ c.times (f (realPt x))) → (∃! t, t ∈ c.times (f (realPt y))) →
    c.precedes (f (realPt x)) (f (realPt y))

/-- The same clockwise. -/
def GoesCw (c : Curve) (f : SphereMap) : Prop :=
  ∀ x y : ℝ, x < y → (∃! t, t ∈ c.times (f (realPt x))) → (∃! t, t ∈ c.times (f (realPt y))) →
    c.precedes (f (realPt y)) (f (realPt x))

/-- There are two boundary points which `c` visits once, so that the two orientations say something. -/
def SeesTwo (c : Curve) (f : SphereMap) : Prop :=
  ∃ x y : ℝ, x < y ∧ (∃! t, t ∈ c.times (f (realPt x))) ∧ (∃! t, t ∈ c.times (f (realPt y)))

/-- **The table, stated once.** The inward chord `c` turns round a component of side `s` clockwise for `left` and counterclockwise for
`right`. -/
def Turns (s : Side) (c : Curve) (f : SphereMap) : Prop := SeesTwo c f ∧ s.select (GoesCw c f) (GoesCcw c f)

theorem turns_left (c : Curve) (f : SphereMap) : Turns .left c f ↔ SeesTwo c f ∧ GoesCw c f := Iff.rfl

theorem turns_right (c : Curve) (f : SphereMap) : Turns .right c f ↔ SeesTwo c f ∧ GoesCcw c f := Iff.rfl

private theorem firstTime_of_unique {c : Curve} {p : Sph} {t : ℝ} (ht : t ∈ c.times p) (hu : ∀ u ∈ c.times p, u = t) :
    c.firstTime {p} = t := by
  have h : {u ∈ unitInterval | c.run u ∈ ({p} : Set Sph)} = {t} := by
    ext u
    refine ⟨fun hu' => hu u ⟨hu'.1, hu'.2⟩, fun h => ?_⟩
    rw [mem_singleton_iff] at h
    exact h ▸ ⟨ht.1, ht.2⟩
  rw [Curve.firstTime, h, csInf_insert (bddBelow_singleton) (singleton_nonempty t), csInf_singleton]
  exact min_eq_right ht.1.2

/-- The two rows of the table exclude each other: a component has one side only. -/
theorem not_turns_both {c : Curve} {f : SphereMap} (hf : InjOn f (closure half)) (h : Turns .left c f) : ¬ Turns .right c f := by
  rintro ⟨-, hccw⟩
  obtain ⟨⟨x, y, hxy, hx, hy⟩, hcw⟩ := h
  have h1 := (hccw x y hxy hx hy).2.2
  have h2 := (hcw x y hxy hx hy).2.2
  obtain ⟨t, ht, hut⟩ := hx
  obtain ⟨u, hu, huu⟩ := hy
  rw [firstTime_of_unique ht hut, firstTime_of_unique hu huu] at h1 h2
  have htu : t = u := le_antisymm h1 h2
  have he : f (realPt x) = f (realPt y) := by rw [← ht.2, ← hu.2, htu]
  have := hf (IGBlueprint.Lib.N9_8.realPt_mem_closure_half x) (IGBlueprint.Lib.N9_8.realPt_mem_closure_half y) he
  exact hxy.ne (Complex.ofReal_injective (OnePoint.coe_injective this))

/-! ## The real object -/

theorem isBeadComp_of_chordInsertions {K : ℝ} {w : Word} {g : HField} {z : SeedList} {A : Curve}
    (h : chordInsertions K w g z A) (i : ℕ) (hinj : InjOn (fusedAt K w g (z i)).chart (closure half)) :
    IsBeadComp (graphPath K w g) A (fusedAt K w g (z i)) := by
  obtain ⟨-, -, -, hfaces, T, -, hall⟩ := h
  obtain ⟨⟨hmarked, hblock, hfill, hstart, hfinish⟩, t, hborn, hpast, -⟩ := hall i
  refine ⟨?_, ⟨t, hborn, hpast⟩, hblock, hfill, hfill ▸ hstart, hfill ▸ hfinish, hmarked.2.1, hinj, hmarked.2.2.1⟩
  rw [hfaces]
  exact ⟨i, rfl⟩

/-- Almost surely the components of the critical chord are those of the seeds, and each is as node Fl2 asks, with the paired filling. -/
theorem ae_isBeadComp (K : ℝ) (hK : narrow K) (z : SeedList) (hz : inHalf z) :
    ∀ᵐ g ∂(criticalPair K).field K,
      (graphPath K (criticalPair K) g).faces = range (fun i => (fusedAt K (criticalPair K) g (z i)).cell) ∧
      ∀ i, IsBeadComp (graphPath K (criticalPair K) g) (pairedFill K g) (fusedAt K (criticalPair K) g (z i)) := by
  have h1 := MoT.Pf.S25_Fl1.chordInsertions_pairedFill K hK z hz
  have h2 : ∀ᵐ g ∂(criticalPair K).field K, ∀ i,
      ∃ s T, (fusedAt K (criticalPair K) g (z i)).perimeterWord s T :=
    ae_all_iff.2 fun i => n60_3 K (criticalPair K) (z i) hK (MoT.Pf.S25_Fl1.profiles K hK).2.2.2
      (hz.1.1 (mem_range_self i))
  filter_upwards [h1, h2] with g hg hg'
  refine ⟨hg.2.2.2.1, fun i => isBeadComp_of_chordInsertions hg i ?_⟩
  obtain ⟨s, T, hp⟩ := hg' i
  exact hp.2.2.1

/-- The inward filling `A` without its clock, read outwards on `[0, 1]`. -/
def readOutwards (A : Curve) (s : ℝ) : Sph := if s ∈ unitInterval then A.run (1 - s) else pole

/-- The words for a timed path are met by the filling of a component. -/
theorem isBlock_readOutwards {Γ A : Curve} {d : Fusion} (h : IsBeadComp Γ A d) (hp : pole ∉ d.cell) :
    IsBlock (readOutwards A) d.cell := by
  have hopen : IsOpen d.cell := h.chart.1.2.1.1
  obtain ⟨hne, hcl, htr⟩ := h.block
  set V := d.cell with hV
  have hsub : A.inRegion V ⊆ Icc (0 : ℝ) 1 := fun t ht => ht.1
  have hbb : BddBelow (A.inRegion V) := bddBelow_Icc.mono hsub
  have hba : BddAbove (A.inRegion V) := bddAbove_Icc.mono hsub
  have hf : (0 : ℝ) ≤ A.firstIn V := le_csInf hne fun t ht => (hsub ht).1
  have hl : A.lastIn V ≤ 1 := csSup_le hne fun t ht => (hsub ht).2
  have hfl : A.firstIn V < A.lastIn V := by
    obtain ⟨t, ht⟩ := hne
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hopen.preimage (IGBlueprint.Lib.N17_2Window.continuous_run A)) t ht.2
    have key : ∀ u ∈ Icc (0 : ℝ) 1, |u - t| < ε → u ∈ A.inRegion V := fun u hu hut =>
      ⟨hu, hball (by rwa [Metric.mem_ball, Real.dist_eq])⟩
    have ht1 := (hsub ht).1
    have ht2 := (hsub ht).2
    obtain ⟨u, hu, hut⟩ : ∃ u ∈ A.inRegion V, u ≠ t := by
      set e := min (ε / 2) (1 / 2) with he
      have he0 : 0 < e := lt_min (by linarith) (by norm_num)
      have he1 : e ≤ 1 / 2 := min_le_right _ _
      have heε : e < ε := (min_le_left _ _).trans_lt (by linarith)
      by_cases hc : t ≤ 1 / 2
      · refine ⟨t + e, key _ ⟨by linarith, by linarith⟩ ?_, by linarith⟩
        rw [add_sub_cancel_left, abs_of_pos he0]; exact heε
      · refine ⟨t - e, key _ ⟨by linarith, by linarith⟩ ?_, by linarith⟩
        rw [show t - e - t = -e by ring, abs_neg, abs_of_pos he0]; exact heε
    rcases lt_or_gt_of_ne hut with h' | h'
    · exact (csInf_le hbb hu).trans_lt (h'.trans_le (le_csSup hba ht))
    · exact (csInf_le hbb ht).trans_lt (h'.trans_le (le_csSup hba hu))
  -- the reflected set of times
  have hpre : readOutwards A ⁻¹' V = (Homeomorph.subLeft (1 : ℝ)) '' A.inRegion V := by
    ext s
    constructor
    · intro hs
      by_cases h01 : s ∈ unitInterval
      · have hs' : A.run (1 - s) ∈ V := by simpa [readOutwards, h01] using hs
        refine ⟨1 - s, ⟨⟨by linarith [h01.2], by linarith [h01.1]⟩, hs'⟩, ?_⟩
        simp [Homeomorph.subLeft]
      · exact absurd (by simpa [readOutwards, h01] using hs) hp
    · rintro ⟨t, ht, rfl⟩
      have h01 : 1 - t ∈ unitInterval := ⟨by linarith [(hsub ht).2], by linarith [(hsub ht).1]⟩
      show readOutwards A (1 - t) ∈ V
      rw [readOutwards, ite_eq_left h01, sub_sub_cancel]
      exact ht.2
  have hIcc : (Homeomorph.subLeft (1 : ℝ)) '' Icc (A.firstIn V) (A.lastIn V) = Icc (1 - A.lastIn V) (1 - A.firstIn V) :=
    image_const_sub_Icc 1 _ _
  have hclo : closure (readOutwards A ⁻¹' V) = Icc (1 - A.lastIn V) (1 - A.firstIn V) := by
    rw [hpre, ← (Homeomorph.subLeft (1 : ℝ)).image_closure, hcl, hIcc]
  have hne' : (readOutwards A ⁻¹' V).Nonempty := by rw [hpre]; exact hne.image _
  have hb : BddBelow (readOutwards A ⁻¹' V) := bddBelow_Icc.mono (subset_closure.trans hclo.subset)
  have ha : BddAbove (readOutwards A ⁻¹' V) := bddAbove_Icc.mono (subset_closure.trans hclo.subset)
  have hle : 1 - A.lastIn V ≤ 1 - A.firstIn V := by linarith
  have hs : fillStart (readOutwards A) V = 1 - A.lastIn V := by
    exact ((isGLB_iff_of_subset_of_subset_closure subset_closure Subset.rfl).2 (hclo ▸ isGLB_Icc hle)).csInf_eq hne'
  have he : fillEnd (readOutwards A) V = 1 - A.firstIn V := by
    exact ((isLUB_iff_of_subset_of_subset_closure subset_closure Subset.rfl).2 (hclo ▸ isLUB_Icc hle)).csSup_eq hne'
  have hval : ∀ t ∈ Icc (A.firstIn V) (A.lastIn V), readOutwards A (1 - t) = A.run t := by
    intro t ht
    have h01 : 1 - t ∈ unitInterval := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [readOutwards, ite_eq_left h01, sub_sub_cancel]
  have himg : readOutwards A '' Icc (1 - A.lastIn V) (1 - A.firstIn V) = A.run '' Icc (A.firstIn V) (A.lastIn V) := by
    rw [← hIcc, image_image]
    exact image_congr fun t ht => hval t ht
  refine ⟨hne', hb, ha, ?_, ?_, ?_, ?_⟩
  · rw [hs, he]; linarith
  · rw [hs, he]; exact hclo
  · rw [hs, he, himg, ← IGBlueprint.Lib.N15_1.trace_part A hf hfl.le hl]
    exact htr
  · rw [hs, he, hval _ (right_mem_Icc.2 hfl.le), hval _ (left_mem_Icc.2 hfl.le),
      ← IGBlueprint.Lib.N1_1J.part_finish A (A.firstIn V), ← IGBlueprint.Lib.N1_1J.part_start A _ (A.lastIn V)]
    exact h.finish.trans h.start.symm

/-- The hypothesis of `isBlock_readOutwards` on `pole` holds: a component lies in `half`. -/
theorem pole_notMem_of_face {Γ : Curve} {V : Region} (hV : V ∈ Γ.faces) : pole ∉ V := by
  obtain ⟨x, hx, rfl⟩ := hV
  intro h
  exact IGBlueprint.Lib.N17_2Comp.pole_not_mem_half (connectedComponentIn_subset (half \ Γ.trace) x h).1

end MoT.Sec25Comp

#print axioms MoT.Sec25Comp.ae_isBeadComp
#print axioms MoT.Sec25Comp.not_turns_both
#print axioms MoT.Sec25Comp.isBlock_readOutwards
