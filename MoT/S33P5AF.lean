import MoT.S33P5AD
import MoT.S33P5AE
import MoT.S33P5AA

/-!
# 33.P5a, part F: the reading map on one sample

`Θ = (chain, forest)`: from the list `M` (times, sizes, normal forms of the disks) the path `x = -Y` is the compensated sum. The jumps of `x` which
exceed the old supremum are the beads (`chR`), with the excess as length of the real bank. The other jumps are the circles; put back to their first
encounter they are the list of the forest (`flR`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S33P5A

open MoT.Lev MoT.Pf.S27_F1 MoT.For MoT.Zip MoT.Sk33

variable {γ : ℝ} {e : Side} {r : RawChain HField} {F : Forest γ e} {nf : RDisk γ → HField}

/-! ## The reading map -/

/-- The path of a list. -/
def xL (γ : ℝ) (M : Lst) : ℝ≥0 → ℝ := pth γ (jl M)

theorem measurable_xL (γ : ℝ) : Measurable (xL γ) := (measurable_pth γ).comp measurable_jl

/-- The entry `p` is a jump above the old supremum. -/
def NewJ (p : ℕ × ℕ) (x : ℝ≥0 → ℝ) : Prop := newTop x (tmP p x) < ((atT x (tmP p x) : ℝ) : EReal)

theorem measurable_newJ (p : ℕ × ℕ) : MeasurableSet {x | NewJ p x} := by
  have h : Measurable fun x : ℝ≥0 → ℝ => (x, tmP p x) := measurable_id.prodMk (measurable_tmP p)
  exact measurableSet_lt (measurable_newTop.comp h) (measurable_coe_real_ereal.comp (measurable_atT.comp h))

/-- The entry `p` of the chain. -/
def beadR (γ : ℝ) (e : Side) (p : ℕ × ℕ) (M : Lst) : ℝ × Bead γ :=
  ((tmP p (xL γ M) : ℝ), readBead γ e (pick p.1 (tmP p (xL γ M)) M, atT (xL γ M) (tmP p (xL γ M)) - (newTop (xL γ M) (tmP p (xL γ M))).toReal))

/-- The chain of the beads. -/
def chR (γ : ℝ) (e : Side) (M : Lst) : RawChain (Bead γ) := fun n =>
  if M ∈ xL γ ⁻¹' ({x | n.unpair ∈ idx x} ∩ {x | NewJ n.unpair x}) then some (beadR γ e n.unpair M) else none

/-- The entry `p` of the list of the forest. -/
def circR (γ : ℝ) (p : ℕ × ℕ) (M : Lst) : ℝ≥0 × ℝ × HField :=
  (firstT (xL γ M) (tmP p (xL γ M)), szP p (xL γ M), pick p.1 (tmP p (xL γ M)) M)

/-- The list of the forest. -/
def flR (γ : ℝ) (M : Lst) : Lst := Measure.sum fun p : ℕ × ℕ =>
  if M ∈ xL γ ⁻¹' ({x | p ∈ idx x} ∩ {x | NewJ p x}ᶜ) then Measure.dirac (circR γ p M) else 0

theorem measurable_at (γ : ℝ) (p : ℕ × ℕ) : Measurable fun M : Lst => (xL γ M, tmP p (xL γ M)) :=
  (measurable_xL γ).prodMk ((measurable_tmP p).comp (measurable_xL γ))

theorem measurable_pickR (γ : ℝ) (p : ℕ × ℕ) : Measurable fun M : Lst => pick p.1 (tmP p (xL γ M)) M :=
  (measurable_pick p.1).comp ((measurable_at γ p).snd.prodMk measurable_id)

theorem measurable_chR (γ : ℝ) (e : Side) : Measurable (chR γ e) := by
  refine measurable_pi_iff.2 fun n => ?_
  refine Measurable.ite (measurable_xL γ ((measurableSet_idx _).inter (measurable_newJ _))) (measurable_some.comp ?_) measurable_const
  have h1 := measurable_at γ n.unpair
  have h2 : Measurable fun M : Lst => atT (xL γ M) (tmP n.unpair (xL γ M)) - (newTop (xL γ M) (tmP n.unpair (xL γ M))).toReal :=
    (measurable_atT.comp h1).sub (measurable_ereal_toReal.comp (measurable_newTop.comp h1))
  exact (measurable_coe_nnreal_real.comp h1.snd).prodMk ((measurable_readBead γ e).comp ((measurable_pickR γ _).prodMk h2))

theorem measurable_flR (γ : ℝ) : Measurable (flR γ) :=
  measurable_enum (fun p => measurable_xL γ ((measurableSet_idx p).inter (measurable_newJ p).compl)) fun p =>
    (measurable_firstT.comp (measurable_at γ p)).prodMk (((measurable_szP p).comp (measurable_xL γ)).prodMk (measurable_pickR γ p))

/-! ## The path of the list -/

theorem compPath_eq {S : Type} [MeasurableSpace S] (N : Measure (ℝ≥0 × ℝ × S)) : compPath (pIdx γ) N = pth γ (N.map fun q => (q.1, q.2.1)) := by
  funext t
  unfold compPath pth Phi
  congr 1
  funext n
  have hA : MeasurableSet (Iic t ×ˢ Ioi (un n) : Set (ℝ≥0 × ℝ)) := measurableSet_Iic.prod measurableSet_Ioi
  have hm : Measurable fun q : ℝ≥0 × ℝ × S => q.2.1 := measurable_fst.comp measurable_snd
  unfold Sn mm
  rw [setLIntegral_map hA measurable_size measurable_two, one_mul]
  have e1 : (fun q : ℝ≥0 × ℝ × S => (q.1, q.2.1)) ⁻¹' (Iic t ×ˢ Ioi (un n)) = {q : ℝ≥0 × ℝ × S | q.1 ≤ t ∧ (1 / 2 : ℝ) ^ n < q.2.1} := rfl
  rw [e1, integral_eq_lintegral_of_nonneg_ae ?_ hm.aestronglyMeasurable]
  · rfl
  · refine (ae_restrict_iff' (measurable_two hA)).2 (ae_of_all _ fun q hq => ?_)
    exact (un_pos n).le.trans (le_of_lt hq.2)

/-- The list with normal forms of the disks. -/
def toL (nf : RDisk γ → HField) (N : Measure (ℝ≥0 × ℝ × RDisk γ)) : Lst := N.map fun q => (q.1, q.2.1, nf q.2.2)

theorem measurable_three (h : Measurable nf) : Measurable fun q : ℝ≥0 × ℝ × RDisk γ => (q.1, q.2.1, nf q.2.2) :=
  measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk (h.comp (measurable_snd.comp measurable_snd)))

theorem xL_side (h : Measurable nf) : xL γ (toL nf (sideList γ e r F)) = upSide γ e r F := by
  unfold xL jl toL
  rw [Measure.map_map measurable_two (measurable_three h)]
  have h1 := compPath_eq (γ := γ) (sideList γ e r F)
  funext t
  have h2 : upSide γ e r F t = compPath (pIdx γ) (sideList γ e r F) t := neg_neg _
  rw [h2, h1]
  rfl

/-! ## The entries of the list -/

/-- Circles and beads. -/
abbrev Ent (r : RawChain HField) (F : Forest γ e) : Type := jumps F.path ⊕ {i // (r i).isSome}

def tim (r : RawChain HField) (F : Forest γ e) : Ent r F → ℝ≥0 :=
  Sum.elim (fun v => circleTime F.path v 0) fun i => lineTime F.path (gluedEnd γ e r i)

def siz (r : RawChain HField) (F : Forest γ e) : Ent r F → ℝ := Sum.elim (fun v => Lev.jump F.path v) fun i => perim γ (fieldAt r i)

def dsk (r : RawChain HField) (F : Forest γ e) : Ent r F → RDisk γ := Sum.elim (fun v => F.disk v) fun i => RDisk.mk γ (fieldAt r i)

theorem tim_inj (S : SideShape γ e r F) : Function.Injective (tim r F) := by
  rintro (v | i) (w | j) h
  · exact congrArg Sum.inl (Subtype.ext (S.circle_inj v v.2 w w.2 h))
  · exact absurd h (S.disjoint v v.2 j j.2)
  · exact absurd h.symm (S.disjoint w w.2 i i.2)
  · exact congrArg Sum.inr (Subtype.ext (S.bead_inj i j i.2 j.2 h))

theorem tim_jump (S : SideShape γ e r F) (a : Ent r F) : Lev.jump (upSide γ e r F) (tim r F a) = siz r F a ∧ 0 < siz r F a := by
  rcases a with v | i
  · exact ⟨by rw [up_jump S]; exact (congrArg Neg.neg (S.circle_jump v v.2)).trans (neg_neg _), v.2⟩
  · exact ⟨by rw [up_jump S]; exact (congrArg Neg.neg (S.bead_jump i i.2).1).trans (neg_neg _), (S.bead_jump i i.2).2⟩

/-- The entries are the jumps of the path. -/
def ent (S : SideShape γ e r F) : Ent r F ≃ jumps (upSide γ e r F) :=
  Equiv.ofBijective (fun a => ⟨tim r F a, (tim_jump S a).2.trans_eq (tim_jump S a).1.symm⟩)
    ⟨fun a b h => tim_inj S (congrArg Subtype.val h), fun t => by
      have h1 : 0 < Lev.jump (upSide γ e r F) t := t.2
      rw [up_jump S] at h1
      rcases S.only t (fun h => by rw [h] at h1; simp at h1) with ⟨v, hv, h⟩ | ⟨i, hi, h⟩
      · exact ⟨Sum.inl ⟨v, hv⟩, Subtype.ext h.symm⟩
      · exact ⟨Sum.inr ⟨i, hi⟩, Subtype.ext h.symm⟩⟩

/-- The normal form of the disk at a jump. -/
def mrk (nf : RDisk γ → HField) (r : RawChain HField) (F : Forest γ e) (t : ℝ≥0) : HField :=
  if h : ∃ a, tim r F a = t then nf (dsk r F h.choose) else 0

theorem mrk_at (S : SideShape γ e r F) (a : Ent r F) : mrk nf r F (tim r F a) = nf (dsk r F a) := by
  have h : ∃ b, tim r F b = tim r F a := ⟨a, rfl⟩
  unfold mrk
  rw [dite_eq_left h, tim_inj S h.choose_spec]

theorem tsum_ent (S : SideShape γ e r F) (f : ℝ≥0 → ℝ≥0∞) : ∑' t : jumps (upSide γ e r F), f t =
    ∑' v : jumps F.path, f (circleTime F.path v 0) + ∑' i : {i // (r i).isSome}, f (lineTime F.path (gluedEnd γ e r i)) := by
  rw [← (ent S).tsum_eq]
  exact (HasSum.sum (f := fun a : Ent r F => f (tim r F a)) ENNReal.summable.hasSum ENNReal.summable.hasSum).tsum_eq

theorem list_eq (S : SideShape γ e r F) (h : Measurable nf) : toL nf (sideList γ e r F) = lst (upSide γ e r F) (mrk nf r F) := by
  refine Measure.ext fun A hA => ?_
  have h1 := measurable_three h hA
  have e1 : ∀ a, (upSide γ e r F |> fun x => A.indicator (1 : ℝ≥0 × ℝ × HField → ℝ≥0∞) (tim r F a, Lev.jump x (tim r F a), mrk nf r F (tim r F a))) =
      A.indicator 1 (tim r F a, siz r F a, nf (dsk r F a)) := fun a => by
    dsimp only
    rw [(tim_jump S a).1, mrk_at S]
  rw [toL, Measure.map_apply (measurable_three h) hA, sideList, Measure.add_apply, Measure.sum_apply _ h1, Measure.sum_apply _ h1, lst, markMeasure,
    Measure.sum_apply _ hA]
  simp only [Measure.dirac_apply' _ hA, Measure.dirac_apply' _ h1]
  rw [tsum_ent S fun t => A.indicator (1 : ℝ≥0 × ℝ × HField → ℝ≥0∞) (t, Lev.jump (upSide γ e r F) t, mrk nf r F t)]
  refine congrArg₂ (· + ·) (tsum_congr fun v => ?_) (tsum_congr fun i => ?_)
  · exact (e1 (Sum.inl v)).symm
  · exact (e1 (Sum.inr i)).symm

/-! ## The forest -/

theorem new_circle (S : SideShape γ e r F) (v : jumps F.path) {p : ℕ × ℕ} (h : tmP p (upSide γ e r F) = circleTime F.path v 0) : ¬ NewJ p (upSide γ e r F) := by
  unfold NewJ
  rw [h, atT_eq (up_cadlag S)]
  exact top_circle S v.2

theorem new_bead (S : SideShape γ e r F) {i : ℕ} (hi : (r i).isSome) (hd : 0 < bankD γ e (fieldAt r i)) {p : ℕ × ℕ}
    (h : tmP p (upSide γ e r F) = lineTime F.path (gluedEnd γ e r i)) : NewJ p (upSide γ e r F) := by
  unfold NewJ
  rw [h, atT_eq (up_cadlag S), top_bead S hi]
  exact EReal.coe_lt_coe_iff.2 (by linarith)

/-- **The list of the forest is read back.** -/
theorem flR_eq (S : SideShape γ e r F) (H : GoodExt γ e r) (hF : IsGoodPath F.path) (hx : xL γ (lst (upSide γ e r F) (mrk nf r F)) = upSide γ e r F) :
    flR γ (lst (upSide γ e r F) (mrk nf r F)) = lst F.path fun v => nf (F.disk v) := by
  set x := upSide γ e r F with hxd
  set M := lst x (mrk nf r F) with hM
  have hc : IsCadlag x := up_cadlag S
  refine Measure.ext fun A hA => ?_
  set f : ℝ≥0 → ℝ≥0∞ := fun t => if newTop x t < ((atT x t : ℝ) : EReal) then 0 else A.indicator 1 (firstT x t, Lev.jump x t, mrk nf r F t) with hf
  have e1 : flR γ M A = ∑' p : ℕ × ℕ, if p ∈ idx x then f (tmP p x) else 0 := by
    rw [flR, Measure.sum_apply _ hA]
    refine tsum_congr fun p => ?_
    simp only [mem_preimage, hx]
    by_cases hp : p ∈ idx x
    · rw [ite_eq_left hp]
      by_cases hn : NewJ p x
      · rw [ite_eq_right (fun h => h.2 hn)]
        exact (ite_eq_left (show newTop x (tmP p x) < ((atT x (tmP p x) : ℝ) : EReal) from hn)).symm
      · rw [ite_eq_left ⟨hp, hn⟩, Measure.dirac_apply' _ hA]
        refine Eq.trans ?_ (ite_eq_right (show ¬ newTop x (tmP p x) < ((atT x (tmP p x) : ℝ) : EReal) from hn)).symm
        rw [circR, hx, (idx_spec hc hp).2.1, hM, pick_eq hc _ hp]
    · rw [ite_eq_right hp, ite_eq_right (fun h => hp h.1)]; rfl
  rw [e1, tsum_idx hc f, tsum_ent S f, lst, markMeasure, Measure.sum_apply _ hA]
  have e2 : ∑' i : {i // (r i).isSome}, f (lineTime F.path (gluedEnd γ e r i)) = 0 := by
    refine ENNReal.tsum_eq_zero.2 fun i => ite_eq_left ?_
    rw [atT_eq hc, top_bead S i.2]
    exact EReal.coe_lt_coe_iff.2 (by linarith [bankD_pos e (H.bead i i.2)])
  rw [e2, add_zero]
  refine tsum_congr fun v => ?_
  have h1 : ¬ newTop x (circleTime F.path v 0) < ((atT x (circleTime F.path v 0) : ℝ) : EReal) := by
    rw [atT_eq hc]; exact top_circle S v.2
  have h2 : mrk nf r F (circleTime F.path v 0) = nf (F.disk v) := mrk_at S (Sum.inl v)
  have h3 : Lev.jump x (circleTime F.path v 0) = Lev.jump F.path v := (tim_jump S (Sum.inl v)).1
  rw [hf]
  dsimp only
  rw [ite_eq_right h1, first_circle S hF v.2, h2, h3, Measure.dirac_apply' _ hA]

/-! ## The chain -/

theorem some_eq {i : ℕ} (hi : (r i).isSome) : r i = some (lab r i, fieldAt r i) := by
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 hi
  simp [lab, fieldAt, hq]

/-- **The chain is read back.** -/
theorem chR_eq (S : SideShape γ e r F) (H : GoodExt γ e r) (hF : IsGoodPath F.path)
    (hnf : ∀ g, GoodBead γ g → ∃ a b : ℝ, 0 < a ∧ nf (RDisk.mk γ g) = tr γ g a b)
    (hx : xL γ (lst (upSide γ e r F) (mrk nf r F)) = upSide γ e r F) :
    Chain.mk (chR γ e (lst (upSide γ e r F) (mrk nf r F))) = plainBeads γ r := by
  set x := upSide γ e r F with hxd
  set M := lst x (mrk nf r F) with hM
  have hc : IsCadlag x := up_cadlag S
  -- the place of a bead
  have hplace : ∀ i : {i // (r i).isSome}, ∃ n : ℕ, n.unpair ∈ idx x ∧ tmP n.unpair x = lineTime F.path (gluedEnd γ e r i) := fun i => by
    obtain ⟨p, ⟨h1, h2⟩, -⟩ := idx_bij hc (ent S (Sum.inr i)).2
    refine ⟨Nat.pair p.1 p.2, ?_, ?_⟩ <;> rw [Nat.unpair_pair]
    · exact h1
    · exact h2
  choose n hn1 hn2 using hplace
  have hval : ∀ i, chR γ e M (n i) = some ((lineTime F.path (gluedEnd γ e r i) : ℝ), Bead.of γ (fieldAt r i)) := fun i => by
    have G := H.bead i i.2
    have h1 : NewJ (n i).unpair x := new_bead S i.2 (bankD_pos e G) (hn2 i)
    have h2 : M ∈ xL γ ⁻¹' ({x | (n i).unpair ∈ idx x} ∩ {x | NewJ (n i).unpair x}) := by
      rw [mem_preimage, hx]; exact ⟨hn1 i, h1⟩
    have h3 : mrk nf r F (lineTime F.path (gluedEnd γ e r i)) = nf (RDisk.mk γ (fieldAt r i)) := mrk_at S (Sum.inr i)
    obtain ⟨a, b, ha, h4⟩ := hnf _ G
    rw [chR, ite_eq_left h2, beadR, hx, hM, pick_eq hc _ (hn1 i), hn2 i, h3, h4, atT_eq hc, top_bead S i.2, EReal.toReal_coe, sub_sub_cancel,
      readBead_eq G e b ha]
  have hall : ∀ m, (chR γ e M m).isSome → ∃ i, n i = m := fun m hm => by
    have h1 : M ∈ xL γ ⁻¹' ({x | m.unpair ∈ idx x} ∩ {x | NewJ m.unpair x}) := by
      by_contra h
      rw [chR, ite_eq_right h] at hm
      simp at hm
    rw [mem_preimage, hx] at h1
    obtain ⟨a, ha⟩ := (ent S).surjective ⟨_, idx_mem hc h1.1⟩
    have ha' : tim r F a = tmP m.unpair x := congrArg Subtype.val ha
    rcases a with v | i
    · exact absurd h1.2 (new_circle S v ha'.symm)
    · refine ⟨i, ?_⟩
      have h2 := idx_inj hc (hn1 i) h1.1 ((hn2 i).trans ha')
      have h3 := congrArg (fun p : ℕ × ℕ => Nat.pair p.1 p.2) h2
      simpa only [Nat.pair_unpair] using h3
  have hsome : ∀ i, ((r.map (Bead.of γ)) i).isSome = (r i).isSome := S33P1.some_map _ r
  let φ : {i // ((r.map (Bead.of γ)) i).isSome} → {m // (chR γ e M m).isSome} := fun i =>
    ⟨n ⟨i, (hsome i) ▸ i.2⟩, by rw [hval]; rfl⟩
  have hφ : Function.Bijective φ := by
    constructor
    · intro i j h
      have h1 : n ⟨i, (hsome i) ▸ i.2⟩ = n ⟨j, (hsome j) ▸ j.2⟩ := congrArg Subtype.val h
      have h2 := hn2 ⟨i, (hsome i) ▸ i.2⟩
      rw [h1, hn2] at h2
      exact Subtype.ext (S.bead_inj _ _ ((hsome j) ▸ j.2) ((hsome i) ▸ i.2) h2).symm
    · intro m
      obtain ⟨i, hi⟩ := hall m m.2
      exact ⟨⟨i, (hsome i).symm ▸ i.2⟩, Subtype.ext hi⟩
  refine (Quotient.sound (s := chainSetoid (Bead γ)) (show SameChain (r.map (Bead.of γ)) (chR γ e M) from ?_)).symm
  have g1 : ∀ i : {i // ((r.map (Bead.of γ)) i).isSome}, ((r.map (Bead.of γ)) i).get i.2 = (lab r i, Bead.of γ (fieldAt r i)) := fun i =>
    Option.get_of_eq_some _ (by rw [RawChain.map, some_eq (r := r) ((hsome i) ▸ i.2)]; rfl)
  have g2 : ∀ i, (chR γ e M (φ i)).get (φ i).2 = ((lineTime F.path (gluedEnd γ e r i) : ℝ), Bead.of γ (fieldAt r i)) := fun i =>
    Option.get_of_eq_some _ (hval _)
  refine ⟨Equiv.ofBijective φ hφ, fun i => ?_, fun i j => ?_⟩
  · exact (congrArg Prod.snd (g1 i)).trans (congrArg Prod.snd (g2 i)).symm
  · have h1 := congrArg Prod.fst (g1 i)
    have h2 := congrArg Prod.fst (g1 j)
    have h3 := congrArg Prod.fst (g2 i)
    have h4 := congrArg Prod.fst (g2 j)
    have h5 := time_lt_iff H S hF ((hsome i) ▸ i.2) ((hsome j) ▸ j.2)
    rw [← NNReal.coe_lt_coe] at h5
    exact (Iff.of_eq (congrArg₂ (· < ·) h1 h2)).trans (h5.trans (Iff.of_eq (congrArg₂ (· < ·) h3 h4)).symm)

end MoT.S33P5A
