import MoT.S22C1A
import MoT.SkBDef

/-!
# 22.C1, part B: records of both coordinates are the residual times

`Half`: one sample of a half, with everything that is used of it: the reading of the half by the curve (19.N19.3, `HalfRead`), records and bank points
(21.H2, `S21BR.n21_H2`, `S21BR.n21_H2_onto`) and links (21.H1, `S21BR.n21_H1`). From this the first and second statement of 22.C1 follow without probability.
A length level is reached at one bank point only, since two records of one level are linked; so all lengths on a bank are positive.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT.Sfc MoT.SkB

namespace MoT.S22C1

/-- What is used of one sample of a half with a timed list. -/
structure Half (γ : ℝ) (h : PlaneField) (η : Contour) (Z : ℝ → ℝ × ℝ) (a : ℝ) (e : Side) (r : RawChain (Dec hWin 1)) (V : ℕ → Region)
    (F : ℕ → SphereMap) (b : ℕ → ℝ → Sph) : Prop where
  lift : HalfLift γ h η a e r V F b
  read : HalfRead γ h η a e r V b
  rcd : ∀ i u, IsRecord (halfZ Z a e i) u → OnBank γ η a e r V b (bankOf e i) u (-halfZ Z a e i u)
  onto : ∀ i, (∀ y ≥ 0, ∃ u, IsRecord (halfZ Z a e i) u ∧ halfZ Z a e i u = -y) ∧
    ∀ n, (r n).isSome → ∀ X > 0, bankPos γ (forget r) (bankOf e i) n X < ⊤ ∧
      ∃ u ∈ interior (beadTimes η a e (V n)), IsRecord (halfZ Z a e i) u ∧ b n u = realPt ((bankOf e i).sign * X) ∧
        halfZ Z a e i u = -(bankPos γ (forget r) (bankOf e i) n X).toReal
  link : ∀ i, ∀ u ≥ 0, ∀ v ≥ 0, (a + e.sign * u, a + e.sign * v) ∈ treeRel (fun t => coord i (Z t)) → SameHat η a e r V b u v

/-- The occupied entries. -/
def occ (r : RawChain (Dec hWin 1)) : Set ℕ := {n | (r n).isSome}
/-- Opening and closing time of the bead `n`. -/
def op (η : Contour) (a : ℝ) (e : Side) (V : ℕ → Region) (n : ℕ) : ℝ := sInf (beadTimes η a e (V n))
def cl (η : Contour) (a : ℝ) (e : Side) (V : ℕ → Region) (n : ℕ) : ℝ := sSup (beadTimes η a e (V n))

variable {γ : ℝ} {h : PlaneField} {η : Contour} {Z : ℝ → ℝ × ℝ} {a : ℝ} {e : Side} {r : RawChain (Dec hWin 1)} {V : ℕ → Region}
  {F : ℕ → SphereMap} {b : ℕ → ℝ → Sph}

theorem read_times (H : HalfRead γ h η a e r V b) (hk : 2 < γ ^ 2) {n : ℕ} (hn : n ∈ occ r) :
    0 < op η a e V n ∧ op η a e V n < cl η a e V n ∧ beadTimes η a e (V n) = Icc (op η a e V n) (cl η a e V n) := by
  obtain ⟨o, d, h1, h2, h3⟩ := (H.thin hk).1 n hn
  have e1 : op η a e V n = o := by rw [op, h3, csInf_Icc h2.le]
  have e2 : cl η a e V n = d := by rw [cl, h3, csSup_Icc h2.le]
  rw [e1, e2]; exact ⟨h1, h2, h3⟩

theorem read_int (H : HalfRead γ h η a e r V b) (hk : 2 < γ ^ 2) {n : ℕ} (hn : n ∈ occ r) :
    interior (beadTimes η a e (V n)) = Ioo (op η a e V n) (cl η a e V n) := by
  rw [(read_times H hk hn).2.2, interior_Icc]

theorem read_ivl (H : HalfRead γ h η a e r V b) (hk : 2 < γ ^ 2) : Ivl (occ r) (op η a e V) (cl η a e V) where
  pos n hn := (read_times H hk hn).1
  lt n hn := (read_times H hk hn).2.1
  disj n hn m hm hnm := by
    obtain ⟨-, h1, h2⟩ := read_times H hk hn
    obtain ⟨-, h3, h4⟩ := read_times H hk hm
    have h5 := H.disjoint n m hn hm hnm
    rw [h2, h4] at h5
    by_contra hc
    push Not at hc
    refine Set.disjoint_left.1 h5 (show max (op η a e V n) (op η a e V m) ∈ _ from ⟨le_max_left _ _, max_le h1.le hc.1⟩)
      ⟨le_max_right _ _, max_le hc.2 h3.le⟩
  null := by
    have h1 := H.null
    rwa [iUnion₂_congr (fun n (hn : n ∈ {n | (r n).isSome}) => read_int H hk hn)] at h1
  start u hu := by
    obtain ⟨n, hn, h1⟩ := ((H.thin hk).2 u hu).nonempty
    refine ⟨n, hn, ?_⟩
    obtain ⟨-, h2, h3⟩ := read_times H hk hn
    rw [h3] at h1
    exact h1 ⟨h2.le, le_rfl⟩

/-- The order of the labels is the order of the times. -/
theorem read_order (H : HalfRead γ h η a e r V b) (hk : 2 < γ ^ 2) {n m : ℕ} (hn : n ∈ occ r) (hm : m ∈ occ r) :
    lab r n < lab r m ↔ cl η a e V n < op η a e V m := by
  obtain ⟨-, h1, h2⟩ := read_times H hk hn
  obtain ⟨-, h3, h4⟩ := read_times H hk hm
  rw [H.order n m hn hm, h2, h4]
  exact ⟨fun h => h _ ⟨h1.le, le_rfl⟩ _ ⟨le_rfl, h3.le⟩, fun h u hu v hv => (hu.2.trans_lt h).trans_le hv.1⟩

theorem occ_forget (n : ℕ) : (forget r n).isSome ↔ n ∈ occ r := by
  simp [forget, RawChain.map, occ]

theorem lab_forget (n : ℕ) : lab (forget r) n = lab r n := by
  unfold lab forget RawChain.map; cases r n <;> rfl

namespace Half

variable (H : Half γ h η Z a e r V F b) (hk : 2 < γ ^ 2)

/-- Length of the bank of colour `i` of the bead `n`. -/
def _root_.MoT.S22C1.bk (γ : ℝ) (r : RawChain (Dec hWin 1)) (s : Side) (n : ℕ) : ℝ≥0∞ := bankTotal γ (fieldAt (forget r) n) s

include H hk

/-- Before the bead `n`: the sum over the labels is the sum over the times. -/
theorem bankPos_eq (s : Side) {n : ℕ} (hn : n ∈ occ r) (X : ℝ) :
    bankPos γ (forget r) s n X = upto (occ r) (cl η a e V) (bk γ r s) (op η a e V n) + bankLen γ (fieldAt (forget r) n) s (Ioc 0 X) := by
  unfold bankPos upto
  congr 1
  refine tsum_congr fun m => if_congr ?_ rfl rfl
  rw [occ_forget, lab_forget, lab_forget]
  refine and_congr_right fun hm => ?_
  rw [read_order H.read hk hm hn]
  have HI := read_ivl H.read hk
  refine ⟨le_of_lt, fun h1 => ?_⟩
  have h2 := HI.lt n hn
  exact HI.le_iff hn hm (h1.trans h2.le) fun hmn => by subst hmn; linarith

theorem bankPos_le (s : Side) {n : ℕ} (hn : n ∈ occ r) (X : ℝ) :
    bankPos γ (forget r) s n X ≤ upto (occ r) (cl η a e V) (bk γ r s) (cl η a e V n) := by
  rw [H.bankPos_eq hk s hn, (read_ivl H.read hk).upto_closing _ hn]
  gcongr
  exact measure_mono (subset_univ _)

/-- Different points of a bank have different positions. -/
theorem bankPos_lt (i : Side) {n : ℕ} (hn : n ∈ occ r) {X X' : ℝ} (hX : 0 < X) (hX' : X < X') :
    bankPos γ (forget r) (bankOf e i) n X < bankPos γ (forget r) (bankOf e i) n X' := by
  refine lt_of_le_of_ne ?_ fun heq => ?_
  · unfold bankPos; gcongr
  obtain ⟨-, u, hu, hr, hb, hz⟩ := (H.onto i).2 n hn X hX
  obtain ⟨-, u', hu', hr', hb', hz'⟩ := (H.onto i).2 n hn X' (hX.trans hX')
  have hzz : halfZ Z a e i u = halfZ Z a e i u' := by rw [hz, hz', heq]
  have hsg : e.sign = 1 ∨ e.sign = -1 := by cases e <;> simp [Side.sign]
  have hc : ∀ t, coord i (Z (a + e.sign * t)) = halfZ Z a e i t + coord i (Z a) := fun t => by
    unfold halfZ coord Side.select; split_ifs <;> simp
  have hl : (a + e.sign * u, a + e.sign * u') ∈ treeRel fun t => coord i (Z t) := by
    refine ⟨by simp only [hc, hzz], fun v hv => ?_⟩
    obtain ⟨w, hw, rfl⟩ : ∃ w ∈ uIcc u u', v = a + e.sign * w := by
      refine ⟨e.sign * (v - a), ?_, ?_⟩
      · rw [mem_uIcc] at hv ⊢
        rcases hsg with h1 | h1 <;> rw [h1] at hv ⊢ <;> rcases hv with h2 | h2
        · exact Or.inl ⟨by linarith, by linarith⟩
        · exact Or.inr ⟨by linarith, by linarith⟩
        · exact Or.inr ⟨by linarith, by linarith⟩
        · exact Or.inl ⟨by linarith, by linarith⟩
      · rcases hsg with h1 | h1 <;> rw [h1] <;> ring
    simp only [hc]
    have h3 : halfZ Z a e i u ≤ halfZ Z a e i w := by
      rcases le_total u u' with h4 | h4
      · rw [uIcc_of_le h4] at hw
        rw [hzz]; exact hr'.2 w ⟨hr.1.trans hw.1, hw.2⟩
      · rw [uIcc_of_ge h4] at hw
        exact hr.2 w ⟨hr'.1.trans hw.1, hw.2⟩
    linarith
  have hne : b n u ≠ b n u' := fun h1 => by
    rw [hb, hb'] at h1
    have h2 : (bankOf e i).sign * X = (bankOf e i).sign * X' := Complex.ofReal_injective (OnePoint.coe_injective h1)
    have h3 : (bankOf e i).sign ≠ 0 := by cases bankOf e i <;> simp [Side.sign]
    exact hX'.ne (mul_left_cancel₀ h3 h2)
  rcases H.link i u hr.1 u' hr'.1 hl with h1 | ⟨m, hm, h1, -, h2⟩
  · exact hne (by rw [h1])
  · have hmn : m = n := by
      by_contra hmn
      exact Set.disjoint_left.1 (H.read.disjoint m n hm hn hmn) h1 (interior_subset hu)
    subst hmn
    exact hne h2

theorem upto_lt (i : Side) {t : ℝ} (ht : 0 ≤ t) : upto (occ r) (cl η a e V) (bk γ r (bankOf e i)) t < ⊤ := by
  obtain ⟨n, hn, h1⟩ := (read_ivl H.read hk).beyond ht
  refine lt_of_le_of_lt ?_ ((H.onto i).2 n hn 1 one_pos).1
  rw [H.bankPos_eq hk _ hn]
  exact (upto_mono _ h1).trans le_self_add

theorem bk_pos (i : Side) {n : ℕ} (hn : n ∈ occ r) : 0 < bk γ r (bankOf e i) n := by
  rw [pos_iff_ne_zero]
  intro h0
  have h1 := H.bankPos_lt hk i hn one_pos one_lt_two
  have h2 : ∀ X, bankLen γ (fieldAt (forget r) n) (bankOf e i) (Ioc 0 X) = 0 := fun X => measure_mono_null (subset_univ _) h0
  rw [H.bankPos_eq hk _ hn, H.bankPos_eq hk _ hn, h2, h2] at h1
  exact lt_irrefl _ h1

/-- Between two residual times the bank grows. -/
theorem upto_strict (i : Side) {s t : ℝ} (hs : s ∈ Res (occ r) (op η a e V) (cl η a e V)) (ht : t ∈ Res (occ r) (op η a e V) (cl η a e V))
    (hst : s < t) : upto (occ r) (cl η a e V) (bk γ r (bankOf e i)) s < upto (occ r) (cl η a e V) (bk γ r (bankOf e i)) t := by
  have HI := read_ivl H.read hk
  obtain ⟨n, hn, h1, h2⟩ := HI.between hs ht hst
  exact (ENNReal.lt_add_right (H.upto_lt hk i hs.1).ne (H.bk_pos hk i hn).ne').trans_le (HI.upto_add _ hn h1 h2)

theorem not_int {u : ℝ} : (∀ n, (r n).isSome → u ∉ interior (beadTimes η a e (V n))) ↔ ∀ n ∈ occ r, u ∉ Ioo (op η a e V n) (cl η a e V n) :=
  forall₂_congr fun n hn => by rw [read_int H.read hk hn]

/-- The sum in `OnBank` is the sum over the beads closed by `u`. -/
theorem sum_eq (s : Side) (u : ℝ) : (∑' n, if (r n).isSome ∧ beadTimes η a e (V n) ⊆ Iic u then bankTotal γ (fieldAt (forget r) n) s else 0) =
    upto (occ r) (cl η a e V) (bk γ r s) u := by
  refine tsum_congr fun n => if_congr (and_congr_right fun hn => ?_) rfl rfl
  obtain ⟨-, h1, h2⟩ := read_times H.read hk hn
  rw [h2]
  exact ⟨fun h => h ⟨h1.le, le_rfl⟩, fun h p hp => hp.2.trans h⟩

/-- **A residual time is a record of each coordinate**, and the level is the total bank length of the beads closed before. -/
theorem res_record (i : Side) {t : ℝ} (ht : t ∈ Res (occ r) (op η a e V) (cl η a e V)) : IsRecord (halfZ Z a e i) t ∧
    halfZ Z a e i t = -(upto (occ r) (cl η a e V) (bk γ r (bankOf e i)) t).toReal := by
  have HI := read_ivl H.read hk
  set L := bk γ r (bankOf e i) with hL
  set S := upto (occ r) (cl η a e V) L with hS
  have hf : ∀ t, 0 ≤ t → S t < ⊤ := fun t ht => H.upto_lt hk i ht
  obtain ⟨u, hu, hz⟩ := (H.onto i).1 (S t).toReal ENNReal.toReal_nonneg
  have hb := H.rcd i u hu
  rw [hz, neg_neg] at hb
  suffices hut : u = t by rw [← hut]; exact ⟨hu, by rw [hz, hut]⟩
  obtain ⟨-, ⟨n, X, hn, hun, hX, -, hp⟩ | ⟨hr, hp⟩⟩ := hb
  · exfalso
    rw [ENNReal.ofReal_toReal (hf t ht.1).ne] at hp
    rw [read_int H.read hk hn] at hun
    rcases le_or_gt t (op η a e V n) with h1 | h1
    · have h2 := H.bankPos_lt hk i hn (half_pos hX) (half_lt_self hX)
      rw [hp, H.bankPos_eq hk _ hn] at h2
      exact absurd (upto_mono L h1) (not_le.2 (le_self_add.trans_lt h2))
    · have h1 : cl η a e V n ≤ t := not_lt.1 fun h' => ht.2 n hn ⟨h1, h'⟩
      have h2 := H.bankPos_lt hk i hn hX (lt_add_one X)
      rw [hp] at h2
      exact absurd ((H.bankPos_le hk _ hn (X + 1)).trans (upto_mono L h1)) (not_le.2 h2)
  · rw [H.sum_eq hk, ENNReal.ofReal_toReal (hf t ht.1).ne] at hp
    have hur : u ∈ Res (occ r) (op η a e V) (cl η a e V) := ⟨hu.1, (H.not_int hk).1 hr⟩
    rcases lt_trichotomy u t with h1 | h1 | h1
    · exact absurd hp.symm (H.upto_strict hk i hur ht h1).ne
    · exact h1
    · exact absurd hp (H.upto_strict hk i ht hur h1).ne

/-- **A record of both coordinates is residual**: inside a bead it would be on both banks. -/
theorem record_res {t : ℝ} (ht : ∀ i, IsRecord (halfZ Z a e i) t) : t ∈ Res (occ r) (op η a e V) (cl η a e V) := by
  refine ⟨(ht .left).1, ?_⟩
  by_contra hc
  rw [← H.not_int hk] at hc
  have key : ∀ i, ∃ n X, (r n).isSome ∧ t ∈ interior (beadTimes η a e (V n)) ∧ 0 < X ∧ b n t = realPt ((bankOf e i).sign * X) := fun i => by
    obtain ⟨-, ⟨n, X, h1, h2, h3, h4, -⟩ | ⟨h1, -⟩⟩ := H.rcd i t (ht i)
    · exact ⟨n, X, h1, h2, h3, h4⟩
    · exact absurd h1 hc
  obtain ⟨n, X, hn, h1, hX, h2⟩ := key .left
  obtain ⟨m, X', hm, h1', hX', h2'⟩ := key .right
  have hmn : m = n := by
    by_contra hmn
    exact Set.disjoint_left.1 (H.read.disjoint m n hm hn hmn) (interior_subset h1') (interior_subset h1)
  subst hmn
  have h3 : (bankOf e .left).sign * X = (bankOf e .right).sign * X' :=
    Complex.ofReal_injective (OnePoint.coe_injective (h2.symm.trans h2'))
  cases e <;> simp [bankOf, Side.select, Side.opp, Side.sign] at h3 <;> linarith

end Half

end MoT.S22C1
