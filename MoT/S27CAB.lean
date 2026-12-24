import MoT.S27CAA
import MoT.Pf.S21_H4Def

/-!
# 27.C1, part B: links and banks for one sample

Deterministic, with the notation of part A (`Sit`). `links`: 21.H3 in terms of the scalar links; `bank`: 21.H2 as a formula for the point of the chain.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Classical

namespace MoT.S27CA

open MoT.For MoT.Lev MoT.Sfc MoT.Sk27 MoT.S22C1
open MoT.Sec27G1 (Linked)
open MoT.Pf.S21_H4 (chain linkRel)

theorem linked_iff {z : ℝ≥0 → ℝ × ℝ} {Z : ℝ → ℝ × ℝ} (hz : ∀ t : ℝ≥0, z t = Z t) (j : Side) (a c : ℝ≥0) :
    Linked (sidePath z j) a c ↔ ((a : ℝ), (c : ℝ)) ∈ treeRel fun t => coord j (Z t) := by
  have e1 : ∀ t : ℝ, 0 ≤ t → sidePath z j t.toNNReal = coord j (Z t) := fun t ht => by
    rw [sidePath, hz, Real.coe_toNNReal t ht]
  have hpos : ∀ t ∈ uIcc (a : ℝ) c, 0 ≤ t := fun t ht => (le_inf a.2 c.2).trans ht.1
  refine and_congr ?_ (forall₂_congr fun t ht => ?_)
  · show sidePath z j (a : ℝ).toNNReal = sidePath z j (c : ℝ).toNNReal ↔ coord j (Z a) = coord j (Z c)
    rw [e1 _ a.coe_nonneg, e1 _ c.coe_nonneg]
  · show sidePath z j (a : ℝ).toNNReal ≤ sidePath z j t.toNNReal ↔ coord j (Z a) ≤ coord j (Z t)
    rw [e1 _ a.coe_nonneg, e1 _ (hpos t ht)]

variable {γ : ℝ} {h : PlaneField} {η : Contour} {Z : ℝ → ℝ × ℝ} {r : RawChain (Dec hWin 1)} {V : ℕ → Region} {F : ℕ → SphereMap}
  {o e : ℕ → ℝ≥0} {β : ℕ → ℝ → Sph} {b : ℝ≥0 → Pos}

namespace Sit

variable (S : Sit γ h η Z r V F o e β b)
include S

/-- **The fibres**: two times have the same point exactly when finitely many scalar links join them. -/
theorem links {z : ℝ≥0 → ℝ × ℝ} (hz : ∀ t : ℝ≥0, z t = Z t) (w : C(ℝ, ℝ × ℝ)) (hw : ⇑w = Z)
    (H3 : ∀ u ≥ 0, ∀ v ≥ 0, SkB.SameHat η 0 .right r V (fun n => exchange ∘ β n) u v →
      (0 + Side.right.sign * u, 0 + Side.right.sign * v) ∈ linkRel w (SkB.sideTimes 0 .right)) (u u' : ℝ≥0) :
    b u = b u' ↔ Relation.EqvGen (fun a c => ∃ j, Linked (sidePath z j) a c) u u' := by
  constructor
  · intro hb
    have h1 := H3 u u.2 u' u'.2 ((S.same_iff u u').1 hb)
    simp only [Side.sign, one_mul, zero_add] at h1
    obtain ⟨n, hn⟩ := mem_iUnion.1 h1
    have key : ∀ n, ∀ t : ℝ, ((u : ℝ), t) ∈ chain w (SkB.sideTimes 0 .right) n →
        ∃ v : ℝ≥0, (v : ℝ) = t ∧ Relation.EqvGen (fun a c => ∃ j, Linked (sidePath z j) a c) u v := by
      intro n
      induction n with
      | zero => rintro t ⟨-, h2⟩; exact ⟨u, h2, .refl _⟩
      | succ n ih =>
        rintro t (h2 | ⟨s, h2, h3, h4, i, h5⟩)
        · exact ih t h2
        · obtain ⟨v, rfl, h6⟩ := ih s h2
          have ht : (0 : ℝ) ≤ t := h4
          refine ⟨⟨t, ht⟩, rfl, h6.trans _ _ _ (.rel _ _ ⟨i, (linked_iff hz i v ⟨t, ht⟩).2 ?_⟩)⟩
          rw [← hw]; exact h5
    obtain ⟨v, h2, h3⟩ := key n u' hn
    rwa [NNReal.coe_injective h2] at h3
  · intro hr
    induction hr with
    | rel a c hac =>
      obtain ⟨j, hj⟩ := hac
      refine (S.same_iff a c).2 (S.half.link j a a.2 c c.2 ?_)
      simp only [Side.sign, one_mul, zero_add]
      exact (linked_iff hz j a c).1 hj
    | refl a => rfl
    | symm a c _ ih => exact ih.symm
    | trans a c d _ _ ih1 ih2 => exact ih1.trans ih2

/-- **The banks**: at a record of depth `y` the curve is at the point of the bank at length `y`. -/
theorem bank {z : ℝ≥0 → ℝ × ℝ} (hz : ∀ t : ℝ≥0, z t = Z t) (hZ0 : Z 0 = 0) (j : Side) (u : ℝ≥0) (y : ℝ)
    (h1 : Sfc.coord j (z u) = -y) (h2 : ∀ u' ≤ u, -y ≤ Sfc.coord j (z u')) :
    b u = (0, bankVec γ (forget r) j y, fun _ _ => pole) := by
  have hZ : ∀ t, SkB.halfZ Z 0 .right j t = Sfc.coord j (Z t) := fun t => by
    simp [SkB.halfZ, Side.sign, hZ0]
  have hrec : SkB.IsRecord (SkB.halfZ Z 0 .right j) u := ⟨u.2, fun v hv => by
    rw [hZ, hZ, ← hz, h1]
    have := h2 v.toNNReal (Real.toNNReal_le_iff_le_coe.2 hv.2)
    rwa [hz, Real.coe_toNNReal v hv.1] at this⟩
  have hval : -SkB.halfZ Z 0 .right j u = y := by rw [hZ, ← hz, h1, neg_neg]
  have hB := S.half.rcd j u hrec
  rw [hval] at hB
  have hbk : SkB.bankOf .right j = j := rfl
  rw [hbk] at hB
  set up := upto (occ r) (cl η 0 .right V) (bk γ r j) with hup
  have hle : ∀ m ∈ occ r, ∀ X, bankPos γ (forget r) j m X ≤ up (e m) := fun m hm X => by
    rw [← S.cl_eq hm]; exact S.half.bankPos_le S.thin j hm X
  have hge : ∀ m ∈ occ r, ∀ X, up (o m) ≤ bankPos γ (forget r) j m X := fun m hm X => by
    rw [S.half.bankPos_eq S.thin j hm, S.op_eq hm]; exact le_self_add
  have hlt : ∀ m ∈ occ r, ∀ X X' : ℝ, 0 < X → X < X' → bankPos γ (forget r) j m X < bankPos γ (forget r) j m X' :=
    fun m hm X X' => S.half.bankPos_lt S.thin j hm
  have hmono : ∀ m, Monotone (bankPos γ (forget r) j m) := fun m X X' hX => by unfold bankPos; gcongr
  -- a bead which is not passed
  have ahead : ∀ m ∈ occ r, ENNReal.ofReal y ≤ up (o m) → bankVec γ (forget r) j y m = pt 0 := fun m hm h3 => by
    rw [bankVec, ite_eq_left ((occ_forget m).2 hm), ite_eq_left (h3.trans (hge m hm 0))]
  -- a bead which is passed
  have passed : ∀ m ∈ occ r, up (e m) ≤ ENNReal.ofReal y → bankVec γ (forget r) j y m = pole := fun m hm h3 => by
    have h4 : ∀ X, bankPos γ (forget r) j m X < ENNReal.ofReal y := fun X =>
      (hmono m (le_max_left X 1)).trans_lt
        (((hlt m hm _ _ (lt_max_of_lt_right one_pos) (lt_add_one _)).trans_le (hle m hm _)).trans_le h3)
    rw [bankVec, ite_eq_left ((occ_forget m).2 hm), ite_eq_right (not_le.2 (h4 0)), ite_eq_right]
    rintro ⟨X, -, h5⟩
    exact absurd h5 (not_le.2 (h4 X))
  have empty : ∀ m, m ∉ occ r → bankVec γ (forget r) j y m = pt 0 := fun m hm =>
    ite_eq_right fun h => hm ((occ_forget m).1 h)
  refine pos_ext (S.base u).1 (fun m => ?_) (S.base u).2
  show (b u).2.1 m = bankVec γ (forget r) j y m
  by_cases hm : m ∈ occ r
  swap
  · rw [S.none m hm, empty m hm]
  obtain ⟨-, ⟨n, X, hn, hun, hX, hbX, hp⟩ | ⟨hr, hp⟩⟩ := hB
  · replace hn : n ∈ occ r := hn
    rw [S.times hn, interior_Icc] at hun
    have hu1 : o n < u := NNReal.coe_lt_coe.1 hun.1
    have hu2 : u < e n := NNReal.coe_lt_coe.1 hun.2
    by_cases hmn : m = n
    · subst hmn
      have h3 : ¬ENNReal.ofReal y ≤ bankPos γ (forget r) j m 0 := by
        rw [← hp, not_le]
        exact (hmono m (half_pos hX).le).trans_lt (hlt m hm _ _ (half_pos hX) (half_lt_self hX))
      have h4 : {x | 0 < x ∧ ENNReal.ofReal y ≤ bankPos γ (forget r) j m x} = Ici X := by
        ext x
        rw [← hp]
        refine ⟨fun h => not_lt.1 fun h5 => absurd h.2 (not_le.2 (hlt m hm _ _ h.1 h5)), fun h => ⟨hX.trans_le h, hmono m h⟩⟩
      rw [bankVec, ite_eq_left ((occ_forget m).2 hm), ite_eq_right h3, ite_eq_left ⟨X, hX, hp.ge⟩, h4, csInf_Ici]
      exact (S.coord m hm u).trans hbX
    · rcases S.disj hm hn hmn with h3 | h3
      · rw [S.after hm (h3.trans hu1).le, passed m hm]
        rw [← hp]
        exact (upto_mono _ (NNReal.coe_le_coe.2 h3.le)).trans (hge n hn X)
      · rw [S.before hm (hu2.trans h3).le, ahead m hm]
        rw [← hp]
        exact (hle n hn X).trans (upto_mono _ (NNReal.coe_le_coe.2 h3.le))
  · rw [S.half.sum_eq S.thin] at hp
    have hres := S.mem_res.1 (⟨u.2, (S.half.not_int S.thin).1 hr⟩ : (u : ℝ) ∈ Res (occ r) (op η 0 .right V) (cl η 0 .right V))
    rcases hres m hm with h3 | h3
    · rw [S.before hm h3, ahead m hm]
      rw [hp]; exact upto_mono _ (NNReal.coe_le_coe.2 h3)
    · rw [S.after hm h3, passed m hm]
      rw [hp]; exact upto_mono _ (NNReal.coe_le_coe.2 h3)

end Sit

end MoT.S27CA
