import MoT.S33J1B

/-!
# Pieces 29.N3c, 33.J1, part D: a disk has one side (deterministic)

`Nice`: a circle disk with the sweep of 29.N3a, clause 1. Almost all its boundary points are visited once (`Nice.D`), there are infinitely many, and their
times tend to the time of disconnection. `side_of`: two sweeps with the same times at infinitely many points have the same direction. `Idx.self`: the disk
which 29.N3a gives for the jump `v` is the disk of `v` in the gluing. So `exists_nice`: *every* component which is not outside the walls has the sweep of
29.N3a. `one_side_det`: no component is a bubble of both sides.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S33J1

open MoT.For MoT.Zip MoT.Sk28 MoT.S28C1

/-! ## Real Moebius maps -/

/-- The value of a real Moebius map. -/
def mob (m k p q y : ℝ) : ℝ := (m * y + k) / (p * y + q)

theorem mob_sub {m k p q y y' : ℝ} (h : p * y + q ≠ 0) (h' : p * y' + q ≠ 0) :
    mob m k p q y' - mob m k p q y = (m * q - k * p) * (y' - y) / ((p * y + q) * (p * y' + q)) := by
  unfold mob
  rw [div_sub_div _ _ h' h, div_eq_div_iff (mul_ne_zero h' h) (mul_ne_zero h h')]
  ring

theorem mob_lt {m k p q y y' : ℝ} (hdet : 0 < m * q - k * p) (h : 0 < (p * y + q) * (p * y' + q)) (hy : y < y') : mob m k p q y < mob m k p q y' := by
  have h1 : p * y + q ≠ 0 := fun h0 => by rw [h0, zero_mul] at h; exact lt_irrefl _ h
  have h2 : p * y' + q ≠ 0 := fun h0 => by rw [h0, mul_zero] at h; exact lt_irrefl _ h
  rw [← sub_pos, mob_sub h1 h2]
  exact div_pos (mul_pos hdet (sub_pos.2 hy)) h

theorem two_of_infinite {S : Set ℝ} (hS : S.Infinite) : ∃ y ∈ S, ∃ y' ∈ S, y < y' := by
  obtain ⟨y, hy, y', hy', hne⟩ := hS.nontrivial
  rcases hne.lt_or_gt with h | h
  · exact ⟨y, hy, y', hy', h⟩
  · exact ⟨y', hy', y, hy, h⟩

/-- **Two sweeps with the same times have the same direction.** `f` is the time of visit; the second coordinate is `mob y`. -/
theorem side_of {e e' : Side} {m k p q : ℝ} (hdet : 0 < m * q - k * p) {S : Set ℝ} (hS : S.Infinite) (hne : ∀ y ∈ S, p * y + q ≠ 0) {f : ℝ → ℝ≥0}
    (h1 : ∀ y ∈ S, ∀ y' ∈ S, along e y < along e y' → f y < f y')
    (h2 : ∀ y ∈ S, ∀ y' ∈ S, along e' (mob m k p q y) < along e' (mob m k p q y') → f y < f y') : e = e' := by
  obtain ⟨y, hy, y', hy', hlt, hs⟩ : ∃ y ∈ S, ∃ y' ∈ S, y < y' ∧ 0 < (p * y + q) * (p * y' + q) := by
    have hu : S = (S ∩ {y | 0 < p * y + q}) ∪ (S ∩ {y | p * y + q < 0}) := by
      rw [← inter_union_distrib_left, eq_comm, inter_eq_left]
      exact fun y hy => (hne y hy).lt_or_gt.symm
    rw [hu, infinite_union] at hS
    rcases hS with h | h
    · obtain ⟨y, hy, y', hy', hlt⟩ := two_of_infinite h
      exact ⟨y, hy.1, y', hy'.1, hlt, mul_pos hy.2 hy'.2⟩
    · obtain ⟨y, hy, y', hy', hlt⟩ := two_of_infinite h
      exact ⟨y, hy.1, y', hy'.1, hlt, mul_pos_of_neg_of_neg hy.2 hy'.2⟩
  have h3 := mob_lt hdet hs hlt
  cases e <;> cases e'
  · rfl
  · exact absurd (h1 y hy y' hy' (by rw [along_left, along_left]; exact hlt))
      (lt_asymm (h2 y' hy' y hy (by rw [along_right, along_right]; exact neg_lt_neg h3)))
  · exact absurd (h1 y' hy' y hy (by rw [along_right, along_right]; exact neg_lt_neg hlt))
      (lt_asymm (h2 y hy y' hy' (by rw [along_left, along_left]; exact h3)))
  · rfl

/-! ## The disks of 29.N3a -/

variable {γ : ℝ} {x : HField × Curve} {N : ℝ≥0 → ℝ≥0} {e e' s : Side} {v v' : ℝ≥0} {U U' : Set ℂ} {b b' : Sweep}

/-- A circle disk with the sweep of 29.N3a. -/
structure Nice (γ : ℝ) (x : HField × Curve) (N : ℝ≥0 → ℝ≥0) (e : Side) (v : ℝ≥0) (U : Set ℂ) (b : Sweep) : Prop where
  jump : v ∈ Lev.jumps (forestOf γ x e).path
  bub : IsBubble (capOf x.2) e U b
  op : b.op = ⊥
  close : N (closeCap (capOf x.2) U) = Lev.circleTime (forestOf γ x e).path v 0
  disk : RDisk.mk γ (bubbleField γ x.1 b) = (forestOf γ x e).disk v
  per : perim γ (bubbleField γ x.1 b) = Lev.jump (forestOf γ x e).path v
  ae : ∀ᵐ y ∂rootLen γ (bubbleField γ x.1 b), OnceAt (capOf x.2) (b.T y) ∧
    N (b.T y) = Lev.circleTime (forestOf γ x e).path v (Lev.jump (forestOf γ x e).path v - zCoord γ e (bubbleField γ x.1 b) y)

/-- The boundary points which are visited once, at the time given by the forest. -/
def good (γ : ℝ) (x : HField × Curve) (N : ℝ≥0 → ℝ≥0) (e : Side) (v : ℝ≥0) (b : Sweep) : Set ℝ :=
  {y | OnceAt (capOf x.2) (b.T y) ∧
    N (b.T y) = Lev.circleTime (forestOf γ x e).path v (Lev.jump (forestOf γ x e).path v - zCoord γ e (bubbleField γ x.1 b) y)}

theorem op_lt (h : b.op = ⊥) (y : ℝ) : b.op < (along e y : ℝ) := h ▸ EReal.bot_lt_coe _

theorem Nice.mono (h : Nice γ x N e v U b) {y y' : ℝ} (hy : along e y < along e y') : b.T y < b.T y' := h.bub.mono y y' (op_lt h.op y) hy

theorem Nice.finite (h : Nice γ x N e v U b) : rootLen γ (bubbleField γ x.1 b) univ ≠ ⊤ := fun h1 => by
  have h2 := h.per
  have h3 : 0 < Lev.jump (forestOf γ x e).path v := h.jump
  rw [perim, h1, ENNReal.toReal_top] at h2
  exact h3.ne h2

theorem Nice.z_mem (h : Nice γ x N e v U b) (y : ℝ) :
    Lev.jump (forestOf γ x e).path v - zCoord γ e (bubbleField γ x.1 b) y ∈ Icc 0 (Lev.jump (forestOf γ x e).path v) := by
  have h1 : zCoord γ e (bubbleField γ x.1 b) y ≤ perim γ (bubbleField γ x.1 b) := ENNReal.toReal_mono h.finite (measure_mono (subset_univ _))
  have h2 : 0 ≤ zCoord γ e (bubbleField γ x.1 b) y := ENNReal.toReal_nonneg
  rw [h.per] at h1
  exact ⟨by linarith, by linarith⟩

/-- No good point is the last one. -/
theorem Nice.no_last (h : Nice γ x N e v U b) (hN : Function.Injective N) {y : ℝ} (hy : y ∈ good γ x N e v b) : ∃ y' ∈ good γ x N e v b, along e y < along e y' := by
  by_contra hn
  push Not at hn
  have h1 : zCoord γ e (bubbleField γ x.1 b) y = Lev.jump (forestOf γ x e).path v := by
    rw [← h.per, perim, zCoord]
    congr 1
    refine measure_eq_measure_of_null_sdiff (subset_univ _) (measure_mono_null (fun y' hy' h2 => hy'.2 (hn y' h2)) h.ae)
  have h2 := hy.2
  rw [h1, sub_self, ← h.close] at h2
  exact (h.bub.visit_lt (op_lt h.op y)).ne (hN h2)

theorem Nice.nonempty (h : Nice γ x N e v U b) : (good γ x N e v b).Nonempty := by
  by_contra hn
  rw [not_nonempty_iff_eq_empty] at hn
  have h1 : rootLen γ (bubbleField γ x.1 b) univ = 0 := measure_mono_null (show univ ⊆ (good γ x N e v b)ᶜ by rw [hn, compl_empty]) h.ae
  have h2 := h.per
  have h3 : 0 < Lev.jump (forestOf γ x e).path v := h.jump
  rw [perim, h1, ENNReal.toReal_zero] at h2
  exact h3.ne h2

theorem infinite_of_no_last {S : Set ℝ} {f : ℝ → ℝ} (h0 : S.Nonempty) (h : ∀ y ∈ S, ∃ y' ∈ S, f y < f y') : S.Infinite := fun hf => by
  obtain ⟨y, hy, hm⟩ := hf.exists_maximalFor f S h0
  obtain ⟨y', hy', hlt⟩ := h y hy
  exact not_le.2 hlt (hm hy' hlt.le)

theorem Nice.infinite (h : Nice γ x N e v U b) (hN : Function.Injective N) : (good γ x N e v b).Infinite :=
  infinite_of_no_last h.nonempty fun _ hy => h.no_last hN hy

/-- At a given point of the sphere there is at most one good boundary point. -/
theorem Nice.over (h : Nice γ x N e v U b) (P : Sph) : (good γ x N e v b ∩ {y | b.F (realPt y) = P}).Subsingleton := by
  rintro y ⟨hy, hyP⟩ y' ⟨hy', hyP'⟩
  have h1 : (capOf x.2).η (b.T y') = (capOf x.2).η (b.T y) := pt_inj (by
    rw [← h.bub.swept y (op_lt h.op y), ← h.bub.swept y' (op_lt h.op y')]; exact (hyP'.trans (Eq.symm hyP)))
  have h2 := hy.1.2 _ h1
  by_contra hne
  have h3 : along e y ≠ along e y' := fun h3 => hne (by cases e <;> simpa [along, Side.sign] using h3)
  rcases h3.lt_or_gt with h4 | h4
  · exact (h.mono h4).ne' h2
  · exact (h.mono h4).ne h2

theorem Nice.avoid (h : Nice γ x N e v U b) (hN : Function.Injective N) {F : Set Sph} (hF : F.Finite) {m k p q : ℝ} (hdet : 0 < m * q - k * p) :
    {y ∈ good γ x N e v b | p * y + q ≠ 0 ∧ b.F (realPt y) ∉ F}.Infinite := by
  have h1 : (⋃ P ∈ F, good γ x N e v b ∩ {y | b.F (realPt y) = P}).Finite := hF.biUnion fun P _ => (h.over P).finite
  have h2 : {y : ℝ | p * y + q = 0}.Subsingleton := fun y hy y' hy' => by
    have hy : p * y + q = 0 := hy
    have hy' : p * y' + q = 0 := hy'
    have hp : p ≠ 0 := fun h0 => by subst h0; simp at hy; subst hy; simp at hdet
    exact mul_left_cancel₀ hp (by linarith)
  refine ((h.infinite hN).sdiff (h1.union h2.finite)).mono fun y hy => ⟨hy.1, fun h3 => hy.2 (.inr h3), fun h3 => hy.2 (.inl ?_)⟩
  exact mem_biUnion h3 ⟨hy.1, rfl⟩

end MoT.S33J1
