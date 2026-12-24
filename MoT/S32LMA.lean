import MoT.Pf.S27_F1a
import MoT.S32L6CA
import MoT.S32L6CE
import MoT.Sk31Def

/-!
# 32.L6a, 32.L6b, part A: the jumps of one excursion read back, and their enumeration by size

`back y L T` is the excursion on the gap `(L,T)` read back from `T`. Its jumps are the downward jumps of `y` inside `(L,T)`, read back; if the
sizes are different and there are infinitely many, then `rankJump` enumerates them all, each once.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S32LM

open MoT.Lev MoT.Sk31 MoT.S32L6C

variable {y V : ℝ≥0 → ℝ} {L T : ℝ≥0}

theorem back_left (hy : IsCadlag y) {s : ℝ≥0} (hs : s ≤ T - L) : Tendsto (back y L T) (𝓝[<] s) (𝓝 (y (T - s) - y L)) := by
  have hc : Tendsto (fun x => T - x) (𝓝[<] s) (𝓝[>] (T - s)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨((continuous_const.sub continuous_id).tendsto s).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact tsub_lt_tsub_left_of_le (hs.trans tsub_le_self) hx
  refine (((leftLim_right hy (T - s)).comp hc).sub_const (y L)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (ite_eq_left (lt_of_lt_of_le hx hs)).symm

/-- A jump of the reversed path at `s` is the jump of `y` at `T - s`, with the other sign. -/
theorem jump_back (hy : IsCadlag y) {s : ℝ≥0} (h0 : 0 < s) (hs : s < T - L) : jump (back y L T) s = -jump y (T - s) := by
  have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h0⟩
  have e : back y L T s = Function.leftLim y (T - s) - y L := ite_eq_left hs
  rw [jump, leftLim_eq_of_tendsto (back_left hy hs.le), e, jump]
  ring

/-- There is no jump at the start of the reversed path, and none after it has reached zero. -/
theorem jump_back_zero (hy : IsCadlag y) (hLT : L ≤ T) {s : ℝ≥0} (hs : s = 0 ∨ T - L ≤ s) : jump (back y L T) s = 0 := by
  rcases eq_or_ne s 0 with rfl | h0
  · exact jump_zero _
  have hs' : T - L ≤ s := hs.resolve_left h0
  have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 h0⟩
  have e : back y L T s = 0 := ite_eq_right (not_lt.2 hs')
  have hl : Tendsto (back y L T) (𝓝[<] s) (𝓝 0) := by
    rcases hs'.eq_or_lt with h | h
    · have := back_left (T := T) (L := L) hy h.ge
      rwa [← h, tsub_tsub_cancel_of_le hLT, sub_self, h] at this
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT h] with x hx
      exact (ite_eq_right (not_lt.2 hx.1.le)).symm
  rw [jump, leftLim_eq_of_tendsto hl, e, sub_zero]

theorem mem_jumps_back (hy : IsCadlag y) (hLT : L ≤ T) {s : ℝ≥0} :
    s ∈ jumps (back y L T) ↔ 0 < s ∧ s < T - L ∧ jump y (T - s) < 0 := by
  constructor
  · intro (h : 0 < jump (back y L T) s)
    have h0 : 0 < s := pos_iff_ne_zero.2 fun e => h.ne' (jump_back_zero hy hLT (.inl e))
    have h1 : s < T - L := not_le.1 fun e => h.ne' (jump_back_zero hy hLT (.inr e))
    rw [jump_back hy h0 h1] at h
    exact ⟨h0, h1, neg_pos.1 h⟩
  · rintro ⟨h0, h1, h2⟩
    show 0 < jump (back y L T) s
    rw [jump_back hy h0 h1]
    exact neg_pos.2 h2

/-- The lifetime of the excursion read back. -/
theorem life_back (hj : ∀ t, jump y t ≤ 0) (h1 : ∀ t ∈ Ioo L T, y L < y t) (h2 : y L < Function.leftLim y T) :
    life (back y L T) = T - L := by
  refine IsLeast.csInf_eq ⟨(ite_eq_right (lt_irrefl _) : back y L T (T - L) = 0).le, fun s hs => ?_⟩
  by_contra h
  have h' : s < T - L := not_le.1 h
  have e : back y L T s = Function.leftLim y (T - s) - y L := ite_eq_left h'
  have hs' : back y L T s ≤ 0 := hs
  rw [e] at hs'
  rcases eq_or_ne s 0 with rfl | h0
  · rw [tsub_zero] at hs'; linarith
  · have hLT : L < T := tsub_pos_iff_lt.1 (zero_le.trans_lt h')
    have a := h1 (T - s) ⟨lt_tsub_comm.1 h', tsub_lt_self (zero_le.trans_lt hLT) (pos_iff_ne_zero.2 h0)⟩
    have b := hj (T - s)
    rw [jump] at b
    linarith

/-! ## The jumps by decreasing size -/

/-- The larger jumps. -/
def larger (V : ℝ≥0 → ℝ) (s : ℝ≥0) : Set ℝ≥0 := {r | r ∈ jumps V ∧ jump V s < jump V r}

theorem finite_larger (hV : IsCadlag V) {R : ℝ≥0} (hR : ∀ s ∈ jumps V, s ≤ R) {s : ℝ≥0} (hs : s ∈ jumps V) : (larger V s).Finite :=
  (Pf.S27_F1.finite_big hV hs R).subset fun r hr => ⟨⟨S32L6C.pos_of_jump (ne_of_gt hr.1), hR r hr.1⟩, hr.2⟩

theorem ncard_lt (hV : IsCadlag V) {R : ℝ≥0} (hR : ∀ s ∈ jumps V, s ≤ R) {s r : ℝ≥0} (hs : s ∈ jumps V) (hr : r ∈ jumps V)
    (h : jump V s < jump V r) : (larger V r).ncard < (larger V s).ncard :=
  ncard_lt_ncard ⟨fun _ hx => ⟨hx.1, h.trans hx.2⟩, fun hsub => lt_irrefl _ (hsub (show r ∈ larger V s from ⟨hr, h⟩)).2⟩
    (finite_larger hV hR hs)

/-- **The enumeration by size** of the jumps of a path with infinitely many jumps of different sizes, in a bounded time. -/
theorem rank_spec (hV : IsCadlag V) (hinj : InjOn (jump V) (jumps V)) (hinf : (jumps V).Infinite) {R : ℝ≥0} (hR : ∀ s ∈ jumps V, s ≤ R) :
    (∀ k, rankJump V k ∈ jumps V) ∧ Function.Injective (rankJump V) ∧ ∀ s ∈ jumps V, ∃ k, rankJump V k = s := by
  have inj : InjOn (fun s => (larger V s).ncard) (jumps V) := by
    intro s hs r hr (h : (larger V s).ncard = (larger V r).ncard)
    rcases lt_trichotomy (jump V s) (jump V r) with h1 | h1 | h1
    · exact absurd h (ncard_lt hV hR hs hr h1).ne'
    · exact hinj hs hr h1
    · exact absurd h (ncard_lt hV hR hr hs h1).ne
  have down : ∀ n k, ∀ s ∈ jumps V, (larger V s).ncard = k + n → ∃ r ∈ jumps V, (larger V r).ncard = k := by
    intro n
    induction n with
    | zero => exact fun k s hs h => ⟨s, hs, h⟩
    | succ n ih =>
      intro k s hs h
      have hne : (larger V s).Nonempty := nonempty_of_ncard_ne_zero (by omega)
      obtain ⟨r, hr, hmin⟩ := (finite_larger hV hR hs).exists_minimalFor (jump V) _ hne
      refine ih k r hr.1 ?_
      have e : larger V r = larger V s \ {r} := by
        ext x
        constructor
        · exact fun hx => ⟨⟨hx.1, hr.2.trans hx.2⟩, fun e : x = r => lt_irrefl _ (e ▸ hx.2)⟩
        · rintro ⟨hx, hxr⟩
          refine ⟨hx.1, lt_of_le_of_ne ?_ fun e => hxr (hinj hr.1 hx.1 e).symm⟩
          exact (le_total (jump V r) (jump V x)).elim id fun h => hmin hx h
      rw [e, ncard_sdiff_singleton_of_mem hr, h]
      omega
  have surj : ∀ k, ∃ s ∈ jumps V, (larger V s).ncard = k := by
    intro k
    have hi := hinf.image inj
    obtain ⟨m, ⟨s, hs, rfl⟩, hm⟩ := hi.exists_gt k
    exact down ((larger V s).ncard - k) k s hs (by dsimp only at hm; omega)
  have key : ∀ s ∈ jumps V, rankJump V (larger V s).ncard = s := by
    intro s hs
    have e : {r | r ∈ jumps V ∧ (larger V r).Finite ∧ (larger V r).ncard = (larger V s).ncard} = {s} := by
      ext r
      constructor
      · exact fun h => inj h.1 hs h.2.2
      · rintro rfl
        exact ⟨hs, finite_larger hV hR hs, rfl⟩
    have : rankJump V (larger V s).ncard = sInf {r | r ∈ jumps V ∧ (larger V r).Finite ∧ (larger V r).ncard = (larger V s).ncard} := rfl
    rw [this, e, csInf_singleton]
  have hk : ∀ k, rankJump V k ∈ jumps V ∧ (larger V (rankJump V k)).ncard = k := by
    intro k
    obtain ⟨s, hs, rfl⟩ := surj k
    rw [key s hs]
    exact ⟨hs, rfl⟩
  refine ⟨fun k => (hk k).1, fun k l h => ?_, fun s hs => ⟨_, key s hs⟩⟩
  rw [← (hk k).2, ← (hk l).2, h]

/-- What is used of the path `y` besides `LadderPath`: right continuous with left limits, only downward jumps, of different sizes, and dense. -/
structure JumpPath (y : ℝ≥0 → ℝ) : Prop where
  cadlag : IsCadlag y
  down : ∀ t, jump y t ≤ 0
  sizes : ∀ s t, jump y s < 0 → jump y s = jump y t → s = t
  dense : ∀ a b, a < b → ∃ t ∈ Ioo a b, jump y t < 0

theorem JumpPath.infinite (h : JumpPath y) {a b : ℝ≥0} (hab : a < b) : {t | t ∈ Ioo a b ∧ jump y t < 0}.Infinite := by
  intro hf
  obtain ⟨t, ht, ht'⟩ := h.dense a b hab
  obtain ⟨m, hm, hmin⟩ := hf.exists_minimalFor id _ ⟨t, ht, ht'⟩
  obtain ⟨r, hr, hr'⟩ := h.dense a m hm.1.1
  exact absurd (hmin (show r ∈ {t | t ∈ Ioo a b ∧ jump y t < 0} from ⟨⟨hr.1, hr.2.trans hm.1.2⟩, hr'⟩) hr.2.le) (not_le.2 hr.2)

/-- **All jumps inside an excursion**, by decreasing size: the times `T - rankJump V k` are different and are all the jumps in `(L,T)`. -/
theorem back_rank (h : JumpPath y) (hLT : L < T) :
    (∀ k, 0 < rankJump (back y L T) k ∧ rankJump (back y L T) k < T - L ∧ jump y (T - rankJump (back y L T) k) < 0 ∧
      jump (back y L T) (rankJump (back y L T) k) = -jump y (T - rankJump (back y L T) k)) ∧
    Function.Injective (fun k => T - rankJump (back y L T) k) ∧
    ∀ t ∈ Ioo L T, jump y t < 0 → ∃ k, T - rankJump (back y L T) k = t := by
  have hm := fun s => mem_jumps_back h.cadlag hLT.le (s := s)
  have hTT : ∀ {s}, s < T - L → T - (T - s) = s := fun hs => tsub_tsub_cancel_of_le (hs.le.trans tsub_le_self)
  have hinj : InjOn (jump (back y L T)) (jumps (back y L T)) := by
    intro s hs r hr e
    obtain ⟨a1, a2, a3⟩ := (hm s).1 hs
    obtain ⟨b1, b2, -⟩ := (hm r).1 hr
    rw [jump_back h.cadlag a1 a2, jump_back h.cadlag b1 b2, neg_inj] at e
    rw [← hTT a2, h.sizes _ _ a3 e, hTT b2]
  have hinf : (jumps (back y L T)).Infinite := by
    refine ((h.infinite hLT).image (f := fun t => T - t) ?_).mono ?_
    · intro s hs r hr (e : T - s = T - r)
      rw [← tsub_tsub_cancel_of_le hs.1.2.le, e, tsub_tsub_cancel_of_le hr.1.2.le]
    · rintro _ ⟨t, ⟨ht, ht'⟩, rfl⟩
      refine (hm _).2 ⟨tsub_pos_of_lt ht.2, tsub_lt_tsub_left_of_le ht.2.le ht.1, ?_⟩
      rwa [tsub_tsub_cancel_of_le ht.2.le]
  obtain ⟨r1, r2, r3⟩ := rank_spec (back_cadlag h.cadlag L T) hinj hinf fun s hs => ((hm s).1 hs).2.1.le
  refine ⟨fun k => ?_, fun k l e => r2 ?_, fun t ht ht' => ?_⟩
  · obtain ⟨a, b, c⟩ := (hm _).1 (r1 k)
    exact ⟨a, b, c, jump_back h.cadlag a b⟩
  · have e' : T - rankJump (back y L T) k = T - rankJump (back y L T) l := e
    rw [← hTT ((hm _).1 (r1 k)).2.1, e', hTT ((hm _).1 (r1 l)).2.1]
  · obtain ⟨k, hk⟩ := r3 (T - t) ((hm _).2 ⟨tsub_pos_of_lt ht.2, tsub_lt_tsub_left_of_le ht.2.le ht.1, by
      rwa [tsub_tsub_cancel_of_le ht.2.le]⟩)
    exact ⟨k, by rw [hk, tsub_tsub_cancel_of_le ht.2.le]⟩

end MoT.S32LM
